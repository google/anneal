// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sibling-workflow anti-spoofing linter (`audit_workflows`).
//!
//! Enforces `spec/SPEC.md` §2.1(3):
//! 1. Rejects `pull_request_target` in ANY workflow.
//! 2. Rejects `actions/checkout`, local `./` actions, or untrusted repository
//!    script execution
//!    in ANY job holding `id-token: write` or `packages: write` (or
//!    `write-all`).
//! 3. Verifies workflow job names / matrix declarations stay in sync with
//!    `ManifestV2`.

use std::collections::BTreeSet;

use anneal_ci_model::ManifestV2;
use serde_yaml_ng::{Mapping, Value};

use crate::PolicyError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkflowAuditFinding {
    pub workflow: String,
    pub job: Option<String>,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkflowAuditReport {
    pub workflows_scanned: usize,
    pub findings: Vec<WorkflowAuditFinding>,
}

impl WorkflowAuditReport {
    pub fn is_clean(&self) -> bool {
        self.findings.is_empty()
    }
}

/// Audit all `.github/workflows/*.yml` files against anti-spoofing invariants
/// and `manifest`.
///
/// Returns `Ok(report)` when zero violations exist; fails closed with
/// `Err(PolicyError)` on
/// malformed YAML or any security/sync violation.
pub fn audit_workflows(
    workflows: &[(String, String)],
    manifest: &ManifestV2,
) -> Result<WorkflowAuditReport, PolicyError> {
    let mut findings = Vec::new();
    let mut discovered_check_refs: BTreeSet<String> = BTreeSet::new();
    let mut invoked_check_ids: Vec<(String, String, String)> = Vec::new();
    let mut has_dynamic_plan_matrix = false;

    for (filename, content) in workflows {
        let doc: Value =
            serde_yaml_ng::from_str(content).map_err(|e| PolicyError::WorkflowViolation {
                workflow: filename.clone(),
                reason: format!("malformed YAML: {e}"),
            })?;

        let Some(root) = doc.as_mapping() else {
            return Err(PolicyError::WorkflowViolation {
                workflow: filename.clone(),
                reason: "workflow root must be a YAML mapping".to_string(),
            });
        };

        // Rule 1: Reject `pull_request_target` anywhere in `on`.
        if has_pull_request_target(root) {
            findings.push(WorkflowAuditFinding {
                workflow: filename.clone(),
                job: None,
                reason: "forbidden trigger `pull_request_target` detected".to_string(),
            });
        }

        let is_pull_request_wf = has_pull_request_trigger(root);
        let is_trusted_wf = filename.ends_with("_ci-trusted-impl.yml")
            || filename.ends_with("ci-trusted.yml")
            || has_trigger(root, "merge_group")
            || has_trigger(root, "push");

        // Compute workflow-level permissions baseline.
        let top_perms = parse_privileged_perms(map_get_str(root, "permissions"));
        if is_pull_request_wf && top_perms.is_privileged() {
            findings.push(WorkflowAuditFinding {
                workflow: filename.clone(),
                job: None,
                reason: format!(
                    "pull_request workflow must be strictly read-only, found top-level `{}`",
                    top_perms.describe()
                ),
            });
        }

        if let Some(jobs) = map_get_str(root, "jobs").and_then(Value::as_mapping) {
            for (job_key_val, job_val) in jobs {
                let job_key = job_key_val.as_str().unwrap_or("<non-string>").to_string();
                discovered_check_refs.insert(job_key.clone());

                let Some(job_map) = job_val.as_mapping() else {
                    findings.push(WorkflowAuditFinding {
                        workflow: filename.clone(),
                        job: Some(job_key),
                        reason: "job entry must be a YAML mapping".to_string(),
                    });
                    continue;
                };

                if let Some(name) = map_get_str(job_map, "name").and_then(Value::as_str) {
                    discovered_check_refs.insert(name.to_string());
                }

                // Rule 1b: Reusable workflow references must be pinned to a
                // 40-hex commit SHA.
                if let Some(uses_wf) = map_get_str(job_map, "uses").and_then(Value::as_str)
                    && uses_wf.contains("/.github/workflows/")
                {
                    let valid_pin = uses_wf
                        .rsplit_once('@')
                        .is_some_and(|(_, sha)| anneal_ci_model::is_lower_hex(sha, 40));
                    if !valid_pin {
                        findings.push(WorkflowAuditFinding {
                            workflow: filename.clone(),
                            job: Some(job_key.clone()),
                            reason: format!(
                                "unpinned reusable workflow `{uses_wf}` must be pinned to a 40-lowercase-hex commit SHA"
                            ),
                        });
                    }
                }

                // Collect matrix-declared check identifiers if present.
                if has_plan_driven_matrix(job_map) {
                    has_dynamic_plan_matrix = true;
                }
                collect_matrix_check_refs(job_map, &mut discovered_check_refs);

                // Effective permissions: job-level overrides workflow-level
                // when present.
                let eff_perms = match map_get_str(job_map, "permissions") {
                    Some(job_perm_val) => parse_privileged_perms(Some(job_perm_val)),
                    None => top_perms,
                };

                if is_pull_request_wf && eff_perms.is_privileged() && !top_perms.is_privileged() {
                    findings.push(WorkflowAuditFinding {
                        workflow: filename.clone(),
                        job: Some(job_key.clone()),
                        reason: format!(
                            "pull_request workflow must be strictly read-only, found job-level `{}`",
                            eff_perms.describe()
                        ),
                    });
                }

                // Rule 2: Privileged jobs (`id-token: write` or `packages:
                // write`) MUST NOT
                // checkout untrusted code or execute repo scripts.
                if let Some(steps) = map_get_str(job_map, "steps").and_then(Value::as_sequence) {
                    for (step_idx, step_val) in steps.iter().enumerate() {
                        let Some(step_map) = step_val.as_mapping() else {
                            continue;
                        };
                        if eff_perms.is_privileged() {
                            audit_privileged_step(
                                filename,
                                &job_key,
                                step_idx,
                                step_map,
                                eff_perms,
                                &mut findings,
                            );
                        }
                        // Collect explicit `anneal-ci run-check <id>`
                        // invocations for sync check, and forbid
                        // `--ephemeral-env-dir` in any trusted or privileged
                        // workflow.
                        if let Some(run_cmd) = map_get_str(step_map, "run").and_then(Value::as_str)
                        {
                            if (is_trusted_wf || eff_perms.is_privileged())
                                && run_cmd.contains("--ephemeral-env-dir")
                            {
                                findings.push(WorkflowAuditFinding {
                                    workflow: filename.clone(),
                                    job: Some(job_key.clone()),
                                    reason: format!(
                                        "step {step_idx} uses `--ephemeral-env-dir` in a trusted or privileged workflow"
                                    ),
                                });
                            }
                            for check_id in extract_run_check_invocations(run_cmd) {
                                discovered_check_refs.insert(check_id.clone());
                                invoked_check_ids.push((
                                    filename.clone(),
                                    job_key.clone(),
                                    check_id,
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    // Rule 3: Verify ManifestV2 checks stay in sync with workflow job names.
    // When workflows dispatch checks dynamically via Stage-0 `plan` outputs
    // (`strategy.matrix: ${{ fromJSON(needs.plan.outputs.*) }}`), every check
    // declared in `ManifestV2` is materialized from `plan.json` at runtime, so
    // static enumeration of every check ID in YAML is not required (explicit
    // static `run-check <id>` invocations are still checked below).
    let manifest_check_ids: BTreeSet<&str> =
        manifest.checks.iter().map(|c| c.id.as_str()).collect();
    if !has_dynamic_plan_matrix {
        for check in &manifest.checks {
            if !check.required {
                continue;
            }
            let expanded = ManifestV2::expand_check_ids(check).unwrap_or_default();
            let has_base = discovered_check_refs.contains(&check.id);
            let has_all_expanded = !expanded.is_empty()
                && expanded.iter().all(|id| discovered_check_refs.contains(id));
            if !has_base && !has_all_expanded {
                findings.push(WorkflowAuditFinding {
                    workflow: "<manifest-sync>".to_string(),
                    job: Some(check.id.clone()),
                    reason: format!(
                        "required manifest check `{}` is missing from workflow job definitions",
                        check.id
                    ),
                });
            }
        }
    }

    for (wf, job, check_id) in invoked_check_ids {
        // Ignore template expressions like `${{ matrix.check }}`.
        if check_id.contains("${{") || check_id.starts_with('$') {
            continue;
        }
        if !manifest_check_ids.contains(check_id.as_str()) {
            findings.push(WorkflowAuditFinding {
                workflow: wf,
                job: Some(job),
                reason: format!(
                    "workflow invokes unknown check `{check_id}` not declared in ManifestV2"
                ),
            });
        }
    }

    if let Some(first) = findings.first() {
        return Err(PolicyError::WorkflowViolation {
            workflow: first.workflow.clone(),
            reason: findings
                .iter()
                .map(|f| match &f.job {
                    Some(j) => format!("[{}:{}] {}", f.workflow, j, f.reason),
                    None => format!("[{}] {}", f.workflow, f.reason),
                })
                .collect::<Vec<_>>()
                .join("; "),
        });
    }

    Ok(WorkflowAuditReport { workflows_scanned: workflows.len(), findings })
}

#[derive(Debug, Clone, Copy, Default)]
struct PrivilegedPerms {
    id_token_write: bool,
    packages_write: bool,
}

impl PrivilegedPerms {
    fn is_privileged(self) -> bool {
        self.id_token_write || self.packages_write
    }

    fn describe(self) -> &'static str {
        match (self.id_token_write, self.packages_write) {
            (true, true) => "id-token: write, packages: write",
            (true, false) => "id-token: write",
            (false, true) => "packages: write",
            (false, false) => "none",
        }
    }
}

fn parse_privileged_perms(val: Option<&Value>) -> PrivilegedPerms {
    let Some(v) = val else {
        return PrivilegedPerms::default();
    };
    if let Some(s) = v.as_str() {
        if s.eq_ignore_ascii_case("write-all") {
            return PrivilegedPerms { id_token_write: true, packages_write: true };
        }
        return PrivilegedPerms::default();
    }
    let Some(map) = v.as_mapping() else {
        return PrivilegedPerms::default();
    };
    let id_token_write = map_get_str(map, "id-token")
        .and_then(Value::as_str)
        .is_some_and(|s| s.eq_ignore_ascii_case("write"));
    let packages_write = map_get_str(map, "packages")
        .and_then(Value::as_str)
        .is_some_and(|s| s.eq_ignore_ascii_case("write"));
    PrivilegedPerms { id_token_write, packages_write }
}

fn map_get_str<'a>(map: &'a Mapping, key: &str) -> Option<&'a Value> {
    map.get(Value::String(key.to_string()))
}

fn has_pull_request_target(root: &Mapping) -> bool {
    has_trigger(root, "pull_request_target")
}

fn has_pull_request_trigger(root: &Mapping) -> bool {
    has_trigger(root, "pull_request")
}

fn has_trigger(root: &Mapping, trigger: &str) -> bool {
    // Handle both `"on"` and YAML 1.1 `true` key parsing.
    let on_val = map_get_str(root, "on").or_else(|| root.get(Value::Bool(true)));
    let Some(on_val) = on_val else {
        return false;
    };
    match on_val {
        Value::String(s) => s == trigger,
        Value::Sequence(seq) => seq.iter().any(|item| item.as_str() == Some(trigger)),
        Value::Mapping(m) => map_get_str(m, trigger).is_some(),
        _ => false,
    }
}

fn audit_privileged_step(
    workflow: &str,
    job: &str,
    step_idx: usize,
    step: &Mapping,
    perms: PrivilegedPerms,
    findings: &mut Vec<WorkflowAuditFinding>,
) {
    if let Some(uses) = map_get_str(step, "uses").and_then(Value::as_str) {
        let lower = uses.trim().to_ascii_lowercase();
        if lower == "actions/checkout" || lower.starts_with("actions/checkout@") {
            findings.push(WorkflowAuditFinding {
                workflow: workflow.to_string(),
                job: Some(job.to_string()),
                reason: format!(
                    "step {step_idx} uses `{uses}` inside privileged job ({})",
                    perms.describe()
                ),
            });
        }
        if lower.starts_with("./") || lower.starts_with("../") {
            findings.push(WorkflowAuditFinding {
                workflow: workflow.to_string(),
                job: Some(job.to_string()),
                reason: format!(
                    "step {step_idx} uses local repository action `{uses}` inside privileged job ({})",
                    perms.describe()
                ),
            });
        }
    }

    if let Some(run_script) = map_get_str(step, "run").and_then(Value::as_str)
        && let Some(offender) = find_untrusted_repo_script_exec(run_script)
    {
        findings.push(WorkflowAuditFinding {
            workflow: workflow.to_string(),
            job: Some(job.to_string()),
            reason: format!(
                "step {step_idx} executes untrusted repository script (`{offender}`) inside privileged job ({})",
                perms.describe()
            ),
        });
    }
}

/// Detect untrusted repository script execution inside privileged checkout-free
/// jobs.
fn find_untrusted_repo_script_exec(script: &str) -> Option<String> {
    for raw_line in script.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let tokens: Vec<&str> = line.split_whitespace().collect();
        if tokens.is_empty() {
            continue;
        }

        // Direct relative executable invocation (`./...`)
        for &tok in &tokens {
            let cleaned = tok.trim_matches(|c| c == '"' || c == '\'' || c == ';');
            if cleaned.starts_with("./") || cleaned.starts_with("../") {
                return Some(cleaned.to_string());
            }
        }

        // Shell or interpreter executing a relative repo path
        let first = tokens[0];
        if matches!(
            first,
            "bash" | "sh" | "dash" | "zsh" | "source" | "." | "python" | "python3" | "node"
        ) {
            for &arg in &tokens[1..] {
                if arg.starts_with('-') {
                    continue;
                }
                let cleaned = arg.trim_matches(|c| c == '"' || c == '\'' || c == ';');
                // Allow absolute system/runner-temp paths (`/tmp/...`,
                // `$RUNNER_TEMP/...`).
                if !cleaned.starts_with('/')
                    && !cleaned.starts_with('$')
                    && (cleaned.contains('/')
                        || cleaned.ends_with(".sh")
                        || cleaned.ends_with(".py"))
                {
                    return Some(format!("{first} {cleaned}"));
                }
                break;
            }
        }

        // Running `cargo` or `git checkout` inside a privileged
        // signing/publishing job
        if first == "cargo" {
            return Some("cargo".to_string());
        }
        if first == "git"
            && tokens
                .get(1)
                .is_some_and(|&sub| matches!(sub, "checkout" | "clone" | "pull" | "switch"))
        {
            return Some(format!("git {}", tokens[1]));
        }
    }
    None
}

fn has_plan_driven_matrix(job_map: &Mapping) -> bool {
    map_get_str(job_map, "strategy")
        .and_then(Value::as_mapping)
        .and_then(|s| map_get_str(s, "matrix"))
        .and_then(Value::as_str)
        .is_some_and(|expr| expr.contains("fromJSON(needs.plan.outputs."))
}

fn collect_matrix_check_refs(job_map: &Mapping, out: &mut BTreeSet<String>) {
    let Some(matrix) = map_get_str(job_map, "strategy")
        .and_then(Value::as_mapping)
        .and_then(|s| map_get_str(s, "matrix"))
        .and_then(Value::as_mapping)
    else {
        return;
    };

    for key in ["check", "check_id", "checks", "job"] {
        if let Some(seq) = map_get_str(matrix, key).and_then(Value::as_sequence) {
            for v in seq {
                if let Some(s) = v.as_str() {
                    out.insert(s.to_string());
                }
            }
        }
    }
    if let Some(includes) = map_get_str(matrix, "include").and_then(Value::as_sequence) {
        for item in includes {
            if let Some(m) = item.as_mapping() {
                for key in ["check", "check_id", "id", "name"] {
                    if let Some(s) = map_get_str(m, key).and_then(Value::as_str) {
                        out.insert(s.to_string());
                    }
                }
            }
        }
    }
}

fn extract_run_check_invocations(script: &str) -> Vec<String> {
    let mut found = Vec::new();
    for line in script.lines() {
        let tokens: Vec<&str> = line.split_whitespace().collect();
        for win in tokens.windows(2) {
            if win[0] == "run-check" {
                let id = win[1].trim_matches(|c| c == '"' || c == '\'' || c == ';');
                if !id.is_empty() && !id.starts_with('-') {
                    found.push(id.to_string());
                }
            }
        }
    }
    found
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    fn test_manifest() -> ManifestV2 {
        ManifestV2::from_toml_str(
            r#"
schema_version = 2
cas_epoch = 1

[repo]
slug = "google/anneal"
id = "1470611610"
trusted_engine_shas = ["0123456789abcdef0123456789abcdef01234567"]

[tcb]
owner_user_ids = [1001]

[runners]
profile = "large"

[envs.anneal-base]
dockerfile = "envs/anneal-base.Dockerfile"

[[checks]]
id = "lint-and-tools"
env = "anneal-base"
command = ["echo", "ok"]

[[checks]]
id = "audit-pass1"
env = "anneal-base"
command = ["echo", "ok"]
"#,
        )
        .unwrap()
    }

    #[test]
    fn clean_privilege_separated_workflows_pass() {
        let manifest = test_manifest();
        let wf = r#"
name: CI Trusted
on:
  merge_group:
  push:
    branches: [main]
permissions:
  contents: read
jobs:
  lint-and-tools:
    runs-on: ubuntu-latest
    steps:
      - run: /tmp/anneal-ci run-check lint-and-tools
  audit-pass1:
    runs-on: ubuntu-latest
    steps:
      - run: /tmp/anneal-ci run-check audit-pass1
  publish-receipts:
    runs-on: ubuntu-latest
    permissions:
      id-token: write
      packages: write
    steps:
      - run: /tmp/anneal-ci publish-receipts --plan "$RUNNER_TEMP/plan.json"
"#;
        let report =
            audit_workflows(&[("_ci-trusted-impl.yml".to_string(), wf.to_string())], &manifest)
                .unwrap();
        assert!(report.is_clean());
        assert_eq!(report.workflows_scanned, 1);
    }

    #[test]
    fn rejects_pull_request_target() {
        let manifest = test_manifest();
        let wf = r#"
name: Bad
on:
  pull_request_target:
jobs:
  lint-and-tools:
    runs-on: ubuntu-latest
    steps: []
  audit-pass1:
    runs-on: ubuntu-latest
    steps: []
"#;
        let err =
            audit_workflows(&[("bad.yml".to_string(), wf.to_string())], &manifest).unwrap_err();
        assert!(err.to_string().contains("pull_request_target"));
    }

    #[test]
    fn rejects_checkout_and_repo_scripts_in_privileged_jobs() {
        let manifest = test_manifest();

        let checkout_wf = r#"
on: [push]
jobs:
  lint-and-tools:
    steps: []
  audit-pass1:
    steps: []
  publish:
    permissions:
      id-token: write
    steps:
      - uses: actions/checkout@v4
"#;
        assert!(
            audit_workflows(&[("checkout.yml".to_string(), checkout_wf.to_string())], &manifest)
                .is_err()
        );

        let script_wf = r#"
on: [push]
jobs:
  lint-and-tools:
    steps: []
  audit-pass1:
    steps: []
  publish:
    permissions:
      packages: write
    steps:
      - run: ./ci/publish.sh
"#;
        assert!(
            audit_workflows(&[("script.yml".to_string(), script_wf.to_string())], &manifest)
                .is_err()
        );

        let write_all_wf = r#"
on: [push]
permissions: write-all
jobs:
  lint-and-tools:
    steps:
      - uses: actions/checkout@v4
  audit-pass1:
    steps: []
"#;
        assert!(
            audit_workflows(&[("writeall.yml".to_string(), write_all_wf.to_string())], &manifest)
                .is_err()
        );
    }

    #[test]
    fn rejects_manifest_workflow_job_drift() {
        let manifest = test_manifest();
        let missing_job_wf = r#"
on: [push]
jobs:
  lint-and-tools:
    steps: []
"#;
        let err =
            audit_workflows(&[("drift.yml".to_string(), missing_job_wf.to_string())], &manifest)
                .unwrap_err();
        assert!(err.to_string().contains("audit-pass1"));

        let unknown_check_wf = r#"
on: [push]
jobs:
  lint-and-tools:
    steps:
      - run: /tmp/anneal-ci run-check lint-and-tools
  audit-pass1:
    steps:
      - run: /tmp/anneal-ci run-check phantom-check
"#;
        let err2 = audit_workflows(
            &[("phantom.yml".to_string(), unknown_check_wf.to_string())],
            &manifest,
        )
        .unwrap_err();
        assert!(err2.to_string().contains("phantom-check"));
    }

    #[test]
    fn rejects_unpinned_reusable_workflows_and_privileged_pull_request_workflows() {
        let manifest = test_manifest();

        let unpinned_wf = r#"
on: [push]
jobs:
  lint-and-tools:
    steps: []
  audit-pass1:
    steps: []
  caller:
    uses: google/anneal/.github/workflows/_ci-trusted-impl.yml@main
"#;
        let err =
            audit_workflows(&[("ci-trusted.yml".to_string(), unpinned_wf.to_string())], &manifest)
                .unwrap_err();
        assert!(err.to_string().contains("unpinned reusable workflow"));

        let priv_pr_wf = r#"
on:
  pull_request:
permissions:
  contents: read
  packages: write
jobs:
  lint-and-tools:
    steps: []
  audit-pass1:
    steps: []
"#;
        let err2 = audit_workflows(&[("ci-pr.yml".to_string(), priv_pr_wf.to_string())], &manifest)
            .unwrap_err();
        assert!(err2.to_string().contains("pull_request workflow must be strictly read-only"));
    }

    #[test]
    fn accepts_dynamic_plan_driven_matrices() {
        let manifest = test_manifest();
        let dynamic_wf = r#"
on:
  workflow_call:
jobs:
  plan:
    runs-on: ubuntu-24.04
    steps: []
  stage2-independent:
    needs: [plan]
    strategy:
      matrix: ${{ fromJSON(needs.plan.outputs.ind-matrix) }}
    runs-on: ${{ matrix.runner }}
    steps:
      - run: /tmp/anneal-ci run-check "${CHECK_ID}"
"#;
        let report = audit_workflows(
            &[("_ci-trusted-impl.yml".to_string(), dynamic_wf.to_string())],
            &manifest,
        )
        .unwrap();
        assert!(report.is_clean());
    }

    #[test]
    fn forbids_ephemeral_env_dir_in_trusted_workflows() {
        let manifest = test_manifest();
        let trusted_wf = r#"
on:
  workflow_call:
jobs:
  plan:
    runs-on: ubuntu-24.04
    steps: []
  stage2-independent:
    needs: [plan]
    strategy:
      matrix: ${{ fromJSON(needs.plan.outputs.ind-matrix) }}
    runs-on: ${{ matrix.runner }}
    steps:
      - run: /tmp/anneal-ci run-check "${CHECK_ID}" --ephemeral-env-dir /tmp/e
"#;
        let err = audit_workflows(
            &[("_ci-trusted-impl.yml".to_string(), trusted_wf.to_string())],
            &manifest,
        )
        .unwrap_err();
        assert!(err.to_string().contains("--ephemeral-env-dir"));

        let pr_report =
            audit_workflows(&[("_ci-pr-impl.yml".to_string(), trusted_wf.to_string())], &manifest)
                .unwrap();
        assert!(pr_report.is_clean());
    }
}
