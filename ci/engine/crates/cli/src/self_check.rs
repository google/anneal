// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-ci self-check`: static validation of `checks.toml`,
//! `.github/workflows/*.yml`,
//! `.github/CODEOWNERS` coverage & positive-only syntax, privilege separation,
//! and `Cargo.lock`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anneal_ci_cargo_audit::audit_cargo_lock_str;
use anneal_ci_model::ManifestV2;
use anneal_ci_policy::{Codeowners, audit_codeowners_coverage, audit_workflows};
use clap::Args;
use serde::{Deserialize, Serialize};

use crate::CliError;

/// Top-level roots enforced for complete `.github/CODEOWNERS` boundary coverage
/// (`spec/EXTERNAL_CONTRACTS.md` §4.3).
pub const CHECKED_ROOTS: &[&str] = &["trusted", "ci"];

/// Required executable CI/TCB paths that `.github/CODEOWNERS` MUST cover
/// (`spec/SPEC.md` §2.1(3)).
pub const REQUIRED_CODEOWNED_TCB_PATHS: &[&str] = &[
    ".github/workflows/ci-pr.yml",
    ".github/workflows/ci-trusted.yml",
    ".github/CODEOWNERS",
    "ci/checks.toml",
    "ci/engine/Cargo.toml",
    "ci/checks/driver.py",
    "ci/pins/rust-stable.toml",
    "ci/docker/anneal-base.Dockerfile",
    "Cargo.toml",
    "Cargo.lock",
    "flake.nix",
    "flake.lock",
];

#[derive(Debug, Args)]
pub struct SelfCheckArgs {
    #[arg(long, default_value = "ci/checks.toml")]
    pub manifest: PathBuf,

    #[arg(long, alias = "workflows", default_value = ".github/workflows")]
    pub workflows_dir: PathBuf,

    #[arg(long)]
    pub codeowners: Option<PathBuf>,

    /// Optional `Cargo.lock` to statically audit (`v3`/`v4` checksums + pinned
    /// git sources).
    #[arg(long)]
    pub cargo_lock: Option<PathBuf>,

    /// Repository root directory used for manifest path and `CHECKED_ROOTS`
    /// boundary verification.
    #[arg(long, default_value = ".")]
    pub repo_root: PathBuf,

    /// Verify declared `envs.*.dockerfile` and check command `/work/<relpath>`
    /// scripts exist under
    /// `--repo-root` (enabled automatically when `--repo-root/trusted/`
    /// exists).
    #[arg(long)]
    pub verify_paths: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SelfCheckReport {
    pub manifest_checks: usize,
    pub workflows_scanned: usize,
    pub codeowners_rules: usize,
    pub cargo_lock_audited: bool,
    #[serde(default)]
    pub paths_verified: bool,
    #[serde(default)]
    pub boundary_files_checked: usize,
}

pub fn run_self_check(args: &SelfCheckArgs) -> Result<SelfCheckReport, CliError> {
    let manifest_raw = fs::read_to_string(&args.manifest).map_err(|source| CliError::Io {
        path: Some(args.manifest.clone()),
        source,
    })?;
    let (manifest, dag) = ManifestV2::parse_and_validate(&manifest_raw)?;

    let loaded_codeowners: Option<Codeowners> = if let Some(co_path) = &args.codeowners {
        let co_raw = fs::read_to_string(co_path).map_err(|source| CliError::Io {
            path: Some(co_path.clone()),
            source,
        })?;
        let codeowners = Codeowners::parse(&co_raw)?;
        audit_codeowners_coverage(&codeowners, REQUIRED_CODEOWNED_TCB_PATHS)?;
        Some(codeowners)
    } else {
        let default_co = args.repo_root.join(".github/CODEOWNERS");
        if default_co.exists() || args.repo_root.join(".github").exists() {
            let co_raw = fs::read_to_string(&default_co).map_err(|source| CliError::Io {
                path: Some(default_co),
                source,
            })?;
            let codeowners = Codeowners::parse(&co_raw)?;
            audit_codeowners_coverage(&codeowners, REQUIRED_CODEOWNED_TCB_PATHS)?;
            Some(codeowners)
        } else {
            None
        }
    };
    let codeowners_rules = loaded_codeowners.as_ref().map_or(0, |co| co.rules().len());

    let effective_verify_paths = args.verify_paths || args.repo_root.join("trusted").is_dir();
    if effective_verify_paths {
        verify_manifest_paths(&manifest, &args.repo_root)?;
    }

    let boundary_files_checked = if let Some(ref codeowners) = loaded_codeowners
        && CHECKED_ROOTS
            .iter()
            .any(|root| args.repo_root.join(root).is_dir())
    {
        verify_codeowners_checked_roots(codeowners, &args.repo_root)?
    } else {
        0
    };

    let mut workflows: Vec<(String, String)> = Vec::new();
    let rd = fs::read_dir(&args.workflows_dir).map_err(|source| CliError::Io {
        path: Some(args.workflows_dir.clone()),
        source,
    })?;
    for entry_res in rd {
        let entry = entry_res.map_err(|source| CliError::Io {
            path: Some(args.workflows_dir.clone()),
            source,
        })?;
        let path = entry.path();
        if path.is_file()
            && path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e == "yml" || e == "yaml")
        {
            let name = entry.file_name().to_string_lossy().into_owned();
            let content = fs::read_to_string(&path).map_err(|source| CliError::Io {
                path: Some(path),
                source,
            })?;
            workflows.push((name, content));
        }
    }
    workflows.sort_by(|a, b| a.0.cmp(&b.0));

    if workflows.is_empty() {
        return Err(CliError::Validation(format!(
            "no workflow YAML files found in `{}`",
            args.workflows_dir.display()
        )));
    }

    let wf_report = audit_workflows(&workflows, &manifest)?;

    let mut cargo_lock_audited = false;
    if let Some(lock_path) = &args.cargo_lock {
        let lock_raw = fs::read_to_string(lock_path).map_err(|source| CliError::Io {
            path: Some(lock_path.clone()),
            source,
        })?;
        let _ = audit_cargo_lock_str(&lock_raw)?;
        cargo_lock_audited = true;
    }

    Ok(SelfCheckReport {
        manifest_checks: dag.expanded_required_checks.len(),
        workflows_scanned: wf_report.workflows_scanned,
        codeowners_rules,
        cargo_lock_audited,
        paths_verified: effective_verify_paths,
        boundary_files_checked,
    })
}

/// Verify that every declared `envs.*.dockerfile` and `/work/<relpath>` command
/// script exists
/// under `repo_root`.
pub fn verify_manifest_paths(manifest: &ManifestV2, repo_root: &Path) -> Result<(), CliError> {
    let mut missing = Vec::new();
    for (env_id, env_node) in &manifest.envs {
        let rel = env_node.dockerfile.trim_start_matches('/');
        if !repo_root.join(rel).is_file() {
            missing.push(format!("envs.{env_id}.dockerfile (`{rel}`)"));
        }
    }

    let work_prefix = format!("{}/", manifest.sandbox.work_mount.trim_end_matches('/'));

    let mut check_cmd = |label: &str, cmd: &[String]| {
        let mut prev_is_dash_c = false;
        for tok in cmd {
            if prev_is_dash_c {
                prev_is_dash_c = false;
                continue;
            }
            if tok == "-c" {
                prev_is_dash_c = true;
                continue;
            }
            let rel_opt = tok.strip_prefix(&work_prefix).or_else(|| {
                if tok.starts_with("--") {
                    tok.split_once('=')
                        .and_then(|(_, rhs)| rhs.strip_prefix(&work_prefix))
                } else {
                    None
                }
            });
            if let Some(rel) = rel_opt
                && !rel.is_empty()
                && !repo_root.join(rel).exists()
            {
                missing.push(format!("{label} command script (`{rel}`)"));
            }
        }
    };

    if let Some(ws) = &manifest.stage1.ws_bundle {
        for sub in &ws.sub_sandboxes {
            check_cmd(&format!("stage1.ws_bundle.{}", sub.id), &sub.command);
        }
    }
    for (slot_id, slot) in &manifest.build_slots {
        for sub in &slot.sub_sandboxes {
            check_cmd(&format!("build_slots.{slot_id}.{}", sub.id), &sub.command);
        }
    }
    for check in &manifest.checks {
        check_cmd(&format!("checks.{}", check.id), &check.command);
    }

    if !missing.is_empty() {
        return Err(CliError::Validation(format!(
            "missing declared manifest path(s) under `{}`: {}",
            repo_root.display(),
            missing.join(", ")
        )));
    }
    Ok(())
}

/// Returns true iff `rel_path` matches the candidate allowlist in
/// `spec/EXTERNAL_CONTRACTS.md` §4.3
/// that is explicitly permitted to remain unowned under `CHECKED_ROOTS =
/// ("trusted", "ci")`.
pub fn is_candidate_allowlisted_path(rel_path: &str) -> bool {
    let p = rel_path.trim_start_matches("./").trim_start_matches('/');

    // 1. `trusted/lean/Trusted/**` (outside `Vetted/`)
    if let Some(rest) = p.strip_prefix("trusted/lean/Trusted/") {
        return !rest.split('/').any(|seg| seg == "Vetted");
    }
    // 2. `trusted/lean/candidate-manifest.json`
    if p == "trusted/lean/candidate-manifest.json" {
        return true;
    }
    // 3. `trusted/correspondence/**`
    if p.starts_with("trusted/correspondence/") {
        return true;
    }
    // 4. `trusted/rustc-capture/src/**`
    if p.starts_with("trusted/rustc-capture/src/") {
        return true;
    }
    // 5. `trusted/mir-ir/src/**`
    if p.starts_with("trusted/mir-ir/src/") {
        return true;
    }
    // 6. `ci/fixtures/guard_mutation/**`
    if p.starts_with("ci/fixtures/guard_mutation/") {
        return true;
    }
    // 7. `ci/guard_mutation/(?:mir|extract)_[^/]*\.toml`
    if let Some(fname) = p.strip_prefix("ci/guard_mutation/")
        && !fname.contains('/')
        && (fname.starts_with("mir_") || fname.starts_with("extract_"))
        && fname.ends_with(".toml")
    {
        return true;
    }
    // 8. `ci/stdlib_intrinsics.toml`
    p == "ci/stdlib_intrinsics.toml"
}

/// Verify that every tracked file under `CHECKED_ROOTS = ("trusted", "ci")` in
/// `repo_root` is
/// owned in `codeowners` unless matched by [`is_candidate_allowlisted_path`].
pub fn verify_codeowners_checked_roots(
    codeowners: &Codeowners,
    repo_root: &Path,
) -> Result<usize, CliError> {
    let files = list_checked_root_files(repo_root)?;
    let mut unowned = Vec::new();
    for rel in &files {
        if is_candidate_allowlisted_path(rel) {
            continue;
        }
        if !codeowners.is_owned(rel) {
            unowned.push(rel.clone());
        }
    }
    if !unowned.is_empty() {
        return Err(CliError::Validation(format!(
            "CODEOWNERS boundary violation: {} unowned file(s) under CHECKED_ROOTS (`trusted/`, `ci/`): {}",
            unowned.len(),
            unowned.join(", ")
        )));
    }
    Ok(files.len())
}

fn list_checked_root_files(repo_root: &Path) -> Result<Vec<String>, CliError> {
    if repo_root.join(".git").exists()
        && let Ok(out) = Command::new("git")
            .arg("-C")
            .arg(repo_root)
            .args(["ls-files", "-z", "--"])
            .args(CHECKED_ROOTS)
            .output()
        && out.status.success()
    {
        let mut files: Vec<String> = out
            .stdout
            .split(|&b| b == 0)
            .filter(|s| !s.is_empty())
            .map(|s| String::from_utf8_lossy(s).into_owned())
            .collect();
        files.sort();
        return Ok(files);
    }

    // Fallback for non-git trees: walk `trusted/` and `ci/`, skipping
    // build/cache directories.
    let mut files = Vec::new();
    for root_name in CHECKED_ROOTS {
        let root_dir = repo_root.join(root_name);
        if !root_dir.is_dir() {
            continue;
        }
        let mut stack = vec![root_dir];
        while let Some(dir) = stack.pop() {
            let rd = fs::read_dir(&dir).map_err(|source| CliError::Io {
                path: Some(dir.clone()),
                source,
            })?;
            for entry_res in rd {
                let entry = entry_res.map_err(|source| CliError::Io {
                    path: Some(dir.clone()),
                    source,
                })?;
                let name = entry.file_name();
                if matches!(
                    name.to_str(),
                    Some("target" | ".git" | "__pycache__" | ".lake")
                ) {
                    continue;
                }
                let path = entry.path();
                let meta = fs::symlink_metadata(&path).map_err(|source| CliError::Io {
                    path: Some(path.clone()),
                    source,
                })?;
                if meta.file_type().is_dir() {
                    stack.push(path);
                } else if let Ok(rel) = path.strip_prefix(repo_root) {
                    files.push(rel.to_string_lossy().replace('\\', "/"));
                }
            }
        }
    }
    files.sort();
    Ok(files)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn candidate_allowlist_matches_external_contracts_4_3_precisely() {
        let allowlisted = [
            "trusted/lean/Trusted/MirSemantics.lean",
            "trusted/lean/Trusted/Sub/Helper.lean",
            "trusted/lean/candidate-manifest.json",
            "trusted/correspondence/Proof.lean",
            "trusted/rustc-capture/src/lower.rs",
            "trusted/mir-ir/src/lib.rs",
            "ci/fixtures/guard_mutation/case1.rs",
            "ci/guard_mutation/mir_core.toml",
            "ci/guard_mutation/extract_guards.toml",
            "ci/stdlib_intrinsics.toml",
        ];
        for path in allowlisted {
            assert!(
                is_candidate_allowlisted_path(path),
                "expected `{path}` to be allowlisted"
            );
        }

        let must_be_owned = [
            "trusted/lean/Trusted/Vetted/Core.lean",
            "trusted/lean/lean-toolchain",
            "trusted/rustc-capture/Cargo.toml",
            "trusted/mir-ir/Cargo.toml",
            "trusted/audit/src/lib.rs",
            "ci/checks.toml",
            "ci/guard_mutation/other.toml",
            "ci/guard_mutation/sub/mir_nested.toml",
            "ci/guard_mutation/mir_script.py",
        ];
        for path in must_be_owned {
            assert!(
                !is_candidate_allowlisted_path(path),
                "expected `{path}` NOT to be allowlisted"
            );
        }
    }
}
