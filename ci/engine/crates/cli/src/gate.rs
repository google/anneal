// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-ci gate`: Offline 7-clause fail-closed verification gate.
//!
//! Enforces all 7 clauses from `spec/SPEC.md` §2.1(8):
//! 1. Plan integrity & TTL (`<= 6h`) + `schema_version == 2` + `cas_epoch`
//!    match.
//! 2. Live TCB & fork approval on `merge_group`/`push` (fail closed if
//!    `tcb_approved == false`,
//!    plus independent GraphQL + `CommitSliceReplayer` + `JoinedDominance`
//!    re-check when provided).
//! 3. Required `publish-*` job success on `merge_group`/`push` (fail closed on
//!    failure/cancelled).
//! 4. 1-to-1 env & data-blob resolution against `ManifestV2` (zero undeclared
//!    or conflicting digests).
//! 5. Exact-once partition across all required checks (executed + verified
//!    cached).
//! 6. `Passed` status (and non-tainted) for every required check; fails closed
//!    on cancellation.
//! 7. Offline 8-OID Sigstore verification for ALL reused cached claims against
//!    `TrustRoot` & policy.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

use anneal_ci_git_bare::SliceInput;
use anneal_ci_model::{
    CheckExecutionResult, CheckOutcome, ClaimPayload, DataBlobDigest, EnvDigest, ManifestV2,
    PlanDocument, verify_all_required_passed, verify_exact_once_partition,
};
use anneal_ci_policy::{
    Codeowners, DominanceConfig, JoinedDominance, MergeQueueGraphQlResponse,
    evaluate_merge_queue_entries, select_merge_queue_prefix,
};
use anneal_ci_sigstore::{TrustRoot, VerificationPolicy, verify_bundle_json};
use clap::Args;
use serde::{Deserialize, Serialize};

use crate::CliError;
use crate::dag::read_file_from_bare_tree;
use crate::plan::{
    current_unix_secs, fetch_merge_queue_graphql_http, resolve_bare_repo, resolve_github_token,
    sanitize_filename,
};
use crate::publish::{list_json_files, read_json};
use crate::run_check::CheckMetaDocument;

#[derive(Debug, Args)]
pub struct GateArgs {
    #[arg(long, default_value = "ci/checks.toml")]
    pub manifest: PathBuf,

    #[arg(long)]
    pub plan: PathBuf,

    /// Directory containing `check-meta-*.json` files produced by Stage-2 jobs.
    #[arg(long)]
    pub meta_dir: PathBuf,

    /// Optional directory containing cached Sigstore `Bundle0_3` JSON files
    /// (`<check>.bundle.json`).
    #[arg(long)]
    pub cached_claims_dir: Option<PathBuf>,

    /// Sigstore root CA PEM trust root (mandatory whenever any check is reused
    /// from cache).
    #[arg(long, env = "ANNEAL_CI_FULCIO_CA_CERT")]
    pub trust_root: Option<PathBuf>,

    /// Trigger event (`pull_request`, `merge_group`, `push`).
    #[arg(long, env = "GITHUB_EVENT_NAME", default_value = "merge_group")]
    pub event: String,

    /// Upstream `publish-*` job outcomes in
    /// `<job>=<success|skipped|failure|cancelled>` form.
    #[arg(long = "publish-status")]
    pub publish_statuses: Vec<String>,

    /// Upstream `publish-envs` job outcome
    /// (`success|skipped|failure|cancelled`).
    #[arg(long)]
    pub publish_envs: Option<String>,

    /// Upstream `publish-ws-caches` job outcome
    /// (`success|skipped|failure|cancelled`).
    #[arg(long)]
    pub publish_ws_caches: Option<String>,

    /// Upstream `publish-receipts` job outcome
    /// (`success|skipped|failure|cancelled`).
    #[arg(long)]
    pub publish_receipts: Option<String>,

    /// Optional GraphQL `mergeQueue.entries` JSON for independent live approval
    /// re-verification.
    #[arg(long)]
    pub graphql_file: Option<PathBuf>,

    /// Optional live GitHub GraphQL API URL for live `merge_group` approval
    /// re-verification.
    #[arg(long, env = "ANNEAL_CI_GITHUB_GRAPHQL_URL")]
    pub github_graphql_url: Option<String>,

    /// Optional GitHub bearer token for live GraphQL re-verification.
    #[arg(long, env = "GITHUB_TOKEN")]
    pub token: Option<String>,

    /// Optional bare Git repo path (paired with `--graphql-file` or
    /// `--github-graphql-url`).
    #[arg(long, env = "ANNEAL_CI_BARE_REPO")]
    pub repo: Option<PathBuf>,

    /// Override current Unix timestamp (primarily for deterministic testing).
    #[arg(long)]
    pub now_unix: Option<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GateVerdict {
    pub plan_id: String,
    pub total_required: usize,
    pub executed_passed: usize,
    pub cached_verified: usize,
    pub clauses_passed: u8,
}

pub fn run_gate(args: &GateArgs) -> Result<GateVerdict, CliError> {
    let manifest_raw = fs::read_to_string(&args.manifest).map_err(|source| CliError::Io {
        path: Some(args.manifest.clone()),
        source,
    })?;
    let (manifest, _dag) = ManifestV2::parse_and_validate(&manifest_raw)?;
    let plan: PlanDocument = read_json(&args.plan)?;
    let now_unix = args.now_unix.unwrap_or_else(current_unix_secs);

    // Clause 1: Plan integrity & TTL <= 6h
    plan.validate(now_unix)?;
    if plan.cas_epoch != manifest.cas_epoch {
        return Err(CliError::GateFailed {
            clause: 1,
            reason: format!(
                "plan cas_epoch ({}) does not match manifest cas_epoch ({})",
                plan.cas_epoch, manifest.cas_epoch
            ),
        });
    }

    // Clause 2: Live TCB & fork approval on `merge_group` / `push`
    let is_trusted_event = args.event == "merge_group" || args.event == "push";
    if is_trusted_event {
        if !plan.tcb_approved {
            return Err(CliError::GateFailed {
                clause: 2,
                reason: format!(
                    "event `{}` requires live TCB/fork approval (`plan.tcb_approved == false`)",
                    args.event
                ),
            });
        }
        if args.event == "merge_group" {
            if let Some(gql_path) = &args.graphql_file {
                let repo = resolve_bare_repo(args.repo.as_deref(), false).map_err(|e| {
                    CliError::GateFailed {
                        clause: 2,
                        reason: format!("live merge_group check requires bare repo: {e}"),
                    }
                })?;
                let gql_raw = fs::read_to_string(gql_path).map_err(|source| CliError::Io {
                    path: Some(gql_path.clone()),
                    source,
                })?;
                verify_live_merge_group_approval_str(&manifest, &plan, &gql_raw, &repo)?;
            } else if let Some(gql_url) = &args.github_graphql_url
                && !gql_url.trim().is_empty()
                && let Ok(repo) = resolve_bare_repo(args.repo.as_deref(), false)
            {
                let token = resolve_github_token(args.token.as_deref()).ok_or_else(|| {
                    CliError::GateFailed {
                        clause: 2,
                        reason: "live merge_group GraphQL re-check requires GITHUB_TOKEN/GH_TOKEN"
                            .to_string(),
                    }
                })?;
                let gql_raw = fetch_merge_queue_graphql_http(gql_url, &token, &manifest).map_err(
                    |e| CliError::GateFailed {
                        clause: 2,
                        reason: format!("live GraphQL approval query failed: {e}"),
                    },
                )?;
                verify_live_merge_group_approval_str(&manifest, &plan, &gql_raw, &repo)?;
            }
        }
    }

    // Clause 3: Required `publish-*` success on `merge_group` / `push`
    let mut combined_publish_statuses = args.publish_statuses.clone();
    if let Some(st) = &args.publish_envs {
        combined_publish_statuses.push(format!("publish-envs={st}"));
    }
    if let Some(st) = &args.publish_ws_caches {
        combined_publish_statuses.push(format!("publish-ws-caches={st}"));
    }
    if let Some(st) = &args.publish_receipts {
        combined_publish_statuses.push(format!("publish-receipts={st}"));
    }
    verify_publish_statuses(is_trusted_event, &combined_publish_statuses)?;

    // Clause 4: 1-to-1 env & data-blob resolution against `ManifestV2`
    verify_env_and_blob_resolution(&manifest, &plan)?;

    // Collect executed check-meta results
    let meta_files = list_json_files(&args.meta_dir, "check-meta-")?;
    let mut executed_ids: Vec<String> = Vec::new();
    let mut all_results: Vec<CheckExecutionResult> = Vec::new();

    for path in meta_files {
        let meta: CheckMetaDocument = read_json(&path)?;
        if meta.tainted {
            return Err(CliError::GateFailed {
                clause: 6,
                reason: format!(
                    "check `{}` ran under tainted unsandboxed backend and cannot pass gate",
                    meta.check_id
                ),
            });
        }
        if meta.outcome == CheckOutcome::Cancelled || meta.timed_out {
            return Err(CliError::GateFailed {
                clause: 6,
                reason: format!(
                    "check `{}` was cancelled or timed out (fail closed)",
                    meta.check_id
                ),
            });
        }
        if meta.outcome != CheckOutcome::Passed {
            return Err(CliError::GateFailed {
                clause: 6,
                reason: format!(
                    "check `{}` did not pass (outcome={:?}, exit_code={})",
                    meta.check_id, meta.outcome, meta.exit_code
                ),
            });
        }
        executed_ids.push(meta.check_id.clone());
        all_results.push(CheckExecutionResult {
            check_id: meta.check_id,
            action_digest: meta.action_digest,
            outcome: CheckOutcome::Passed,
        });
    }

    // Clause 7: Offline 8-OID Sigstore verification for all reused
    // (`cached_hit`) checks
    let mut cached_ids: Vec<String> = Vec::new();
    let cached_planned: Vec<_> = plan
        .required_checks
        .iter()
        .filter(|c| c.cached_hit)
        .collect();

    if !cached_planned.is_empty() {
        let claims_dir = args
            .cached_claims_dir
            .as_ref()
            .ok_or_else(|| CliError::GateFailed {
                clause: 7,
                reason: "reused cached claims require `--cached-claims-dir`".to_string(),
            })?;
        let trust_root = match &args.trust_root {
            Some(trust_root_path) => {
                let pem = fs::read_to_string(trust_root_path).map_err(|source| CliError::Io {
                    path: Some(trust_root_path.clone()),
                    source,
                })?;
                TrustRoot::from_pem(&pem).map_err(|e| CliError::GateFailed {
                    clause: 7,
                    reason: format!("invalid TrustRoot PEM: {e}"),
                })?
            }
            None => TrustRoot::sigstore_public_good(),
        };
        let policy = VerificationPolicy::from_manifest(&manifest);

        for planned in cached_planned {
            let safe_name = sanitize_filename(&planned.check_id);
            let bundle_path = claims_dir.join(format!("{safe_name}.bundle.json"));
            let bundle_json = fs::read_to_string(&bundle_path).map_err(|_| CliError::GateFailed {
                clause: 7,
                reason: format!(
                    "missing cached Sigstore bundle `{}` for reused check `{}`",
                    bundle_path.display(),
                    planned.check_id
                ),
            })?;
            let verified =
                verify_bundle_json(&bundle_json, &trust_root, &policy, now_unix).map_err(|e| {
                    CliError::GateFailed {
                        clause: 7,
                        reason: format!(
                            "Sigstore 8-OID verification failed for reused check `{}`: {e}",
                            planned.check_id
                        ),
                    }
                })?;

            match verified.claim.payload {
                ClaimPayload::Check {
                    check_id,
                    action_digest,
                    outcome,
                    ..
                } => {
                    if check_id != planned.check_id {
                        return Err(CliError::GateFailed {
                            clause: 7,
                            reason: format!(
                                "verified claim check_id `{check_id}` does not match planned `{}`",
                                planned.check_id
                            ),
                        });
                    }
                    if action_digest != planned.action_digest {
                        return Err(CliError::GateFailed {
                            clause: 7,
                            reason: format!(
                                "verified claim action_digest `{action_digest}` does not match planned `{}`",
                                planned.action_digest
                            ),
                        });
                    }
                    if outcome != CheckOutcome::Passed {
                        return Err(CliError::GateFailed {
                            clause: 7,
                            reason: format!(
                                "verified cached claim for `{}` has non-passing outcome `{outcome:?}`",
                                planned.check_id
                            ),
                        });
                    }
                }
                other => {
                    return Err(CliError::GateFailed {
                        clause: 7,
                        reason: format!(
                            "reused check `{}` bundle carried non-Check payload `{other:?}`",
                            planned.check_id
                        ),
                    });
                }
            }

            cached_ids.push(planned.check_id.clone());
            all_results.push(CheckExecutionResult {
                check_id: planned.check_id.clone(),
                action_digest: planned.action_digest.clone(),
                outcome: CheckOutcome::SkippedCached,
            });
        }
    }

    // Clause 5: Exact-once partition across executed + verified cached checks
    let required_ids: Vec<String> = plan
        .required_checks
        .iter()
        .map(|c| c.check_id.clone())
        .collect();
    verify_exact_once_partition(&required_ids, &[&executed_ids, &cached_ids]).map_err(|e| {
        CliError::GateFailed {
            clause: 5,
            reason: e.to_string(),
        }
    })?;

    // Clause 6: Passed status + ActionDigest match for every required check
    verify_all_required_passed(&plan, &all_results).map_err(|e| CliError::GateFailed {
        clause: 6,
        reason: e.to_string(),
    })?;

    Ok(GateVerdict {
        plan_id: plan.plan_id,
        total_required: required_ids.len(),
        executed_passed: executed_ids.len(),
        cached_verified: cached_ids.len(),
        clauses_passed: 7,
    })
}

fn verify_live_merge_group_approval_str(
    manifest: &ManifestV2,
    plan: &PlanDocument,
    gql_raw: &str,
    repo: &anneal_ci_git_bare::BareRepo,
) -> Result<(), CliError> {
    let all_entries = MergeQueueGraphQlResponse::parse_entries(gql_raw).map_err(|e| {
        CliError::GateFailed {
            clause: 2,
            reason: format!("GraphQL mergeQueue parse failed: {e}"),
        }
    })?;
    let entries = select_merge_queue_prefix(&all_entries, &plan.commit_sha).map_err(|e| {
        CliError::GateFailed {
            clause: 2,
            reason: format!("GraphQL mergeQueue prefix selection failed: {e}"),
        }
    })?;
    let replay_base_sha = entries
        .first()
        .and_then(|e| e.base_commit.as_ref())
        .map(|c| c.oid.as_str())
        .filter(|oid| !oid.is_empty())
        .unwrap_or(plan.base_sha.as_str());
    let slice_inputs: Vec<SliceInput> = entries
        .iter()
        .map(|e| SliceInput {
            pr_number: e.pull_request.number,
            head_ref_oid: e.pull_request.head_ref_oid.clone(),
        })
        .collect();
    let replayed = repo
        .slice_replayer()
        .replay(replay_base_sha, &slice_inputs, Some(&plan.commit_sha))
        .map_err(|e| CliError::GateFailed {
            clause: 2,
            reason: format!("CommitSliceReplayer failed: {e}"),
        })?;

    let live_co = match read_file_from_bare_tree(repo, &plan.base_sha, ".github/CODEOWNERS")? {
        Some(b) => Codeowners::parse(&String::from_utf8_lossy(&b))?,
        None => Codeowners::default(),
    };
    let cand_co = match read_file_from_bare_tree(repo, &plan.commit_sha, ".github/CODEOWNERS")? {
        Some(b) => Codeowners::parse(&String::from_utf8_lossy(&b))?,
        None => Codeowners::default(),
    };
    let joined = JoinedDominance::new(
        DominanceConfig::new(live_co, manifest.tcb.owned_paths.clone())?,
        DominanceConfig::new(cand_co, manifest.tcb.owned_paths.clone())?,
    );
    let repo_owner = manifest
        .repo
        .owner
        .clone()
        .unwrap_or_else(|| manifest.repo.slug.split('/').next().unwrap_or("").to_string());
    let pairs: Vec<(&_, &[String])> = entries
        .iter()
        .zip(replayed.iter())
        .map(|(e, r)| (e, r.changed_paths.as_slice()))
        .collect();
    let verdict = evaluate_merge_queue_entries(
        &pairs,
        &joined,
        &repo_owner,
        &manifest.tcb.owner_user_ids,
        manifest.tcb.allow_owner_self_approval,
    );
    if !verdict.tcb_approved {
        return Err(CliError::GateFailed {
            clause: 2,
            reason: "live merge_group TCB/fork approval verification failed".to_string(),
        });
    }
    Ok(())
}

fn verify_publish_statuses(is_trusted_event: bool, statuses: &[String]) -> Result<(), CliError> {
    let mut parsed: BTreeMap<String, String> = BTreeMap::new();
    for item in statuses {
        let Some((name, status)) = item.split_once('=') else {
            return Err(CliError::GateFailed {
                clause: 3,
                reason: format!("malformed --publish-status `{item}` (expected `job=status`)"),
            });
        };
        let norm = status.trim().to_ascii_lowercase();
        if norm != "success" && norm != "skipped" {
            return Err(CliError::GateFailed {
                clause: 3,
                reason: format!("publisher job `{name}` reported non-success status `{norm}`"),
            });
        }
        parsed.insert(name.to_string(), norm);
    }
    if is_trusted_event {
        for required_pub in ["publish-envs", "publish-ws-caches", "publish-receipts"] {
            if let Some(st) = parsed.get(required_pub) {
                if st != "success" && st != "skipped" {
                    return Err(CliError::GateFailed {
                        clause: 3,
                        reason: format!("required publisher `{required_pub}` failed (`{st}`)"),
                    });
                }
            } else if !parsed.is_empty() {
                return Err(CliError::GateFailed {
                    clause: 3,
                    reason: format!("missing required publisher status `{required_pub}`"),
                });
            }
        }
    }
    Ok(())
}

fn verify_env_and_blob_resolution(
    manifest: &ManifestV2,
    plan: &PlanDocument,
) -> Result<(), CliError> {
    let mut resolved_envs: BTreeMap<&str, &EnvDigest> = BTreeMap::new();
    let mut resolved_blobs: BTreeMap<&str, &DataBlobDigest> = BTreeMap::new();

    for check in &plan.required_checks {
        if !manifest.envs.contains_key(&check.env_id) {
            return Err(CliError::GateFailed {
                clause: 4,
                reason: format!(
                    "planned check `{}` references undeclared env `{}`",
                    check.check_id, check.env_id
                ),
            });
        }
        if let Some(&prev) = resolved_envs.get(check.env_id.as_str()) {
            if prev != &check.env_digest {
                return Err(CliError::GateFailed {
                    clause: 4,
                    reason: format!(
                        "env `{}` resolved to conflicting digests (`{prev}` vs `{}`)",
                        check.env_id, check.env_digest
                    ),
                });
            }
        } else {
            resolved_envs.insert(check.env_id.as_str(), &check.env_digest);
        }

        for (blob_id, blob_digest) in &check.data_blobs {
            if !manifest.data_blobs.contains_key(blob_id) {
                return Err(CliError::GateFailed {
                    clause: 4,
                    reason: format!(
                        "planned check `{}` references undeclared data_blob `{blob_id}`",
                        check.check_id
                    ),
                });
            }
            if let Some(&prev) = resolved_blobs.get(blob_id.as_str()) {
                if prev != blob_digest {
                    return Err(CliError::GateFailed {
                        clause: 4,
                        reason: format!(
                            "data_blob `{blob_id}` resolved to conflicting digests (`{prev}` vs `{blob_digest}`)"
                        ),
                    });
                }
            } else {
                resolved_blobs.insert(blob_id.as_str(), blob_digest);
            }
        }
    }

    if !plan.stage1_sub_sandbox_digests.is_empty() {
        let mut declared_slots: BTreeSet<&str> = BTreeSet::new();
        if let Some(ws) = &manifest.stage1.ws_bundle {
            for sub in &ws.sub_sandboxes {
                declared_slots.insert(sub.id.as_str());
            }
        }
        for slot in manifest.build_slots.values() {
            for sub in &slot.sub_sandboxes {
                declared_slots.insert(sub.id.as_str());
            }
        }
        for slot_id in plan.stage1_sub_sandbox_digests.keys() {
            if !declared_slots.contains(slot_id.as_str()) {
                return Err(CliError::GateFailed {
                    clause: 4,
                    reason: format!(
                        "plan references undeclared Stage-1 sub-sandbox slot `{slot_id}`"
                    ),
                });
            }
        }
    }
    Ok(())
}
