// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-ci plan` implementation: bare-git fetch/read, forbidden-override
//! scan, joined
//! `CODEOWNERS` + live GraphQL fork/owner approval evaluation, DAG digest
//! computation,
//! bounded-parallel GHCR receipt lookup, and `plan.json` + GitHub Job Summary
//! output.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use anneal_ci_cas_ghcr::{CasTag, MAX_CONCURRENCY, OciClient, RegistryConfig};
use anneal_ci_git_bare::{BareRepo, SliceInput};
use anneal_ci_model::{
    ClaimPayload, MAX_PLAN_TTL_SECS, ManifestV2, PlanDocument, PlannedCheck, hex_encode,
};
use anneal_ci_policy::{
    Codeowners, DominanceConfig, JoinedDominance, MergeQueueGraphQlResponse,
    evaluate_merge_queue_entries, select_merge_queue_prefix,
};
use anneal_ci_sigstore::{TrustRoot, VerificationPolicy, verify_bundle_json};
use clap::Args;
use sha2::{Digest as _, Sha256};

use crate::CliError;
use crate::dag::{compute_dag_digests, read_file_from_bare_tree};

/// GraphQL query for `mergeQueue.entries` (`spec/EXTERNAL_CONTRACTS.md` §1.2).
pub const MERGE_QUEUE_GRAPHQL_QUERY: &str = r#"
query($owner: String!, $name: String!, $branch: String!) {
  repository(owner: $owner, name: $name) {
    mergeQueue(branch: $branch) {
      entries(first: 20) {
        nodes {
          position
          headCommit { oid }
          baseCommit { oid }
          pullRequest {
            number
            isCrossRepository
            headRefOid
            headRepositoryOwner { login }
            author { ... on User { databaseId login } }
            reviews(last: 100) {
              nodes {
                state
                body
                commit { oid }
                author { ... on User { databaseId login } }
              }
            }
          }
        }
      }
    }
  }
}
"#;

#[derive(Debug, Args)]
pub struct PlanArgs {
    /// Path to declarative manifest TOML (`ci/checks.toml`).
    #[arg(long, default_value = "ci/checks.toml")]
    pub manifest: PathBuf,

    /// Path to bare Git repository (or existing `.git` directory).
    #[arg(long, env = "ANNEAL_CI_BARE_REPO")]
    pub repo: Option<PathBuf>,

    /// Optional remote URL to fetch into the bare repository (never accepts
    /// `file://`).
    #[arg(long)]
    pub remote_url: Option<String>,

    /// Refspecs to fetch when `--remote-url` is provided.
    #[arg(long)]
    pub refspec: Vec<String>,

    /// Candidate commit SHA or ref.
    #[arg(long, default_value = "HEAD")]
    pub commit: String,

    /// Trusted base commit SHA or ref (e.g. `origin/main`).
    #[arg(long, default_value = "HEAD")]
    pub base: String,

    /// GitHub event name (`pull_request`, `merge_group`, `push`).
    #[arg(long, env = "GITHUB_EVENT_NAME", default_value = "pull_request")]
    pub event: String,

    /// Path to cached GraphQL `mergeQueue.entries` JSON (for offline/test
    /// evaluation).
    #[arg(long)]
    pub graphql_file: Option<PathBuf>,

    /// GitHub GraphQL API endpoint (used on `merge_group` when `--graphql-file`
    /// is omitted).
    #[arg(
        long,
        env = "ANNEAL_CI_GITHUB_GRAPHQL_URL",
        default_value = "https://api.github.com/graphql"
    )]
    pub github_graphql_url: String,

    /// Optional OCI registry base URL (overrides `ANNEAL_CI_REGISTRY_URL` /
    /// `ANNEAL_CI_GHCR_URL` / `https://ghcr.io`).
    #[arg(long, env = "ANNEAL_CI_REGISTRY_URL")]
    pub registry: Option<String>,

    /// Optional bearer token for GHCR / GitHub GraphQL API.
    #[arg(long, env = "GITHUB_TOKEN")]
    pub token: Option<String>,

    /// Optional Sigstore root CA PEM file to verify fetched GHCR receipts
    /// offline.
    #[arg(long, env = "ANNEAL_CI_FULCIO_CA_CERT")]
    pub trust_root: Option<PathBuf>,

    /// Directory to persist verified cached Sigstore claim bundles for
    /// `anneal-ci gate`.
    #[arg(long)]
    pub cached_claims_out_dir: Option<PathBuf>,

    /// Skip GHCR network lookups (mark all checks as cache misses).
    #[arg(long)]
    pub offline: bool,

    /// Plan TTL in seconds (must be `1..=21600`, i.e., `<= 6h`).
    #[arg(long, default_value_t = MAX_PLAN_TTL_SECS)]
    pub ttl_secs: i64,

    /// Output path for generated `plan.json`.
    #[arg(long, default_value = "plan.json")]
    pub out: PathBuf,

    /// Optional path to write the exact validated manifest TOML (for
    /// checkout-free downstream jobs).
    #[arg(long)]
    pub manifest_out: Option<PathBuf>,

    /// Optional path to write GitHub Job Summary markdown (defaults to
    /// `$GITHUB_STEP_SUMMARY`).
    #[arg(long, env = "GITHUB_STEP_SUMMARY")]
    pub summary_out: Option<PathBuf>,

    /// Override current Unix timestamp (primarily for deterministic testing).
    #[arg(long)]
    pub now_unix: Option<i64>,
}

pub fn run_plan(args: &PlanArgs) -> Result<PlanDocument, CliError> {
    if args.ttl_secs <= 0 || args.ttl_secs > MAX_PLAN_TTL_SECS {
        return Err(CliError::Validation(format!(
            "plan TTL {}s must be in 1..={MAX_PLAN_TTL_SECS}s (6h)",
            args.ttl_secs
        )));
    }

    let eff_token = resolve_github_token(args.token.as_deref());
    let repo = resolve_bare_repo(args.repo.as_deref(), args.remote_url.is_some())?;
    if let Some(remote) = &args.remote_url {
        let refs: Vec<&str> = if args.refspec.is_empty() {
            vec!["+refs/heads/main:refs/remotes/origin/main"]
        } else {
            args.refspec.iter().map(String::as_str).collect()
        };
        repo.fetch_with_token(remote, &refs, eff_token.as_deref())?;
    }

    let commit_sha = repo.rev_parse(&args.commit)?;
    let base_sha = repo.rev_parse(&args.base)?;

    let manifest_raw = if args.manifest.exists() {
        fs::read_to_string(&args.manifest).map_err(|source| CliError::Io {
            path: Some(args.manifest.clone()),
            source,
        })?
    } else {
        let rel_path = args
            .manifest
            .to_string_lossy()
            .trim_start_matches("./")
            .trim_start_matches('/')
            .to_string();
        let bytes = read_file_from_bare_tree(&repo, &commit_sha, &rel_path)?.ok_or_else(|| {
            CliError::Validation(format!(
                "manifest `{}` not found on disk or in bare git tree at `{commit_sha}`",
                args.manifest.display()
            ))
        })?;
        String::from_utf8(bytes).map_err(|e| {
            CliError::Validation(format!(
                "manifest `{rel_path}` in git tree `{commit_sha}` is not valid UTF-8: {e}"
            ))
        })?
    };
    let (manifest, dag) = ManifestV2::parse_and_validate(&manifest_raw)?;

    // 1. Global Forbidden-Override Scanner on candidate commit tree (fail
    // closed).
    repo.scan_forbidden_overrides(&commit_sha)?;

    // 2. Build joined `live_cfg ∪ candidate_cfg` CODEOWNERS dominance
    // classifier.
    let live_co_bytes = read_file_from_bare_tree(&repo, &base_sha, ".github/CODEOWNERS")?;
    let cand_co_bytes = read_file_from_bare_tree(&repo, &commit_sha, ".github/CODEOWNERS")?;
    let live_co = match live_co_bytes {
        Some(b) => Codeowners::parse(&String::from_utf8_lossy(&b))?,
        None => Codeowners::default(),
    };
    let cand_co = match cand_co_bytes {
        Some(b) => Codeowners::parse(&String::from_utf8_lossy(&b))?,
        None => Codeowners::default(),
    };
    let joined = JoinedDominance::new(
        DominanceConfig::new(live_co, manifest.tcb.owned_paths.clone())?,
        DominanceConfig::new(cand_co, manifest.tcb.owned_paths.clone())?,
    );

    // 3. Evaluate TCB / external-fork approval status according to trigger
    // event.
    let repo_owner = manifest
        .repo
        .owner
        .clone()
        .unwrap_or_else(|| {
            manifest
                .repo
                .slug
                .split('/')
                .next()
                .unwrap_or("")
                .to_string()
        });
    let mut summary_notes: Vec<String> = Vec::new();
    let tcb_approved = match args.event.as_str() {
        "push" => {
            summary_notes.push("Event `push`: running on trusted branch.".to_string());
            true
        }
        "merge_group" => {
            let graphql_json = load_merge_queue_graphql(args, &manifest)?;
            let all_entries = MergeQueueGraphQlResponse::parse_entries(&graphql_json)?;
            let entries = select_merge_queue_prefix(&all_entries, &commit_sha)?;
            let replay_base_sha = entries
                .first()
                .and_then(|e| e.base_commit.as_ref())
                .map(|c| c.oid.as_str())
                .filter(|oid| !oid.is_empty())
                .unwrap_or(base_sha.as_str());
            if let Some(remote) = &args.remote_url {
                let mut pr_refs: Vec<String> = entries
                    .iter()
                    .map(|e| {
                        format!(
                            "+refs/pull/{}/head:refs/remotes/origin/mq-pr-{}",
                            e.pull_request.number, e.pull_request.number
                        )
                    })
                    .collect();
                if repo.rev_parse(replay_base_sha).is_err() {
                    pr_refs.push(replay_base_sha.to_string());
                }
                let pr_ref_strs: Vec<&str> = pr_refs.iter().map(String::as_str).collect();
                if !pr_ref_strs.is_empty() {
                    repo.fetch_with_token(remote, &pr_ref_strs, eff_token.as_deref())?;
                }
            }
            let slice_inputs: Vec<SliceInput> = entries
                .iter()
                .map(|e| SliceInput {
                    pr_number: e.pull_request.number,
                    head_ref_oid: e.pull_request.head_ref_oid.clone(),
                })
                .collect();
            let replayed =
                repo.slice_replayer()
                    .replay(replay_base_sha, &slice_inputs, Some(&commit_sha))?;
            let entries_with_paths: Vec<(&_, &[String])> = entries
                .iter()
                .zip(replayed.iter())
                .map(|(e, r)| (e, r.changed_paths.as_slice()))
                .collect();
            let verdict = evaluate_merge_queue_entries(
                &entries_with_paths,
                &joined,
                &repo_owner,
                &manifest.tcb.owner_user_ids,
                manifest.tcb.allow_owner_self_approval,
            );
            for s in &verdict.slices {
                summary_notes.push(format!(
                    "- PR #{}: fork={} owned_paths={} approval_required={} approved={}",
                    s.pr_number,
                    s.is_external_fork,
                    s.classification.owned_paths.len(),
                    s.approval_required,
                    s.approved
                ));
            }
            verdict.tcb_approved
        }
        _ => {
            // `pull_request`: strictly read-only, non-blocking informational
            // annotation.
            let changed = list_changed_paths_between(&repo, &base_sha, &commit_sha)?;
            let cls = joined.classify_paths(&changed);
            if cls.requires_owner_approval {
                summary_notes.push(format!(
                    "Informational (non-blocking on PR): {} owned/TCB path(s) modified ({}); owner approval will be enforced at `merge_group`.",
                    cls.owned_paths.len(),
                    cls.owned_paths.join(", ")
                ));
            } else {
                summary_notes.push(
                    "Informational (non-blocking on PR): strictly unowned paths modified."
                        .to_string(),
                );
            }
            false
        }
    };

    // 4. Compute deterministic DAG digests over candidate tree.
    let entries = repo.list_tree_entries(&commit_sha)?;
    let computed = compute_dag_digests(&manifest, &dag, &entries)?;

    // 5. Parallel GHCR receipt lookup (bounded concurrency <= 16) unless
    // `--offline`.
    let now_unix = args.now_unix.unwrap_or_else(current_unix_secs);
    let mut cached_hits: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let oci_ctx: Option<(OciClient, TrustRoot, VerificationPolicy)> = if !args.offline {
        let reg_cfg = match resolve_registry_url(args.registry.as_deref()) {
            Some(url) => RegistryConfig::with_base_url(
                url,
                format!("{}/ci-cas", manifest.repo.slug),
                eff_token,
            ),
            None => RegistryConfig::for_repo_slug(&manifest.repo.slug, eff_token),
        };
        let client = OciClient::new(reg_cfg);
        let trust_root = match &args.trust_root {
            Some(p) => {
                let pem = fs::read_to_string(p).map_err(|source| CliError::Io {
                    path: Some(p.clone()),
                    source,
                })?;
                TrustRoot::from_pem(&pem)?
            }
            None => TrustRoot::sigstore_public_good(),
        };
        let policy = VerificationPolicy::from_manifest(&manifest);

        let lookup_items: Vec<(String, CasTag)> = dag
            .expanded_required_checks
            .iter()
            .filter_map(|cid| {
                computed
                    .check_digests
                    .get(cid)
                    .map(|ad| (cid.clone(), CasTag::from(ad)))
            })
            .collect();
        let tags: Vec<CasTag> = lookup_items.iter().map(|(_, t)| t.clone()).collect();
        let results = client.batch_get_claims(&tags, MAX_CONCURRENCY);

        let plan_expires_at = now_unix.saturating_add(args.ttl_secs);
        for ((cid, _tag), (_rtag, res)) in lookup_items.into_iter().zip(results) {
            // Propagate CAS integrity errors (e.g. SHA-256 DigestMismatch) and
            // exhausted
            // registry failures fail-closed; 404 cache misses return
            // `Ok(None)`.
            if let Some(bundle_bytes) = res? {
                let bundle_str = String::from_utf8_lossy(&bundle_bytes);
                // Require the cached receipt to verify both now (rejecting
                // future-dated Rekor
                // timestamps) and at `plan_expires_at` so short-lived
                // Fulcio-only receipts
                // published during a Rekor outage can never expire mid-run
                // before `gate` Clause 7.
                let valid = verify_bundle_json(&bundle_str, &trust_root, &policy, now_unix).is_ok()
                    && match verify_bundle_json(&bundle_str, &trust_root, &policy, plan_expires_at)
                    {
                        Ok(vb) => match vb.claim.payload {
                            ClaimPayload::Check {
                                ref check_id,
                                ref action_digest,
                                outcome,
                                ..
                            } => {
                                check_id == &cid
                                    && computed.check_digests.get(&cid) == Some(action_digest)
                                    && outcome.is_passing()
                            }
                            _ => false,
                        },
                        Err(_) => false,
                    };
                if valid {
                    cached_hits.insert(cid, bundle_bytes);
                }
            }
        }
        Some((client, trust_root, policy))
    } else {
        None
    };

    if let Some(claims_dir) = &args.cached_claims_out_dir {
        fs::create_dir_all(claims_dir).map_err(|source| CliError::Io {
            path: Some(claims_dir.clone()),
            source,
        })?;
        for (cid, bytes) in &cached_hits {
            let safe_name = sanitize_filename(cid);
            let p = claims_dir.join(format!("{safe_name}.bundle.json"));
            fs::write(&p, bytes).map_err(|source| CliError::Io {
                path: Some(p),
                source,
            })?;
        }
    }

    // 6. Assemble `PlanDocument`.
    let check_lookup: BTreeMap<&str, &anneal_ci_model::CheckNode> = manifest
        .checks
        .iter()
        .map(|c| (c.id.as_str(), c))
        .collect();
    let mut required_checks = Vec::with_capacity(dag.expanded_required_checks.len());
    for inst_id in &dag.expanded_required_checks {
        let base_id = base_check_id(inst_id);
        let check = check_lookup.get(base_id).ok_or_else(|| {
            CliError::Validation(format!("internal error: missing check `{base_id}`"))
        })?;
        let action_digest = computed
            .check_digests
            .get(inst_id)
            .cloned()
            .ok_or_else(|| CliError::Validation(format!("missing ActionDigest for `{inst_id}`")))?;
        let env_digest = computed
            .env_digests
            .get(&check.env)
            .cloned()
            .ok_or_else(|| CliError::Validation(format!("missing EnvDigest for `{}`", check.env)))?;
        let mut data_blobs = BTreeMap::new();
        for blob_id in &check.data_blobs {
            let bd = computed
                .blob_digests
                .get(blob_id)
                .cloned()
                .ok_or_else(|| {
                    CliError::Validation(format!("missing DataBlobDigest for `{blob_id}`"))
                })?;
            data_blobs.insert(blob_id.clone(), bd);
        }
        required_checks.push(PlannedCheck {
            check_id: inst_id.clone(),
            action_digest,
            env_id: check.env.clone(),
            env_digest,
            data_blobs,
            needs_ws_bundle: check.needs_ws_bundle || !check.needs_sub_sandboxes.is_empty(),
            cached_hit: cached_hits.contains_key(inst_id),
        });
    }

    let needs_ws_bundle = required_checks
        .iter()
        .any(|c| !c.cached_hit && c.needs_ws_bundle);

    let (needs_envs, missing_envs, missing_blobs) = compute_needs_envs(
        &manifest,
        &required_checks,
        needs_ws_bundle,
        &computed,
        oci_ctx.as_ref(),
        now_unix,
    )?;

    let plan_id = format!(
        "plan-{}",
        &hex_encode(&Sha256::digest(
            format!("{commit_sha}:{base_sha}:{now_unix}:{}", manifest.cas_epoch).as_bytes()
        ))[..16]
    );
    let plan = PlanDocument {
        schema_version: manifest.schema_version,
        cas_epoch: manifest.cas_epoch,
        plan_id,
        created_at_unix: now_unix,
        expires_at_unix: now_unix.saturating_add(args.ttl_secs),
        commit_sha,
        base_sha,
        tcb_approved,
        needs_envs,
        missing_envs,
        missing_blobs,
        needs_ws_bundle,
        stage1_sub_sandbox_digests: computed.sub_sandbox_digests,
        required_checks,
    };
    plan.validate(now_unix)?;

    if let Some(manifest_out) = &args.manifest_out {
        if let Some(parent) = manifest_out.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent).map_err(|source| CliError::Io {
                path: Some(parent.to_path_buf()),
                source,
            })?;
        }
        fs::write(manifest_out, &manifest_raw).map_err(|source| CliError::Io {
            path: Some(manifest_out.clone()),
            source,
        })?;
    }

    if let Some(parent) = args.out.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|source| CliError::Io {
            path: Some(parent.to_path_buf()),
            source,
        })?;
    }
    let json = serde_json::to_string_pretty(&plan)?;
    fs::write(&args.out, &json).map_err(|source| CliError::Io {
        path: Some(args.out.clone()),
        source,
    })?;

    if let Some(summary_path) = &args.summary_out {
        let md = render_plan_summary(&plan, &args.event, &summary_notes);
        let mut existing = fs::read_to_string(summary_path).unwrap_or_default();
        existing.push_str(&md);
        fs::write(summary_path, existing).map_err(|source| CliError::Io {
            path: Some(summary_path.clone()),
            source,
        })?;
    }

    Ok(plan)
}

pub(crate) fn open_or_init_bare_repo(path: &Path) -> Result<BareRepo, CliError> {
    if path.exists() {
        if let Ok(repo) = BareRepo::open(path) {
            return Ok(repo);
        }
        return Err(CliError::Validation(format!(
            "path `{}` is not a bare Git repository (checkout-free BareRepo required)",
            path.display()
        )));
    }
    Ok(BareRepo::init_bare(path)?)
}

pub(crate) fn resolve_bare_repo(
    explicit: Option<&Path>,
    allow_init_default: bool,
) -> Result<BareRepo, CliError> {
    if let Some(p) = explicit {
        return open_or_init_bare_repo(p);
    }
    if let Ok(origin) = std::env::var("ANNEAL_CI_ORIGIN_URL") {
        let trimmed = origin.trim();
        if !trimmed.is_empty() {
            let p = Path::new(trimmed);
            if p.is_dir()
                && let Ok(repo) = BareRepo::open(p)
            {
                return Ok(repo);
            }
        }
    }
    if allow_init_default {
        let base = std::env::var_os("RUNNER_TEMP")
            .map(PathBuf::from)
            .unwrap_or_else(std::env::temp_dir);
        return open_or_init_bare_repo(&base.join("anneal-ci-bare.git"));
    }
    Err(CliError::Validation(
        "missing bare Git repository path: pass `--repo <path>` or set `ANNEAL_CI_BARE_REPO`/`ANNEAL_CI_ORIGIN_URL`"
            .to_string(),
    ))
}

pub(crate) fn resolve_github_token(explicit: Option<&str>) -> Option<String> {
    if let Some(t) = explicit
        && !t.trim().is_empty()
    {
        return Some(t.to_string());
    }
    std::env::var("GITHUB_TOKEN")
        .ok()
        .filter(|v| !v.trim().is_empty())
        .or_else(|| {
            std::env::var("GH_TOKEN")
                .ok()
                .filter(|v| !v.trim().is_empty())
        })
}

pub(crate) fn resolve_registry_url(explicit: Option<&str>) -> Option<String> {
    if let Some(u) = explicit
        && !u.trim().is_empty()
    {
        return Some(u.to_string());
    }
    std::env::var("ANNEAL_CI_REGISTRY_URL")
        .ok()
        .filter(|v| !v.trim().is_empty())
        .or_else(|| {
            std::env::var("ANNEAL_CI_GHCR_URL")
                .ok()
                .filter(|v| !v.trim().is_empty())
        })
}

pub(crate) fn fetch_merge_queue_graphql_http(
    graphql_url: &str,
    token: &str,
    manifest: &ManifestV2,
) -> Result<String, CliError> {
    let (owner, name) = manifest.repo.slug.split_once('/').ok_or_else(|| {
        CliError::Validation(format!("invalid repo.slug `{}`", manifest.repo.slug))
    })?;
    let payload = serde_json::json!({
        "query": MERGE_QUEUE_GRAPHQL_QUERY,
        "variables": {
            "owner": owner,
            "name": name,
            "branch": manifest.repo.default_branch,
        }
    });
    let resp = ureq::post(graphql_url)
        .set("Authorization", &format!("Bearer {token}"))
        .set("User-Agent", "anneal-ci")
        .send_json(payload)
        .map_err(|e| CliError::External(format!("GitHub GraphQL query failed: {e}")))?;
    resp.into_string()
        .map_err(|e| CliError::External(format!("failed to read GraphQL response body: {e}")))
}

pub(crate) fn load_merge_queue_graphql(
    args: &PlanArgs,
    manifest: &ManifestV2,
) -> Result<String, CliError> {
    if let Some(file) = &args.graphql_file {
        return fs::read_to_string(file).map_err(|source| CliError::Io {
            path: Some(file.clone()),
            source,
        });
    }
    let token = resolve_github_token(args.token.as_deref()).ok_or_else(|| {
        CliError::Validation(
            "merge_group requires `--graphql-file` or `--token`/`GITHUB_TOKEN`/`GH_TOKEN` for live GraphQL query"
                .to_string(),
        )
    })?;
    fetch_merge_queue_graphql_http(&args.github_graphql_url, &token, manifest)
}

fn list_changed_paths_between(
    repo: &BareRepo,
    base_sha: &str,
    commit_sha: &str,
) -> Result<Vec<String>, CliError> {
    let base_entries = repo.list_tree_entries(base_sha)?;
    let cand_entries = repo.list_tree_entries(commit_sha)?;
    let base_map: BTreeMap<&str, (&str, &str)> = base_entries
        .iter()
        .map(|e| (e.path.as_str(), (e.mode.as_str(), e.oid.as_str())))
        .collect();
    let cand_map: BTreeMap<&str, (&str, &str)> = cand_entries
        .iter()
        .map(|e| (e.path.as_str(), (e.mode.as_str(), e.oid.as_str())))
        .collect();

    let mut changed = Vec::new();
    for (&path, &val) in &cand_map {
        if base_map.get(path) != Some(&val) {
            changed.push(path.to_string());
        }
    }
    for &path in base_map.keys() {
        if !cand_map.contains_key(path) {
            changed.push(path.to_string());
        }
    }
    changed.sort();
    Ok(changed)
}

pub(crate) fn base_check_id(inst_id: &str) -> &str {
    inst_id.split(" (").next().unwrap_or(inst_id)
}

pub(crate) fn sanitize_filename(name: &str) -> String {
    name.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' || c == '.' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

pub(crate) fn current_unix_secs() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs() as i64)
        .unwrap_or(0)
}

fn compute_needs_envs(
    manifest: &ManifestV2,
    required_checks: &[PlannedCheck],
    needs_ws_bundle: bool,
    computed: &crate::dag::ComputedDagDigests,
    oci_ctx: Option<&(OciClient, TrustRoot, VerificationPolicy)>,
    now_unix: i64,
) -> Result<(bool, Vec<String>, Vec<String>), CliError> {
    let mut needed_envs: BTreeSet<String> = BTreeSet::new();
    let mut needed_blobs: BTreeSet<String> = BTreeSet::new();

    for check in required_checks {
        if check.cached_hit {
            continue;
        }
        needed_envs.insert(check.env_id.clone());
        for blob_id in check.data_blobs.keys() {
            needed_blobs.insert(blob_id.clone());
            if let Some(blob_node) = manifest.data_blobs.get(blob_id)
                && let Some(env_ref) = &blob_node.env
            {
                needed_envs.insert(env_ref.clone());
            }
        }
    }

    if needs_ws_bundle && let Some(ws) = &manifest.stage1.ws_bundle {
        needed_envs.insert(ws.env.clone());
        for blob_id in &ws.data_blobs {
            needed_blobs.insert(blob_id.clone());
            if let Some(blob_node) = manifest.data_blobs.get(blob_id)
                && let Some(env_ref) = &blob_node.env
            {
                needed_envs.insert(env_ref.clone());
            }
        }
    }

    // Expand transitive `base_env` dependencies.
    let mut stack: Vec<String> = needed_envs.iter().cloned().collect();
    while let Some(env_id) = stack.pop() {
        if let Some(env_node) = manifest.envs.get(&env_id)
            && let Some(base_id) = &env_node.base_env
            && needed_envs.insert(base_id.clone())
        {
            stack.push(base_id.clone());
        }
    }

    if needed_envs.is_empty() && needed_blobs.is_empty() {
        return Ok((false, Vec::new(), Vec::new()));
    }

    let Some((client, trust_root, policy)) = oci_ctx else {
        // Offline planning cannot verify GHCR presence -> mark all referenced
        // envs/blobs missing.
        let missing_envs: Vec<String> = needed_envs.into_iter().collect();
        let missing_blobs: Vec<String> = needed_blobs.into_iter().collect();
        let needs = !missing_envs.is_empty() || !missing_blobs.is_empty();
        return Ok((needs, missing_envs, missing_blobs));
    };

    let mut items: Vec<(bool, String, CasTag)> =
        Vec::with_capacity(needed_envs.len() + needed_blobs.len());
    for env_id in &needed_envs {
        if let Some(ed) = computed.env_digests.get(env_id) {
            items.push((true, env_id.clone(), CasTag::from(ed)));
        }
    }
    for blob_id in &needed_blobs {
        if let Some(bd) = computed.blob_digests.get(blob_id) {
            items.push((false, blob_id.clone(), CasTag::from(bd)));
        }
    }
    if items.is_empty() {
        return Ok((false, Vec::new(), Vec::new()));
    }

    let tags: Vec<CasTag> = items.iter().map(|(_, _, t)| t.clone()).collect();
    let results = client.batch_get_claims(&tags, MAX_CONCURRENCY);

    let mut missing_envs = Vec::new();
    let mut missing_blobs = Vec::new();
    for ((is_env, id, tag), (_rtag, res)) in items.into_iter().zip(results) {
        let verified_present = match res? {
            Some(bundle_bytes) => {
                let bundle_str = String::from_utf8_lossy(&bundle_bytes);
                match verify_bundle_json(&bundle_str, trust_root, policy, now_unix) {
                    Ok(vb) => match vb.claim.payload {
                        ClaimPayload::Image { env_digest, .. } if is_env => {
                            env_digest.as_str() == tag.as_str()
                        }
                        ClaimPayload::DataBlob { blob_digest, .. } if !is_env => {
                            blob_digest.as_str() == tag.as_str()
                        }
                        _ => false,
                    },
                    Err(_) => false,
                }
            }
            None => false,
        };
        if !verified_present {
            if is_env {
                missing_envs.push(id);
            } else {
                missing_blobs.push(id);
            }
        }
    }

    let needs_envs = !missing_envs.is_empty() || !missing_blobs.is_empty();
    Ok((needs_envs, missing_envs, missing_blobs))
}

fn render_plan_summary(plan: &PlanDocument, event: &str, notes: &[String]) -> String {
    let hits = plan.required_checks.iter().filter(|c| c.cached_hit).count();
    let total = plan.required_checks.len();
    let mut out = format!(
        "## `anneal-ci plan` (`{}`)\n\n- **Event:** `{event}`\n- **Commit:** `{}` (base `{}`)\n- **TCB Approved:** `{}`\n- **Required Checks:** `{total}` (`{hits}` cached hits, `{}` to run)\n\n",
        plan.plan_id,
        plan.commit_sha,
        plan.base_sha,
        plan.tcb_approved,
        total.saturating_sub(hits),
    );
    for note in notes {
        out.push_str(note);
        out.push('\n');
    }
    out.push('\n');
    out
}
