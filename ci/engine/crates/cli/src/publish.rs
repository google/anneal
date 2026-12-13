// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Checkout-free trusted publishers:
//! - `anneal-ci publish-envs`: signs & uploads `Claim::Image` (`isha256-`),
//!   `msha256-` retention
//!   anchors, and `Claim::DataBlob` (`dsha256-`).
//! - `anneal-ci publish-ws-caches`: signs & uploads Tier-2 exact-key
//!   `Claim::Cache` (`ksha256-`)
//!   strictly when `tcb_approved == true` AND `read_inputs_eq_key_inputs ==
//!   true`.
//! - `anneal-ci publish-receipts`: signs & uploads partial-pass `Claim::Check`
//!   (`asha256-`) in
//!   parallel (`<= 16` concurrent) AND publishes Tier-3 base caches
//!   (`anneal-bundled-oleans-base-v1`,
//!   `miri-v1`) strictly post-audit when the governing audit check passed!

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use anneal_ci_cas_ghcr::{CasTag, MAX_CONCURRENCY, OciClient, RegistryConfig};
use anneal_ci_model::{
    CacheKeyDigest, CacheTier, CheckOutcome, Claim, ClaimPayload, ManifestV2, PlanDocument,
};
use anneal_ci_sigstore::{
    DEFAULT_CLAIM_PAYLOAD_TYPE, DEFAULT_FULCIO_URL, DEFAULT_OIDC_AUDIENCE, OidcSignerConfig,
    OidcSigningSession, resolve_allow_rekor_fallback, resolve_rekor_url,
};

/// Maximum concurrent Rekor transparency-log submissions per publish batch so
/// we avoid
/// burst-triggering transient 5xx / 429 responses on public Rekor while keeping
/// GHCR uploads fast.
const REKOR_SIGN_CONCURRENCY: usize = 4;
use clap::Args;
use serde::{Deserialize, Serialize};

use crate::CliError;
use crate::plan::{current_unix_secs, resolve_github_token, resolve_registry_url};
use crate::prepare::{BlobMetaDocument, EnvMetaDocument};
use crate::run_check::CheckMetaDocument;
use crate::workspace::WsBundleManifest;

/// Shared arguments for all checkout-free trusted publisher subcommands.
#[derive(Debug, Args)]
pub struct PublishCommonArgs {
    #[arg(long, default_value = "ci/checks.toml")]
    pub manifest: PathBuf,

    #[arg(long)]
    pub plan: PathBuf,

    /// Directory containing `env-meta-*.json`, `blob-meta-*.json`,
    /// `ws-bundle-manifest.json`,
    /// or `check-meta-*.json` artifacts produced by upstream unprivileged jobs.
    #[arg(long, aliases = ["artifacts", "bundle"])]
    pub meta_dir: PathBuf,

    /// Optional directory containing Tier-3 base cache descriptors
    /// (`tier3-cache-*.json`).
    #[arg(long)]
    pub tier3_dir: Option<PathBuf>,

    /// OCI registry base URL (defaults to
    /// `ANNEAL_CI_REGISTRY_URL`/`ANNEAL_CI_GHCR_URL` or `https://ghcr.io`).
    #[arg(long, env = "ANNEAL_CI_REGISTRY_URL")]
    pub registry: Option<String>,

    /// Registry bearer token.
    #[arg(long, env = "GITHUB_TOKEN")]
    pub registry_token: Option<String>,

    /// OIDC token request URL (`ACTIONS_ID_TOKEN_REQUEST_URL`).
    #[arg(long, env = "ACTIONS_ID_TOKEN_REQUEST_URL")]
    pub oidc_url: Option<String>,

    /// OIDC token request bearer token (`ACTIONS_ID_TOKEN_REQUEST_TOKEN`).
    #[arg(long, env = "ACTIONS_ID_TOKEN_REQUEST_TOKEN")]
    pub oidc_token: Option<String>,

    /// Fulcio v2 base URL (`FULCIO_URL` / `ANNEAL_CI_FULCIO_URL`).
    #[arg(long, env = "FULCIO_URL")]
    pub fulcio_url: Option<String>,

    /// 40-hex SHA of the trusted reusable workflow executing this publish job.
    /// If omitted, derived automatically from the OIDC JWT `job_workflow_sha`
    /// claim.
    #[arg(long, env = "ANNEAL_CI_JOB_WORKFLOW_SHA")]
    pub job_workflow_sha: Option<String>,

    /// GitHub event name (`merge_group` or `push`).
    #[arg(long, env = "GITHUB_EVENT_NAME")]
    pub event_name: String,

    /// Source Git ref (e.g. `refs/heads/main` or
    /// `refs/heads/gh-readonly-queue/main/...`).
    #[arg(long, env = "GITHUB_REF")]
    pub source_ref: Option<String>,

    /// Optional current Unix timestamp override.
    #[arg(long)]
    pub now_unix: Option<i64>,
}

/// Tier-3 cross-tree base cache descriptor (`publish-ws-caches` for
/// non-post-audit Rust build caches; `publish-receipts` for post-audit caches
/// such as Lean `.olean`s and Miri).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Tier3CacheDescriptor {
    pub slot_id: String,
    #[serde(default)]
    pub governing_check_id: String,
    pub cache_key_digest: CacheKeyDigest,
    pub archive_path: PathBuf,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sha256: Option<String>,
}

/// Returns true iff `slot_id` is governed by any check's `post_audit_caches`
/// declaration and therefore must ONLY be published post-audit via
/// `publish-receipts`.
pub(crate) fn is_post_audit_cache_slot(manifest: &ManifestV2, slot_id: &str) -> bool {
    manifest
        .checks
        .iter()
        .any(|c| c.post_audit_caches.iter().any(|p| p == slot_id))
}

/// Summary returned by each publisher command.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PublishReport {
    pub published_tags: Vec<String>,
    pub skipped_items: Vec<String>,
}

fn validate_publish_preconditions(
    args: &PublishCommonArgs,
) -> Result<(ManifestV2, PlanDocument, OciClient, OidcSignerConfig, i64), CliError> {
    if args.event_name != "merge_group" && args.event_name != "push" {
        return Err(CliError::Validation(format!(
            "publishing forbidden on event `{}` (strictly allowed on `merge_group` or `push`)",
            args.event_name
        )));
    }

    let manifest_raw = fs::read_to_string(&args.manifest).map_err(|source| CliError::Io {
        path: Some(args.manifest.clone()),
        source,
    })?;
    let (manifest, _dag) = ManifestV2::parse_and_validate(&manifest_raw)?;

    let plan_raw = fs::read_to_string(&args.plan).map_err(|source| CliError::Io {
        path: Some(args.plan.clone()),
        source,
    })?;
    let plan: PlanDocument = serde_json::from_str(&plan_raw)?;
    let now_unix = args.now_unix.unwrap_or_else(current_unix_secs);
    plan.validate(now_unix)?;

    if !plan.tcb_approved {
        return Err(CliError::Validation(
            "refusing to publish: `plan.tcb_approved == false`".to_string(),
        ));
    }
    if plan.cas_epoch != manifest.cas_epoch {
        return Err(CliError::Validation(format!(
            "plan cas_epoch ({}) does not match manifest cas_epoch ({})",
            plan.cas_epoch, manifest.cas_epoch
        )));
    }

    let oidc_url = args.oidc_url.clone().ok_or_else(|| {
        CliError::Validation("missing `--oidc-url` / `ACTIONS_ID_TOKEN_REQUEST_URL`".to_string())
    })?;
    let oidc_token = args.oidc_token.clone().ok_or_else(|| {
        CliError::Validation(
            "missing `--oidc-token` / `ACTIONS_ID_TOKEN_REQUEST_TOKEN`".to_string(),
        )
    })?;
    let fulcio_url = args
        .fulcio_url
        .clone()
        .filter(|v| !v.trim().is_empty())
        .or_else(|| {
            std::env::var("ANNEAL_CI_FULCIO_URL")
                .ok()
                .filter(|v| !v.trim().is_empty())
        })
        .unwrap_or_else(|| DEFAULT_FULCIO_URL.to_string());
    let rekor_url = resolve_rekor_url(&fulcio_url);
    let signer_cfg = OidcSignerConfig {
        oidc_request_url: oidc_url,
        oidc_request_token: oidc_token,
        oidc_audience: DEFAULT_OIDC_AUDIENCE.to_string(),
        fulcio_url,
        rekor_url,
        allow_rekor_fallback_on_outage: resolve_allow_rekor_fallback(),
        payload_type: DEFAULT_CLAIM_PAYLOAD_TYPE.to_string(),
        timeout: Duration::from_secs(30),
    };

    let eff_token = resolve_github_token(args.registry_token.as_deref());
    let reg_cfg = match resolve_registry_url(args.registry.as_deref()) {
        Some(url) => RegistryConfig::with_base_url(
            url,
            format!("{}/ci-cas", manifest.repo.slug),
            eff_token,
        ),
        None => RegistryConfig::for_repo_slug(&manifest.repo.slug, eff_token),
    };
    let client = OciClient::new(reg_cfg);

    Ok((manifest, plan, client, signer_cfg, now_unix))
}

pub fn run_publish_envs(args: &PublishCommonArgs) -> Result<PublishReport, CliError> {
    let (_manifest, plan, client, signer_cfg, now_unix) = validate_publish_preconditions(args)?;
    let env_files = list_json_files(&args.meta_dir, "env-meta-")?;
    let blob_files = list_json_files(&args.meta_dir, "blob-meta-")?;
    if env_files.is_empty() && blob_files.is_empty() {
        return Ok(PublishReport {
            published_tags: Vec::new(),
            skipped_items: Vec::new(),
        });
    }
    let session = OidcSigningSession::acquire(&signer_cfg)?;
    let mut to_upload: Vec<(CasTag, Vec<u8>)> = Vec::new();
    let mut published_tags = Vec::new();

    for path in env_files {
        let meta: EnvMetaDocument = read_json(&path)?;
        let archive_path = resolve_artifact_path(&args.meta_dir, &meta.artifact_path);
        let archive_bytes = fs::read(&archive_path).map_err(|source| CliError::Io {
            path: Some(archive_path),
            source,
        })?;
        let anchor_tag = CasTag::anchor_for_env(&meta.env_digest);
        let oci_manifest_digest = if let Some(cfg_rel) = &meta.oci_config_path {
            let cfg_path = resolve_artifact_path(&args.meta_dir, cfg_rel);
            if cfg_path.exists() {
                let config_bytes = fs::read(&cfg_path).map_err(|source| CliError::Io {
                    path: Some(cfg_path),
                    source,
                })?;
                client.put_oci_image_zstd(&anchor_tag, &config_bytes, &archive_bytes)?
            } else {
                client.put_tar_zstd_artifact(&anchor_tag, &archive_bytes)?
            }
        } else {
            client.put_tar_zstd_artifact(&anchor_tag, &archive_bytes)?
        };
        published_tags.push(anchor_tag.as_str().to_string());

        let claim = Claim {
            schema_version: 2,
            cas_epoch: plan.cas_epoch,
            job_workflow_sha: args.job_workflow_sha.clone().unwrap_or_default(),
            commit_sha: plan.commit_sha.clone(),
            created_at_unix: now_unix,
            source_ref: args.source_ref.clone(),
            event_name: Some(args.event_name.clone()),
            payload: ClaimPayload::Image {
                env_id: meta.env_id,
                env_digest: meta.env_digest.clone(),
                oci_manifest_digest,
                arch: meta.arch,
            },
        };
        let bundle = session.sign_claim(&claim)?;
        let bundle_bytes = serde_json::to_vec(&bundle)?;
        to_upload.push((CasTag::from(&meta.env_digest), bundle_bytes));
    }

    for path in blob_files {
        let meta: BlobMetaDocument = read_json(&path)?;
        let archive_path = resolve_artifact_path(&args.meta_dir, &meta.artifact_path);
        let archive_bytes = fs::read(&archive_path).map_err(|source| CliError::Io {
            path: Some(archive_path),
            source,
        })?;
        let anchor = CasTag::anchor_for_blob(&meta.blob_digest);
        let manifest_digest = client.put_tar_zstd_artifact(&anchor, &archive_bytes)?;
        published_tags.push(anchor.as_str().to_string());
        let claim = Claim {
            schema_version: 2,
            cas_epoch: plan.cas_epoch,
            job_workflow_sha: args.job_workflow_sha.clone().unwrap_or_default(),
            commit_sha: plan.commit_sha.clone(),
            created_at_unix: now_unix,
            source_ref: args.source_ref.clone(),
            event_name: Some(args.event_name.clone()),
            payload: ClaimPayload::DataBlob {
                blob_id: meta.blob_id,
                blob_digest: meta.blob_digest.clone(),
                oci_manifest_digest: manifest_digest,
                mount_path: meta.mount_path,
                arch: meta.arch,
            },
        };
        let bundle = session.sign_claim(&claim)?;
        let bundle_bytes = serde_json::to_vec(&bundle)?;
        to_upload.push((CasTag::from(&meta.blob_digest), bundle_bytes));
    }

    for (tag, res) in client.batch_put_claims(&to_upload, MAX_CONCURRENCY) {
        res?;
        published_tags.push(tag.as_str().to_string());
    }

    Ok(PublishReport {
        published_tags,
        skipped_items: Vec::new(),
    })
}

pub fn run_publish_ws_caches(args: &PublishCommonArgs) -> Result<PublishReport, CliError> {
    let (manifest, plan, client, signer_cfg, now_unix) = validate_publish_preconditions(args)?;
    let ws_manifest_path = args.meta_dir.join("ws-bundle-manifest.json");
    let ws: WsBundleManifest = read_json(&ws_manifest_path)?;

    let mut skipped_items = Vec::new();
    let mut tier2_to_publish = Vec::new();
    for art in &ws.artifacts {
        if art.from_cache {
            skipped_items.push(format!("tier2:{} (reused from cache)", art.slot_id));
            continue;
        }
        if !art.read_inputs_eq_key_inputs {
            return Err(CliError::Validation(format!(
                "refusing to publish Tier-2 cache `{}`: read_inputs_eq_key_inputs is false",
                art.slot_id
            )));
        }
        tier2_to_publish.push(art);
    }

    let mut tier3_to_publish: Vec<(Tier3CacheDescriptor, PathBuf)> = Vec::new();
    if let Some(tier3_dir) = &args.tier3_dir
        && tier3_dir.exists()
    {
        for path in list_json_files(tier3_dir, "tier3-cache-")? {
            let desc: Tier3CacheDescriptor = read_json(&path)?;
            if !desc.governing_check_id.is_empty()
                || is_post_audit_cache_slot(&manifest, &desc.slot_id)
            {
                return Err(CliError::Validation(format!(
                    "refusing to publish post-audit Tier-3 cache `{}` in `publish-ws-caches` (must publish via `publish-receipts` after governing audit check passes)",
                    desc.slot_id
                )));
            }
            let archive_path = resolve_artifact_path(tier3_dir, &desc.archive_path);
            tier3_to_publish.push((desc, archive_path));
        }
    }

    if tier2_to_publish.is_empty() && tier3_to_publish.is_empty() {
        return Ok(PublishReport {
            published_tags: Vec::new(),
            skipped_items,
        });
    }
    let session = OidcSigningSession::acquire(&signer_cfg)?;

    let mut to_upload = Vec::new();
    let mut published_tags = Vec::new();
    for art in tier2_to_publish {
        let archive_path = resolve_artifact_path(&args.meta_dir, &art.archive_path);
        let anchor = CasTag::anchor_for_cache(&art.cache_key_digest);
        let manifest_digest =
            client.put_tar_zstd_artifact_file(&anchor, &archive_path, Some(&art.sha256))?;
        published_tags.push(anchor.as_str().to_string());

        let claim = Claim {
            schema_version: 2,
            cas_epoch: plan.cas_epoch,
            job_workflow_sha: args.job_workflow_sha.clone().unwrap_or_default(),
            commit_sha: plan.commit_sha.clone(),
            created_at_unix: now_unix,
            source_ref: args.source_ref.clone(),
            event_name: Some(args.event_name.clone()),
            payload: ClaimPayload::Cache {
                slot_id: art.slot_id.clone(),
                cache_key_digest: art.cache_key_digest.clone(),
                oci_manifest_digest: manifest_digest,
                tier: CacheTier::Tier2Exact,
                read_inputs_eq_key_inputs: true,
            },
        };
        let bundle = session.sign_claim(&claim)?;
        to_upload.push((CasTag::from(&art.cache_key_digest), serde_json::to_vec(&bundle)?));
    }

    for (desc, archive_path) in tier3_to_publish {
        let anchor = CasTag::anchor_for_cache(&desc.cache_key_digest);
        let manifest_digest = client.put_tar_zstd_artifact_file(
            &anchor,
            &archive_path,
            desc.sha256.as_deref(),
        )?;
        published_tags.push(anchor.as_str().to_string());

        let claim = Claim {
            schema_version: 2,
            cas_epoch: plan.cas_epoch,
            job_workflow_sha: args.job_workflow_sha.clone().unwrap_or_default(),
            commit_sha: plan.commit_sha.clone(),
            created_at_unix: now_unix,
            source_ref: args.source_ref.clone(),
            event_name: Some(args.event_name.clone()),
            payload: ClaimPayload::Cache {
                slot_id: desc.slot_id,
                cache_key_digest: desc.cache_key_digest.clone(),
                oci_manifest_digest: manifest_digest,
                tier: CacheTier::Tier3Base,
                read_inputs_eq_key_inputs: false,
            },
        };
        let bundle = session.sign_claim(&claim)?;
        to_upload.push((CasTag::from(&desc.cache_key_digest), serde_json::to_vec(&bundle)?));
    }

    for (tag, res) in client.batch_put_claims(&to_upload, MAX_CONCURRENCY) {
        res?;
        published_tags.push(tag.as_str().to_string());
    }
    Ok(PublishReport {
        published_tags,
        skipped_items,
    })
}

pub fn run_publish_receipts(args: &PublishCommonArgs) -> Result<PublishReport, CliError> {
    let (_manifest, plan, client, signer_cfg, now_unix) = validate_publish_preconditions(args)?;
    let meta_files = list_json_files(&args.meta_dir, "check-meta-")?;

    let mut passed_instances: BTreeMap<String, CheckMetaDocument> = BTreeMap::new();
    let mut skipped_items = Vec::new();
    let mut claim_inputs: Vec<(CasTag, Claim)> = Vec::new();

    for path in meta_files {
        let meta: CheckMetaDocument = read_json(&path)?;
        // Partial-pass banking: publish ONLY Passed + non-tainted checks, skip
        // Failed/Cancelled!
        if meta.outcome != CheckOutcome::Passed || meta.tainted {
            skipped_items.push(format!(
                "{} (outcome={:?}, tainted={})",
                meta.check_id, meta.outcome, meta.tainted
            ));
            continue;
        }
        passed_instances.insert(meta.check_id.clone(), meta.clone());
        let claim = Claim {
            schema_version: 2,
            cas_epoch: plan.cas_epoch,
            job_workflow_sha: args.job_workflow_sha.clone().unwrap_or_default(),
            commit_sha: plan.commit_sha.clone(),
            created_at_unix: now_unix,
            source_ref: args.source_ref.clone(),
            event_name: Some(args.event_name.clone()),
            payload: ClaimPayload::Check {
                check_id: meta.check_id.clone(),
                action_digest: meta.action_digest.clone(),
                outcome: CheckOutcome::Passed,
                arch: meta.arch,
                shard: meta.shard.clone(),
            },
        };
        claim_inputs.push((CasTag::from(&meta.action_digest), claim));
    }

    // Tier-3 cross-tree base caches publish strictly post-audit when ALL
    // required instances (including matrix shards) of their governing check
    // passed (or were verified cached hits in Stage-0 plan)!
    if let Some(tier3_dir) = &args.tier3_dir
        && tier3_dir.exists()
    {
        for path in list_json_files(tier3_dir, "tier3-cache-")? {
            let desc: Tier3CacheDescriptor = read_json(&path)?;
            let audit_passed = governing_check_all_instances_passed(
                &plan,
                &passed_instances,
                &desc.governing_check_id,
            );
            if !audit_passed {
                skipped_items.push(format!(
                    "tier3:{} (governing check `{}` did not pass)",
                    desc.slot_id, desc.governing_check_id
                ));
                continue;
            }
            let archive_path = resolve_artifact_path(tier3_dir, &desc.archive_path);
            let anchor = CasTag::anchor_for_cache(&desc.cache_key_digest);
            let manifest_digest = client.put_tar_zstd_artifact_file(
                &anchor,
                &archive_path,
                desc.sha256.as_deref(),
            )?;
            let claim = Claim {
                schema_version: 2,
                cas_epoch: plan.cas_epoch,
                job_workflow_sha: args.job_workflow_sha.clone().unwrap_or_default(),
                commit_sha: plan.commit_sha.clone(),
                created_at_unix: now_unix,
                source_ref: args.source_ref.clone(),
                event_name: Some(args.event_name.clone()),
                payload: ClaimPayload::Cache {
                    slot_id: desc.slot_id,
                    cache_key_digest: desc.cache_key_digest.clone(),
                    oci_manifest_digest: manifest_digest,
                    tier: CacheTier::Tier3Base,
                    read_inputs_eq_key_inputs: false,
                },
            };
            claim_inputs.push((CasTag::from(&desc.cache_key_digest), claim));
        }
    }

    if claim_inputs.is_empty() {
        return Ok(PublishReport {
            published_tags: Vec::new(),
            skipped_items,
        });
    }

    // Acquire a single short-lived Fulcio cert for the batch, then submit Rekor
    // entries with
    // gentle concurrency (`<= 4`) and upload signed receipts to GHCR in
    // parallel (`<= 16`).
    let session = OidcSigningSession::acquire(&signer_cfg)?;
    let signed_results = anneal_ci_cas_ghcr::parallel_map_bounded(
        &claim_inputs,
        REKOR_SIGN_CONCURRENCY,
        |(tag, claim)| {
            let bundle = session
                .sign_claim(claim)
                .map_err(CliError::from)
                .and_then(|b| serde_json::to_vec(&b).map_err(CliError::from));
            (tag.clone(), bundle)
        },
    );

    let mut ready_uploads = Vec::with_capacity(signed_results.len());
    for (tag, res) in signed_results {
        ready_uploads.push((tag, res?));
    }

    let mut published_tags = Vec::with_capacity(ready_uploads.len());
    for (tag, res) in client.batch_put_claims(&ready_uploads, MAX_CONCURRENCY) {
        res?;
        published_tags.push(tag.as_str().to_string());
    }

    Ok(PublishReport {
        published_tags,
        skipped_items,
    })
}

pub(crate) fn list_json_files(dir: &Path, prefix: &str) -> Result<Vec<PathBuf>, CliError> {
    let mut out = Vec::new();
    if !dir.exists() {
        return Ok(out);
    }
    for entry_res in fs::read_dir(dir).map_err(|source| CliError::Io {
        path: Some(dir.to_path_buf()),
        source,
    })? {
        let entry = entry_res.map_err(|source| CliError::Io {
            path: Some(dir.to_path_buf()),
            source,
        })?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with(prefix) && name.ends_with(".json") {
            out.push(entry.path());
        }
    }
    out.sort();
    Ok(out)
}

/// Resolve a relative or cross-runner artifact path cleanly against `base_dir`.
pub(crate) fn resolve_artifact_path(base_dir: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() && path.exists() {
        return path.to_path_buf();
    }
    let direct = base_dir.join(path);
    if direct.exists() {
        return direct;
    }
    if let Some(file_name) = path.file_name() {
        let sibling = base_dir.join(file_name);
        if sibling.exists() {
            return sibling;
        }
    }
    if path.is_relative() {
        direct
    } else {
        path.to_path_buf()
    }
}

pub(crate) fn read_json<T: for<'de> Deserialize<'de>>(path: &Path) -> Result<T, CliError> {
    let raw = fs::read_to_string(path).map_err(|source| CliError::Io {
        path: Some(path.to_path_buf()),
        source,
    })?;
    Ok(serde_json::from_str(&raw)?)
}

fn governing_check_all_instances_passed(
    plan: &PlanDocument,
    passed_instances: &BTreeMap<String, CheckMetaDocument>,
    governing_check_id: &str,
) -> bool {
    if governing_check_id.is_empty() {
        return false;
    }
    let gov_prefix = format!("{governing_check_id} (");
    let planned_gov: Vec<_> = plan
        .required_checks
        .iter()
        .filter(|c| c.check_id == governing_check_id || c.check_id.starts_with(&gov_prefix))
        .collect();
    !planned_gov.is_empty()
        && planned_gov.iter().all(|c| {
            c.cached_hit
                || passed_instances.get(&c.check_id).is_some_and(|m| {
                    m.outcome == CheckOutcome::Passed
                        && !m.tainted
                        && m.action_digest == c.action_digest
                })
        })
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use anneal_ci_model::{ActionDigest, EnvDigest, PlannedCheck, TargetArch};
    use anneal_ci_sandbox::BackendKind;

    fn mk_planned(id: &str, dig_ch: char, cached_hit: bool) -> PlannedCheck {
        PlannedCheck {
            check_id: id.to_string(),
            env_id: "anneal-verify".to_string(),
            env_digest: EnvDigest::parse(format!("isha256-{}", "1".repeat(64))).unwrap(),
            data_blobs: BTreeMap::new(),
            action_digest: ActionDigest::parse(format!("asha256-{}", dig_ch.to_string().repeat(64)))
                .unwrap(),
            cached_hit,
            needs_ws_bundle: false,
        }
    }

    fn mk_meta(id: &str, dig: &ActionDigest, outcome: CheckOutcome) -> CheckMetaDocument {
        CheckMetaDocument {
            check_id: id.to_string(),
            base_check_id: "audit-pass1".to_string(),
            shard: None,
            action_digest: dig.clone(),
            arch: TargetArch::X86_64,
            outcome,
            exit_code: 0,
            timed_out: false,
            tainted: false,
            backend: BackendKind::RootfsBwrap,
            duration_ms: 10,
            post_audit_caches: vec![],
        }
    }

    #[test]
    fn sharded_governing_check_requires_all_shards_passed_or_cached() {
        let s1 = mk_planned("audit-pass1 (1/2)", 'a', false);
        let s2 = mk_planned("audit-pass1 (2/2)", 'b', false);
        let mut plan = PlanDocument {
            schema_version: 2,
            cas_epoch: 1,
            plan_id: "p1".to_string(),
            created_at_unix: 100,
            expires_at_unix: 200,
            commit_sha: "0".repeat(40),
            base_sha: "0".repeat(40),
            tcb_approved: true,
            needs_envs: false,
            missing_envs: vec![],
            missing_blobs: vec![],
            needs_ws_bundle: false,
            stage1_sub_sandbox_digests: BTreeMap::new(),
            required_checks: vec![s1.clone(), s2.clone()],
        };

        // Shard 1/2 passed, shard 2/2 missing -> MUST be false!
        let mut passed = BTreeMap::new();
        passed.insert(
            s1.check_id.clone(),
            mk_meta(&s1.check_id, &s1.action_digest, CheckOutcome::Passed),
        );
        assert!(!governing_check_all_instances_passed(
            &plan,
            &passed,
            "audit-pass1"
        ));

        // Shard 1/2 passed AND shard 2/2 passed -> true!
        passed.insert(
            s2.check_id.clone(),
            mk_meta(&s2.check_id, &s2.action_digest, CheckOutcome::Passed),
        );
        assert!(governing_check_all_instances_passed(
            &plan,
            &passed,
            "audit-pass1"
        ));

        // Shard 1/2 passed AND shard 2/2 verified cached_hit -> true!
        passed.remove(&s2.check_id);
        plan.required_checks[1].cached_hit = true;
        assert!(governing_check_all_instances_passed(
            &plan,
            &passed,
            "audit-pass1"
        ));
    }
}
