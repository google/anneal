// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-ci build-workspace`: orchestrates the 3 isolated `bwrap`
//! sub-sandboxes,
//! enforces per-slot & total bundle size ceilings (`512 MiB` / `2 GiB` / `1
//! GiB` / `256 MiB`,
//! total `<= 4 GiB`), and writes `ws-bundle-manifest.json`.

use std::{
    collections::BTreeMap,
    fs,
    path::{Component, Path, PathBuf},
    time::Duration,
};

use anneal_ci_cas_ghcr::{
    ArchiveCompression, CasTag, OciClient, RegistryConfig, parse_oci_config_env,
    write_oci_env_for_rootfs,
};
use anneal_ci_git_bare::{BareRepo, TreeEntry, scan_tree_entries};
use anneal_ci_model::{
    CacheKeyDigest, CacheTier, ClaimPayload, DataBlobDigest, EnvDigest, ManifestV2, PlanDocument,
    SubSandboxNode, WsBundleNode,
};
use anneal_ci_sandbox::{
    BackendKind, ReadOnlyMount, ReadWriteMount, SandboxSpec, build_backend,
    unpack_verified_artifact, validate_subset_inputs,
};
use anneal_ci_sigstore::{TrustRoot, VerificationPolicy, verify_bundle_json};
use clap::Args;
use serde::{Deserialize, Serialize};

use crate::{
    CliError,
    dag::{compute_dag_digests, compute_tier3_base_cache_key},
    plan::{current_unix_secs, resolve_bare_repo, resolve_github_token, resolve_registry_url},
    prepare::{BlobMetaDocument, EnvMetaDocument, pack_dir_to_tar_zst_file},
    publish::{Tier3CacheDescriptor, is_post_audit_cache_slot, read_json, resolve_artifact_path},
};

/// Default hard single-file / bundle caps from `spec/SPEC.md` §3.3.
pub const CAP_RUSTC_CAPTURE_BYTES: u64 = 512 * 1024 * 1024;
pub const CAP_WS_NEXTEST_BYTES: u64 = 2 * 1024 * 1024 * 1024;
pub const CAP_BUNDLED_OLEANS_BYTES: u64 = 1024 * 1024 * 1024;
pub const CAP_ANNEAL_DIFF_BYTES: u64 = 256 * 1024 * 1024;
pub const CAP_TOTAL_BUNDLE_BYTES: u64 = 4 * 1024 * 1024 * 1024;
/// Hard cap on a single compressed Tier-3 cross-tree base cache archive
/// (1.5 GiB).
pub const CAP_TIER3_BASE_CACHE_BYTES: u64 = 1536 * 1024 * 1024;

/// Single artifact produced by a Stage-1b isolated sub-sandbox.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WsBundleArtifact {
    pub slot_id: String,
    pub cache_key_digest: CacheKeyDigest,
    pub archive_path: PathBuf,
    pub sha256: String,
    pub size_bytes: u64,
    pub max_artifact_bytes: u64,
    pub compression: String,
    pub read_inputs_eq_key_inputs: bool,
    pub omit_root_cargo_toml: bool,
    pub disable_lean_elab: bool,
    #[serde(default)]
    pub from_cache: bool,
}

/// Manifest written by `anneal-ci build-workspace` (`ws-bundle-manifest.json`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WsBundleManifest {
    pub schema_version: u32,
    pub cas_epoch: u64,
    pub bundle_id: String,
    pub commit_sha: String,
    pub total_bytes: u64,
    pub max_total_bytes: u64,
    pub artifacts: Vec<WsBundleArtifact>,
}

#[derive(Debug, Args)]
pub struct BuildWorkspaceArgs {
    #[arg(long, default_value = "ci/checks.toml")]
    pub manifest: PathBuf,

    /// Optional Stage-0 `plan.json` (used to resolve commit SHA when `--commit`
    /// is omitted).
    #[arg(long)]
    pub plan: Option<PathBuf>,

    #[arg(long, env = "ANNEAL_CI_BARE_REPO")]
    pub repo: Option<PathBuf>,

    #[arg(long, default_value = "HEAD")]
    pub commit: String,

    /// Host checkout directory to stage into isolated read-only sub-sandboxes.
    #[arg(long, default_value = ".")]
    pub source_dir: PathBuf,

    /// Host writable scratch directory (defaults to a fresh isolated temporary
    /// directory).
    #[arg(long)]
    pub scratch_dir: Option<PathBuf>,

    /// Output directory for sub-sandbox archives and `ws-bundle-manifest.json`.
    #[arg(long, alias = "out", default_value = "ws-bundle-out")]
    pub out_dir: PathBuf,

    /// Optional build slot ID (defaults to `[stage1.ws_bundle]`).
    #[arg(long)]
    pub slot: Option<String>,

    /// Sandbox backend (`rootfs`, `nix`, `oci`, `native`).
    #[arg(long, default_value = "nix")]
    pub backend: String,

    /// Verified rootfs directory (auto-pulled from GHCR when omitted under
    /// `--backend rootfs`).
    #[arg(long)]
    pub rootfs_dir: Option<PathBuf>,

    /// Explicit path to `bwrap` binary.
    #[arg(long)]
    pub bwrap: Option<PathBuf>,

    /// OCI registry base URL for auto-pulling verified rootfs & data blobs.
    #[arg(long, env = "ANNEAL_CI_REGISTRY_URL")]
    pub registry: Option<String>,

    /// Optional bearer token for GHCR auto-pull.
    #[arg(long, env = "GITHUB_TOKEN")]
    pub token: Option<String>,

    /// Optional Sigstore root CA PEM override (defaults to embedded Sigstore
    /// Public Good).
    #[arg(long, env = "ANNEAL_CI_FULCIO_CA_CERT")]
    pub trust_root: Option<PathBuf>,

    /// Cache directory for auto-pulled verified rootfs & data blobs.
    #[arg(long)]
    pub env_cache_dir: Option<PathBuf>,

    /// Data blob host mounts in `blob_id=/host/path` form.
    #[arg(long = "blob-dir")]
    pub blob_dirs: Vec<String>,

    /// Optional output directory for Tier-3 cross-tree base cache archives and
    /// descriptors (`tier3-cache-<slot>.json`). Passed only in trusted
    /// workflows (`merge_group`/`push`).
    #[arg(long)]
    pub base_cache_out: Option<PathBuf>,

    /// Optional directory containing unprivileged PR `prepare-env` artifacts
    /// (`env-meta-*.json`, `blob-meta-*.json`, `*.tar.zst`,
    /// `env-config-*.json`). Strictly forbidden on trusted events
    /// (`merge_group`, `push`).
    #[arg(long)]
    pub ephemeral_env_dir: Option<PathBuf>,

    /// GitHub event name (`pull_request`, `merge_group`, `push`) used to
    /// fail closed if `--ephemeral-env-dir` is passed on a trusted event.
    #[arg(long, env = "GITHUB_EVENT_NAME")]
    pub event_name: Option<String>,

    /// Optional Unix timestamp override for offline Sigstore cache-claim
    /// verification (defaults to current wall-clock time).
    #[arg(long)]
    pub now_unix: Option<i64>,
}

pub fn run_build_workspace(args: &BuildWorkspaceArgs) -> Result<WsBundleManifest, CliError> {
    reject_ephemeral_on_trusted_event(
        args.ephemeral_env_dir.as_deref(),
        args.event_name.as_deref(),
    )?;
    let manifest_raw = fs::read_to_string(&args.manifest)
        .map_err(|source| CliError::Io { path: Some(args.manifest.clone()), source })?;
    let (manifest, dag) = ManifestV2::parse_and_validate(&manifest_raw)?;

    let ws_node: &WsBundleNode = match &args.slot {
        Some(slot_id) => manifest
            .build_slots
            .get(slot_id)
            .or_else(|| manifest.stage1.ws_bundle.as_ref().filter(|w| &w.id == slot_id))
            .ok_or_else(|| {
                CliError::Validation(format!("build slot `{slot_id}` not found in manifest"))
            })?,
        None => manifest.stage1.ws_bundle.as_ref().ok_or_else(|| {
            CliError::Validation("manifest does not declare `[stage1.ws_bundle]`".to_string())
        })?,
    };

    let plan_opt: Option<PlanDocument> = match &args.plan {
        Some(p) => Some(read_json(p)?),
        None => None,
    };
    let effective_commit = if args.commit == "HEAD"
        && let Some(plan) = &plan_opt
    {
        plan.commit_sha.as_str()
    } else {
        args.commit.as_str()
    };

    let (commit_sha, sub_sandbox_digests, env_digests, blob_digests) =
        resolve_workspace_digests(args, &manifest, &dag, plan_opt.as_ref(), effective_commit)?;

    let temp_scratch = if args.scratch_dir.is_none() {
        Some(tempfile::tempdir().map_err(|source| CliError::Io { path: None, source })?)
    } else {
        None
    };
    let scratch_root: &Path = match &args.scratch_dir {
        Some(p) => p.as_path(),
        None => {
            temp_scratch.as_ref().map(tempfile::TempDir::path).unwrap_or_else(|| Path::new("."))
        }
    };

    let backend_kind = parse_backend_kind(&args.backend)?;
    let backend = build_backend(backend_kind);
    let mut blob_map = parse_blob_dir_args(&args.blob_dirs)?;
    let mut effective_rootfs_dir = args.rootfs_dir.clone();

    let pull_ctx = PullContext {
        manifest: &manifest,
        registry: args.registry.as_deref(),
        token: args.token.as_deref(),
        trust_root_path: args.trust_root.as_deref(),
        env_cache_dir: args.env_cache_dir.as_deref(),
        ephemeral_env_dir: args.ephemeral_env_dir.as_deref(),
    };
    let cache_pull_enabled = backend_kind == BackendKind::RootfsBwrap || args.registry.is_some();
    let now_unix = args.now_unix.unwrap_or_else(current_unix_secs);

    if backend_kind == BackendKind::RootfsBwrap && effective_rootfs_dir.is_none() {
        let env_digest = env_digests.get(&ws_node.env).ok_or_else(|| {
            CliError::Validation(format!(
                "missing EnvDigest for ws_bundle env `{}` (pass `--rootfs-dir` or `--repo`)",
                ws_node.env
            ))
        })?;
        effective_rootfs_dir = Some(ensure_verified_rootfs(&pull_ctx, &ws_node.env, env_digest)?);

        for blob_id in &ws_node.data_blobs {
            if !blob_map.contains_key(blob_id)
                && let Some(bd) = blob_digests.get(blob_id)
            {
                let blob_dir = ensure_verified_data_blob(&pull_ctx, blob_id, bd)?;
                blob_map.insert(blob_id.clone(), blob_dir);
            }
        }
    }

    fs::create_dir_all(&args.out_dir)
        .map_err(|source| CliError::Io { path: Some(args.out_dir.clone()), source })?;
    if let Some(base_out) = &args.base_cache_out {
        fs::create_dir_all(base_out)
            .map_err(|source| CliError::Io { path: Some(base_out.clone()), source })?;
    }

    let mut artifacts = Vec::with_capacity(ws_node.sub_sandboxes.len());
    let mut total_bytes = 0u64;
    let max_total = ws_node.max_total_bytes.min(CAP_TOTAL_BUNDLE_BYTES);

    for sub in &ws_node.sub_sandboxes {
        // Strict Tier-2 input isolation: read_inputs == key_inputs.
        let _ = validate_subset_inputs(Some(&sub.key_inputs), sub.read_inputs.as_deref())?;

        let cache_key_digest = sub_sandbox_digests.get(&sub.id).cloned().ok_or_else(|| {
            CliError::Validation(format!("missing CacheKeyDigest for sub-sandbox `{}`", sub.id))
        })?;
        let effective_cap = effective_slot_cap(&sub.id, sub.max_artifact_bytes);
        let rel_archive = PathBuf::from(format!("{}.tar.zst", sub.id));
        let full_archive_path = args.out_dir.join(&rel_archive);

        // 1. Attempt verified Tier-2 exact-key cache hit (skips sub-sandbox
        // execution completely while still enforcing size ceilings and Sigstore
        // offline verification).
        if cache_pull_enabled {
            match try_pull_verified_tier2_cache(
                &pull_ctx,
                &sub.id,
                &cache_key_digest,
                &full_archive_path,
                effective_cap,
                now_unix,
            ) {
                Ok(Some((size_bytes, sha256))) => {
                    let next_total = total_bytes.saturating_add(size_bytes);
                    if next_total <= max_total {
                        total_bytes = next_total;
                        eprintln!(
                            "[build-workspace] tier2 cache hit for `{}` ({size_bytes} bytes, skipped build)",
                            sub.id
                        );
                        artifacts.push(WsBundleArtifact {
                            slot_id: sub.id.clone(),
                            cache_key_digest,
                            archive_path: rel_archive,
                            sha256,
                            size_bytes,
                            max_artifact_bytes: effective_cap,
                            compression: "zstd".to_string(),
                            read_inputs_eq_key_inputs: true,
                            omit_root_cargo_toml: sub.omit_root_cargo_toml,
                            disable_lean_elab: sub.disable_lean_elab,
                            from_cache: true,
                        });
                        continue;
                    }
                    let _ = fs::remove_file(&full_archive_path);
                    eprintln!(
                        "[build-workspace] tier2 cache for `{}` would exceed max_total_bytes ({next_total} > {max_total}); rebuilding",
                        sub.id
                    );
                }
                Ok(None) => {}
                Err(err) => {
                    let _ = fs::remove_file(&full_archive_path);
                    eprintln!(
                        "[build-workspace] tier2 cache rejected/unavailable for `{}` (falling back to build): {err}",
                        sub.id
                    );
                }
            }
        }

        // Private non-overlapping scratch and output directories per
        // sub-sandbox!
        let sub_scratch = scratch_root.join(format!("sub-{}", sub.id));
        let sub_out_host = args.out_dir.join(format!("stage-{}", sub.id));
        if sub_out_host.exists() {
            fs::remove_dir_all(&sub_out_host)
                .map_err(|source| CliError::Io { path: Some(sub_out_host.clone()), source })?;
        }
        fs::create_dir_all(&sub_out_host)
            .map_err(|source| CliError::Io { path: Some(sub_out_host.clone()), source })?;

        let out_mount =
            sub.output_dir.clone().unwrap_or_else(|| format!("/scratch/out-{}", sub.id));
        let mut cmd = if sub.command.is_empty() {
            vec!["/bin/true".to_string()]
        } else {
            sub.command.clone()
        };

        // 2. Attempt verified Tier-3 cross-tree base cache hydration (fail-open
        // to cold build on miss, verification rejection, or extraction error).
        let tier3_key_opt = if let Some(base_slot_id) = &sub.base_cache_slot {
            Some((
                base_slot_id.clone(),
                compute_tier3_base_cache_key(
                    &manifest,
                    ws_node,
                    sub,
                    base_slot_id,
                    &env_digests,
                    &blob_digests,
                )?,
            ))
        } else {
            None
        };
        let mut extra_ro_mounts: Vec<ReadOnlyMount> = Vec::new();
        if cache_pull_enabled
            && let Some((ref base_slot_id, ref tier3_key)) = tier3_key_opt
            && let Some(target_kind) =
                resolve_tier3_target_layout(&manifest, sub, &sub_scratch, scratch_root)
        {
            let restore_dir = target_kind.restore_host_dir();
            match try_pull_verified_tier3_base_cache(
                &pull_ctx,
                base_slot_id,
                tier3_key,
                restore_dir,
                now_unix,
            ) {
                Ok(Some(files_extracted)) => {
                    eprintln!(
                        "[build-workspace] tier3 base cache hit for `{}` (slot `{}`, {files_extracted} files)",
                        sub.id, base_slot_id
                    );
                    if let Tier3TargetLayout::OleanReadOnly(ref ro_dir) = target_kind {
                        let sandbox_ro = "/scratch/base-cache-ro".to_string();
                        extra_ro_mounts.push(ReadOnlyMount {
                            host_path: ro_dir.clone(),
                            sandbox_path: sandbox_ro.clone(),
                        });
                        if !cmd.iter().any(|a| a == "--base-cache-dir") {
                            cmd.push("--base-cache-dir".to_string());
                            cmd.push(sandbox_ro);
                        }
                    }
                }
                Ok(None) => {}
                Err(err) => {
                    let _ = fs::remove_dir_all(restore_dir);
                    eprintln!(
                        "[build-workspace] tier3 base cache rejected/unavailable for `{}` (slot `{}`): {err}",
                        sub.id, base_slot_id
                    );
                }
            }
        }

        let mut spec = SandboxSpec::new(&args.source_dir, &sub_scratch, cmd);
        spec.work_mount = manifest.sandbox.work_mount.clone();
        spec.scratch_mount = manifest.sandbox.scratch_mount.clone();
        spec.nextest_target_dir = manifest.sandbox.nextest_target_dir.clone();
        spec.rootfs_dir = effective_rootfs_dir.clone();
        spec.bwrap_path = args.bwrap.clone();
        spec.key_inputs = Some(sub.key_inputs.clone());
        spec.read_inputs = Some(sub.read_inputs.clone().unwrap_or_else(|| sub.key_inputs.clone()));
        spec.omit_root_cargo_toml = sub.omit_root_cargo_toml;
        spec.disable_lean_elab = sub.disable_lean_elab;
        spec.timeout = Duration::from_secs(manifest.sandbox.default_timeout_secs);
        spec.env_vars = sub.env_vars.clone();
        spec.env_vars.insert("ANNEAL_SUB_SANDBOX_OUT".to_string(), out_mount.clone());
        spec.extra_ro_mounts.extend(extra_ro_mounts);
        spec.extra_rw_mounts
            .push(ReadWriteMount { host_path: sub_out_host.clone(), sandbox_path: out_mount });

        for blob_id in &ws_node.data_blobs {
            if let Some(blob_node) = manifest.data_blobs.get(blob_id)
                && let Some(host_p) = blob_map.get(blob_id)
            {
                spec.data_blobs.push(ReadOnlyMount {
                    host_path: host_p.clone(),
                    sandbox_path: blob_node.mount_path.clone(),
                });
            }
        }

        eprintln!("[build-workspace] starting sub-sandbox `{}`...", sub.id);
        let res = backend.execute(&spec)?;
        if res.exit_code != 0 || res.timed_out {
            return Err(CliError::Validation(format!(
                "sub-sandbox `{}` failed (exit_code={}, timed_out={}): {}",
                sub.id, res.exit_code, res.timed_out, res.stderr
            )));
        }

        // Stream sub-sandbox private output directly into a zstd-compressed tar
        // archive
        // (avoids multi-GiB in-memory buffering and stdin/stdout pipe
        // deadlocks) and enforce caps.
        let (size_bytes, sha256) = pack_dir_to_tar_zst_file(&sub_out_host, &full_archive_path)?;
        // Remove intermediate staging directory inside `--out` so downstream
        // artifact uploads do not bundle an uncompressed duplicate copy.
        let _ = fs::remove_dir_all(&sub_out_host);
        eprintln!(
            "[build-workspace] finished sub-sandbox `{}` ({size_bytes} bytes, {}ms)",
            sub.id, res.duration_ms
        );
        if size_bytes > effective_cap {
            let _ = fs::remove_file(&full_archive_path);
            return Err(CliError::Validation(format!(
                "sub-sandbox `{}` artifact size ({size_bytes} bytes) exceeds cap ({effective_cap} bytes)",
                sub.id
            )));
        }

        total_bytes = total_bytes.saturating_add(size_bytes);
        if total_bytes > max_total {
            let _ = fs::remove_file(&full_archive_path);
            return Err(CliError::Validation(format!(
                "workspace bundle total size ({total_bytes} bytes) exceeds cap ({max_total} bytes)"
            )));
        }

        // 3. Export pruned Tier-3 cross-tree Rust build base cache when
        // requested in trusted workflows (`--base-cache-out`), strictly
        // skipping post-audit slots (e.g. `anneal-bundled-oleans-base-v1`).
        if let Some(base_out) = &args.base_cache_out
            && let Some((ref base_slot_id, ref tier3_key)) = tier3_key_opt
            && !is_post_audit_cache_slot(&manifest, base_slot_id)
            && let Some(Tier3TargetLayout::RustTarget { target_dir, prune_debug_executables }) =
                resolve_tier3_target_layout(&manifest, sub, &sub_scratch, scratch_root)
            && target_dir.is_dir()
        {
            export_rust_tier3_base_cache(
                base_out,
                base_slot_id,
                tier3_key,
                &target_dir,
                prune_debug_executables,
            )?;
        }

        artifacts.push(WsBundleArtifact {
            slot_id: sub.id.clone(),
            cache_key_digest,
            archive_path: rel_archive,
            sha256,
            size_bytes,
            max_artifact_bytes: effective_cap,
            compression: "zstd".to_string(),
            read_inputs_eq_key_inputs: true,
            omit_root_cargo_toml: sub.omit_root_cargo_toml,
            disable_lean_elab: sub.disable_lean_elab,
            from_cache: false,
        });
    }

    let bundle_manifest = WsBundleManifest {
        schema_version: manifest.schema_version,
        cas_epoch: manifest.cas_epoch,
        bundle_id: ws_node.id.clone(),
        commit_sha,
        total_bytes,
        max_total_bytes: max_total,
        artifacts,
    };

    let manifest_path = args.out_dir.join("ws-bundle-manifest.json");
    fs::write(&manifest_path, serde_json::to_string_pretty(&bundle_manifest)?)
        .map_err(|source| CliError::Io { path: Some(manifest_path), source })?;

    Ok(bundle_manifest)
}

fn effective_slot_cap(slot_id: &str, declared_max: u64) -> u64 {
    let spec_cap = match slot_id {
        "anneal-rustc-capture-v1" => CAP_RUSTC_CAPTURE_BYTES,
        "anneal-ws-nextest-archive-v1" => CAP_WS_NEXTEST_BYTES,
        "anneal-bundled-oleans-v1" => CAP_BUNDLED_OLEANS_BYTES,
        "anneal-diff" => CAP_ANNEAL_DIFF_BYTES,
        _ => declared_max,
    };
    declared_max.min(spec_cap)
}

enum Tier3TargetLayout {
    RustTarget { target_dir: PathBuf, prune_debug_executables: bool },
    OleanReadOnly(PathBuf),
}

impl Tier3TargetLayout {
    fn restore_host_dir(&self) -> &Path {
        match self {
            Self::RustTarget { target_dir, .. } => target_dir.as_path(),
            Self::OleanReadOnly(dir) => dir.as_path(),
        }
    }
}

fn resolve_tier3_target_layout(
    manifest: &ManifestV2,
    sub: &SubSandboxNode,
    sub_scratch: &Path,
    scratch_root: &Path,
) -> Option<Tier3TargetLayout> {
    match sub.id.as_str() {
        "anneal-ws-nextest-archive-v1" => {
            let scratch_prefix = manifest.sandbox.scratch_mount.trim_end_matches('/');
            let rel = manifest
                .sandbox
                .nextest_target_dir
                .strip_prefix(scratch_prefix)
                .map(|s| s.trim_start_matches('/'))
                .filter(|s| !s.is_empty())
                .unwrap_or("ws-nextest-extracted/target");
            Some(Tier3TargetLayout::RustTarget {
                target_dir: sub_scratch.join(rel),
                prune_debug_executables: true,
            })
        }
        "anneal-rustc-capture-v1" => Some(Tier3TargetLayout::RustTarget {
            target_dir: sub_scratch.join("target-rustc-capture"),
            prune_debug_executables: false,
        }),
        "anneal-bundled-oleans-v1" => Some(Tier3TargetLayout::OleanReadOnly(
            scratch_root.join(format!("tier3-ro-{}", sub.id)),
        )),
        _ => None,
    }
}

/// Pull and offline-verify a signed Tier-2 exact-key sub-sandbox cache
/// (`ksha256-...`) from GHCR, streaming its single `tar+zstd` layer directly to
/// `dest_archive` with byte-for-byte SHA-256 verification and size-cap
/// enforcement.
fn try_pull_verified_tier2_cache(
    ctx: &PullContext<'_>,
    slot_id: &str,
    cache_key_digest: &CacheKeyDigest,
    dest_archive: &Path,
    max_bytes: u64,
    now_unix: i64,
) -> Result<Option<(u64, String)>, CliError> {
    let (client, trust_root, policy) = build_pull_client_and_trust(ctx)?;
    let tag = CasTag::from(cache_key_digest);
    let Some(bundle_bytes) = client.get_sigstore_claim(&tag)? else {
        return Ok(None);
    };
    let bundle_str = String::from_utf8_lossy(&bundle_bytes);
    let verified = verify_bundle_json(&bundle_str, &trust_root, &policy, now_unix)?;
    let oci_manifest_digest = match verified.claim.payload {
        ClaimPayload::Cache {
            slot_id: ref claimed_slot,
            cache_key_digest: ref claimed_key,
            ref oci_manifest_digest,
            tier: CacheTier::Tier2Exact,
            read_inputs_eq_key_inputs: true,
        } if claimed_slot == slot_id && claimed_key == cache_key_digest => {
            oci_manifest_digest.clone()
        }
        other => {
            return Err(CliError::Validation(format!(
                "verified GHCR claim `{tag}` does not match Tier2Exact `{slot_id}` ({cache_key_digest}): {other:?}"
            )));
        }
    };
    let (size_bytes, sha256) = client.download_single_tar_zstd_layer_to_file(
        &oci_manifest_digest,
        dest_archive,
        max_bytes,
    )?;
    Ok(Some((size_bytes, sha256)))
}

/// Pull and offline-verify a signed Tier-3 cross-tree base cache
/// (`ksha256-...`) from GHCR, safely streaming extraction directly into
/// `dest_dir` via `OciClient::extract_rootfs_from_manifest`.
fn try_pull_verified_tier3_base_cache(
    ctx: &PullContext<'_>,
    base_slot_id: &str,
    cache_key_digest: &CacheKeyDigest,
    dest_dir: &Path,
    now_unix: i64,
) -> Result<Option<usize>, CliError> {
    let (client, trust_root, policy) = build_pull_client_and_trust(ctx)?;
    let tag = CasTag::from(cache_key_digest);
    let Some(bundle_bytes) = client.get_sigstore_claim(&tag)? else {
        return Ok(None);
    };
    let bundle_str = String::from_utf8_lossy(&bundle_bytes);
    let verified = verify_bundle_json(&bundle_str, &trust_root, &policy, now_unix)?;
    let oci_manifest_digest = match verified.claim.payload {
        ClaimPayload::Cache {
            slot_id: ref claimed_slot,
            cache_key_digest: ref claimed_key,
            ref oci_manifest_digest,
            tier: CacheTier::Tier3Base,
            read_inputs_eq_key_inputs: false,
        } if claimed_slot == base_slot_id && claimed_key == cache_key_digest => {
            oci_manifest_digest.clone()
        }
        other => {
            return Err(CliError::Validation(format!(
                "verified GHCR claim `{tag}` does not match Tier3Base `{base_slot_id}` ({cache_key_digest}): {other:?}"
            )));
        }
    };
    if dest_dir.exists() {
        fs::remove_dir_all(dest_dir)
            .map_err(|source| CliError::Io { path: Some(dest_dir.to_path_buf()), source })?;
    }
    let report = client.extract_rootfs_from_manifest(&oci_manifest_digest, dest_dir)?;
    Ok(Some(report.files_extracted))
}

/// Prune non-portable / oversized Cargo outputs from `target_dir` before
/// packing a Tier-3 cross-tree base cache archive.
///
/// Always removes `incremental/` directories and Cargo lock files. When
/// `prune_debug_executables` is true, also removes extensionless executable
/// binaries under `debug/` and `debug/deps/` (test/bin ELF binaries carrying
/// multi-GiB DWARF debuginfo) while preserving all `.rlib`, `.rmeta`, `.so`,
/// `.o`, `.d`, `build/`, and `.fingerprint/` outputs so third-party and
/// workspace library crates stay 100% warm.
pub(crate) fn prune_rust_target_for_tier3_cache(
    target_dir: &Path,
    prune_debug_executables: bool,
) -> Result<(), CliError> {
    for lock_name in [".cargo-lock", ".cargo-build-lock", ".cargo-artifact-lock"] {
        let p = target_dir.join(lock_name);
        if p.exists() {
            let _ = fs::remove_file(&p);
        }
    }
    for profile in ["debug", "release"] {
        let prof_dir = target_dir.join(profile);
        if !prof_dir.is_dir() {
            continue;
        }
        let inc = prof_dir.join("incremental");
        if inc.exists() {
            let _ = fs::remove_dir_all(&inc);
        }
        for lock_name in [".cargo-lock", ".cargo-build-lock", ".cargo-artifact-lock"] {
            let p = prof_dir.join(lock_name);
            if p.exists() {
                let _ = fs::remove_file(&p);
            }
        }
    }
    if prune_debug_executables {
        let debug_dir = target_dir.join("debug");
        for scan_dir in [debug_dir.join("deps"), debug_dir] {
            if !scan_dir.is_dir() {
                continue;
            }
            let Ok(rd) = fs::read_dir(&scan_dir) else {
                continue;
            };
            for entry in rd.flatten() {
                let path = entry.path();
                if path.extension().is_some() {
                    continue;
                }
                let Ok(meta) = fs::symlink_metadata(&path) else {
                    continue;
                };
                if !meta.file_type().is_file() {
                    continue;
                }
                #[cfg(unix)]
                let is_exec = {
                    use std::os::unix::fs::PermissionsExt as _;
                    (meta.permissions().mode() & 0o111) != 0
                };
                #[cfg(not(unix))]
                let is_exec = false;
                if is_exec {
                    let _ = fs::remove_file(&path);
                }
            }
        }
    }
    Ok(())
}

fn export_rust_tier3_base_cache(
    base_out: &Path,
    base_slot_id: &str,
    tier3_key: &CacheKeyDigest,
    target_dir: &Path,
    prune_debug_executables: bool,
) -> Result<(), CliError> {
    prune_rust_target_for_tier3_cache(target_dir, prune_debug_executables)?;
    let rel_archive = PathBuf::from(format!("tier3-{base_slot_id}.tar.zst"));
    let full_archive = base_out.join(&rel_archive);
    let (size_bytes, sha256) = pack_dir_to_tar_zst_file(target_dir, &full_archive)?;
    if size_bytes > CAP_TIER3_BASE_CACHE_BYTES {
        let _ = fs::remove_file(&full_archive);
        eprintln!(
            "[build-workspace] skipping tier3 base cache `{base_slot_id}`: packed size ({size_bytes} bytes) exceeds cap ({CAP_TIER3_BASE_CACHE_BYTES} bytes)"
        );
        return Ok(());
    }
    let desc = Tier3CacheDescriptor {
        slot_id: base_slot_id.to_string(),
        governing_check_id: String::new(),
        cache_key_digest: tier3_key.clone(),
        archive_path: rel_archive,
        sha256: Some(sha256),
    };
    let desc_path = base_out.join(format!("tier3-cache-{base_slot_id}.json"));
    fs::write(&desc_path, serde_json::to_string_pretty(&desc)?)
        .map_err(|source| CliError::Io { path: Some(desc_path), source })?;
    eprintln!("[build-workspace] exported tier3 base cache `{base_slot_id}` ({size_bytes} bytes)");
    Ok(())
}

pub(crate) fn parse_backend_kind(raw: &str) -> Result<BackendKind, CliError> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "rootfs" | "rootfs_bwrap" => Ok(BackendKind::RootfsBwrap),
        "nix" | "nix_bwrap" => Ok(BackendKind::NixBwrap),
        "oci" | "oci_container" | "docker" | "podman" => Ok(BackendKind::OciContainer),
        "native" | "native_tainted" => Ok(BackendKind::NativeTainted),
        "darwin" | "seatbelt" | "darwin_seatbelt" => Ok(BackendKind::DarwinSeatbelt),
        other => Err(CliError::Validation(format!(
            "unknown sandbox backend `{other}` (expected rootfs|nix|oci|native|darwin)"
        ))),
    }
}

pub(crate) fn parse_blob_dir_args(
    entries: &[String],
) -> Result<BTreeMap<String, PathBuf>, CliError> {
    let mut map = BTreeMap::new();
    for item in entries {
        let Some((id, path)) = item.split_once('=') else {
            return Err(CliError::Validation(format!(
                "invalid --blob-dir `{item}` (expected `<blob_id>=<host_path>`)"
            )));
        };
        map.insert(id.to_string(), PathBuf::from(path));
    }
    Ok(map)
}

/// Verify and unpack all artifacts listed in `ws-bundle-manifest.json` before
/// entering a
/// Stage-2 consumer sandbox (`O_NOFOLLOW` + `S_ISREG` + exact SHA-256).
pub(crate) fn verify_and_unpack_ws_bundle(
    manifest_path: &Path,
    dest_root: &Path,
) -> Result<WsBundleManifest, CliError> {
    let raw = fs::read_to_string(manifest_path)
        .map_err(|source| CliError::Io { path: Some(manifest_path.to_path_buf()), source })?;
    let ws: WsBundleManifest = serde_json::from_str(&raw)?;
    if ws.total_bytes > ws.max_total_bytes || ws.total_bytes > CAP_TOTAL_BUNDLE_BYTES {
        return Err(CliError::Validation(format!(
            "ws-bundle-manifest total_bytes {} exceeds ceiling",
            ws.total_bytes
        )));
    }
    let base_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
    let mut sum = 0u64;
    for art in &ws.artifacts {
        if art.size_bytes > art.max_artifact_bytes {
            return Err(CliError::Validation(format!(
                "ws-bundle artifact `{}` exceeds max_artifact_bytes",
                art.slot_id
            )));
        }
        sum = sum.saturating_add(art.size_bytes);
        let compression = if art.compression == "none" {
            ArchiveCompression::None
        } else {
            ArchiveCompression::Zstd
        };
        let resolved_archive = resolve_artifact_path(base_dir, &art.archive_path);
        let slot_dest = dest_root.join(&art.slot_id);
        anneal_ci_sandbox::unpack_verified_artifact(
            &resolved_archive,
            &art.sha256,
            compression,
            &slot_dest,
        )?;
    }
    if sum > ws.max_total_bytes {
        return Err(CliError::Validation(format!(
            "ws-bundle summed artifact sizes ({sum}) exceed max_total_bytes ({})",
            ws.max_total_bytes
        )));
    }
    Ok(ws)
}

/// Shared GHCR + Sigstore offline verification context for auto-pulling
/// verified rootfs & blobs (with optional run-local PR ephemeral fallback).
pub(crate) struct PullContext<'a> {
    pub manifest: &'a ManifestV2,
    pub registry: Option<&'a str>,
    pub token: Option<&'a str>,
    pub trust_root_path: Option<&'a Path>,
    pub env_cache_dir: Option<&'a Path>,
    pub ephemeral_env_dir: Option<&'a Path>,
}

/// Reject `--ephemeral-env-dir` on trusted events (`merge_group`, `push`).
pub(crate) fn reject_ephemeral_on_trusted_event(
    ephemeral_env_dir: Option<&Path>,
    event_name: Option<&str>,
) -> Result<(), CliError> {
    if ephemeral_env_dir.is_none() {
        return Ok(());
    }
    if let Some(ev) = event_name.map(str::trim)
        && matches!(ev, "merge_group" | "push")
    {
        return Err(CliError::Validation(format!(
            "refusing `--ephemeral-env-dir` on trusted event `{ev}` (trusted runs must consume verified GHCR images/blobs)"
        )));
    }
    Ok(())
}

/// Resolve a relative file inside `base_dir`, rejecting absolute paths,
/// parent-dir traversal (`..`), and symlinks at every path component.
fn resolve_safe_ephemeral_path(base_dir: &Path, rel: &Path) -> Result<PathBuf, CliError> {
    if rel.as_os_str().is_empty() || rel.is_absolute() {
        return Err(CliError::Validation(format!(
            "ephemeral artifact path `{}` must be relative",
            rel.display()
        )));
    }
    let mut cur = base_dir.to_path_buf();
    for comp in rel.components() {
        match comp {
            Component::Normal(part) => {
                cur.push(part);
                let meta = fs::symlink_metadata(&cur)
                    .map_err(|source| CliError::Io { path: Some(cur.clone()), source })?;
                if meta.file_type().is_symlink() {
                    return Err(CliError::Validation(format!(
                        "refusing symlinked ephemeral artifact path `{}`",
                        cur.display()
                    )));
                }
            }
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(CliError::Validation(format!(
                    "ephemeral artifact path `{}` escapes artifact directory",
                    rel.display()
                )));
            }
        }
    }
    Ok(cur)
}

fn try_hydrate_ephemeral_rootfs(
    eph_dir: &Path,
    env_id: &str,
    env_digest: &EnvDigest,
    rootfs_dir: &Path,
    marker: &Path,
) -> Result<Option<PathBuf>, CliError> {
    let meta_rel = PathBuf::from(format!("env-meta-{env_id}.json"));
    let meta_candidate = eph_dir.join(&meta_rel);
    match fs::symlink_metadata(&meta_candidate) {
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(source) => {
            return Err(CliError::Io { path: Some(meta_candidate), source });
        }
        Ok(_) => {}
    }
    let meta_path = resolve_safe_ephemeral_path(eph_dir, &meta_rel)?;
    let meta: EnvMetaDocument = read_json(&meta_path)?;
    if meta.env_id != env_id || &meta.env_digest != env_digest {
        return Err(CliError::Validation(format!(
            "ephemeral env metadata `{}` mismatch: expected `{env_id}` ({env_digest}), got `{}` ({})",
            meta_path.display(),
            meta.env_id,
            meta.env_digest
        )));
    }
    let archive_path = resolve_safe_ephemeral_path(eph_dir, &meta.artifact_path)?;
    if rootfs_dir.exists() {
        fs::remove_dir_all(rootfs_dir)
            .map_err(|source| CliError::Io { path: Some(rootfs_dir.to_path_buf()), source })?;
    }
    unpack_verified_artifact(&archive_path, &meta.sha256, ArchiveCompression::Zstd, rootfs_dir)?;
    if let Some(cfg_rel) = &meta.oci_config_path {
        let cfg_path = resolve_safe_ephemeral_path(eph_dir, cfg_rel)?;
        let cfg_bytes =
            fs::read(&cfg_path).map_err(|source| CliError::Io { path: Some(cfg_path), source })?;
        let oci_env = parse_oci_config_env(&cfg_bytes)?;
        write_oci_env_for_rootfs(rootfs_dir, &oci_env)?;
    }
    fs::write(marker, format!("ephemeral:{}\n", meta.sha256))
        .map_err(|source| CliError::Io { path: Some(marker.to_path_buf()), source })?;
    eprintln!("[ephemeral-env] hydrated env `{env_id}` ({env_digest}) from local PR artifact");
    Ok(Some(rootfs_dir.to_path_buf()))
}

fn try_hydrate_ephemeral_data_blob(
    eph_dir: &Path,
    blob_id: &str,
    blob_digest: &DataBlobDigest,
    data_dir: &Path,
    marker: &Path,
) -> Result<Option<PathBuf>, CliError> {
    let meta_rel = PathBuf::from(format!("blob-meta-{blob_id}.json"));
    let meta_candidate = eph_dir.join(&meta_rel);
    match fs::symlink_metadata(&meta_candidate) {
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(source) => {
            return Err(CliError::Io { path: Some(meta_candidate), source });
        }
        Ok(_) => {}
    }
    let meta_path = resolve_safe_ephemeral_path(eph_dir, &meta_rel)?;
    let meta: BlobMetaDocument = read_json(&meta_path)?;
    if meta.blob_id != blob_id || &meta.blob_digest != blob_digest {
        return Err(CliError::Validation(format!(
            "ephemeral data blob metadata `{}` mismatch: expected `{blob_id}` ({blob_digest}), got `{}` ({})",
            meta_path.display(),
            meta.blob_id,
            meta.blob_digest
        )));
    }
    let archive_path = resolve_safe_ephemeral_path(eph_dir, &meta.artifact_path)?;
    if data_dir.exists() {
        fs::remove_dir_all(data_dir)
            .map_err(|source| CliError::Io { path: Some(data_dir.to_path_buf()), source })?;
    }
    unpack_verified_artifact(&archive_path, &meta.sha256, ArchiveCompression::Zstd, data_dir)?;
    fs::write(marker, format!("ephemeral:{}\n", meta.sha256))
        .map_err(|source| CliError::Io { path: Some(marker.to_path_buf()), source })?;
    eprintln!(
        "[ephemeral-env] hydrated data_blob `{blob_id}` ({blob_digest}) from local PR artifact"
    );
    Ok(Some(data_dir.to_path_buf()))
}

fn build_pull_client_and_trust(
    ctx: &PullContext<'_>,
) -> Result<(OciClient, TrustRoot, VerificationPolicy), CliError> {
    let eff_token = resolve_github_token(ctx.token);
    let reg_cfg = match resolve_registry_url(ctx.registry) {
        Some(url) => RegistryConfig::with_base_url(
            url,
            format!("{}/ci-cas", ctx.manifest.repo.slug),
            eff_token,
        ),
        None => RegistryConfig::for_repo_slug(&ctx.manifest.repo.slug, eff_token),
    };
    let client = OciClient::new(reg_cfg);
    let trust_root = match ctx.trust_root_path {
        Some(p) => {
            let pem = fs::read_to_string(p)
                .map_err(|source| CliError::Io { path: Some(p.to_path_buf()), source })?;
            TrustRoot::from_pem(&pem)?
        }
        None => TrustRoot::sigstore_public_good(),
    };
    let policy = VerificationPolicy::from_manifest(ctx.manifest);
    Ok((client, trust_root, policy))
}

fn resolve_env_cache_dir(explicit: Option<&Path>) -> PathBuf {
    if let Some(p) = explicit {
        return p.to_path_buf();
    }
    let base = std::env::var_os("RUNNER_TEMP")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    base.join("anneal-ci-env-cache")
}

/// Pull `isha256-<env_digest>` from GHCR, verify its Sigstore bundle offline
/// against `TrustRoot`
/// and `VerificationPolicy`, and extract the verified `oci_manifest_digest`
/// rootfs.
pub(crate) fn ensure_verified_rootfs(
    ctx: &PullContext<'_>,
    env_id: &str,
    env_digest: &EnvDigest,
) -> Result<PathBuf, CliError> {
    let cache_root = resolve_env_cache_dir(ctx.env_cache_dir);
    let env_dir = cache_root.join("envs").join(env_digest.as_str());
    let rootfs_dir = env_dir.join("rootfs");
    let marker = env_dir.join(".verified");
    if marker.is_file() && rootfs_dir.is_dir() {
        return Ok(rootfs_dir);
    }

    if let Some(eph_dir) = ctx.ephemeral_env_dir
        && let Some(dir) =
            try_hydrate_ephemeral_rootfs(eph_dir, env_id, env_digest, &rootfs_dir, &marker)?
    {
        return Ok(dir);
    }

    let (client, trust_root, policy) = build_pull_client_and_trust(ctx)?;
    let now_unix = current_unix_secs();
    let tag = CasTag::from(env_digest);
    let bundle_bytes = client.get_sigstore_claim(&tag)?.ok_or_else(|| {
        CliError::Validation(format!(
            "missing signed image claim `{tag}` in GHCR for env `{env_id}`"
        ))
    })?;
    let bundle_str = String::from_utf8_lossy(&bundle_bytes);
    let verified = verify_bundle_json(&bundle_str, &trust_root, &policy, now_unix)?;
    let oci_manifest_digest = match verified.claim.payload {
        ClaimPayload::Image {
            env_id: ref claimed_env,
            env_digest: ref claimed_digest,
            ref oci_manifest_digest,
            ..
        } if claimed_env == env_id && claimed_digest == env_digest => oci_manifest_digest.clone(),
        other => {
            return Err(CliError::Validation(format!(
                "verified GHCR claim `{tag}` does not match Image `{env_id}` ({env_digest}): {other:?}"
            )));
        }
    };

    if rootfs_dir.exists() {
        fs::remove_dir_all(&rootfs_dir)
            .map_err(|source| CliError::Io { path: Some(rootfs_dir.clone()), source })?;
    }
    client.extract_rootfs_from_manifest(&oci_manifest_digest, &rootfs_dir)?;
    fs::write(&marker, format!("{oci_manifest_digest}\n"))
        .map_err(|source| CliError::Io { path: Some(marker), source })?;
    Ok(rootfs_dir)
}

/// Pull `dsha256-<blob_digest>` from GHCR, verify its Sigstore bundle offline
/// against `TrustRoot`
/// and `VerificationPolicy`, and extract the verified `oci_manifest_digest`
/// data blob.
pub(crate) fn ensure_verified_data_blob(
    ctx: &PullContext<'_>,
    blob_id: &str,
    blob_digest: &DataBlobDigest,
) -> Result<PathBuf, CliError> {
    let cache_root = resolve_env_cache_dir(ctx.env_cache_dir);
    let blob_dir = cache_root.join("blobs").join(blob_digest.as_str());
    let data_dir = blob_dir.join("data");
    let marker = blob_dir.join(".verified");
    if marker.is_file() && data_dir.is_dir() {
        return Ok(data_dir);
    }

    if let Some(eph_dir) = ctx.ephemeral_env_dir
        && let Some(dir) =
            try_hydrate_ephemeral_data_blob(eph_dir, blob_id, blob_digest, &data_dir, &marker)?
    {
        return Ok(dir);
    }

    let (client, trust_root, policy) = build_pull_client_and_trust(ctx)?;
    let now_unix = current_unix_secs();
    let tag = CasTag::from(blob_digest);
    let bundle_bytes = client.get_sigstore_claim(&tag)?.ok_or_else(|| {
        CliError::Validation(format!(
            "missing signed data blob claim `{tag}` in GHCR for blob `{blob_id}`"
        ))
    })?;
    let bundle_str = String::from_utf8_lossy(&bundle_bytes);
    let verified = verify_bundle_json(&bundle_str, &trust_root, &policy, now_unix)?;
    let oci_manifest_digest = match verified.claim.payload {
        ClaimPayload::DataBlob {
            blob_id: ref claimed_blob,
            blob_digest: ref claimed_digest,
            ref oci_manifest_digest,
            ..
        } if claimed_blob == blob_id && claimed_digest == blob_digest => {
            oci_manifest_digest.clone()
        }
        other => {
            return Err(CliError::Validation(format!(
                "verified GHCR claim `{tag}` does not match DataBlob `{blob_id}` ({blob_digest}): {other:?}"
            )));
        }
    };

    if data_dir.exists() {
        fs::remove_dir_all(&data_dir)
            .map_err(|source| CliError::Io { path: Some(data_dir.clone()), source })?;
    }
    client.extract_rootfs_from_manifest(&oci_manifest_digest, &data_dir)?;
    fs::write(&marker, format!("{oci_manifest_digest}\n"))
        .map_err(|source| CliError::Io { path: Some(marker), source })?;
    Ok(data_dir)
}

type WorkspaceDigests = (
    String,
    BTreeMap<String, CacheKeyDigest>,
    BTreeMap<String, EnvDigest>,
    BTreeMap<String, DataBlobDigest>,
);

fn resolve_workspace_digests(
    args: &BuildWorkspaceArgs,
    manifest: &ManifestV2,
    dag: &anneal_ci_model::ValidatedDag,
    plan_opt: Option<&PlanDocument>,
    effective_commit: &str,
) -> Result<WorkspaceDigests, CliError> {
    let repo_opt: Option<BareRepo> =
        if let Ok(repo) = resolve_bare_repo(args.repo.as_deref(), false) {
            Some(repo)
        } else {
            let dot_git = args.source_dir.join(".git");
            if dot_git.exists() { Some(BareRepo::open_git_dir(&dot_git)?) } else { None }
        };

    if let Some(repo) = repo_opt {
        if let Ok(commit_sha) = repo.rev_parse(effective_commit) {
            repo.scan_forbidden_overrides(&commit_sha)?;
            let entries = repo.list_tree_entries(&commit_sha)?;
            let computed = compute_dag_digests(manifest, dag, &entries)?;
            return Ok((
                commit_sha,
                computed.sub_sandbox_digests,
                computed.env_digests,
                computed.blob_digests,
            ));
        }
        if let Some(plan) = plan_opt
            && !plan.stage1_sub_sandbox_digests.is_empty()
        {
            if let Ok(head_sha) = repo.rev_parse("HEAD") {
                repo.scan_forbidden_overrides(&head_sha)?;
            } else {
                scan_source_dir_forbidden_overrides(&args.source_dir)?;
            }
            let (env_digests, blob_digests) = extract_plan_env_and_blob_digests(plan);
            return Ok((
                plan.commit_sha.clone(),
                plan.stage1_sub_sandbox_digests.clone(),
                env_digests,
                blob_digests,
            ));
        }
        let _ = repo.rev_parse(effective_commit)?;
    }

    if let Some(plan) = plan_opt
        && !plan.stage1_sub_sandbox_digests.is_empty()
    {
        scan_source_dir_forbidden_overrides(&args.source_dir)?;
        let (env_digests, blob_digests) = extract_plan_env_and_blob_digests(plan);
        return Ok((
            plan.commit_sha.clone(),
            plan.stage1_sub_sandbox_digests.clone(),
            env_digests,
            blob_digests,
        ));
    }

    Err(CliError::Validation(
        "build-workspace requires `--repo`, `<source_dir>/.git`, or `--plan` with `stage1_sub_sandbox_digests`"
            .to_string(),
    ))
}

fn extract_plan_env_and_blob_digests(
    plan: &PlanDocument,
) -> (BTreeMap<String, EnvDigest>, BTreeMap<String, DataBlobDigest>) {
    let mut envs = BTreeMap::new();
    let mut blobs = BTreeMap::new();
    for check in &plan.required_checks {
        envs.entry(check.env_id.clone()).or_insert_with(|| check.env_digest.clone());
        for (bid, bd) in &check.data_blobs {
            blobs.entry(bid.clone()).or_insert_with(|| bd.clone());
        }
    }
    (envs, blobs)
}

fn scan_source_dir_forbidden_overrides(source_dir: &Path) -> Result<(), CliError> {
    let mut entries: Vec<TreeEntry> = Vec::new();
    let mut symlink_targets: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut stack = vec![source_dir.to_path_buf()];
    let mut idx = 0usize;

    while let Some(dir) = stack.pop() {
        let rd = match fs::read_dir(&dir) {
            Ok(rd) => rd,
            Err(source) => {
                return Err(CliError::Io { path: Some(dir), source });
            }
        };
        for item_res in rd {
            let item =
                item_res.map_err(|source| CliError::Io { path: Some(dir.clone()), source })?;
            let path = item.path();
            if path.file_name().is_some_and(|n| n == ".git") {
                continue;
            }
            let rel = path
                .strip_prefix(source_dir)
                .map_err(|e| CliError::Validation(format!("path strip error: {e}")))?
                .to_string_lossy()
                .replace('\\', "/");
            let meta = fs::symlink_metadata(&path)
                .map_err(|source| CliError::Io { path: Some(path.clone()), source })?;
            if meta.file_type().is_symlink() {
                let target = fs::read_link(&path)
                    .map_err(|source| CliError::Io { path: Some(path.clone()), source })?;
                let oid = format!("{idx:040x}");
                idx += 1;
                symlink_targets
                    .insert(oid.clone(), target.to_string_lossy().into_owned().into_bytes());
                entries.push(TreeEntry {
                    mode: "120000".to_string(),
                    obj_type: "blob".to_string(),
                    oid,
                    path: rel,
                });
            } else if meta.is_dir() {
                stack.push(path);
            } else {
                let oid = format!("{idx:040x}");
                idx += 1;
                entries.push(TreeEntry {
                    mode: "100644".to_string(),
                    obj_type: "blob".to_string(),
                    oid,
                    path: rel,
                });
            }
        }
    }

    let violations = scan_tree_entries(&entries, |oid| {
        Ok(symlink_targets.get(oid).cloned().unwrap_or_default())
    })?;
    if !violations.is_empty() {
        return Err(CliError::GitBare(anneal_ci_git_bare::GitBareError::ForbiddenOverrides {
            rev: source_dir.display().to_string(),
            count: violations.len(),
            violations,
        }));
    }
    Ok(())
}
