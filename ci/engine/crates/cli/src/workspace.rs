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

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use anneal_ci_cas_ghcr::{ArchiveCompression, CasTag, OciClient, RegistryConfig};
use anneal_ci_git_bare::{BareRepo, TreeEntry, scan_tree_entries};
use anneal_ci_model::{
    CacheKeyDigest, ClaimPayload, DataBlobDigest, EnvDigest, ManifestV2, PlanDocument, WsBundleNode,
};
use anneal_ci_sandbox::{
    BackendKind, ReadOnlyMount, ReadWriteMount, SandboxSpec, build_backend, validate_subset_inputs,
};
use anneal_ci_sigstore::{TrustRoot, VerificationPolicy, verify_bundle_json};
use clap::Args;
use serde::{Deserialize, Serialize};

use crate::CliError;
use crate::dag::compute_dag_digests;
use crate::plan::{
    current_unix_secs, resolve_bare_repo, resolve_github_token, resolve_registry_url,
};
use crate::prepare::pack_dir_to_tar_zst_file;
use crate::publish::{read_json, resolve_artifact_path};

/// Default hard single-file / bundle caps from `spec/SPEC.md` §3.3.
pub const CAP_RUSTC_CAPTURE_BYTES: u64 = 512 * 1024 * 1024;
pub const CAP_WS_NEXTEST_BYTES: u64 = 2 * 1024 * 1024 * 1024;
pub const CAP_BUNDLED_OLEANS_BYTES: u64 = 1024 * 1024 * 1024;
pub const CAP_ANNEAL_DIFF_BYTES: u64 = 256 * 1024 * 1024;
pub const CAP_TOTAL_BUNDLE_BYTES: u64 = 4 * 1024 * 1024 * 1024;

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
}

pub fn run_build_workspace(args: &BuildWorkspaceArgs) -> Result<WsBundleManifest, CliError> {
    let manifest_raw = fs::read_to_string(&args.manifest).map_err(|source| CliError::Io {
        path: Some(args.manifest.clone()),
        source,
    })?;
    let (manifest, dag) = ManifestV2::parse_and_validate(&manifest_raw)?;

    let ws_node: &WsBundleNode = match &args.slot {
        Some(slot_id) => manifest
            .build_slots
            .get(slot_id)
            .or_else(|| {
                manifest
                    .stage1
                    .ws_bundle
                    .as_ref()
                    .filter(|w| &w.id == slot_id)
            })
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
        None => temp_scratch
            .as_ref()
            .map(tempfile::TempDir::path)
            .unwrap_or_else(|| Path::new(".")),
    };

    let backend_kind = parse_backend_kind(&args.backend)?;
    let backend = build_backend(backend_kind);
    let mut blob_map = parse_blob_dir_args(&args.blob_dirs)?;
    let mut effective_rootfs_dir = args.rootfs_dir.clone();

    if backend_kind == BackendKind::RootfsBwrap && effective_rootfs_dir.is_none() {
        let pull_ctx = PullContext {
            manifest: &manifest,
            registry: args.registry.as_deref(),
            token: args.token.as_deref(),
            trust_root_path: args.trust_root.as_deref(),
            env_cache_dir: args.env_cache_dir.as_deref(),
        };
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

    fs::create_dir_all(&args.out_dir).map_err(|source| CliError::Io {
        path: Some(args.out_dir.clone()),
        source,
    })?;

    let mut artifacts = Vec::with_capacity(ws_node.sub_sandboxes.len());
    let mut total_bytes = 0u64;
    let max_total = ws_node.max_total_bytes.min(CAP_TOTAL_BUNDLE_BYTES);

    for sub in &ws_node.sub_sandboxes {
        // Strict Tier-2 input isolation: read_inputs == key_inputs.
        let _ = validate_subset_inputs(Some(&sub.key_inputs), sub.read_inputs.as_deref())?;

        let cache_key_digest = sub_sandbox_digests
            .get(&sub.id)
            .cloned()
            .ok_or_else(|| {
                CliError::Validation(format!("missing CacheKeyDigest for sub-sandbox `{}`", sub.id))
            })?;

        // Private non-overlapping scratch and output directories per
        // sub-sandbox!
        let sub_scratch = scratch_root.join(format!("sub-{}", sub.id));
        let sub_out_host = args.out_dir.join(format!("stage-{}", sub.id));
        if sub_out_host.exists() {
            fs::remove_dir_all(&sub_out_host).map_err(|source| CliError::Io {
                path: Some(sub_out_host.clone()),
                source,
            })?;
        }
        fs::create_dir_all(&sub_out_host).map_err(|source| CliError::Io {
            path: Some(sub_out_host.clone()),
            source,
        })?;

        let out_mount = sub
            .output_dir
            .clone()
            .unwrap_or_else(|| format!("/scratch/out-{}", sub.id));
        let cmd = if sub.command.is_empty() {
            vec!["/bin/true".to_string()]
        } else {
            sub.command.clone()
        };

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
        spec.env_vars
            .insert("ANNEAL_SUB_SANDBOX_OUT".to_string(), out_mount.clone());
        spec.extra_rw_mounts.push(ReadWriteMount {
            host_path: sub_out_host.clone(),
            sandbox_path: out_mount,
        });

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
        let rel_archive = PathBuf::from(format!("{}.tar.zst", sub.id));
        let full_archive_path = args.out_dir.join(&rel_archive);
        let (size_bytes, sha256) = pack_dir_to_tar_zst_file(&sub_out_host, &full_archive_path)?;
        eprintln!(
            "[build-workspace] finished sub-sandbox `{}` ({size_bytes} bytes, {}ms)",
            sub.id, res.duration_ms
        );
        let effective_cap = effective_slot_cap(&sub.id, sub.max_artifact_bytes);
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
    fs::write(&manifest_path, serde_json::to_string_pretty(&bundle_manifest)?).map_err(
        |source| CliError::Io {
            path: Some(manifest_path),
            source,
        },
    )?;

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

pub(crate) fn parse_blob_dir_args(entries: &[String]) -> Result<BTreeMap<String, PathBuf>, CliError> {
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
    let raw = fs::read_to_string(manifest_path).map_err(|source| CliError::Io {
        path: Some(manifest_path.to_path_buf()),
        source,
    })?;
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
/// verified rootfs & blobs.
pub(crate) struct PullContext<'a> {
    pub manifest: &'a ManifestV2,
    pub registry: Option<&'a str>,
    pub token: Option<&'a str>,
    pub trust_root_path: Option<&'a Path>,
    pub env_cache_dir: Option<&'a Path>,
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
            let pem = fs::read_to_string(p).map_err(|source| CliError::Io {
                path: Some(p.to_path_buf()),
                source,
            })?;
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
        fs::remove_dir_all(&rootfs_dir).map_err(|source| CliError::Io {
            path: Some(rootfs_dir.clone()),
            source,
        })?;
    }
    client.extract_rootfs_from_manifest(&oci_manifest_digest, &rootfs_dir)?;
    fs::write(&marker, format!("{oci_manifest_digest}\n")).map_err(|source| CliError::Io {
        path: Some(marker),
        source,
    })?;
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
        fs::remove_dir_all(&data_dir).map_err(|source| CliError::Io {
            path: Some(data_dir.clone()),
            source,
        })?;
    }
    client.extract_rootfs_from_manifest(&oci_manifest_digest, &data_dir)?;
    fs::write(&marker, format!("{oci_manifest_digest}\n")).map_err(|source| CliError::Io {
        path: Some(marker),
        source,
    })?;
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
    let repo_opt: Option<BareRepo> = if let Ok(repo) = resolve_bare_repo(args.repo.as_deref(), false) {
        Some(repo)
    } else {
        let dot_git = args.source_dir.join(".git");
        if dot_git.exists() {
            Some(BareRepo::open_git_dir(&dot_git)?)
        } else {
            None
        }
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
        envs.entry(check.env_id.clone())
            .or_insert_with(|| check.env_digest.clone());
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
                return Err(CliError::Io {
                    path: Some(dir),
                    source,
                });
            }
        };
        for item_res in rd {
            let item = item_res.map_err(|source| CliError::Io {
                path: Some(dir.clone()),
                source,
            })?;
            let path = item.path();
            if path.file_name().is_some_and(|n| n == ".git") {
                continue;
            }
            let rel = path
                .strip_prefix(source_dir)
                .map_err(|e| CliError::Validation(format!("path strip error: {e}")))?
                .to_string_lossy()
                .replace('\\', "/");
            let meta = fs::symlink_metadata(&path).map_err(|source| CliError::Io {
                path: Some(path.clone()),
                source,
            })?;
            if meta.file_type().is_symlink() {
                let target = fs::read_link(&path).map_err(|source| CliError::Io {
                    path: Some(path.clone()),
                    source,
                })?;
                let oid = format!("{idx:040x}");
                idx += 1;
                symlink_targets.insert(oid.clone(), target.to_string_lossy().into_owned().into_bytes());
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
        return Err(CliError::GitBare(
            anneal_ci_git_bare::GitBareError::ForbiddenOverrides {
                rev: source_dir.display().to_string(),
                count: violations.len(),
                violations,
            },
        ));
    }
    Ok(())
}
