// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-ci prepare-env <env_id>` and `anneal-ci prepare-blob <blob_id>`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{BufReader, Read as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use anneal_ci_cargo_audit::require_inert_cargo_home;
use anneal_ci_cas_ghcr::sha256_digest_prefixed;
use anneal_ci_git_bare::{BareRepo, HARDENED_GIT_ARGS};
use anneal_ci_model::{
    DataBlobDigest, EnvDigest, EnvNode, ManifestV2, PlanDocument, TargetArch, ValidatedDag,
    hex_encode, is_lower_hex,
};
use clap::Args;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

use crate::CliError;
use crate::dag::compute_dag_digests;
use crate::plan::{resolve_bare_repo, resolve_github_token};
use crate::publish::read_json;

/// Metadata emitted by `anneal-ci prepare-env <env_id>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnvMetaDocument {
    pub env_id: String,
    pub env_digest: EnvDigest,
    pub arch: TargetArch,
    pub oci_manifest_digest: String,
    pub artifact_path: PathBuf,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub oci_config_path: Option<PathBuf>,
    pub sha256: String,
}

/// Metadata emitted by `anneal-ci prepare-blob <blob_id>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlobMetaDocument {
    pub blob_id: String,
    pub blob_digest: DataBlobDigest,
    pub mount_path: String,
    pub arch: TargetArch,
    pub oci_manifest_digest: String,
    pub artifact_path: PathBuf,
    pub sha256: String,
}

#[derive(Debug, Args)]
pub struct PrepareEnvArgs {
    /// Environment identifier declared under `[envs.<env_id>]` (omit with
    /// `--plan` to prepare all).
    pub env_id: Option<String>,

    #[arg(long, default_value = "ci/checks.toml")]
    pub manifest: PathBuf,

    /// Optional Stage-0 `plan.json` (selects environments & commit SHA when
    /// `env_id` is omitted).
    #[arg(long)]
    pub plan: Option<PathBuf>,

    #[arg(long, env = "ANNEAL_CI_BARE_REPO")]
    pub repo: Option<PathBuf>,

    #[arg(long, default_value = "HEAD")]
    pub commit: String,

    /// Optional pre-built `.tar.zst` rootfs archive to verify and register.
    #[arg(long)]
    pub prebuilt_archive: Option<PathBuf>,

    /// Source repository checkout directory (for `--build-docker`,
    /// `--include-blobs`, and `.git` auto-discovery).
    #[arg(long)]
    pub source_dir: Option<PathBuf>,

    /// Build missing environments via `docker build` + `docker export | zstd`
    /// and capture OCI `config.Env`.
    #[arg(long)]
    pub build_docker: bool,

    /// Optional target architecture filter (`x86_64` or `aarch64`).
    #[arg(long)]
    pub arch: Option<String>,

    /// Also build and register missing data blobs (`vendor-crates`, `zerocopy`,
    /// `starnix`) into `--out-dir`.
    #[arg(long)]
    pub include_blobs: bool,

    /// Output directory for `env-meta-<env_id>.json` and built archive.
    #[arg(long, alias = "out", default_value = "out-envs")]
    pub out_dir: PathBuf,
}

#[derive(Debug, Args)]
pub struct PrepareBlobArgs {
    /// Data blob identifier declared under `[data_blobs.<blob_id>]`.
    pub blob_id: String,

    #[arg(long, default_value = "ci/checks.toml")]
    pub manifest: PathBuf,

    /// Optional Stage-0 `plan.json` providing commit SHA.
    #[arg(long)]
    pub plan: Option<PathBuf>,

    #[arg(long, env = "ANNEAL_CI_BARE_REPO")]
    pub repo: Option<PathBuf>,

    #[arg(long, default_value = "HEAD")]
    pub commit: String,

    /// Source directory to pack into the read-only data blob archive (audited
    /// inert for `vendor-crates`),
    /// or repository checkout directory when `--build` is set.
    #[arg(long)]
    pub source_dir: Option<PathBuf>,

    /// Build the data blob archive directly (`vendor-crates`, `zerocopy`,
    /// `starnix`) from `--source-dir`.
    #[arg(long)]
    pub build: bool,

    /// Output directory for `blob-meta-<blob_id>.json` and packed archive.
    #[arg(long, alias = "out", default_value = "out-blobs")]
    pub out_dir: PathBuf,
}

pub fn run_prepare_env(args: &PrepareEnvArgs) -> Result<EnvMetaDocument, CliError> {
    let mut results = run_prepare_env_batch(args)?;
    results.drain(..1).next().ok_or_else(|| {
        CliError::Validation("no environment prepared (empty plan or missing env_id)".to_string())
    })
}

pub fn run_prepare_env_batch(args: &PrepareEnvArgs) -> Result<Vec<EnvMetaDocument>, CliError> {
    let manifest_raw = fs::read_to_string(&args.manifest).map_err(|source| CliError::Io {
        path: Some(args.manifest.clone()),
        source,
    })?;
    let (manifest, dag) = ManifestV2::parse_and_validate(&manifest_raw)?;

    let plan_opt: Option<PlanDocument> = match &args.plan {
        Some(p) => Some(read_json(p)?),
        None => None,
    };

    let arch_filter = match &args.arch {
        Some(raw) => Some(parse_target_arch(raw)?),
        None => None,
    };

    let mut raw_env_ids: Vec<String> = if let Some(id) = &args.env_id {
        vec![id.clone()]
    } else if let Some(plan) = &plan_opt {
        if args.build_docker {
            if !plan.needs_envs && plan.missing_envs.is_empty() {
                Vec::new()
            } else if !plan.missing_envs.is_empty() {
                plan.missing_envs.clone()
            } else if !plan.missing_blobs.is_empty() {
                Vec::new()
            } else {
                collect_plan_env_ids(&manifest, plan)
            }
        } else {
            collect_plan_env_ids(&manifest, plan)
        }
    } else {
        return Err(CliError::Validation(
            "prepare-env requires either `<env_id>` or `--plan <plan.json>`".to_string(),
        ));
    };

    // Sort in topological `dag.env_order` and apply optional `--arch` filter.
    let order_index: BTreeMap<&str, usize> = dag
        .env_order
        .iter()
        .enumerate()
        .map(|(i, id)| (id.as_str(), i))
        .collect();
    raw_env_ids.sort_by_key(|id| order_index.get(id.as_str()).copied().unwrap_or(usize::MAX));
    raw_env_ids.dedup();
    let target_env_ids: Vec<String> = raw_env_ids
        .into_iter()
        .filter(|env_id| match (arch_filter, manifest.envs.get(env_id)) {
            (Some(want), Some(node)) => node.arch == want,
            _ => true,
        })
        .collect();

    let target_blob_ids: Vec<String> = if args.include_blobs {
        let raw_blobs = if let Some(plan) = &plan_opt {
            if !plan.needs_envs && plan.missing_blobs.is_empty() {
                Vec::new()
            } else if !plan.missing_blobs.is_empty() {
                plan.missing_blobs.clone()
            } else if !plan.missing_envs.is_empty() {
                Vec::new()
            } else {
                collect_plan_blob_ids(&manifest, plan)
            }
        } else {
            dag.data_blob_ids.clone()
        };
        raw_blobs
            .into_iter()
            .filter(|blob_id| match (arch_filter, manifest.data_blobs.get(blob_id)) {
                (Some(want), Some(node)) => node.arch == want,
                _ => true,
            })
            .collect()
    } else {
        Vec::new()
    };

    fs::create_dir_all(&args.out_dir).map_err(|source| CliError::Io {
        path: Some(args.out_dir.clone()),
        source,
    })?;

    if target_env_ids.is_empty() && target_blob_ids.is_empty() {
        return Ok(Vec::new());
    }

    let resolved = resolve_prepare_digests(
        &manifest,
        &dag,
        plan_opt.as_ref(),
        args.repo.as_deref(),
        args.source_dir.as_deref(),
        &args.commit,
    )?;

    let source_dir = args
        .source_dir
        .clone()
        .unwrap_or_else(|| PathBuf::from("."));

    let mut out = Vec::with_capacity(target_env_ids.len());
    for env_id in target_env_ids {
        let env_node = manifest.envs.get(&env_id).ok_or_else(|| {
            CliError::Validation(format!("unknown environment `{env_id}` in manifest"))
        })?;
        let env_digest = resolved.env_digests.get(&env_id).cloned().ok_or_else(|| {
            CliError::Validation(format!("failed to resolve EnvDigest for `{env_id}`"))
        })?;

        let rel_artifact = PathBuf::from(format!("{env_id}.tar.zst"));
        let full_artifact_path = args.out_dir.join(&rel_artifact);
        let (sha256, oci_config_path) = if args.build_docker {
            let (sha, cfg_rel) =
                build_docker_env(&source_dir, &env_id, env_node, &args.out_dir, &full_artifact_path)?;
            (sha, Some(cfg_rel))
        } else if let Some(prebuilt) = &args.prebuilt_archive {
            let data = fs::read(prebuilt).map_err(|source| CliError::Io {
                path: Some(prebuilt.clone()),
                source,
            })?;
            fs::write(&full_artifact_path, &data).map_err(|source| CliError::Io {
                path: Some(full_artifact_path.clone()),
                source,
            })?;
            (sha256_digest_prefixed(&data), None)
        } else {
            // Pack deterministic build descriptor archive if no container
            // builder was supplied.
            let desc = serde_json::json!({
                "env_id": env_id,
                "env_digest": env_digest,
                "dockerfile": env_node.dockerfile,
                "arch": env_node.arch,
                "commit_sha": resolved.commit_sha,
            });
            let tar_bytes =
                build_single_file_tar("env-descriptor.json", desc.to_string().as_bytes())?;
            let zst_bytes = compress_zstd(&tar_bytes)?;
            fs::write(&full_artifact_path, &zst_bytes).map_err(|source| CliError::Io {
                path: Some(full_artifact_path.clone()),
                source,
            })?;
            (sha256_digest_prefixed(&zst_bytes), None)
        };

        let meta = EnvMetaDocument {
            env_id: env_id.clone(),
            env_digest,
            arch: env_node.arch,
            oci_manifest_digest: sha256.clone(),
            artifact_path: rel_artifact,
            oci_config_path,
            sha256,
        };

        let meta_path = args.out_dir.join(format!("env-meta-{env_id}.json"));
        fs::write(&meta_path, serde_json::to_string_pretty(&meta)?).map_err(|source| {
            CliError::Io {
                path: Some(meta_path),
                source,
            }
        })?;
        out.push(meta);
    }

    for blob_id in target_blob_ids {
        let blob_node = manifest.data_blobs.get(&blob_id).ok_or_else(|| {
            CliError::Validation(format!("unknown data_blob `{blob_id}` in manifest"))
        })?;
        let blob_digest = resolved.blob_digests.get(&blob_id).cloned().ok_or_else(|| {
            CliError::Validation(format!("failed to resolve DataBlobDigest for `{blob_id}`"))
        })?;
        let _blob_meta = build_and_write_blob_meta(
            &blob_id,
            blob_node,
            blob_digest,
            &source_dir,
            &args.out_dir,
        )?;
    }

    Ok(out)
}

pub fn run_prepare_blob(args: &PrepareBlobArgs) -> Result<BlobMetaDocument, CliError> {
    let manifest_raw = fs::read_to_string(&args.manifest).map_err(|source| CliError::Io {
        path: Some(args.manifest.clone()),
        source,
    })?;
    let (manifest, dag) = ManifestV2::parse_and_validate(&manifest_raw)?;
    let blob_node = manifest.data_blobs.get(&args.blob_id).ok_or_else(|| {
        CliError::Validation(format!("unknown data_blob `{}` in manifest", args.blob_id))
    })?;

    let plan_opt: Option<PlanDocument> = match &args.plan {
        Some(p) => Some(read_json(p)?),
        None => None,
    };

    let resolved = resolve_prepare_digests(
        &manifest,
        &dag,
        plan_opt.as_ref(),
        args.repo.as_deref(),
        args.source_dir.as_deref(),
        &args.commit,
    )?;
    let blob_digest = resolved
        .blob_digests
        .get(&args.blob_id)
        .cloned()
        .ok_or_else(|| {
            CliError::Validation(format!(
                "failed to resolve DataBlobDigest for `{}`",
                args.blob_id
            ))
        })?;

    fs::create_dir_all(&args.out_dir).map_err(|source| CliError::Io {
        path: Some(args.out_dir.clone()),
        source,
    })?;

    if args.build {
        let src = args
            .source_dir
            .clone()
            .unwrap_or_else(|| PathBuf::from("."));
        return build_and_write_blob_meta(&args.blob_id, blob_node, blob_digest, &src, &args.out_dir);
    }

    let rel_artifact = PathBuf::from(format!("{}.tar.zst", args.blob_id));
    let full_artifact_path = args.out_dir.join(&rel_artifact);
    let tar_bytes = if let Some(src_dir) = &args.source_dir {
        if args.blob_id == "vendor-crates" || blob_node.mount_path.contains("cargo-vendor") {
            require_inert_cargo_home(src_dir)?;
        }
        pack_dir_to_tar(src_dir)?
    } else {
        let desc = serde_json::json!({
            "blob_id": args.blob_id,
            "blob_digest": blob_digest,
            "mount_path": blob_node.mount_path,
            "commit_sha": resolved.commit_sha,
        });
        build_single_file_tar("blob-descriptor.json", desc.to_string().as_bytes())?
    };

    let zst_bytes = compress_zstd(&tar_bytes)?;
    fs::write(&full_artifact_path, &zst_bytes).map_err(|source| CliError::Io {
        path: Some(full_artifact_path),
        source,
    })?;
    let sha256 = sha256_digest_prefixed(&zst_bytes);

    let meta = BlobMetaDocument {
        blob_id: args.blob_id.clone(),
        blob_digest,
        mount_path: blob_node.mount_path.clone(),
        arch: blob_node.arch,
        oci_manifest_digest: sha256.clone(),
        artifact_path: rel_artifact,
        sha256,
    };

    let meta_path = args.out_dir.join(format!("blob-meta-{}.json", args.blob_id));
    fs::write(&meta_path, serde_json::to_string_pretty(&meta)?).map_err(|source| CliError::Io {
        path: Some(meta_path),
        source,
    })?;

    Ok(meta)
}

struct ResolvedPrepareDigests {
    commit_sha: String,
    env_digests: BTreeMap<String, EnvDigest>,
    blob_digests: BTreeMap<String, DataBlobDigest>,
}

fn resolve_prepare_digests(
    manifest: &ManifestV2,
    dag: &ValidatedDag,
    plan_opt: Option<&PlanDocument>,
    repo_arg: Option<&Path>,
    source_dir_arg: Option<&Path>,
    commit_arg: &str,
) -> Result<ResolvedPrepareDigests, CliError> {
    let effective_commit = if commit_arg == "HEAD"
        && let Some(plan) = plan_opt
    {
        plan.commit_sha.as_str()
    } else {
        commit_arg
    };

    let repo_opt: Option<BareRepo> = if let Ok(repo) = resolve_bare_repo(repo_arg, false) {
        Some(repo)
    } else if let Some(src) = source_dir_arg {
        let dot_git = src.join(".git");
        if dot_git.exists() {
            Some(BareRepo::open_git_dir(&dot_git)?)
        } else {
            None
        }
    } else if plan_opt.is_none() && Path::new(".git").exists() {
        Some(BareRepo::open_git_dir(Path::new(".git"))?)
    } else {
        None
    };

    if let Some(repo) = repo_opt {
        if let Ok(commit_sha) = repo.rev_parse(effective_commit) {
            repo.scan_forbidden_overrides(&commit_sha)?;
            let entries = repo.list_tree_entries(&commit_sha)?;
            let computed = compute_dag_digests(manifest, dag, &entries)?;
            return Ok(ResolvedPrepareDigests {
                commit_sha,
                env_digests: computed.env_digests,
                blob_digests: computed.blob_digests,
            });
        }
        // If explicit commit isn't present in a shallow `.git` checkout and
        // `--plan` was supplied,
        // still scan HEAD (when present) and read digests from `--plan`.
        if let Some(plan) = plan_opt {
            if let Ok(head_sha) = repo.rev_parse("HEAD") {
                repo.scan_forbidden_overrides(&head_sha)?;
            }
            return Ok(digests_from_plan(plan));
        }
        let _ = repo.rev_parse(effective_commit)?;
    }

    if let Some(plan) = plan_opt {
        return Ok(digests_from_plan(plan));
    }

    Err(CliError::Validation(
        "missing Git repository: pass `--repo <path>`, `--source-dir <checkout>`, or `--plan <plan.json>`"
            .to_string(),
    ))
}

fn digests_from_plan(plan: &PlanDocument) -> ResolvedPrepareDigests {
    let mut env_digests = BTreeMap::new();
    let mut blob_digests = BTreeMap::new();
    for check in &plan.required_checks {
        env_digests
            .entry(check.env_id.clone())
            .or_insert_with(|| check.env_digest.clone());
        for (bid, bd) in &check.data_blobs {
            blob_digests.entry(bid.clone()).or_insert_with(|| bd.clone());
        }
    }
    ResolvedPrepareDigests {
        commit_sha: plan.commit_sha.clone(),
        env_digests,
        blob_digests,
    }
}

fn collect_plan_env_ids(manifest: &ManifestV2, plan: &PlanDocument) -> Vec<String> {
    let mut ids = BTreeSet::new();
    for c in &plan.required_checks {
        ids.insert(c.env_id.clone());
    }
    if let Some(ws) = &manifest.stage1.ws_bundle {
        ids.insert(ws.env.clone());
    }
    ids.into_iter().collect()
}

fn collect_plan_blob_ids(manifest: &ManifestV2, plan: &PlanDocument) -> Vec<String> {
    let mut ids = BTreeSet::new();
    for c in &plan.required_checks {
        for bid in c.data_blobs.keys() {
            ids.insert(bid.clone());
        }
    }
    if let Some(ws) = &manifest.stage1.ws_bundle {
        for bid in &ws.data_blobs {
            ids.insert(bid.clone());
        }
    }
    ids.into_iter().collect()
}

fn parse_target_arch(raw: &str) -> Result<TargetArch, CliError> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "x86_64" | "amd64" => Ok(TargetArch::X86_64),
        "aarch64" | "arm64" => Ok(TargetArch::Aarch64),
        other => Err(CliError::Validation(format!(
            "unsupported --arch `{other}` (expected `x86_64` or `aarch64`)"
        ))),
    }
}

struct DockerCleanupGuard {
    container_id: Option<String>,
    image_tag: String,
}

impl Drop for DockerCleanupGuard {
    fn drop(&mut self) {
        if let Some(cid) = &self.container_id {
            let _ = Command::new("docker")
                .args(["rm", "-f", cid])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
        let _ = Command::new("docker")
            .args(["rmi", "-f", &self.image_tag])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
        let _ = Command::new("docker")
            .args(["builder", "prune", "-af"])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

/// Normalize a tar entry path into clean relative path components (stripping
/// leading `/` and `.`),
/// returning `None` if empty or containing `..` / NUL / unsupported prefixes.
fn normalize_rootfs_rel_components(raw: &Path) -> Option<Vec<String>> {
    let mut comps = Vec::new();
    for comp in raw.components() {
        match comp {
            std::path::Component::RootDir | std::path::Component::CurDir => {}
            std::path::Component::Normal(os) => {
                let s = os.to_str()?;
                if s.is_empty() || s.contains('\0') {
                    return None;
                }
                comps.push(s.to_string());
            }
            std::path::Component::ParentDir => {
                comps.pop();
            }
            std::path::Component::Prefix(_) => return None,
        }
    }
    if comps.is_empty() {
        None
    } else {
        Some(comps)
    }
}

/// Convert any symlink target inside an exported container rootfs into a
/// strictly relative
/// in-rootfs target that never traverses above root (`/`), preserving exact
/// in-rootfs resolution
/// while satisfying `cas_ghcr::extract_safe_tar_stream`.
fn sanitize_rootfs_symlink_target(entry_comps: &[String], raw_target: &Path) -> Option<PathBuf> {
    let parent_depth = entry_comps.len().saturating_sub(1);
    let mut resolved: Vec<String> = if raw_target.is_absolute() {
        Vec::new()
    } else {
        entry_comps[..parent_depth].to_vec()
    };
    for comp in raw_target.components() {
        match comp {
            std::path::Component::RootDir | std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                resolved.pop();
            }
            std::path::Component::Normal(os) => {
                let s = os.to_str()?;
                if s.contains('\0') {
                    return None;
                }
                resolved.push(s.to_string());
            }
            std::path::Component::Prefix(_) => return None,
        }
    }

    let parent = &entry_comps[..parent_depth];
    let mut common = 0usize;
    while common < parent.len() && common < resolved.len() && parent[common] == resolved[common] {
        common += 1;
    }
    let mut rel = PathBuf::new();
    for _ in common..parent.len() {
        rel.push("..");
    }
    for seg in &resolved[common..] {
        rel.push(seg);
    }
    if rel.as_os_str().is_empty() {
        rel.push(".");
    }
    Some(rel)
}

/// Stream-sanitize a `docker export` tar archive into `writer`:
/// - strips setuid/setgid (`0o6000`) bits
/// - skips device/FIFO/unknown nodes and ephemeral `/dev/*`, `/proc/*`,
///   `/sys/*` children
/// - converts absolute or root-clamped symlinks into equivalent in-rootfs
///   relative symlinks
/// - normalizes hardlink targets to clean relative paths
fn sanitize_rootfs_tar_stream<R: std::io::Read, W: std::io::Write>(
    reader: R,
    writer: W,
) -> Result<(), CliError> {
    let mut archive = tar::Archive::new(reader);
    let mut builder = tar::Builder::new(writer);
    builder.sparse(false);
    let entries = archive
        .entries()
        .map_err(|source| CliError::Io { path: None, source })?;

    for entry_res in entries {
        let mut entry = entry_res.map_err(|source| CliError::Io { path: None, source })?;
        let raw_path = entry
            .path()
            .map_err(|source| CliError::Io { path: None, source })?
            .into_owned();
        let Some(comps) = normalize_rootfs_rel_components(&raw_path) else {
            continue;
        };
        if comps.len() > 1 && matches!(comps[0].as_str(), "dev" | "proc" | "sys") {
            continue;
        }
        if comps.len() == 1 && comps[0] == ".dockerenv" {
            continue;
        }

        let etype = entry.header().entry_type();
        let raw_mode = entry.header().mode().unwrap_or(0o644);
        let safe_mode = raw_mode & 0o0777;
        let rel_path: PathBuf = comps.iter().collect();

        match etype {
            tar::EntryType::Directory => {
                let mut hdr = tar::Header::new_gnu();
                hdr.set_entry_type(tar::EntryType::Directory);
                hdr.set_mode(safe_mode | 0o700);
                hdr.set_size(0);
                hdr.set_mtime(0);
                hdr.set_uid(0);
                hdr.set_gid(0);
                hdr.set_cksum();
                builder
                    .append_data(&mut hdr, &rel_path, std::io::empty())
                    .map_err(|source| CliError::Io { path: None, source })?;
            }
            tar::EntryType::Regular | tar::EntryType::Continuous => {
                let size = entry.header().size().unwrap_or(0);
                let mut hdr = tar::Header::new_gnu();
                hdr.set_entry_type(tar::EntryType::Regular);
                hdr.set_mode(safe_mode);
                hdr.set_size(size);
                hdr.set_mtime(0);
                hdr.set_uid(0);
                hdr.set_gid(0);
                hdr.set_cksum();
                builder
                    .append_data(&mut hdr, &rel_path, &mut entry)
                    .map_err(|source| CliError::Io { path: None, source })?;
            }
            tar::EntryType::Symlink => {
                let Some(link_raw) = entry
                    .link_name()
                    .map_err(|source| CliError::Io { path: None, source })?
                else {
                    continue;
                };
                let Some(safe_target) = sanitize_rootfs_symlink_target(&comps, link_raw.as_ref()) else {
                    continue;
                };
                let mut hdr = tar::Header::new_gnu();
                hdr.set_entry_type(tar::EntryType::Symlink);
                hdr.set_mode(0o777);
                hdr.set_size(0);
                hdr.set_mtime(0);
                hdr.set_uid(0);
                hdr.set_gid(0);
                builder
                    .append_link(&mut hdr, &rel_path, &safe_target)
                    .map_err(|source| CliError::Io { path: None, source })?;
            }
            tar::EntryType::Link => {
                let Some(link_raw) = entry
                    .link_name()
                    .map_err(|source| CliError::Io { path: None, source })?
                else {
                    continue;
                };
                let Some(target_comps) = normalize_rootfs_rel_components(link_raw.as_ref()) else {
                    continue;
                };
                let target_rel: PathBuf = target_comps.iter().collect();
                let mut hdr = tar::Header::new_gnu();
                hdr.set_entry_type(tar::EntryType::Link);
                hdr.set_mode(safe_mode);
                hdr.set_size(0);
                hdr.set_mtime(0);
                hdr.set_uid(0);
                hdr.set_gid(0);
                builder
                    .append_link(&mut hdr, &rel_path, &target_rel)
                    .map_err(|source| CliError::Io { path: None, source })?;
            }
            _ => {
                // Drop Char/Block/Fifo and any non-standard tar entries.
            }
        }
    }

    builder
        .finish()
        .map_err(|source| CliError::Io { path: None, source })?;
    Ok(())
}

fn build_docker_env(
    source_dir: &Path,
    env_id: &str,
    env_node: &EnvNode,
    out_dir: &Path,
    artifact_full_path: &Path,
) -> Result<(String, PathBuf), CliError> {
    let image_tag = format!("anneal-ci-env-{env_id}:build");
    let dockerfile_path = source_dir.join(&env_node.dockerfile);

    let mut build_cmd = Command::new("docker");
    build_cmd
        .arg("build")
        .arg("--file")
        .arg(&dockerfile_path)
        .arg("--tag")
        .arg(&image_tag);
    for (k, v) in &env_node.build_args {
        build_cmd.arg("--build-arg").arg(format!("{k}={v}"));
    }
    build_cmd.arg(source_dir);

    let build_status = build_cmd.status().map_err(|source| CliError::Io {
        path: Some(dockerfile_path.clone()),
        source,
    })?;
    if !build_status.success() {
        return Err(CliError::External(format!(
            "docker build failed for env `{env_id}` (status {:?})",
            build_status.code()
        )));
    }

    let mut guard = DockerCleanupGuard {
        container_id: None,
        image_tag: image_tag.clone(),
    };

    let inspect_out = Command::new("docker")
        .args([
            "inspect",
            "--format",
            r#"{"config":{"Env":{{json .Config.Env}}}}"#,
            &image_tag,
        ])
        .output()
        .map_err(|source| CliError::Io { path: None, source })?;
    if !inspect_out.status.success() {
        return Err(CliError::External(format!(
            "docker inspect failed for `{image_tag}`: {}",
            String::from_utf8_lossy(&inspect_out.stderr).trim()
        )));
    }
    let cfg_rel = PathBuf::from(format!("env-config-{env_id}.json"));
    let cfg_full = out_dir.join(&cfg_rel);
    fs::write(&cfg_full, &inspect_out.stdout).map_err(|source| CliError::Io {
        path: Some(cfg_full),
        source,
    })?;

    let create_out = Command::new("docker")
        .args(["create", &image_tag])
        .output()
        .map_err(|source| CliError::Io { path: None, source })?;
    if !create_out.status.success() {
        return Err(CliError::External(format!(
            "docker create failed for `{image_tag}`: {}",
            String::from_utf8_lossy(&create_out.stderr).trim()
        )));
    }
    let cid = String::from_utf8_lossy(&create_out.stdout).trim().to_string();
    if cid.is_empty() {
        return Err(CliError::External(format!(
            "docker create returned empty container ID for `{image_tag}`"
        )));
    }
    guard.container_id = Some(cid.clone());

    let mut export_child = Command::new("docker")
        .args(["export", &cid])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|source| CliError::Io { path: None, source })?;
    let export_stdout = export_child.stdout.take().ok_or_else(|| {
        CliError::External(format!("failed to capture stdout from `docker export {cid}`"))
    })?;

    let mut zstd_child = Command::new("zstd")
        .args(["-T0", "-3", "-f", "-o"])
        .arg(artifact_full_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|source| CliError::Io {
            path: Some(artifact_full_path.to_path_buf()),
            source,
        })?;
    let zstd_stdin = zstd_child.stdin.take().ok_or_else(|| {
        CliError::External(format!("failed to open zstd stdin for `{env_id}`"))
    })?;

    let sanitize_res = sanitize_rootfs_tar_stream(
        std::io::BufReader::new(export_stdout),
        std::io::BufWriter::new(zstd_stdin),
    );
    let zstd_out = zstd_child
        .wait_with_output()
        .map_err(|source| CliError::Io {
            path: Some(artifact_full_path.to_path_buf()),
            source,
        })?;
    let export_out = export_child
        .wait_with_output()
        .map_err(|source| CliError::Io { path: None, source })?;

    if !zstd_out.status.success() {
        return Err(CliError::External(format!(
            "zstd compression failed for `{env_id}` (status {:?}): {} (docker export status {:?}: {})",
            zstd_out.status.code(),
            String::from_utf8_lossy(&zstd_out.stderr).trim(),
            export_out.status.code(),
            String::from_utf8_lossy(&export_out.stderr).trim(),
        )));
    }
    if let Err(err) = sanitize_res {
        return Err(CliError::External(format!(
            "rootfs tar sanitization failed for `{env_id}`: {err} (docker export status {:?}: {})",
            export_out.status.code(),
            String::from_utf8_lossy(&export_out.stderr).trim(),
        )));
    }
    if !export_out.status.success() {
        return Err(CliError::External(format!(
            "docker export failed for `{env_id}` (status {:?}): {}",
            export_out.status.code(),
            String::from_utf8_lossy(&export_out.stderr).trim()
        )));
    }

    drop(guard);

    let sha256 = sha256_file_prefixed(artifact_full_path)?;
    Ok((sha256, cfg_rel))
}

fn build_and_write_blob_meta(
    blob_id: &str,
    blob_node: &anneal_ci_model::DataBlobNode,
    blob_digest: DataBlobDigest,
    source_dir: &Path,
    out_dir: &Path,
) -> Result<BlobMetaDocument, CliError> {
    let rel_artifact = PathBuf::from(format!("{blob_id}.tar.zst"));
    let full_artifact_path = out_dir.join(&rel_artifact);

    match blob_id {
        "vendor-crates" => {
            let script = if source_dir.join("ci/docker/vendor_crates_blob.py").is_file() {
                source_dir.join("ci/docker/vendor_crates_blob.py")
            } else {
                source_dir.join("envs/vendor_crates_blob.py")
            };
            let output = Command::new("python3")
                .args(["-I", "-B"])
                .arg(&script)
                .arg("--repo-root")
                .arg(source_dir)
                .arg("--output")
                .arg(&full_artifact_path)
                .output()
                .map_err(|source| CliError::Io {
                    path: Some(script.clone()),
                    source,
                })?;
            if !output.status.success() {
                return Err(CliError::External(format!(
                    "vendor_crates_blob.py failed: {}",
                    String::from_utf8_lossy(&output.stderr).trim()
                )));
            }
        }
        "zerocopy" => {
            let pin_path = source_dir.join("ci/pins/zerocopy-dogfood.json");
            build_pinned_git_blob(&pin_path, &full_artifact_path)?;
        }
        "starnix" => {
            build_starnix_blob(source_dir, &full_artifact_path)?;
        }
        other => {
            return Err(CliError::Validation(format!(
                "unsupported `--build` data blob `{other}` (expected `vendor-crates`, `zerocopy`, or `starnix`)"
            )));
        }
    }

    let sha256 = sha256_file_prefixed(&full_artifact_path)?;
    let meta = BlobMetaDocument {
        blob_id: blob_id.to_string(),
        blob_digest,
        mount_path: blob_node.mount_path.clone(),
        arch: blob_node.arch,
        oci_manifest_digest: sha256.clone(),
        artifact_path: rel_artifact,
        sha256,
    };

    let meta_path = out_dir.join(format!("blob-meta-{blob_id}.json"));
    fs::write(&meta_path, serde_json::to_string_pretty(&meta)?).map_err(|source| CliError::Io {
        path: Some(meta_path),
        source,
    })?;
    Ok(meta)
}

#[derive(Deserialize)]
struct GitPinSpec {
    #[serde(
        alias = "repository",
        alias = "repo_url",
        alias = "url",
        alias = "git_url",
        alias = "remote"
    )]
    repo: Option<String>,
    #[serde(alias = "commit", alias = "sha", alias = "revision", alias = "ref")]
    rev: Option<String>,
    #[serde(alias = "subpath", alias = "path", alias = "directory")]
    subdir: Option<String>,
}

fn build_pinned_git_blob(pin_path: &Path, out_archive: &Path) -> Result<(), CliError> {
    let raw = fs::read_to_string(pin_path).map_err(|source| CliError::Io {
        path: Some(pin_path.to_path_buf()),
        source,
    })?;
    let spec: GitPinSpec = serde_json::from_str(&raw)?;
    let raw_repo = spec
        .repo
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            CliError::Validation(format!(
                "pin file `{}` missing `repo`/`url` field",
                pin_path.display()
            ))
        })?;
    let repo_url = if raw_repo.starts_with("https://") || raw_repo.starts_with("http://") {
        raw_repo.to_string()
    } else if raw_repo.split('/').count() == 2 && !raw_repo.contains(':') {
        format!("https://github.com/{raw_repo}.git")
    } else {
        return Err(CliError::Validation(format!(
            "unsupported or unsafe pin repository URL `{raw_repo}` in `{}`",
            pin_path.display()
        )));
    };
    let rev = spec
        .rev
        .as_deref()
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| is_lower_hex(s, 40))
        .ok_or_else(|| {
            CliError::Validation(format!(
                "pin file `{}` missing immutable 40-hex `rev`/`commit` SHA",
                pin_path.display()
            ))
        })?;

    let tmp = tempfile::tempdir().map_err(|source| CliError::Io { path: None, source })?;
    let bare = BareRepo::init_bare(tmp.path().join("pin.git"))?;
    let token = resolve_github_token(None);
    // Try unauthenticated fetch first for public upstream pins (e.g.
    // `google/zerocopy`)
    // so a repo-scoped `GITHUB_TOKEN` from another repository never causes a
    // 403.
    if bare.fetch_shallow_with_token(&repo_url, &[&rev], None).is_err()
        && bare.fetch_with_token(&repo_url, &[&rev], None).is_err()
        && bare
            .fetch_shallow_with_token(&repo_url, &[&rev], token.as_deref())
            .is_err()
    {
        bare.fetch_with_token(&repo_url, &[&rev], token.as_deref())?;
    }

    archive_bare_tree_to_tar_zst(&bare, &rev, spec.subdir.as_deref(), out_archive)
}

fn build_starnix_blob(source_dir: &Path, out_archive: &Path) -> Result<(), CliError> {
    let script = source_dir.join("ci/verify_starnix_e2e.py");
    let tmp = tempfile::tempdir().map_err(|source| CliError::Io { path: None, source })?;
    let fetched_dir = tmp.path().join("starnix-src");
    let output = Command::new("python3")
        .args(["-I", "-B"])
        .arg(&script)
        .arg("--fetch-only")
        .arg(&fetched_dir)
        .output()
        .map_err(|source| CliError::Io {
            path: Some(script.clone()),
            source,
        })?;
    if !output.status.success() {
        return Err(CliError::External(format!(
            "verify_starnix_e2e.py --fetch-only failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    let tar_bytes = pack_dir_to_tar(&fetched_dir)?;
    let zst_bytes = compress_zstd(&tar_bytes)?;
    fs::write(out_archive, &zst_bytes).map_err(|source| CliError::Io {
        path: Some(out_archive.to_path_buf()),
        source,
    })?;
    Ok(())
}

pub(crate) fn archive_bare_tree_to_tar_zst(
    repo: &BareRepo,
    rev: &str,
    subdir: Option<&str>,
    out_archive: &Path,
) -> Result<(), CliError> {
    let tree_spec = match subdir.map(|s| s.trim_matches('/')).filter(|s| !s.is_empty()) {
        Some(sub) => {
            if sub.split('/').any(|seg| seg.is_empty() || seg == "." || seg == "..") {
                return Err(CliError::Validation(format!(
                    "unsafe pin subdir `{sub}`"
                )));
            }
            format!("{rev}:{sub}")
        }
        None => format!("{rev}^{{tree}}"),
    };

    let mut archive_child = Command::new("git")
        .arg("--git-dir")
        .arg(repo.git_dir())
        .args(HARDENED_GIT_ARGS)
        .args(["archive", "--format=tar", &tree_spec])
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|source| CliError::Io { path: None, source })?;
    let archive_stdout = archive_child.stdout.take().ok_or_else(|| {
        CliError::External(format!("failed to capture stdout from `git archive {tree_spec}`"))
    })?;

    let zstd_out = Command::new("zstd")
        .args(["-T0", "-3", "-f", "-o"])
        .arg(out_archive)
        .stdin(Stdio::from(archive_stdout))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|source| CliError::Io {
            path: Some(out_archive.to_path_buf()),
            source,
        })?;
    let archive_out = archive_child
        .wait_with_output()
        .map_err(|source| CliError::Io { path: None, source })?;

    if !archive_out.status.success() {
        return Err(CliError::External(format!(
            "git archive failed for `{tree_spec}`: {}",
            String::from_utf8_lossy(&archive_out.stderr).trim()
        )));
    }
    if !zstd_out.status.success() {
        return Err(CliError::External(format!(
            "zstd compression failed for `{tree_spec}`: {}",
            String::from_utf8_lossy(&zstd_out.stderr).trim()
        )));
    }
    Ok(())
}

pub(crate) fn sha256_file_prefixed(path: &Path) -> Result<String, CliError> {
    let file = File::open(path).map_err(|source| CliError::Io {
        path: Some(path.to_path_buf()),
        source,
    })?;
    let mut reader = BufReader::new(file);
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = reader.read(&mut buf).map_err(|source| CliError::Io {
            path: Some(path.to_path_buf()),
            source,
        })?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(format!("sha256:{}", hex_encode(&hasher.finalize())))
}

pub(crate) fn build_single_file_tar(name: &str, data: &[u8]) -> Result<Vec<u8>, CliError> {
    let mut out = Vec::new();
    {
        let mut builder = tar::Builder::new(&mut out);
        let mut header = tar::Header::new_gnu();
        header.set_entry_type(tar::EntryType::Regular);
        header.set_mode(0o644);
        header.set_size(data.len() as u64);
        header.set_cksum();
        builder
            .append_data(&mut header, name, data)
            .map_err(|source| CliError::Io { path: None, source })?;
        builder
            .finish()
            .map_err(|source| CliError::Io { path: None, source })?;
    }
    Ok(out)
}

pub(crate) fn pack_dir_to_tar(dir: &std::path::Path) -> Result<Vec<u8>, CliError> {
    let mut out = Vec::new();
    {
        let mut builder = tar::Builder::new(&mut out);
        builder.sparse(false);
        builder.follow_symlinks(false);
        builder
            .append_dir_all(".", dir)
            .map_err(|source| CliError::Io {
                path: Some(dir.to_path_buf()),
                source,
            })?;
        builder
            .finish()
            .map_err(|source| CliError::Io { path: None, source })?;
    }
    Ok(out)
}

pub(crate) fn pack_dir_to_tar_zst_file(
    dir: &std::path::Path,
    out_path: &std::path::Path,
) -> Result<(u64, String), CliError> {
    use std::io::Read as _;
    let mut child = Command::new("zstd")
        .args(["-q", "-T0", "-3", "-f", "-o"])
        .arg(out_path)
        .arg("-")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|source| CliError::Io {
            path: Some(out_path.to_path_buf()),
            source,
        })?;
    let mut stdin = child.stdin.take().ok_or_else(|| {
        CliError::External("zstd child stdin missing".to_string())
    })?;
    let mut stderr_pipe = child.stderr.take();

    let (tar_res, stderr_bytes) = std::thread::scope(|scope| {
        let err_handle = scope.spawn(move || {
            let mut buf = Vec::new();
            if let Some(ref mut r) = stderr_pipe {
                let _ = r.read_to_end(&mut buf);
            }
            buf
        });
        let res = (|| -> Result<(), CliError> {
            let mut builder = tar::Builder::new(&mut stdin);
            builder.sparse(false);
            builder.follow_symlinks(false);
            builder
                .append_dir_all(".", dir)
                .map_err(|source| CliError::Io {
                    path: Some(dir.to_path_buf()),
                    source,
                })?;
            builder
                .finish()
                .map_err(|source| CliError::Io { path: None, source })?;
            Ok(())
        })();
        drop(stdin);
        let err_buf = err_handle.join().unwrap_or_default();
        (res, err_buf)
    });

    let status = child.wait().map_err(|source| CliError::Io {
        path: Some(out_path.to_path_buf()),
        source,
    })?;
    tar_res?;
    if !status.success() {
        return Err(CliError::External(format!(
            "zstd streaming compression failed: {}",
            String::from_utf8_lossy(&stderr_bytes)
        )));
    }
    let meta = fs::metadata(out_path).map_err(|source| CliError::Io {
        path: Some(out_path.to_path_buf()),
        source,
    })?;
    let sha = sha256_file_prefixed(out_path)?;
    Ok((meta.len(), sha))
}

pub(crate) fn compress_zstd(data: &[u8]) -> Result<Vec<u8>, CliError> {
    use std::io::{Read as _, Write as _};
    let mut child = Command::new("zstd")
        .args(["-q", "-T0", "-3", "-c", "-"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|source| CliError::Io { path: None, source })?;
    let mut stdin = child.stdin.take();
    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();

    let (write_res, stdout_bytes, stderr_bytes) = std::thread::scope(|scope| {
        let out_handle = scope.spawn(move || {
            let mut buf = Vec::new();
            if let Some(ref mut r) = stdout_pipe {
                let _ = r.read_to_end(&mut buf);
            }
            buf
        });
        let err_handle = scope.spawn(move || {
            let mut buf = Vec::new();
            if let Some(ref mut r) = stderr_pipe {
                let _ = r.read_to_end(&mut buf);
            }
            buf
        });
        let w = if let Some(mut s) = stdin.take() {
            s.write_all(data)
        } else {
            Ok(())
        };
        let out_buf = out_handle.join().unwrap_or_default();
        let err_buf = err_handle.join().unwrap_or_default();
        (w, out_buf, err_buf)
    });

    let status = child
        .wait()
        .map_err(|source| CliError::Io { path: None, source })?;
    if !status.success() {
        return Err(CliError::External(format!(
            "zstd compression failed: {}",
            String::from_utf8_lossy(&stderr_bytes)
        )));
    }
    write_res.map_err(|source| CliError::Io { path: None, source })?;
    Ok(stdout_bytes)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use std::io::Write as _;

    #[test]
    fn archive_bare_tree_to_tar_zst_roundtrips_through_safe_extractor_with_long_paths_and_subdir() {
        let tmp = tempfile::tempdir().unwrap();
        let bare = BareRepo::init_bare(tmp.path().join("pin.git")).unwrap();

        let long_path = format!("sub/{}/leaf.rs", "segment_0123456789".repeat(7));
        assert!(long_path.len() > 110);

        // Build a synthetic git commit via hash-object + mktree + commit-tree.
        let mut child = Command::new("git")
            .arg("--git-dir")
            .arg(bare.git_dir())
            .args(HARDENED_GIT_ARGS)
            .args(["hash-object", "-w", "--stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.as_mut().unwrap().write_all(b"pub fn ok() {}\n").unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        let blob_oid = String::from_utf8(out.stdout).unwrap().trim().to_string();

        let make_tree = |entries: &[(&str, &str, &str, &str)]| -> String {
            let mut input = Vec::new();
            for (mode, kind, oid, name) in entries {
                input.extend_from_slice(format!("{mode} {kind} {oid}\t{name}\0").as_bytes());
            }
            let mut c = Command::new("git")
                .arg("--git-dir")
                .arg(bare.git_dir())
                .args(HARDENED_GIT_ARGS)
                .args(["mktree", "-z"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap();
            c.stdin.as_mut().unwrap().write_all(&input).unwrap();
            let o = c.wait_with_output().unwrap();
            assert!(o.status.success());
            String::from_utf8(o.stdout).unwrap().trim().to_string()
        };

        let inner_dir_name = "segment_0123456789".repeat(7);
        let t_leaf = make_tree(&[("100644", "blob", &blob_oid, "leaf.rs")]);
        let t_sub = make_tree(&[("040000", "tree", &t_leaf, &inner_dir_name)]);
        let t_root = make_tree(&[("040000", "tree", &t_sub, "sub")]);

        let commit_out = Command::new("git")
            .arg("--git-dir")
            .arg(bare.git_dir())
            .args(HARDENED_GIT_ARGS)
            .args(["commit-tree", &t_root, "-m", "pin"])
            .env("GIT_AUTHOR_NAME", "T")
            .env("GIT_AUTHOR_EMAIL", "t@example.com")
            .env("GIT_AUTHOR_DATE", "1750000000 +0000")
            .env("GIT_COMMITTER_NAME", "T")
            .env("GIT_COMMITTER_EMAIL", "t@example.com")
            .env("GIT_COMMITTER_DATE", "1750000000 +0000")
            .output()
            .unwrap();
        assert!(commit_out.status.success());
        let rev = String::from_utf8(commit_out.stdout).unwrap().trim().to_string();

        // Full tree archive + safe extract
        let full_zst = tmp.path().join("full.tar.zst");
        archive_bare_tree_to_tar_zst(&bare, &rev, None, &full_zst).unwrap();
        let full_sha = sha256_file_prefixed(&full_zst).unwrap();
        let full_dest = tmp.path().join("full-dest");
        let rep = anneal_ci_cas_ghcr::extract_verified_archive_file(
            &full_zst,
            &full_sha,
            anneal_ci_cas_ghcr::ArchiveCompression::Zstd,
            &full_dest,
        )
        .unwrap();
        assert_eq!(rep.files_extracted, 1);
        assert_eq!(
            fs::read_to_string(full_dest.join(&long_path)).unwrap(),
            "pub fn ok() {}\n"
        );

        // Subdir archive + safe extract
        let sub_zst = tmp.path().join("sub.tar.zst");
        archive_bare_tree_to_tar_zst(&bare, &rev, Some("sub"), &sub_zst).unwrap();
        let sub_sha = sha256_file_prefixed(&sub_zst).unwrap();
        let sub_dest = tmp.path().join("sub-dest");
        let rep2 = anneal_ci_cas_ghcr::extract_verified_archive_file(
            &sub_zst,
            &sub_sha,
            anneal_ci_cas_ghcr::ArchiveCompression::Zstd,
            &sub_dest,
        )
        .unwrap();
        assert_eq!(rep2.files_extracted, 1);
        assert_eq!(
            fs::read_to_string(sub_dest.join(&inner_dir_name).join("leaf.rs")).unwrap(),
            "pub fn ok() {}\n"
        );
    }

    #[test]
    fn sanitize_rootfs_tar_strips_setuid_and_rewrites_abs_symlinks_for_safe_extractor() {
        let mut raw_tar = Vec::new();
        {
            let mut b = tar::Builder::new(&mut raw_tar);

            let mut dir_hdr = tar::Header::new_gnu();
            dir_hdr.set_entry_type(tar::EntryType::Directory);
            dir_hdr.set_mode(0o755);
            dir_hdr.set_size(0);
            dir_hdr.set_cksum();
            b.append_data(&mut dir_hdr, "usr/bin", std::io::empty()).unwrap();

            let mut suid_hdr = tar::Header::new_gnu();
            suid_hdr.set_entry_type(tar::EntryType::Regular);
            suid_hdr.set_mode(0o4755);
            suid_hdr.set_size(4);
            suid_hdr.set_cksum();
            b.append_data(&mut suid_hdr, "usr/bin/tool", &b"bin\n"[..]).unwrap();

            let mut sym_hdr = tar::Header::new_gnu();
            sym_hdr.set_entry_type(tar::EntryType::Symlink);
            sym_hdr.set_mode(0o777);
            sym_hdr.set_size(0);
            b.append_link(&mut sym_hdr, "etc/alternatives/tool", "/usr/bin/tool")
                .unwrap();

            let mut dev_hdr = tar::Header::new_gnu();
            dev_hdr.set_entry_type(tar::EntryType::Char);
            dev_hdr.set_mode(0o666);
            dev_hdr.set_size(0);
            dev_hdr.set_cksum();
            b.append_data(&mut dev_hdr, "dev/null", std::io::empty()).unwrap();

            let mut hlink_hdr = tar::Header::new_gnu();
            hlink_hdr.set_entry_type(tar::EntryType::Link);
            hlink_hdr.set_mode(0o755);
            hlink_hdr.set_size(0);
            b.append_link(&mut hlink_hdr, "usr/bin/tool-alias", "/usr/bin/tool")
                .unwrap();

            b.finish().unwrap();
        }

        let mut sanitized = Vec::new();
        sanitize_rootfs_tar_stream(raw_tar.as_slice(), &mut sanitized).unwrap();

        let tmp = tempfile::tempdir().unwrap();
        let dest = tmp.path().join("rootfs");
        let rep = anneal_ci_cas_ghcr::extract_safe_tar_stream(sanitized.as_slice(), &dest).unwrap();
        assert_eq!(rep.files_extracted, 1);
        assert_eq!(rep.symlinks_extracted, 1);
        assert_eq!(rep.hardlinks_extracted, 1);
        assert_eq!(
            fs::read_link(dest.join("etc/alternatives/tool")).unwrap(),
            PathBuf::from("../../usr/bin/tool")
        );
        assert_eq!(
            fs::read_to_string(dest.join("etc/alternatives/tool")).unwrap(),
            "bin\n"
        );
        assert!(!dest.join("dev/null").exists());
    }

    #[test]
    fn compress_zstd_and_streaming_pack_do_not_deadlock_above_pipe_buffer() {
        // 512 KiB of pseudo-random incompressible bytes exceeds the 64 KiB
        // Linux pipe buffer
        // on both stdin and stdout simultaneously.
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut payload = vec![0u8; 512 * 1024];
        for b in &mut payload {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            *b = (state & 0xff) as u8;
        }
        let zst = compress_zstd(&payload).unwrap();
        assert!(zst.len() > 64 * 1024);

        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("src");
        fs::create_dir_all(&src).unwrap();
        fs::write(src.join("blob.bin"), &payload).unwrap();
        let out_zst = tmp.path().join("out.tar.zst");
        let (size_bytes, sha) = pack_dir_to_tar_zst_file(&src, &out_zst).unwrap();
        assert!(size_bytes > 64 * 1024);
        assert!(sha.starts_with("sha256:"));
        let dest = tmp.path().join("dest");
        let rep = anneal_ci_cas_ghcr::extract_verified_archive_file(
            &out_zst,
            &sha,
            anneal_ci_cas_ghcr::ArchiveCompression::Zstd,
            &dest,
        )
        .unwrap();
        assert_eq!(rep.files_extracted, 1);
        assert_eq!(fs::read(dest.join("blob.bin")).unwrap(), payload);

        // Regression test: sparse files (holes created via seek/set_len, common
        // in ELF binaries)
        // must be archived as Regular entries (sparse(false)) rather than
        // GNUSparse so
        // extract_safe_tar_stream accepts them.
        let sparse_src = tmp.path().join("sparse-src");
        fs::create_dir_all(&sparse_src).unwrap();
        {
            use std::io::Seek as _;
            let mut f = fs::File::create(sparse_src.join("cargo-anneal")).unwrap();
            f.write_all(b"\x7fELF").unwrap();
            f.seek(std::io::SeekFrom::Start(256 * 1024)).unwrap();
            f.write_all(b"TAIL").unwrap();
        }
        let sparse_zst = tmp.path().join("sparse.tar.zst");
        let (_, sparse_sha) = pack_dir_to_tar_zst_file(&sparse_src, &sparse_zst).unwrap();
        let sparse_dest = tmp.path().join("sparse-dest");
        let srep = anneal_ci_cas_ghcr::extract_verified_archive_file(
            &sparse_zst,
            &sparse_sha,
            anneal_ci_cas_ghcr::ArchiveCompression::Zstd,
            &sparse_dest,
        )
        .unwrap();
        assert_eq!(srep.files_extracted, 1);
        assert_eq!(
            fs::metadata(sparse_dest.join("cargo-anneal")).unwrap().len(),
            256 * 1024 + 4
        );
    }
}
