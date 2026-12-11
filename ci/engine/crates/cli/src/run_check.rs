// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-ci run-check <check_id> [--shard i/n]` and `anneal-ci local`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use anneal_ci_git_bare::path_matches_selector;
use anneal_ci_model::{ActionDigest, CheckOutcome, ManifestV2, PlanDocument, TargetArch};
use anneal_ci_sandbox::{
    BackendKind, ReadOnlyMount, SandboxSpec, TAINTED_BANNER, build_backend,
};
use clap::Args;
use serde::{Deserialize, Serialize};

use crate::CliError;
use crate::plan::sanitize_filename;
use crate::workspace::{
    PullContext, ensure_verified_data_blob, ensure_verified_rootfs, parse_backend_kind,
    parse_blob_dir_args, verify_and_unpack_ws_bundle,
};

/// Maximum stderr lines included in `$GITHUB_STEP_SUMMARY` (`spec/SPEC.md`
/// §2.1(8)).
pub const MAX_SUMMARY_STDERR_LINES: usize = 80;

/// Metadata emitted by `anneal-ci run-check` (`check-meta-<job>.json`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckMetaDocument {
    pub check_id: String,
    pub base_check_id: String,
    pub shard: Option<String>,
    pub action_digest: ActionDigest,
    pub arch: TargetArch,
    pub outcome: CheckOutcome,
    pub exit_code: i32,
    pub timed_out: bool,
    pub tainted: bool,
    pub backend: BackendKind,
    pub duration_ms: u64,
    #[serde(default)]
    pub post_audit_caches: Vec<String>,
}

#[derive(Debug, Args)]
pub struct RunCheckArgs {
    /// Check identifier declared in `checks.toml`.
    pub check_id: String,

    /// Optional matrix shard selector (e.g. `1/4`).
    #[arg(long)]
    pub shard: Option<String>,

    #[arg(long, default_value = "ci/checks.toml")]
    pub manifest: PathBuf,

    /// Stage-0 `plan.json` providing the exact expected `ActionDigest`.
    #[arg(long)]
    pub plan: PathBuf,

    /// Host repository checkout directory to mount read-only at `/work`.
    #[arg(long, default_value = ".")]
    pub source_dir: PathBuf,

    /// Host writable scratch directory mounted at `/scratch` (defaults to an
    /// isolated temp dir).
    #[arg(long)]
    pub scratch_dir: Option<PathBuf>,

    /// Optional `ws-bundle-manifest.json` (or bundle directory containing it)
    /// from Stage 1b.
    #[arg(long, alias = "bundle")]
    pub ws_bundle_manifest: Option<PathBuf>,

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

    /// Optional OCI image reference (for `--backend oci`).
    #[arg(long)]
    pub oci_image: Option<String>,

    /// Read-only data blob host directories (`blob_id=/host/path`).
    #[arg(long = "blob-dir")]
    pub blob_dirs: Vec<String>,

    /// Output path for `check-meta-<job>.json`.
    #[arg(long)]
    pub meta_out: Option<PathBuf>,

    /// Optional directory where `check-meta-<sanitized-id>.json` is written
    /// when `--meta-out` is omitted.
    #[arg(long)]
    pub meta_dir: Option<PathBuf>,

    /// Optional `$GITHUB_STEP_SUMMARY` markdown output path.
    #[arg(long, env = "GITHUB_STEP_SUMMARY")]
    pub summary_out: Option<PathBuf>,

    /// Optional wall-clock timeout override in seconds.
    #[arg(long)]
    pub timeout_secs: Option<u64>,
}

#[derive(Debug, Args)]
pub struct LocalArgs {
    /// Optional single check identifier to run locally.
    pub check_id: Option<String>,

    /// Select checks whose `input_paths` intersect locally modified files (`git
    /// diff`).
    #[arg(long)]
    pub changed: bool,

    /// Run the full required PR check suite locally.
    #[arg(long)]
    pub pr: bool,

    /// Sandbox backend (`rootfs`, `nix`, `oci`, `native`).
    #[arg(long, default_value = "nix")]
    pub backend: String,

    /// Optional shard selector (`i/n`).
    #[arg(long)]
    pub shard: Option<String>,

    #[arg(long, default_value = "ci/checks.toml")]
    pub manifest: PathBuf,

    /// Repository working tree root (default `.`).
    #[arg(long, default_value = ".")]
    pub source_dir: PathBuf,

    /// Verified rootfs directory (required for `--backend rootfs`).
    #[arg(long)]
    pub rootfs_dir: Option<PathBuf>,

    /// Explicit path to `bwrap` binary.
    #[arg(long)]
    pub bwrap: Option<PathBuf>,

    /// Optional host scratch directory override (falls back to temp dir if
    /// `$HOME` is read-only).
    #[arg(long)]
    pub scratch_dir: Option<PathBuf>,

    /// Optional OCI image reference (for `--backend oci`).
    #[arg(long)]
    pub oci_image: Option<String>,

    /// Read-only data blob host directories (`blob_id=/host/path`).
    #[arg(long = "blob-dir")]
    pub blob_dirs: Vec<String>,

    /// Git base ref for `--changed` diff detection.
    #[arg(long, default_value = "HEAD")]
    pub base_ref: String,

    /// Optional JSON output path for local run results (e.g. benchmark
    /// collection).
    #[arg(long)]
    pub meta_out: Option<PathBuf>,
}

pub fn run_check(args: &RunCheckArgs) -> Result<CheckMetaDocument, CliError> {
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

    let check = manifest
        .checks
        .iter()
        .find(|c| c.id == args.check_id)
        .ok_or_else(|| {
            CliError::Validation(format!("check `{}` not declared in manifest", args.check_id))
        })?;

    let instance_id = format_instance_id(&args.check_id, args.shard.as_deref());
    let planned = plan
        .required_checks
        .iter()
        .find(|c| c.check_id == instance_id)
        .ok_or_else(|| {
            CliError::Validation(format!(
                "check instance `{instance_id}` not found in plan `{}`",
                plan.plan_id
            ))
        })?;

    let backend_kind = parse_backend_kind(&args.backend)?;

    // Cache-hit skip: return SkippedCached WITHOUT writing
    // `--meta-out`/`--meta-dir`
    // so `gate` Clause 5 exact-once partition never sees duplicate
    // executed+cached entries.
    if planned.cached_hit {
        eprintln!("[cache-hit] {instance_id} ({})", planned.action_digest);
        let meta = CheckMetaDocument {
            check_id: instance_id.clone(),
            base_check_id: check.id.clone(),
            shard: args.shard.clone(),
            action_digest: planned.action_digest.clone(),
            arch: check.arch,
            outcome: CheckOutcome::SkippedCached,
            exit_code: 0,
            timed_out: false,
            tainted: false,
            backend: backend_kind,
            duration_ms: 0,
            post_audit_caches: Vec::new(),
        };
        if let Some(summary_path) = &args.summary_out {
            let md = format!(
                "### `{instance_id}` — `SkippedCached`\n\n- **Action Digest:** `{}`\n- Reused verified signed GHCR receipt.\n\n",
                meta.action_digest
            );
            let mut existing = fs::read_to_string(summary_path).unwrap_or_default();
            existing.push_str(&md);
            fs::write(summary_path, existing).map_err(|source| CliError::Io {
                path: Some(summary_path.clone()),
                source,
            })?;
        }
        return Ok(meta);
    }

    let temp_scratch = if args.scratch_dir.is_none() {
        Some(tempfile::tempdir().map_err(|source| CliError::Io { path: None, source })?)
    } else {
        None
    };
    let scratch_dir: &Path = match &args.scratch_dir {
        Some(p) => p.as_path(),
        None => temp_scratch
            .as_ref()
            .map(tempfile::TempDir::path)
            .unwrap_or_else(|| Path::new(".")),
    };

    // Verify and unpack upstream ws-bundle artifacts using O_NOFOLLOW + S_ISREG
    // + SHA-256.
    let resolved_bundle_manifest = args.ws_bundle_manifest.as_ref().map(|p| {
        if p.is_dir() {
            p.join("ws-bundle-manifest.json")
        } else {
            p.clone()
        }
    });
    if check.needs_ws_bundle || !check.needs_sub_sandboxes.is_empty() {
        let Some(bundle_manifest_path) = &resolved_bundle_manifest else {
            return Err(CliError::Validation(format!(
                "check `{instance_id}` requires `--ws-bundle-manifest` / `--bundle`"
            )));
        };
        let extract_dest = scratch_dir.join("ws-bundle");
        verify_and_unpack_ws_bundle(bundle_manifest_path, &extract_dest)?;
    } else if let Some(bundle_manifest_path) = &resolved_bundle_manifest {
        let extract_dest = scratch_dir.join("ws-bundle");
        verify_and_unpack_ws_bundle(bundle_manifest_path, &extract_dest)?;
    }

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
        effective_rootfs_dir = Some(ensure_verified_rootfs(
            &pull_ctx,
            &planned.env_id,
            &planned.env_digest,
        )?);
        for (blob_id, blob_digest) in &planned.data_blobs {
            if !blob_map.contains_key(blob_id) {
                let blob_dir = ensure_verified_data_blob(&pull_ctx, blob_id, blob_digest)?;
                blob_map.insert(blob_id.clone(), blob_dir);
            }
        }
    }

    let mut env_vars = check.env_vars.clone();
    if let Some(shard) = &args.shard {
        env_vars.insert("ANNEAL_CI_SHARD".to_string(), shard.clone());
    }
    let command = if check.command.is_empty() {
        vec!["/bin/true".to_string()]
    } else {
        check.command.clone()
    };

    let mut spec = SandboxSpec::new(&args.source_dir, scratch_dir, command);
    spec.work_mount = manifest.sandbox.work_mount.clone();
    spec.scratch_mount = manifest.sandbox.scratch_mount.clone();
    spec.nextest_target_dir = manifest.sandbox.nextest_target_dir.clone();
    spec.rootfs_dir = effective_rootfs_dir;
    spec.bwrap_path = args.bwrap.clone();
    spec.oci_image = args.oci_image.clone();
    spec.env_vars = env_vars;
    spec.timeout = Duration::from_secs(
        args.timeout_secs
            .or(check.timeout_secs)
            .unwrap_or(manifest.sandbox.default_timeout_secs),
    );
    for blob_id in &check.data_blobs {
        if let Some(blob_node) = manifest.data_blobs.get(blob_id)
            && let Some(host_p) = blob_map.get(blob_id)
        {
            spec.data_blobs.push(ReadOnlyMount {
                host_path: host_p.clone(),
                sandbox_path: blob_node.mount_path.clone(),
            });
        }
    }

    let res = backend.execute(&spec)?;
    let outcome = if res.timed_out {
        CheckOutcome::Cancelled
    } else if res.exit_code == 0 {
        CheckOutcome::Passed
    } else {
        CheckOutcome::Failed
    };

    let meta = CheckMetaDocument {
        check_id: instance_id.clone(),
        base_check_id: check.id.clone(),
        shard: args.shard.clone(),
        action_digest: planned.action_digest.clone(),
        arch: check.arch,
        outcome,
        exit_code: res.exit_code,
        timed_out: res.timed_out,
        tainted: res.tainted,
        backend: res.backend,
        duration_ms: res.duration_ms,
        post_audit_caches: check.post_audit_caches.clone(),
    };

    let resolved_meta_out: Option<PathBuf> = args.meta_out.clone().or_else(|| {
        args.meta_dir
            .as_ref()
            .map(|dir| dir.join(format!("check-meta-{}.json", sanitize_filename(&instance_id))))
    });
    if let Some(meta_out) = &resolved_meta_out {
        if let Some(parent) = meta_out.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent).map_err(|source| CliError::Io {
                path: Some(parent.to_path_buf()),
                source,
            })?;
        }
        fs::write(meta_out, serde_json::to_string_pretty(&meta)?).map_err(|source| {
            CliError::Io {
                path: Some(meta_out.clone()),
                source,
            }
        })?;
    }

    if let Some(summary_path) = &args.summary_out {
        let md = render_check_summary(&meta, &res.stderr);
        let mut existing = fs::read_to_string(summary_path).unwrap_or_default();
        existing.push_str(&md);
        fs::write(summary_path, existing).map_err(|source| CliError::Io {
            path: Some(summary_path.clone()),
            source,
        })?;
    }

    if outcome != CheckOutcome::Passed {
        let stdout_trimmed = res.stdout.trim();
        let stderr_trimmed = res.stderr.trim();
        if !stdout_trimmed.is_empty() {
            eprintln!("--- [{instance_id}] stdout (tail) ---");
            let start = stdout_trimmed.len().saturating_sub(32 * 1024);
            let slice = &stdout_trimmed[stdout_trimmed.ceil_char_boundary(start)..];
            eprintln!("{slice}");
        }
        if !stderr_trimmed.is_empty() {
            eprintln!("--- [{instance_id}] stderr (tail) ---");
            let start = stderr_trimmed.len().saturating_sub(32 * 1024);
            let slice = &stderr_trimmed[stderr_trimmed.ceil_char_boundary(start)..];
            eprintln!("{slice}");
        }
        return Err(CliError::CheckFailed {
            check_id: instance_id,
            exit_code: res.exit_code,
        });
    }

    Ok(meta)
}

pub fn run_local(args: &LocalArgs) -> Result<Vec<(String, i32, bool)>, CliError> {
    let manifest_raw = fs::read_to_string(&args.manifest).map_err(|source| CliError::Io {
        path: Some(args.manifest.clone()),
        source,
    })?;
    let (manifest, dag) = ManifestV2::parse_and_validate(&manifest_raw)?;

    let scratch_base = if let Some(explicit) = &args.scratch_dir {
        fs::create_dir_all(explicit).map_err(|source| CliError::Io {
            path: Some(explicit.clone()),
            source,
        })?;
        explicit.clone()
    } else {
        let primary = resolve_xdg_cache_dir().join("local-scratch");
        if fs::create_dir_all(&primary).is_ok() {
            primary
        } else {
            let fallback = std::env::temp_dir()
                .join("anneal-ci-cache")
                .join("local-scratch");
            fs::create_dir_all(&fallback).map_err(|source| CliError::Io {
                path: Some(fallback.clone()),
                source,
            })?;
            fallback
        }
    };

    let selected: Vec<&anneal_ci_model::CheckNode> = if let Some(cid) = &args.check_id {
        let check = manifest
            .checks
            .iter()
            .find(|c| &c.id == cid)
            .ok_or_else(|| CliError::Validation(format!("unknown check `{cid}`")))?;
        vec![check]
    } else if args.pr {
        let by_id: BTreeMap<&str, &anneal_ci_model::CheckNode> = manifest
            .checks
            .iter()
            .map(|c| (c.id.as_str(), c))
            .collect();
        dag.check_order
            .iter()
            .filter_map(|id| by_id.get(id.as_str()).copied())
            .filter(|c| c.required)
            .collect()
    } else if args.changed {
        let changed_files = git_changed_files_local(&args.source_dir, &args.base_ref)?;
        manifest
            .checks
            .iter()
            .filter(|c| {
                c.input_paths.is_empty()
                    || changed_files.iter().any(|f| {
                        c.input_paths
                            .iter()
                            .any(|sel| path_matches_selector(f, sel))
                    })
            })
            .collect()
    } else {
        return Err(CliError::Validation(
            "specify a `<check_id>`, `--changed`, or `--pr`".to_string(),
        ));
    };

    let backend_kind = parse_backend_kind(&args.backend)?;
    let backend = build_backend(backend_kind);
    let blob_map = parse_blob_dir_args(&args.blob_dirs)?;
    let mut outcomes = Vec::new();

    for check in selected {
        let instance_id = format_instance_id(&check.id, args.shard.as_deref());
        let check_scratch = scratch_base.join(sanitize_filename(&instance_id));
        let mut env_vars = check.env_vars.clone();
        if let Some(shard) = &args.shard {
            env_vars.insert("ANNEAL_CI_SHARD".to_string(), shard.clone());
        }
        let command = if check.command.is_empty() {
            vec!["/bin/true".to_string()]
        } else {
            check.command.clone()
        };
        let mut spec = SandboxSpec::new(&args.source_dir, &check_scratch, command);
        spec.work_mount = manifest.sandbox.work_mount.clone();
        spec.scratch_mount = manifest.sandbox.scratch_mount.clone();
        spec.nextest_target_dir = manifest.sandbox.nextest_target_dir.clone();
        spec.rootfs_dir = args.rootfs_dir.clone();
        spec.bwrap_path = args.bwrap.clone();
        spec.oci_image = args.oci_image.clone();
        spec.env_vars = env_vars;
        spec.timeout = Duration::from_secs(
            check
                .timeout_secs
                .unwrap_or(manifest.sandbox.default_timeout_secs),
        );
        for blob_id in &check.data_blobs {
            if let Some(blob_node) = manifest.data_blobs.get(blob_id)
                && let Some(host_p) = blob_map.get(blob_id)
            {
                spec.data_blobs.push(ReadOnlyMount {
                    host_path: host_p.clone(),
                    sandbox_path: blob_node.mount_path.clone(),
                });
            }
        }
        let res = backend.execute(&spec)?;
        outcomes.push((instance_id.clone(), res.exit_code, res.tainted));
        if res.exit_code != 0 || res.timed_out {
            if let Some((stream_label, tail)) =
                format_failure_tail(&res.stderr, &res.stdout, MAX_SUMMARY_STDERR_LINES)
            {
                eprintln!(
                    "--- [{instance_id}] {stream_label} tail (last <= {MAX_SUMMARY_STDERR_LINES} lines) ---\n{tail}\n--- end [{instance_id}] {stream_label} ---"
                );
            }
            return Err(CliError::CheckFailed {
                check_id: instance_id,
                exit_code: res.exit_code,
            });
        }
    }

    if let Some(meta_out) = &args.meta_out {
        if let Some(parent) = meta_out.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent).map_err(|source| CliError::Io {
                path: Some(parent.to_path_buf()),
                source,
            })?;
        }
        fs::write(meta_out, serde_json::to_string_pretty(&outcomes)?).map_err(|source| {
            CliError::Io {
                path: Some(meta_out.clone()),
                source,
            }
        })?;
    }

    Ok(outcomes)
}

pub(crate) fn format_instance_id(check_id: &str, shard: Option<&str>) -> String {
    match shard {
        Some(s) => format!("{check_id} ({s})"),
        None => check_id.to_string(),
    }
}

/// Select captured child `stderr` (falling back to `stdout` when `stderr` is
/// empty),
/// capped to the last `max_lines` lines for local failure diagnostics.
pub fn format_failure_tail(
    stderr: &str,
    stdout: &str,
    max_lines: usize,
) -> Option<(&'static str, String)> {
    let (stream_label, raw) = if !stderr.trim().is_empty() {
        ("stderr", stderr)
    } else {
        let stripped = stdout
            .strip_prefix(&format!("{TAINTED_BANNER}\n"))
            .or_else(|| stdout.strip_prefix(TAINTED_BANNER))
            .unwrap_or(stdout);
        if !stripped.trim().is_empty() {
            ("stdout", stripped)
        } else {
            return None;
        }
    };
    let lines: Vec<&str> = raw.lines().collect();
    let start = lines.len().saturating_sub(max_lines);
    Some((stream_label, lines[start..].join("\n")))
}

/// Format structured `$GITHUB_STEP_SUMMARY` with `<= 80`-line stderr tail and
/// 1-line repro command.
pub fn render_check_summary(meta: &CheckMetaDocument, stderr: &str) -> String {
    let repro = match &meta.shard {
        Some(s) => format!("./ci/anneal-ci local {} --shard {s}", meta.base_check_id),
        None => format!("./ci/anneal-ci local {}", meta.base_check_id),
    };
    let mut out = format!(
        "### `{}` — `{:?}` (exit `{}`, `{}ms`)\n\n- **Action Digest:** `{}`\n- **Backend:** `{:?}` (tainted=`{}`)\n- **Local Repro:** `{repro}`\n",
        meta.check_id,
        meta.outcome,
        meta.exit_code,
        meta.duration_ms,
        meta.action_digest,
        meta.backend,
        meta.tainted,
    );
    if !stderr.trim().is_empty() {
        let lines: Vec<&str> = stderr.lines().collect();
        let start = lines.len().saturating_sub(MAX_SUMMARY_STDERR_LINES);
        let tail = lines[start..].join("\n");
        out.push_str("\n<details><summary>Stderr tail (last <= 80 lines)</summary>\n\n```text\n");
        out.push_str(&tail);
        out.push_str("\n```\n</details>\n");
    }
    out.push('\n');
    out
}

fn resolve_xdg_cache_dir() -> PathBuf {
    if let Ok(xdg) = std::env::var("XDG_CACHE_HOME")
        && !xdg.trim().is_empty()
    {
        return PathBuf::from(xdg).join("anneal-ci");
    }
    if let Ok(home) = std::env::var("HOME")
        && !home.trim().is_empty()
    {
        return PathBuf::from(home).join(".cache").join("anneal-ci");
    }
    std::env::temp_dir().join("anneal-ci-cache")
}

fn git_changed_files_local(source_dir: &Path, base_ref: &str) -> Result<Vec<String>, CliError> {
    let out = Command::new("git")
        .arg("-C")
        .arg(source_dir)
        .args(["diff", "--name-only", base_ref])
        .output()
        .map_err(|source| CliError::Io {
            path: Some(source_dir.to_path_buf()),
            source,
        })?;
    if !out.status.success() {
        return Ok(Vec::new());
    }
    Ok(String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(ToString::to_string)
        .collect())
}
