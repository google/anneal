// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Phase 1 Cargo verification orchestration (`cargo anneal verify cargo`).

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use serde::Serialize;

use super::{
    cache::{ClaimCache, ClaimCacheKey, ToolFingerprint, compute_claim_key},
    config::{ResolvedUnit, load_anneal_manifest, resolve_verification_units},
    joiner::{join_artifacts_with_records, load_invocation_records, parse_cargo_json_stream},
    recorder::RecorderSession,
};
use crate::{
    core::{Failure, sanitize_inline_string},
    sys_util::SafeFs,
};

const MAX_CARGO_CONFIG_BYTES: u64 = 1024 * 1024;

/// Inputs configuring one `cargo anneal verify cargo` execution.
#[derive(Debug, Clone)]
pub struct CargoVerifyOptions {
    pub manifest_path: PathBuf,
    pub anneal_config: Option<PathBuf>,
    pub explicit_request: Option<PathBuf>,
    pub explicit_proof_dir: Option<PathBuf>,
    pub refresh_cargo: bool,
    pub allow_build_script: bool,
    pub no_cache: bool,
    pub fast_check: bool,
    pub cargo_bin: Option<PathBuf>,
    pub recorder_exe: Option<PathBuf>,
    pub claim_cache_dir: Option<PathBuf>,
    pub extra_cargo_args: Vec<String>,
    pub extra_unstable_features: Vec<String>,
}

/// Outcome of verifying one resolved Cargo unit through `verify`.
#[derive(Debug, Clone)]
pub enum UnitRunResult {
    Verified(serde_json::Value),
    FastCheckDevOnly { crate_name: String, sandbox: String },
}

/// Disposition recorded for a single verification unit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum UnitDisposition {
    Verified,
    Cached,
    FastCheckDevOnly,
    ProofFailed,
    ToolFailed,
}

/// Per-unit result returned inside [`CargoVerifyReport`].
#[derive(Debug, Clone, Serialize)]
pub struct UnitReport {
    pub name: String,
    pub crate_name: String,
    pub disposition: UnitDisposition,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cache_key: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub receipt: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Aggregate result across all verified units in one Cargo run.
#[derive(Debug, Clone, Serialize)]
pub struct CargoVerifyReport {
    pub schema_version: u32,
    pub status: String,
    pub cache_hits: usize,
    pub cache_misses: usize,
    pub units: Vec<UnitReport>,
}

impl CargoVerifyReport {
    /// Exit code matching `cargo anneal verify` (`0`, `1`, `2`, or `3`).
    pub fn exit_code(&self, fast_check: bool) -> u8 {
        if self.units.iter().any(|u| u.disposition == UnitDisposition::ToolFailed) {
            return 2;
        }
        if self.units.iter().any(|u| u.disposition == UnitDisposition::ProofFailed) {
            return 1;
        }
        if fast_check
            || self.units.iter().any(|u| u.disposition == UnitDisposition::FastCheckDevOnly)
        {
            return 3;
        }
        0
    }
}

/// Execute Cargo invocation capture, artifact joining, caching, and proofs.
pub fn run_cargo_verify<F>(
    opts: &CargoVerifyOptions,
    tools_fp: Option<&ToolFingerprint>,
    mut verify_unit: F,
) -> Result<CargoVerifyReport, Failure>
where
    F: FnMut(&ResolvedUnit) -> Result<UnitRunResult, Failure>,
{
    validate_extra_cargo_args(&opts.extra_cargo_args)?;
    let canon_manifest = fs::canonicalize(&opts.manifest_path).map_err(|e| {
        Failure::operational(
            "cargo",
            format!("cannot resolve Cargo manifest {}: {e}", opts.manifest_path.display()),
        )
    })?;
    let manifest_dir = canon_manifest.parent().ok_or_else(|| {
        Failure::operational("cargo", "Cargo manifest path has no parent directory")
    })?;
    let cargo_bin = opts.cargo_bin.as_deref().unwrap_or_else(|| Path::new("cargo"));

    let manifest_info = load_anneal_manifest(opts.anneal_config.as_deref(), manifest_dir)?;
    let mut record_env_keys = collect_cargo_config_env_keys(manifest_dir);
    if let Some((_, m, _)) = &manifest_info {
        for u in &m.units {
            record_env_keys.extend(u.record_env_keys.iter().cloned());
        }
    }
    record_env_keys.sort();
    record_env_keys.dedup();
    let record_key_refs: Vec<&str> = record_env_keys.iter().map(String::as_str).collect();

    let ws_meta = load_workspace_metadata(cargo_bin, &canon_manifest, manifest_dir)?;
    if opts.refresh_cargo {
        clean_workspace_packages(
            cargo_bin,
            &canon_manifest,
            manifest_dir,
            &ws_meta.package_names,
            target_dir_override(&opts.extra_cargo_args),
        )?;
    }

    let recorder = match opts.recorder_exe.as_deref() {
        Some(exe) => RecorderSession::create_for_exe(exe)?,
        None => RecorderSession::create()?,
    };
    let mut check_cmd = Command::new(cargo_bin);
    check_cmd
        .current_dir(manifest_dir)
        .arg("check")
        .arg("--manifest-path")
        .arg(&canon_manifest)
        .arg("--message-format=json")
        .args(&opts.extra_cargo_args);
    recorder.apply_to_command(&mut check_cmd, &record_key_refs);

    let out = check_cmd
        .output()
        .map_err(|e| Failure::operational("cargo", format!("failed to spawn cargo check: {e}")))?;
    if !out.status.success() {
        let stderr_tail = tail_sanitized_stderr(&out.stderr);
        return Err(Failure::operational(
            "cargo",
            format!(
                "cargo check exited with {}{}",
                out.status.code().map_or_else(|| "signal".to_owned(), |c| c.to_string()),
                if stderr_tail.is_empty() { String::new() } else { format!(": {stderr_tail}") }
            ),
        ));
    }

    let stream = parse_cargo_json_stream(&out.stdout)
        .map_err(|e| Failure::operational("cargo", e.to_string()))?;
    let records = load_invocation_records(recorder.record_dir())
        .map_err(|e| Failure::operational("cargo", e.to_string()))?;
    let joined = join_artifacts_with_records(&stream, &records, &ws_meta.package_ids)
        .map_err(|e| Failure::operational("cargo", e.to_string()))?;

    let observed_rustc = joined.first().and_then(|j| query_rustc_version(&j.invocation.rustc_path));
    let resolved = resolve_verification_units(
        &joined,
        manifest_info.as_ref(),
        opts.explicit_request.as_deref(),
        opts.explicit_proof_dir.as_deref(),
        opts.allow_build_script,
        observed_rustc.as_deref(),
    )?;

    let cache = ClaimCache::new(
        opts.claim_cache_dir.clone().unwrap_or_else(|| ClaimCache::default_root(manifest_dir)),
    );
    let manifest_sha = manifest_info.as_ref().map(|(_, _, sha)| sha.as_str());

    let mut reports = Vec::with_capacity(resolved.len());
    let mut cache_hits = 0usize;
    let mut cache_misses = 0usize;

    for unit in &resolved {
        let cache_key: Option<ClaimCacheKey> = if !opts.no_cache && !opts.fast_check {
            match tools_fp {
                Some(fp) => {
                    Some(compute_claim_key(unit, manifest_sha, fp, &opts.extra_unstable_features)?)
                }
                None => None,
            }
        } else {
            None
        };

        if let Some(key) = &cache_key
            && let Some(receipt) = cache.get(&unit.name, key)
        {
            cache_hits += 1;
            reports.push(UnitReport {
                name: unit.name.clone(),
                crate_name: unit.joined.invocation.crate_name.clone(),
                disposition: UnitDisposition::Cached,
                cache_key: Some(key.composite.clone()),
                receipt: Some(receipt),
                error: None,
            });
            continue;
        }

        cache_misses += 1;
        let key_hex = cache_key.as_ref().map(|k| k.composite.clone());
        match verify_unit(unit) {
            Ok(UnitRunResult::Verified(receipt)) => {
                if let Some(key) = &cache_key {
                    cache.put(&unit.name, key, &receipt)?;
                }
                reports.push(UnitReport {
                    name: unit.name.clone(),
                    crate_name: unit.joined.invocation.crate_name.clone(),
                    disposition: UnitDisposition::Verified,
                    cache_key: key_hex,
                    receipt: Some(receipt),
                    error: None,
                });
            }
            Ok(UnitRunResult::FastCheckDevOnly { crate_name, sandbox }) => {
                reports.push(UnitReport {
                    name: unit.name.clone(),
                    crate_name,
                    disposition: UnitDisposition::FastCheckDevOnly,
                    cache_key: None,
                    receipt: Some(serde_json::json!({
                        "status": "unverified_dev_only",
                        "elaboration_sandbox": sandbox,
                    })),
                    error: None,
                });
            }
            Err(failure) => {
                let disp = if failure.code == 1 {
                    UnitDisposition::ProofFailed
                } else {
                    UnitDisposition::ToolFailed
                };
                reports.push(UnitReport {
                    name: unit.name.clone(),
                    crate_name: unit.joined.invocation.crate_name.clone(),
                    disposition: disp,
                    cache_key: key_hex,
                    receipt: None,
                    error: Some(failure.message),
                });
            }
        }
    }

    let status = if reports.iter().any(|r| r.disposition == UnitDisposition::ToolFailed) {
        "tool_failed"
    } else if reports.iter().any(|r| r.disposition == UnitDisposition::ProofFailed) {
        "proof_failed"
    } else if opts.fast_check
        || reports.iter().any(|r| r.disposition == UnitDisposition::FastCheckDevOnly)
    {
        "unverified_dev_only"
    } else {
        "verified"
    };

    Ok(CargoVerifyReport {
        schema_version: 1,
        status: status.to_owned(),
        cache_hits,
        cache_misses,
        units: reports,
    })
}

struct WorkspaceMeta {
    package_ids: BTreeSet<String>,
    package_names: Vec<String>,
}

fn load_workspace_metadata(
    cargo_bin: &Path,
    manifest: &Path,
    cwd: &Path,
) -> Result<WorkspaceMeta, Failure> {
    let out = Command::new(cargo_bin)
        .current_dir(cwd)
        .args(["metadata", "--no-deps", "--format-version=1", "--manifest-path"])
        .arg(manifest)
        .output()
        .map_err(|e| Failure::operational("cargo", format!("failed to run cargo metadata: {e}")))?;
    if !out.status.success() {
        return Err(Failure::operational(
            "cargo",
            format!("cargo metadata failed: {}", tail_sanitized_stderr(&out.stderr)),
        ));
    }
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).map_err(|e| {
        Failure::operational("cargo", format!("malformed cargo metadata JSON: {e}"))
    })?;
    let package_ids: BTreeSet<String> = val["workspace_members"]
        .as_array()
        .ok_or_else(|| Failure::operational("cargo", "missing workspace_members in metadata"))?
        .iter()
        .filter_map(|v| v.as_str().map(ToOwned::to_owned))
        .collect();
    let package_names: Vec<String> = val["packages"]
        .as_array()
        .map(|arr| {
            arr.iter()
                .filter(|p| p["id"].as_str().is_some_and(|id| package_ids.contains(id)))
                .filter_map(|p| p["name"].as_str().map(ToOwned::to_owned))
                .collect()
        })
        .unwrap_or_default();
    Ok(WorkspaceMeta { package_ids, package_names })
}

fn clean_workspace_packages(
    cargo_bin: &Path,
    manifest: &Path,
    cwd: &Path,
    packages: &[String],
    target_dir: Option<&Path>,
) -> Result<(), Failure> {
    if packages.is_empty() {
        return Ok(());
    }
    let mut cmd = Command::new(cargo_bin);
    cmd.current_dir(cwd).arg("clean").arg("--manifest-path").arg(manifest);
    if let Some(td) = target_dir {
        cmd.arg("--target-dir").arg(td);
    }
    for pkg in packages {
        cmd.arg("-p").arg(pkg);
    }
    let out = cmd
        .output()
        .map_err(|e| Failure::operational("cargo", format!("failed to run cargo clean: {e}")))?;
    if !out.status.success() {
        return Err(Failure::operational(
            "cargo",
            format!("cargo clean failed: {}", tail_sanitized_stderr(&out.stderr)),
        ));
    }
    Ok(())
}

fn validate_extra_cargo_args(args: &[String]) -> Result<(), Failure> {
    for arg in args {
        if arg == "--manifest-path"
            || arg.starts_with("--manifest-path=")
            || arg == "--message-format"
            || arg.starts_with("--message-format=")
        {
            return Err(Failure::operational(
                "cargo",
                format!(
                    "`{arg}` cannot be passed after `--`; use `--manifest-path` before `cargo`"
                ),
            ));
        }
    }
    Ok(())
}

fn target_dir_override(args: &[String]) -> Option<&Path> {
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == "--target-dir"
            && let Some(val) = args.get(i + 1)
        {
            return Some(Path::new(val));
        }
        if let Some(val) = args[i].strip_prefix("--target-dir=") {
            return Some(Path::new(val));
        }
        i += 1;
    }
    None
}

fn collect_cargo_config_env_keys(manifest_dir: &Path) -> Vec<String> {
    let mut keys = Vec::new();
    let cfg_path = manifest_dir.join(".cargo").join("config.toml");
    let Ok(text) = SafeFs::read_regular_string_capped(&cfg_path, MAX_CARGO_CONFIG_BYTES, "cargo")
    else {
        return keys;
    };
    let mut in_env = false;
    for raw in text.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            in_env = line[1..line.len() - 1].trim() == "env";
            continue;
        }
        if in_env && let Some((k, _)) = line.split_once('=') {
            let key = k.trim();
            if !key.is_empty() {
                keys.push(key.to_owned());
            }
        }
    }
    keys
}

fn query_rustc_version(rustc: &Path) -> Option<String> {
    let out = Command::new(rustc).arg("-V").output().ok()?;
    if !out.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

fn tail_sanitized_stderr(stderr: &[u8]) -> String {
    let text = String::from_utf8_lossy(stderr);
    let tail: Vec<&str> = text.lines().rev().take(6).collect();
    let joined: String = tail.into_iter().rev().collect::<Vec<_>>().join(" | ");
    sanitize_inline_string(&joined)
}
