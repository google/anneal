// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cargo passthrough execution for `verify cargo` and curated verbs.

use std::{
    collections::BTreeSet,
    ffi::OsString,
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::Command,
};

use serde::Serialize;

use super::{
    cache::{ClaimCache, ClaimCacheKey, ToolFingerprint, compute_claim_key},
    config::{ResolvedUnit, load_anneal_manifest, resolve_verification_units},
    flags::{CuratedVerb, PassthroughCommand},
    joiner::{join_artifacts_with_records, load_invocation_records, parse_cargo_json_stream},
    json_diag::relay_cargo_json_output,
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

/// Outcome returned from [`run_cargo_passthrough`].
#[derive(Debug)]
pub struct PassthroughOutcome {
    pub exit_code: u8,
    pub report: Option<CargoVerifyReport>,
}

/// Execute `cargo anneal verify cargo` (`check` + `ClaimCache`).
pub fn run_cargo_verify<F>(
    opts: &CargoVerifyOptions,
    tools_fp: Option<&ToolFingerprint>,
    verify_unit: F,
) -> Result<CargoVerifyReport, Failure>
where
    F: FnMut(&ResolvedUnit) -> Result<UnitRunResult, Failure>,
{
    validate_extra_cargo_args(&opts.extra_cargo_args)?;
    let raw_args: Vec<OsString> = opts.extra_cargo_args.iter().map(OsString::from).collect();
    let prep = prepare_cargo_context(
        opts.cargo_bin.as_deref(),
        &opts.manifest_path,
        opts.anneal_config.as_deref(),
        opts.refresh_cargo,
        &raw_args,
        opts.recorder_exe.as_deref(),
    )?;
    let out = invoke_cargo_recorded(&prep, &["check"], &raw_args, &[], true)?;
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
    evaluate_stream_and_verify(
        &prep,
        &out.stdout,
        opts.explicit_request.as_deref(),
        opts.explicit_proof_dir.as_deref(),
        opts.allow_build_script,
        opts.no_cache,
        opts.fast_check,
        opts.claim_cache_dir.as_deref(),
        &opts.extra_unstable_features,
        tools_fp,
        verify_unit,
    )
}

/// Execute a Phase 2 curated Cargo passthrough command (`check`/`build`/
/// `test`/`clippy`).
pub fn run_cargo_passthrough<F>(
    cmd: &PassthroughCommand,
    tools_fp: Option<&ToolFingerprint>,
    mut out_stream: &mut impl Write,
    mut err_stream: &mut impl Write,
    verify_unit: F,
) -> Result<PassthroughOutcome, Failure>
where
    F: FnMut(&ResolvedUnit) -> Result<UnitRunResult, Failure>,
{
    if is_cargo_meta_query(&cmd.cargo_args_before_sep) {
        let status = Command::new("cargo")
            .arg(cmd.verb.as_cargo_subcommand())
            .args(&cmd.cargo_args_before_sep)
            .args(trailing_with_sep(&cmd.trailing_args_after_sep))
            .status()
            .map_err(|e| Failure::operational("cargo", format!("failed to run cargo: {e}")))?;
        return Ok(PassthroughOutcome { exit_code: status_to_u8(status), report: None });
    }

    let manifest_path = resolve_manifest_path(cmd.manifest_path.as_deref())?;
    let prep = prepare_cargo_context(
        None,
        &manifest_path,
        cmd.anneal.config.as_deref(),
        cmd.anneal.refresh_cargo,
        &cmd.cargo_args_before_sep,
        None,
    )?;

    if cmd.verb == CuratedVerb::Clippy {
        // Sequential `cargo clippy` first (`cargo-clippy` overwrites
        // `RUSTC_WORKSPACE_WRAPPER`), then `cargo check` with recorder.
        let mut clippy_cmd = Command::new(prep.cargo_bin);
        clippy_cmd
            .current_dir(&prep.manifest_dir)
            .arg("clippy")
            .arg("--manifest-path")
            .arg(&prep.canon_manifest)
            .args(strip_manifest_path_flag(&cmd.cargo_args_before_sep))
            .args(trailing_with_sep(&cmd.trailing_args_after_sep));
        let clippy_out = clippy_cmd.output().map_err(|e| {
            Failure::operational("cargo", format!("failed to spawn cargo clippy: {e}"))
        })?;
        forward_raw_cargo_streams(
            &clippy_out,
            cmd.caller_requests_json,
            &mut out_stream,
            &mut err_stream,
        )?;
        if !clippy_out.status.success() {
            return Ok(PassthroughOutcome {
                exit_code: status_to_u8(clippy_out.status),
                report: None,
            });
        }
    }

    let (phase_subcmd, suppress_relay): (&[&str], bool) = match cmd.verb {
        CuratedVerb::Check => (&["check"], false),
        CuratedVerb::Build => (&["build"], false),
        CuratedVerb::Test => (&["test", "--no-run"], false),
        CuratedVerb::Clippy => (&["check"], true),
    };
    let trailing_during_capture: &[OsString] =
        if matches!(cmd.verb, CuratedVerb::Test | CuratedVerb::Clippy) {
            &[]
        } else {
            &cmd.trailing_args_after_sep
        };
    let cargo_out = invoke_cargo_recorded(
        &prep,
        phase_subcmd,
        &cmd.cargo_args_before_sep,
        trailing_during_capture,
        !has_explicit_message_format(&cmd.cargo_args_before_sep),
    )?;
    if !suppress_relay {
        relay_cargo_json_output(
            &cargo_out.stdout,
            cmd.caller_requests_json,
            &mut out_stream,
            &mut err_stream,
        )
        .map_err(|e| Failure::operational("cargo", format!("cannot write diagnostics: {e}")))?;
        let _ = err_stream.write_all(&cargo_out.stderr);
    }
    if !cargo_out.status.success() {
        return Ok(PassthroughOutcome { exit_code: status_to_u8(cargo_out.status), report: None });
    }

    let report_res = evaluate_stream_and_verify(
        &prep,
        &cargo_out.stdout,
        cmd.anneal.request.as_deref(),
        cmd.anneal.proof_dir.as_deref(),
        cmd.anneal.allow_build_script,
        cmd.anneal.no_cache,
        cmd.anneal.fast_check,
        None,
        &cmd.anneal.allow_unstable_features,
        tools_fp,
        verify_unit,
    );

    let (anneal_code, report_opt) = match report_res {
        Ok(report) => {
            let code = report.exit_code(cmd.anneal.fast_check);
            for u in &report.units {
                if let Some(err) = &u.error {
                    let _ = writeln!(err_stream, "anneal ({}): {err}", u.name);
                }
            }
            (code, Some(report))
        }
        Err(failure) => {
            let _ = writeln!(err_stream, "anneal: {}", failure.message);
            (u8::try_from(failure.code).unwrap_or(2), None)
        }
    };

    if anneal_code != 0 && !cmd.anneal.keep_going && !cmd.anneal.fast_check {
        return Ok(PassthroughOutcome { exit_code: anneal_code, report: report_opt });
    }

    if cmd.verb == CuratedVerb::Test {
        let mut test_cmd = Command::new(prep.cargo_bin);
        test_cmd
            .current_dir(&prep.manifest_dir)
            .arg("test")
            .arg("--manifest-path")
            .arg(&prep.canon_manifest)
            .args(strip_manifest_path_flag(&cmd.cargo_args_before_sep))
            .args(trailing_with_sep(&cmd.trailing_args_after_sep));
        let test_out = test_cmd.output().map_err(|e| {
            Failure::operational("cargo", format!("failed to spawn cargo test: {e}"))
        })?;
        forward_raw_cargo_streams(
            &test_out,
            cmd.caller_requests_json,
            &mut out_stream,
            &mut err_stream,
        )?;
        if !test_out.status.success() {
            return Ok(PassthroughOutcome {
                exit_code: status_to_u8(test_out.status),
                report: report_opt,
            });
        }
    }

    let final_code = if anneal_code != 0 && cmd.anneal.keep_going {
        let _ = writeln!(
            err_stream,
            "WARNING: --anneal-keep-going active (UNVERIFIED_DEV_ONLY, exiting 3)"
        );
        3
    } else if cmd.anneal.fast_check {
        let _ = writeln!(err_stream, "WARNING: --anneal-fast-check active (UNVERIFIED_DEV_ONLY)");
        3
    } else {
        anneal_code
    };
    Ok(PassthroughOutcome { exit_code: final_code, report: report_opt })
}

struct PreparedCargoContext<'a> {
    cargo_bin: &'a Path,
    canon_manifest: PathBuf,
    manifest_dir: PathBuf,
    manifest_info: Option<(PathBuf, super::config::AnnealManifest, String)>,
    ws_meta: WorkspaceMeta,
    record_env_keys: Vec<String>,
    recorder: RecorderSession,
}

fn prepare_cargo_context<'a>(
    cargo_bin_opt: Option<&'a Path>,
    manifest_path: &Path,
    anneal_config: Option<&Path>,
    refresh_cargo: bool,
    cargo_args: &[OsString],
    recorder_exe_override: Option<&Path>,
) -> Result<PreparedCargoContext<'a>, Failure> {
    let cargo_bin = cargo_bin_opt.unwrap_or_else(|| Path::new("cargo"));
    let canon_manifest = fs::canonicalize(manifest_path).map_err(|e| {
        Failure::operational(
            "cargo",
            format!("cannot resolve Cargo manifest {}: {e}", manifest_path.display()),
        )
    })?;
    let manifest_dir = canon_manifest
        .parent()
        .ok_or_else(|| Failure::operational("cargo", "Cargo manifest path has no parent"))?
        .to_path_buf();

    let manifest_info = load_anneal_manifest(anneal_config, &manifest_dir)?;
    let mut record_env_keys = collect_cargo_config_env_keys(&manifest_dir);
    if let Some((_, m, _)) = &manifest_info {
        for u in &m.units {
            record_env_keys.extend(u.record_env_keys.iter().cloned());
        }
    }
    record_env_keys.sort();
    record_env_keys.dedup();

    let ws_meta = load_workspace_metadata(cargo_bin, &canon_manifest, &manifest_dir)?;
    if refresh_cargo {
        let str_args: Vec<String> =
            cargo_args.iter().filter_map(|s| s.to_str().map(ToOwned::to_owned)).collect();
        clean_workspace_packages(
            cargo_bin,
            &canon_manifest,
            &manifest_dir,
            &ws_meta.package_names,
            target_dir_override(&str_args),
        )?;
    }

    let recorder = match recorder_exe_override {
        Some(exe) => RecorderSession::create_for_exe(exe)?,
        None => RecorderSession::create()?,
    };
    Ok(PreparedCargoContext {
        cargo_bin,
        canon_manifest,
        manifest_dir,
        manifest_info,
        ws_meta,
        record_env_keys,
        recorder,
    })
}

fn invoke_cargo_recorded(
    prep: &PreparedCargoContext<'_>,
    subcmd: &[&str],
    cargo_args: &[OsString],
    trailing_args: &[OsString],
    inject_json: bool,
) -> Result<std::process::Output, Failure> {
    let mut cmd = Command::new(prep.cargo_bin);
    cmd.current_dir(&prep.manifest_dir)
        .args(subcmd)
        .arg("--manifest-path")
        .arg(&prep.canon_manifest);
    if inject_json {
        cmd.arg("--message-format=json");
    }
    cmd.args(strip_manifest_path_flag(cargo_args)).args(trailing_with_sep(trailing_args));
    let key_refs: Vec<&str> = prep.record_env_keys.iter().map(String::as_str).collect();
    prep.recorder.apply_to_command(&mut cmd, &key_refs);
    cmd.output().map_err(|e| Failure::operational("cargo", format!("failed to spawn cargo: {e}")))
}

#[allow(clippy::too_many_arguments)]
fn evaluate_stream_and_verify<F>(
    prep: &PreparedCargoContext<'_>,
    cargo_stdout: &[u8],
    explicit_request: Option<&Path>,
    explicit_proof_dir: Option<&Path>,
    allow_build_script: bool,
    no_cache: bool,
    fast_check: bool,
    claim_cache_dir: Option<&Path>,
    extra_unstable_features: &[String],
    tools_fp: Option<&ToolFingerprint>,
    mut verify_unit: F,
) -> Result<CargoVerifyReport, Failure>
where
    F: FnMut(&ResolvedUnit) -> Result<UnitRunResult, Failure>,
{
    let stream = parse_cargo_json_stream(cargo_stdout)
        .map_err(|e| Failure::operational("cargo", e.to_string()))?;
    let records = load_invocation_records(prep.recorder.record_dir())
        .map_err(|e| Failure::operational("cargo", e.to_string()))?;
    let joined = join_artifacts_with_records(&stream, &records, &prep.ws_meta.package_ids)
        .map_err(|e| Failure::operational("cargo", e.to_string()))?;

    let observed_rustc = joined.first().and_then(|j| query_rustc_version(&j.invocation.rustc_path));
    let resolved = resolve_verification_units(
        &joined,
        prep.manifest_info.as_ref(),
        explicit_request,
        explicit_proof_dir,
        allow_build_script,
        observed_rustc.as_deref(),
    )?;

    let cache = ClaimCache::new(
        claim_cache_dir
            .map(Path::to_path_buf)
            .unwrap_or_else(|| ClaimCache::default_root(&prep.manifest_dir)),
    );
    let manifest_sha = prep.manifest_info.as_ref().map(|(_, _, sha)| sha.as_str());

    let mut reports = Vec::with_capacity(resolved.len());
    let mut cache_hits = 0usize;
    let mut cache_misses = 0usize;

    for unit in &resolved {
        let cache_key: Option<ClaimCacheKey> = if !no_cache && !fast_check {
            match tools_fp {
                Some(fp) => {
                    Some(compute_claim_key(unit, manifest_sha, fp, extra_unstable_features)?)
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
    } else if fast_check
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

fn resolve_manifest_path(explicit: Option<&Path>) -> Result<PathBuf, Failure> {
    if let Some(p) = explicit {
        return Ok(p.to_path_buf());
    }
    let out = Command::new("cargo").args(["locate-project", "--message-format=plain"]).output();
    if let Ok(res) = out
        && res.status.success()
    {
        let text = String::from_utf8_lossy(&res.stdout).trim().to_owned();
        if !text.is_empty() {
            return Ok(PathBuf::from(text));
        }
    }
    Ok(PathBuf::from("Cargo.toml"))
}

fn trailing_with_sep(args: &[OsString]) -> Vec<OsString> {
    if args.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(args.len() + 1);
    out.push(OsString::from("--"));
    out.extend_from_slice(args);
    out
}

fn forward_raw_cargo_streams(
    output: &std::process::Output,
    caller_requests_json: bool,
    out_stream: &mut impl Write,
    err_stream: &mut impl Write,
) -> Result<(), Failure> {
    if caller_requests_json {
        let _ = out_stream.write_all(&output.stdout);
        let _ = err_stream.write_all(&output.stderr);
    } else {
        let _ = err_stream.write_all(&output.stdout);
        let _ = err_stream.write_all(&output.stderr);
    }
    Ok(())
}

fn is_cargo_meta_query(args: &[OsString]) -> bool {
    args.iter().any(|a| matches!(a.to_str(), Some("-h" | "--help" | "-V" | "--version" | "--list")))
}

fn strip_manifest_path_flag(args: &[OsString]) -> Vec<OsString> {
    let mut out = Vec::with_capacity(args.len());
    let mut i = 0usize;
    while i < args.len() {
        if let Some(s) = args[i].to_str() {
            if s == "--manifest-path" {
                i += 2;
                continue;
            }
            if s.starts_with("--manifest-path=") {
                i += 1;
                continue;
            }
        }
        out.push(args[i].clone());
        i += 1;
    }
    out
}

fn has_explicit_message_format(args: &[OsString]) -> bool {
    args.iter().any(|a| {
        a.to_str().is_some_and(|s| s == "--message-format" || s.starts_with("--message-format="))
    })
}

fn status_to_u8(status: std::process::ExitStatus) -> u8 {
    match status.code().and_then(|c| u8::try_from(c).ok()) {
        Some(c) if c != 0 => c,
        Some(_) => 0,
        None => 101,
    }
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
