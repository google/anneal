// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `RUSTC_WORKSPACE_WRAPPER` invocation recorder
//! (`anneal-cargo-invocation-v1`).
//!
//! Invoked when Cargo runs `rustc` via a private `anneal-cargo-recorder`
//! wrapper link. Records compiler flags and safe Cargo metadata atomically
//! without mutating `.d` dep-info files or altering Cargo outputs.

use std::{
    collections::BTreeMap,
    ffi::{OsStr, OsString},
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    sync::atomic::{AtomicU64, Ordering},
};

use serde::{Deserialize, Serialize};
use tempfile::TempDir;

use crate::{
    core::{Failure, sha256_bytes},
    sys_util::SafeFs,
};

/// Directory where recorder writes invocation JSON records (`0o700`).
pub const RECORD_DIR_ENV: &str = "ANNEAL_RECORD_DIR";
/// Prior `RUSTC_WORKSPACE_WRAPPER` preserved and chained by recorder.
pub const PREV_WORKSPACE_WRAPPER_ENV: &str = "ANNEAL_PREV_RUSTC_WORKSPACE_WRAPPER";
/// Optional comma-separated list of extra compile-time env keys to capture.
pub const RECORD_ENV_KEYS_ENV: &str = "ANNEAL_RECORD_ENV_KEYS";

/// Recorder binary stem checked on `argv[0]` before enabling wrapper mode.
pub const RECORDER_BIN_STEM: &str = "anneal-cargo-recorder";
/// Schema identifier persisted in each recorded `rustc` invocation file.
pub const RECORD_SCHEMA_ID: &str = "anneal-cargo-invocation-v1";
/// Schema version for [`CargoRustcInvocation`].
pub const RECORD_SCHEMA_VERSION: u32 = 1;

const MAX_ARGFILE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_ARGFILE_DEPTH: usize = 2;
static NEXT_RECORD_SEQ: AtomicU64 = AtomicU64::new(0);

/// Recorded `--extern` argument parsed from a `rustc` command line.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExternArg {
    pub raw: String,
    pub name: String,
    pub path: Option<String>,
}

/// Complete record of one successful workspace `rustc` invocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CargoRustcInvocation {
    pub schema: String,
    pub schema_version: u32,
    pub rustc_path: PathBuf,
    pub cwd: Option<PathBuf>,
    pub crate_name: String,
    pub crate_root: PathBuf,
    pub crate_types: Vec<String>,
    pub is_test: bool,
    pub edition: Option<String>,
    pub target: Option<String>,
    pub panic: Option<String>,
    pub overflow_checks: Option<bool>,
    pub metadata_hash: Option<String>,
    pub extra_filename: Option<String>,
    pub out_dir: Option<PathBuf>,
    pub sysroot: Option<PathBuf>,
    pub emit: Vec<String>,
    pub cfgs: Vec<String>,
    pub check_cfgs: Vec<String>,
    pub env_set: BTreeMap<String, String>,
    pub cargo_env: BTreeMap<String, String>,
    pub library_dirs: Vec<String>,
    pub link_libs: Vec<String>,
    pub externs: Vec<ExternArg>,
    pub remap_path_prefixes: Vec<String>,
    pub unstable_flags: Vec<String>,
    pub codegen_flags: Vec<String>,
    pub raw_args: Vec<String>,
}

/// Ephemeral workspace directory and wrapper binary for a Cargo run.
pub struct RecorderSession {
    root: TempDir,
    wrapper_path: PathBuf,
    records_dir: PathBuf,
}

impl RecorderSession {
    /// Allocate a private `0o700` session directory and wrapper link/binary
    /// pointing to [`std::env::current_exe`].
    pub fn create() -> Result<Self, Failure> {
        let exe = std::env::current_exe().map_err(|e| {
            Failure::operational("cargo", format!("cannot resolve current_exe: {e}"))
        })?;
        Self::create_for_exe(&exe)
    }

    /// Allocate a private `0o700` session directory wrapping `exe`.
    pub fn create_for_exe(exe: &Path) -> Result<Self, Failure> {
        let root = tempfile::Builder::new()
            .prefix("anneal-cargo-rec-")
            .tempdir()
            .map_err(|e| Failure::operational("cargo", format!("cannot create record dir: {e}")))?;
        SafeFs::set_mode(root.path(), 0o700, "cargo")?;
        let records_dir = root.path().join("records");
        let wrapper_dir = root.path().join("wrapper");
        SafeFs::create_dir_mode(&records_dir, 0o700, "cargo")?;
        SafeFs::create_dir_mode(&root.path().join("by-target"), 0o700, "cargo")?;
        SafeFs::create_dir_mode(&wrapper_dir, 0o700, "cargo")?;

        let bin_name = format!("{RECORDER_BIN_STEM}{}", std::env::consts::EXE_SUFFIX);
        let wrapper_path = wrapper_dir.join(bin_name);
        link_or_copy_wrapper(exe, &wrapper_path)?;
        Ok(Self { root, wrapper_path, records_dir })
    }

    /// Directory holding recorded JSON invocation files.
    pub fn record_dir(&self) -> &Path {
        self.root.path()
    }

    /// Path to `records/` inside [`Self::record_dir`].
    pub fn records_subdir(&self) -> &Path {
        &self.records_dir
    }

    /// Path to the `anneal-cargo-recorder` executable passed to Cargo.
    pub fn wrapper_path(&self) -> &Path {
        &self.wrapper_path
    }

    /// Configure `cmd` to run Cargo with workspace `rustc` recording enabled.
    ///
    /// Leaves `RUSTC_WRAPPER` untouched and forwards any existing
    /// `RUSTC_WORKSPACE_WRAPPER` through [`PREV_WORKSPACE_WRAPPER_ENV`].
    pub fn apply_to_command(&self, cmd: &mut Command, extra_env_keys: &[&str]) {
        cmd.env("RUSTC_WORKSPACE_WRAPPER", &self.wrapper_path);
        cmd.env(RECORD_DIR_ENV, self.root.path());
        if let Some(prev) = std::env::var_os("RUSTC_WORKSPACE_WRAPPER")
            && !prev.is_empty()
            && Path::new(&prev) != self.wrapper_path
        {
            cmd.env(PREV_WORKSPACE_WRAPPER_ENV, prev);
        } else {
            cmd.env_remove(PREV_WORKSPACE_WRAPPER_ENV);
        }
        if extra_env_keys.is_empty() {
            cmd.env_remove(RECORD_ENV_KEYS_ENV);
        } else {
            cmd.env(RECORD_ENV_KEYS_ENV, extra_env_keys.join(","));
        }
    }
}

#[cfg(unix)]
fn link_or_copy_wrapper(exe: &Path, wrapper_path: &Path) -> Result<(), Failure> {
    std::os::unix::fs::symlink(exe, wrapper_path).map_err(|e| {
        Failure::operational(
            "cargo",
            format!("cannot symlink wrapper {}: {e}", wrapper_path.display()),
        )
    })
}

#[cfg(not(unix))]
fn link_or_copy_wrapper(exe: &Path, wrapper_path: &Path) -> Result<(), Failure> {
    fs::copy(exe, wrapper_path).map_err(|e| {
        Failure::operational(
            "cargo",
            format!("cannot copy wrapper {}: {e}", wrapper_path.display()),
        )
    })?;
    Ok(())
}

/// True only when invoked as `anneal-cargo-recorder[.exe]`.
pub fn is_recorder_invocation() -> bool {
    std::env::args_os()
        .next()
        .and_then(|arg0| Path::new(&arg0).file_stem().map(|s| s == OsStr::new(RECORDER_BIN_STEM)))
        .unwrap_or(false)
}

/// Wrapper entrypoint invoked by Cargo via `RUSTC_WORKSPACE_WRAPPER`.
pub fn main_from_env() -> ExitCode {
    let args: Vec<OsString> = std::env::args_os().collect();
    if args.len() < 2 {
        eprintln!("anneal-cargo-recorder: expected `<rustc> [ARGS...]`");
        return ExitCode::from(2);
    }
    let Some(record_dir) = std::env::var_os(RECORD_DIR_ENV).filter(|v| !v.is_empty()) else {
        eprintln!("anneal-cargo-recorder: {RECORD_DIR_ENV} must be set");
        return ExitCode::from(2);
    };
    let rustc_path = PathBuf::from(&args[1]);
    let rustc_args = &args[2..];

    let status = match run_wrapped_rustc(&rustc_path, rustc_args) {
        Ok(status) => status,
        Err(msg) => {
            eprintln!("anneal-cargo-recorder: {msg}");
            return ExitCode::from(2);
        }
    };
    if !status.success() {
        return exit_code_from_status(status);
    }

    let cwd = std::env::current_dir().ok();
    let cargo_env = capture_safe_cargo_env();
    match parse_rustc_invocation(&rustc_path, rustc_args, cwd.as_deref(), cargo_env) {
        Ok(Some(record)) => {
            if let Err(err) = write_invocation_record(Path::new(&record_dir), &record) {
                eprintln!("anneal-cargo-recorder: {err}");
                return ExitCode::from(2);
            }
        }
        Ok(None) => {}
        Err(err) => {
            eprintln!("anneal-cargo-recorder: {err}");
            return ExitCode::from(2);
        }
    }
    ExitCode::SUCCESS
}

fn run_wrapped_rustc(rustc: &Path, args: &[OsString]) -> Result<std::process::ExitStatus, String> {
    let mut cmd = if let Some(prev) =
        std::env::var_os(PREV_WORKSPACE_WRAPPER_ENV).filter(|v| !v.is_empty())
    {
        let mut c = Command::new(prev);
        c.arg(rustc);
        c
    } else {
        Command::new(rustc)
    };
    cmd.args(args);
    cmd.status().map_err(|e| format!("failed to execute {}: {e}", rustc.display()))
}

fn exit_code_from_status(status: std::process::ExitStatus) -> ExitCode {
    match status.code().and_then(|c| u8::try_from(c).ok()) {
        Some(code) if code != 0 => ExitCode::from(code),
        _ => ExitCode::from(1),
    }
}

fn capture_safe_cargo_env() -> BTreeMap<String, String> {
    let mut extra_keys: Vec<String> = std::env::var(RECORD_ENV_KEYS_ENV)
        .unwrap_or_default()
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(ToOwned::to_owned)
        .collect();
    extra_keys.sort();
    extra_keys.dedup();

    let mut out = BTreeMap::new();
    for (k, v) in std::env::vars() {
        let capture = k.starts_with("CARGO_PKG_")
            || matches!(
                k.as_str(),
                "CARGO_CRATE_NAME" | "CARGO_BIN_NAME" | "CARGO_PRIMARY_PACKAGE"
            )
            || extra_keys.binary_search(&k).is_ok();
        if capture {
            out.insert(k, v);
        }
    }
    out
}

/// Expand `@argfile` response files safely up to [`MAX_ARGFILE_DEPTH`].
fn expand_response_files(args: &[OsString], depth: usize) -> Result<Vec<String>, String> {
    let mut out = Vec::with_capacity(args.len());
    for raw in args {
        let text = raw
            .to_str()
            .ok_or_else(|| format!("non-UTF-8 rustc argument: {}", raw.to_string_lossy()))?;
        if let Some(argfile) = text.strip_prefix('@') {
            if depth >= MAX_ARGFILE_DEPTH {
                return Err(format!("response file nesting exceeded limit at `{text}`"));
            }
            if argfile.is_empty() {
                return Err("empty `@` response-file argument".to_owned());
            }
            let content =
                SafeFs::read_regular_string_capped(Path::new(argfile), MAX_ARGFILE_BYTES, "cargo")
                    .map_err(|e| e.message)?;
            let nested: Vec<OsString> =
                content.lines().filter(|l| !l.is_empty()).map(OsString::from).collect();
            out.extend(expand_response_files(&nested, depth + 1)?);
        } else {
            out.push(text.to_owned());
        }
    }
    Ok(out)
}

/// Parse one `rustc` command line; returns `Ok(None)` for compiler probes.
pub fn parse_rustc_invocation(
    rustc_path: &Path,
    raw_os_args: &[OsString],
    cwd: Option<&Path>,
    cargo_env: BTreeMap<String, String>,
) -> Result<Option<CargoRustcInvocation>, String> {
    let args = expand_response_files(raw_os_args, 0)?;
    if is_compiler_probe(&args) {
        return Ok(None);
    }

    let mut crate_name: Option<String> = None;
    let mut crate_root: Option<PathBuf> = None;
    let mut crate_types = Vec::new();
    let mut is_test = false;
    let mut edition = None;
    let mut target = None;
    let mut panic = None;
    let mut overflow_checks = None;
    let mut metadata_hash = None;
    let mut extra_filename = None;
    let mut out_dir = None;
    let mut sysroot = None;
    let mut emit = Vec::new();
    let mut cfgs = Vec::new();
    let mut check_cfgs = Vec::new();
    let mut env_set = BTreeMap::new();
    let mut library_dirs = Vec::new();
    let mut link_libs = Vec::new();
    let mut externs = Vec::new();
    let mut remap_path_prefixes = Vec::new();
    let mut unstable_flags = Vec::new();
    let mut codegen_flags = Vec::new();

    let mut i = 0usize;
    while i < args.len() {
        let arg = &args[i];
        if let Some(val) = take_opt(&args, &mut i, "--crate-name")? {
            crate_name = Some(val);
        } else if let Some(val) = take_opt(&args, &mut i, "--crate-type")? {
            crate_types.extend(val.split(',').filter(|s| !s.is_empty()).map(ToOwned::to_owned));
        } else if let Some(val) = take_opt(&args, &mut i, "--edition")? {
            edition = Some(val);
        } else if let Some(val) = take_opt(&args, &mut i, "--target")? {
            target = Some(val);
        } else if let Some(val) = take_opt(&args, &mut i, "--out-dir")? {
            out_dir = Some(PathBuf::from(val));
        } else if let Some(val) = take_opt(&args, &mut i, "--sysroot")? {
            sysroot = Some(PathBuf::from(val));
        } else if let Some(val) = take_opt(&args, &mut i, "--emit")? {
            emit.extend(val.split(',').filter(|s| !s.is_empty()).map(ToOwned::to_owned));
        } else if let Some(val) = take_opt(&args, &mut i, "--cfg")? {
            cfgs.push(val);
        } else if let Some(val) = take_opt(&args, &mut i, "--check-cfg")? {
            check_cfgs.push(val);
        } else if let Some(val) = take_opt(&args, &mut i, "--env-set")? {
            let (k, v) = val
                .split_once('=')
                .ok_or_else(|| format!("malformed `--env-set` value `{val}`"))?;
            env_set.insert(k.to_owned(), v.to_owned());
        } else if let Some(val) = take_opt(&args, &mut i, "--extern")? {
            externs.push(parse_extern_arg(&val)?);
        } else if let Some(val) = take_opt(&args, &mut i, "--remap-path-prefix")? {
            remap_path_prefixes.push(val);
        } else if let Some(val) = match take_opt(&args, &mut i, "--codegen")? {
            Some(v) => Some(v),
            None => take_short_opt(&args, &mut i, "-C")?,
        } {
            apply_codegen_flag(
                &val,
                &mut panic,
                &mut overflow_checks,
                &mut metadata_hash,
                &mut extra_filename,
                &mut codegen_flags,
            )?;
        } else if let Some(val) = take_short_opt(&args, &mut i, "-L")? {
            library_dirs.push(val);
        } else if let Some(val) = take_short_opt(&args, &mut i, "-l")? {
            link_libs.push(val);
        } else if let Some(val) = take_short_opt(&args, &mut i, "-Z")? {
            unstable_flags.push(val);
        } else if arg == "--test" {
            is_test = true;
            i += 1;
        } else if take_value_flag_ignored(&args, &mut i) {
        } else if !arg.starts_with('-') {
            if crate_root.is_none() {
                crate_root = Some(PathBuf::from(arg));
            }
            i += 1;
        } else {
            i += 1;
        }
    }

    let Some(crate_root) = crate_root else {
        return Ok(None);
    };
    if crate_root == Path::new("-") {
        return Ok(None);
    }
    let crate_name = crate_name.ok_or_else(|| {
        format!("rustc invocation for `{}` missing `--crate-name`", crate_root.display())
    })?;
    if crate_name == "___" {
        return Ok(None);
    }

    Ok(Some(CargoRustcInvocation {
        schema: RECORD_SCHEMA_ID.to_owned(),
        schema_version: RECORD_SCHEMA_VERSION,
        rustc_path: rustc_path.to_path_buf(),
        cwd: cwd.map(Path::to_path_buf),
        crate_name,
        crate_root,
        crate_types,
        is_test,
        edition,
        target,
        panic,
        overflow_checks,
        metadata_hash,
        extra_filename,
        out_dir,
        sysroot,
        emit,
        cfgs,
        check_cfgs,
        env_set,
        cargo_env,
        library_dirs,
        link_libs,
        externs,
        remap_path_prefixes,
        unstable_flags,
        codegen_flags,
        raw_args: args,
    }))
}

fn is_compiler_probe(args: &[String]) -> bool {
    args.iter().any(|a| {
        matches!(a.as_str(), "-v" | "-vV" | "-V" | "--version" | "-h" | "--help")
            || a == "--print"
            || a.starts_with("--print=")
    })
}

fn take_opt(args: &[String], idx: &mut usize, flag: &str) -> Result<Option<String>, String> {
    let cur = &args[*idx];
    if cur == flag {
        let next = args.get(*idx + 1).ok_or_else(|| format!("flag `{flag}` missing value"))?;
        *idx += 2;
        return Ok(Some(next.clone()));
    }
    if let Some(rest) = cur.strip_prefix(flag).and_then(|s| s.strip_prefix('=')) {
        *idx += 1;
        return Ok(Some(rest.to_owned()));
    }
    Ok(None)
}

fn take_short_opt(args: &[String], idx: &mut usize, flag: &str) -> Result<Option<String>, String> {
    let cur = &args[*idx];
    if cur == flag {
        let next = args.get(*idx + 1).ok_or_else(|| format!("flag `{flag}` missing value"))?;
        *idx += 2;
        return Ok(Some(next.clone()));
    }
    if let Some(rest) = cur.strip_prefix(flag)
        && !rest.is_empty()
    {
        *idx += 1;
        return Ok(Some(rest.to_owned()));
    }
    Ok(None)
}

fn take_value_flag_ignored(args: &[String], idx: &mut usize) -> bool {
    const PAIR_FLAGS: &[&str] = &[
        "--error-format",
        "--json",
        "--color",
        "--diagnostic-width",
        "--cap-lints",
        "--explain",
        "--force-warn",
        "--allow",
        "--warn",
        "--deny",
        "--forbid",
        "-o",
        "-A",
        "-W",
        "-D",
        "-F",
    ];
    if PAIR_FLAGS.contains(&args[*idx].as_str()) && *idx + 1 < args.len() {
        *idx += 2;
        true
    } else {
        false
    }
}

fn parse_extern_arg(raw: &str) -> Result<ExternArg, String> {
    // Strip modifiers like `priv:` or `noprelude:` before `<crate>=<path>`.
    let without_mods = raw.rsplit_once(':').map(|(_, rhs)| rhs).unwrap_or(raw);
    if let Some((name, path)) = without_mods.split_once('=') {
        if name.is_empty() {
            return Err(format!("malformed `--extern` argument `{raw}`"));
        }
        Ok(ExternArg { raw: raw.to_owned(), name: name.to_owned(), path: Some(path.to_owned()) })
    } else if !without_mods.is_empty() {
        Ok(ExternArg { raw: raw.to_owned(), name: without_mods.to_owned(), path: None })
    } else {
        Err(format!("malformed `--extern` argument `{raw}`"))
    }
}

fn apply_codegen_flag(
    val: &str,
    panic: &mut Option<String>,
    overflow_checks: &mut Option<bool>,
    metadata_hash: &mut Option<String>,
    extra_filename: &mut Option<String>,
    codegen_flags: &mut Vec<String>,
) -> Result<(), String> {
    if let Some(v) = val.strip_prefix("panic=") {
        *panic = Some(v.to_owned());
    } else if let Some(v) = val.strip_prefix("overflow-checks=") {
        *overflow_checks = Some(parse_rustc_bool(v)?);
    } else if val == "overflow-checks" {
        *overflow_checks = Some(true);
    } else if let Some(v) = val.strip_prefix("metadata=") {
        *metadata_hash = Some(v.to_owned());
    } else if let Some(v) = val.strip_prefix("extra-filename=") {
        *extra_filename = Some(v.to_owned());
    } else {
        codegen_flags.push(val.to_owned());
    }
    Ok(())
}

fn parse_rustc_bool(raw: &str) -> Result<bool, String> {
    match raw {
        "y" | "yes" | "on" | "true" => Ok(true),
        "n" | "no" | "off" | "false" => Ok(false),
        other => Err(format!("invalid boolean `-C overflow-checks={other}`")),
    }
}

/// Persist `record` atomically into `records/` and `by-target/` using `SafeFs`.
pub fn write_invocation_record(
    record_dir: &Path,
    record: &CargoRustcInvocation,
) -> Result<PathBuf, String> {
    let bytes = serde_json::to_vec_pretty(record)
        .map_err(|e| format!("cannot serialize invocation record: {e}"))?;
    let records_sub = record_dir.join("records");
    let by_target_sub = record_dir.join("by-target");
    SafeFs::create_dir_mode(&records_sub, 0o700, "cargo").map_err(|e| e.message)?;
    SafeFs::create_dir_mode(&by_target_sub, 0o700, "cargo").map_err(|e| e.message)?;

    let seq = NEXT_RECORD_SEQ.fetch_add(1, Ordering::Relaxed);
    let digest = sha256_bytes(&bytes);
    let file_name = format!("{}-{}-{}.json", std::process::id(), seq, &digest[..16]);
    let record_path = records_sub.join(&file_name);
    write_atomic(&records_sub, &record_path, &bytes)?;

    let target_key = record_target_key(record);
    let target_path = by_target_sub.join(format!("{target_key}.json"));
    write_atomic(&by_target_sub, &target_path, &bytes)?;
    Ok(record_path)
}

fn record_target_key(record: &CargoRustcInvocation) -> String {
    let key_json = serde_json::json!({
        "crate_name": record.crate_name,
        "crate_root": record.crate_root,
        "crate_types": record.crate_types,
        "is_test": record.is_test,
        "extra_filename": record.extra_filename,
        "metadata_hash": record.metadata_hash,
    });
    let hex = sha256_bytes(key_json.to_string().as_bytes());
    hex[..24].to_owned()
}

fn write_atomic(parent: &Path, dst: &Path, bytes: &[u8]) -> Result<(), String> {
    let dst_name = dst.file_name().and_then(|s| s.to_str()).unwrap_or("record.json");
    let (guard, mut file) =
        SafeFs::create_unique_temp(parent, dst_name, "cargo").map_err(|e| e.message)?;
    file.write_all(bytes).map_err(|e| format!("cannot write {}: {e}", dst.display()))?;
    file.flush().map_err(|e| format!("cannot flush {}: {e}", dst.display()))?;
    drop(file);
    fs::rename(guard.path(), dst).map_err(|e| format!("cannot commit {}: {e}", dst.display()))?;
    guard.disarm();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn os(items: &[&str]) -> Vec<OsString> {
        items.iter().map(OsString::from).collect()
    }

    #[test]
    fn skips_compiler_probes_and_stdin() {
        let rustc = Path::new("/toolchain/bin/rustc");
        for args in [
            vec!["-vV"],
            vec!["-", "--crate-name", "___", "--print=file-names", "--print=cfg"],
            vec!["--print", "sysroot"],
            vec!["-"],
            vec!["-W", "warnings"],
        ] {
            let parsed = parse_rustc_invocation(rustc, &os(&args), None, BTreeMap::new())
                .expect("probe must parse");
            assert!(parsed.is_none(), "expected probe skip for {args:?}");
        }
    }

    #[test]
    fn parses_full_cargo_rustc_flags() {
        let rustc = Path::new("/toolchain/bin/rustc");
        let args = os(&[
            "--crate-name",
            "zerocopy",
            "--edition=2021",
            "src/lib.rs",
            "--crate-type",
            "lib",
            "--emit=dep-info,metadata",
            "-C",
            "panic=abort",
            "-Coverflow-checks=yes",
            "-C",
            "metadata=4dde718a",
            "-C",
            "extra-filename=-2aaf815c",
            "--cfg",
            "feature=\"alloc\"",
            "--cfg=no_zerocopy_allocator_api_1_100_0",
            "--env-set",
            "CUSTOM_KEY=val=1",
            "-L",
            "dependency=/tmp/deps",
            "-l",
            "static=foo",
            "--extern",
            "priv:dep=/tmp/libdep.rlib",
            "--remap-path-prefix=/a=/b",
            "-Z",
            "unstable-options",
            "--target",
            "x86_64-unknown-linux-gnu",
            "--sysroot=/tmp/sys",
        ]);
        let mut cargo_env = BTreeMap::new();
        cargo_env.insert("CARGO_PKG_VERSION".to_owned(), "0.8.66".to_owned());

        let rec = parse_rustc_invocation(rustc, &args, Some(Path::new("/ws")), cargo_env)
            .expect("must parse")
            .expect("must record");

        assert_eq!(rec.schema, RECORD_SCHEMA_ID);
        assert_eq!(rec.crate_name, "zerocopy");
        assert_eq!(rec.crate_root, PathBuf::from("src/lib.rs"));
        assert_eq!(rec.crate_types, vec!["lib"]);
        assert!(!rec.is_test);
        assert_eq!(rec.edition.as_deref(), Some("2021"));
        assert_eq!(rec.target.as_deref(), Some("x86_64-unknown-linux-gnu"));
        assert_eq!(rec.panic.as_deref(), Some("abort"));
        assert_eq!(rec.overflow_checks, Some(true));
        assert_eq!(rec.metadata_hash.as_deref(), Some("4dde718a"));
        assert_eq!(rec.extra_filename.as_deref(), Some("-2aaf815c"));
        assert_eq!(rec.cfgs, vec!["feature=\"alloc\"", "no_zerocopy_allocator_api_1_100_0"]);
        assert_eq!(rec.env_set.get("CUSTOM_KEY").map(String::as_str), Some("val=1"));
        assert_eq!(rec.cargo_env.get("CARGO_PKG_VERSION").map(String::as_str), Some("0.8.66"));
        assert_eq!(rec.library_dirs, vec!["dependency=/tmp/deps"]);
        assert_eq!(rec.link_libs, vec!["static=foo"]);
        assert_eq!(
            rec.externs,
            vec![ExternArg {
                raw: "priv:dep=/tmp/libdep.rlib".to_owned(),
                name: "dep".to_owned(),
                path: Some("/tmp/libdep.rlib".to_owned()),
            }]
        );
        assert_eq!(rec.remap_path_prefixes, vec!["/a=/b"]);
        assert_eq!(rec.unstable_flags, vec!["unstable-options"]);
    }

    #[test]
    fn handles_test_harness_and_argfile() {
        let dir = tempfile::tempdir().unwrap();
        let argfile = dir.path().join("args.rsp");
        fs::write(&argfile, "--crate-name\nmy_crate\n--test\nsrc/lib.rs\n").unwrap();
        let flag = format!("@{}", argfile.display());
        let rec = parse_rustc_invocation(
            Path::new("rustc"),
            &[OsString::from(flag)],
            None,
            BTreeMap::new(),
        )
        .unwrap()
        .unwrap();
        assert!(rec.is_test);
        assert_eq!(rec.crate_name, "my_crate");
        assert_eq!(rec.crate_root, PathBuf::from("src/lib.rs"));
    }

    #[test]
    fn writes_records_atomically() {
        let dir = tempfile::tempdir().unwrap();
        let rec = parse_rustc_invocation(
            Path::new("rustc"),
            &os(&["--crate-name", "crate_a", "--edition", "2024", "src/lib.rs"]),
            Some(dir.path()),
            BTreeMap::new(),
        )
        .unwrap()
        .unwrap();
        let path = write_invocation_record(dir.path(), &rec).unwrap();
        assert!(path.is_file());
        let target_files: Vec<_> =
            fs::read_dir(dir.path().join("by-target")).unwrap().collect::<Result<_, _>>().unwrap();
        assert_eq!(target_files.len(), 1);
    }
}
