// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Real-crate ingestion supporting external public-API compilation and
//! isolated verbatim child-module seams (`#[cfg(anneal_harness)]` with
//! relative `#[path]` and `--check-cfg`), offline `build.rs` emulation, and
//! uniform `-C debug-assertions=no` execution across `rustc` and `miri`.

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};

use crate::{
    json_mini::{OwnedTempDir, run_command_with_timeout},
    tb_recorder::ANNEAL_RT_CRATE_SRC,
};

/// Ingestion mode for real external crates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HarnessMode {
    ExternalPublicApi,
    ChildModuleSeam {
        target_module_rel: String,
        seam_code: String,
        reexports: Vec<(String, String)>,
    },
}

impl HarnessMode {
    pub fn telemetry_label(&self) -> &'static str {
        match self {
            Self::ExternalPublicApi => "external_public_api",
            Self::ChildModuleSeam { .. } => "child_module_seam",
        }
    }
}

/// Parsed package metadata and Cargo compile environment.
#[derive(Clone, Debug)]
pub struct CrateMeta {
    pub name: String,
    pub version: String,
    pub edition: String,
    pub has_build_rs: bool,
    pub features: Vec<String>,
}

/// Parsed `cargo:rustc-cfg` / `cargo:rustc-check-cfg` build-script outputs.
#[derive(Clone, Debug, Default)]
pub struct BuildScriptDirectives {
    pub cfgs: Vec<String>,
    pub check_cfgs: Vec<String>,
    pub out_dir: PathBuf,
}

/// Discovered pinned `rustc` + `miri` + sysroot toolchain.
#[derive(Clone, Debug)]
pub struct ToolchainPaths {
    pub rustc_bin: PathBuf,
    pub miri_bin: PathBuf,
    pub miri_sysroot: PathBuf,
}

impl ToolchainPaths {
    /// Locate `rustc`, `miri`, and Miri's sysroot. Checks
    /// `ANNEAL_ITREE_TOOLCHAIN` first, then pinned `nightly-2026-09-30` if it
    /// has `miri`, else `nightly-2026-05-31` (matching `ci/anneal_ci_lib.py`).
    pub fn discover() -> Result<Self, String> {
        let home = env::var("HOME").map_err(|_| "HOME not set".to_string())?;
        let toolchains_root = PathBuf::from(&home).join(".rustup/toolchains");
        let candidates: Vec<String> = match env::var("ANNEAL_ITREE_TOOLCHAIN") {
            Ok(explicit) if !explicit.trim().is_empty() => vec![explicit],
            _ => vec![
                "nightly-2026-09-30-x86_64-unknown-linux-gnu".to_string(),
                "nightly-2026-05-31-x86_64-unknown-linux-gnu".to_string(),
            ],
        };
        let mut selected = None;
        for chan in &candidates {
            let dir = if chan.ends_with("-x86_64-unknown-linux-gnu") {
                toolchains_root.join(chan)
            } else {
                toolchains_root.join(format!("{chan}-x86_64-unknown-linux-gnu"))
            }
            .join("bin");
            if dir.join("rustc").is_file() && dir.join("miri").is_file() {
                selected = Some(dir);
                break;
            }
        }
        let toolchain_bin = selected.ok_or_else(|| {
            format!("missing rustc+miri in {}; tried {:?}", toolchains_root.display(), candidates)
        })?;
        let rustc_bin = toolchain_bin.join("rustc");
        let miri_bin = toolchain_bin.join("miri");
        let miri_sysroot = if let Ok(explicit) = env::var("ANNEAL_ITREE_MIRI_SYSROOT") {
            PathBuf::from(explicit)
        } else {
            PathBuf::from(&home).join(".cache/miri")
        };
        if !miri_sysroot.join("lib/rustlib").is_dir() {
            return Err(format!("invalid Miri sysroot: {}", miri_sysroot.display()));
        }
        Ok(Self { rustc_bin, miri_bin, miri_sysroot })
    }
}

/// Bounded wall-clock child timeout (`ANNEAL_REAL_CRATE_CHILD_TIMEOUT_SECS`).
pub fn child_timeout() -> Duration {
    let secs = env::var("ANNEAL_REAL_CRATE_CHILD_TIMEOUT_SECS")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&s| s > 0)
        .unwrap_or(120);
    Duration::from_secs(secs)
}

/// Result of compiling and running a single compiler/Miri leg.
#[derive(Clone, Debug)]
pub struct ExecOutcome {
    pub compile_ok: bool,
    pub miri_unsupported: bool,
    pub timed_out: bool,
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

/// Parse basic `[package]` fields from `Cargo.toml` cleanly without TOML crate
/// deps.
pub fn parse_cargo_toml_meta(cargo_toml: &Path, features: &[&str]) -> Result<CrateMeta, String> {
    let text = fs::read_to_string(cargo_toml)
        .map_err(|e| format!("read {}: {e}", cargo_toml.display()))?;
    let mut in_pkg = false;
    let mut name = None;
    let mut version = None;
    let mut edition = Some("2021".to_string());
    let mut custom_build: Option<bool> = None;

    for raw in text.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            in_pkg = line == "[package]";
            continue;
        }
        if !in_pkg {
            continue;
        }
        if let Some((k, v)) = line.split_once('=') {
            let key = k.trim();
            let val = v.trim().trim_matches('"');
            match key {
                "name" => name = Some(val.to_string()),
                "version" => version = Some(val.to_string()),
                "edition" => edition = Some(val.to_string()),
                "build" => custom_build = Some(val != "false"),
                _ => {}
            }
        }
    }
    let dir = cargo_toml.parent().ok_or_else(|| "missing crate dir".to_string())?;
    let has_build_rs = custom_build.unwrap_or_else(|| dir.join("build.rs").is_file());
    Ok(CrateMeta {
        name: name.ok_or_else(|| "Cargo.toml missing [package].name".to_string())?,
        version: version.unwrap_or_else(|| "0.0.0".to_string()),
        edition: edition.unwrap_or_else(|| "2021".to_string()),
        has_build_rs,
        features: features.iter().map(|s| (*s).to_string()).collect(),
    })
}

/// Copy crate sources into `dst_root` skipping `target/`, `.git/`, `.lake/`.
pub fn copy_crate_tree(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| format!("mkdir {}: {e}", dst.display()))?;
    let entries = fs::read_dir(src).map_err(|e| format!("readdir {}: {e}", src.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("entry: {e}"))?;
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if matches!(name_str.as_ref(), "target" | ".git" | ".lake" | "__pycache__") {
            continue;
        }
        let meta = fs::symlink_metadata(entry.path()).map_err(|e| format!("stat: {e}"))?;
        if meta.file_type().is_symlink() {
            continue;
        }
        let dst_path = dst.join(&name);
        if meta.is_dir() {
            copy_crate_tree(&entry.path(), &dst_path)?;
        } else {
            fs::copy(entry.path(), &dst_path)
                .map_err(|e| format!("copy {}: {e}", dst_path.display()))?;
        }
    }
    Ok(())
}

/// Stage either an unmodified external-API workspace or an isolated temporary
/// copy with a relative `#[cfg(anneal_harness)]`
/// `#[path = "__anneal_harness_seam.rs"]` child module seam.
pub fn stage_crate_with_mode(
    src_crate: &Path,
    mode: &HarnessMode,
) -> Result<(OwnedTempDir, PathBuf), String> {
    let temp = OwnedTempDir::new("anneal-real-crate-stage")
        .map_err(|e| format!("create staging tempdir: {e}"))?;
    let staged_root = temp.path().join("crate");
    copy_crate_tree(src_crate, &staged_root)?;

    if let HarnessMode::ChildModuleSeam { target_module_rel, seam_code, reexports } = mode {
        if target_module_rel.contains("..") || target_module_rel.starts_with('/') {
            return Err("invalid escaping target_module_rel".to_string());
        }
        let mod_file = staged_root.join(target_module_rel);
        let mod_dir = mod_file.parent().ok_or_else(|| "invalid target_module_rel".to_string())?;
        let seam_file = mod_dir.join("__anneal_harness_seam.rs");
        fs::write(&seam_file, seam_code)
            .map_err(|e| format!("write seam {}: {e}", seam_file.display()))?;

        let mut mod_src = fs::read_to_string(&mod_file)
            .map_err(|e| format!("read {}: {e}", mod_file.display()))?;
        mod_src.push_str(
            "\n#[cfg(anneal_harness)]\n#[path = \"__anneal_harness_seam.rs\"]\npub mod __anneal_harness;\n",
        );
        fs::write(&mod_file, mod_src)
            .map_err(|e| format!("append seam decl to {}: {e}", mod_file.display()))?;

        for (enc_rel, export_item) in reexports {
            if enc_rel.contains("..") || enc_rel.starts_with('/') {
                return Err("invalid enclosing reexport path".to_string());
            }
            let enc_path = staged_root.join(enc_rel);
            let mut enc_src = fs::read_to_string(&enc_path)
                .map_err(|e| format!("read enclosing {}: {e}", enc_path.display()))?;
            enc_src.push_str(&format!("\n#[cfg(anneal_harness)]\npub use {export_item};\n"));
            fs::write(&enc_path, enc_src)
                .map_err(|e| format!("append reexport to {}: {e}", enc_path.display()))?;
        }
    }

    Ok((temp, staged_root))
}

fn split_semver(v: &str) -> (&str, &str, &str) {
    let base = v.split('-').next().unwrap_or(v);
    let mut it = base.split('.');
    (it.next().unwrap_or("0"), it.next().unwrap_or("0"), it.next().unwrap_or("0"))
}

fn apply_cargo_pkg_env(cmd: &mut Command, meta: &CrateMeta, crate_dir: &Path, out_dir: &Path) {
    let (maj, min, pat) = split_semver(&meta.version);
    cmd.env("CARGO_PKG_NAME", &meta.name)
        .env("CARGO_CRATE_NAME", meta.name.replace('-', "_"))
        .env("CARGO_PKG_VERSION", &meta.version)
        .env("CARGO_PKG_VERSION_MAJOR", maj)
        .env("CARGO_PKG_VERSION_MINOR", min)
        .env("CARGO_PKG_VERSION_PATCH", pat)
        .env("CARGO_PKG_VERSION_PRE", "")
        .env("CARGO_PKG_AUTHORS", "")
        .env("CARGO_PKG_DESCRIPTION", "")
        .env("CARGO_PKG_HOMEPAGE", "")
        .env("CARGO_PKG_REPOSITORY", "")
        .env("CARGO_PKG_LICENSE", "BSD-2-Clause OR Apache-2.0 OR MIT")
        .env("CARGO_PKG_LICENSE_FILE", "")
        .env("CARGO_PKG_RUST_VERSION", "1.56.0")
        .env("CARGO_MANIFEST_DIR", crate_dir)
        .env("OUT_DIR", out_dir);
}

/// Compile and execute `build.rs` inside `work_dir` using `-C panic=unwind`
/// and standard Cargo environment variables.
pub fn run_build_script(
    tools: &ToolchainPaths,
    crate_dir: &Path,
    meta: &CrateMeta,
    work_dir: &Path,
) -> Result<BuildScriptDirectives, String> {
    let out_dir = work_dir.join("out");
    fs::create_dir_all(&out_dir).map_err(|e| format!("mkdir OUT_DIR: {e}"))?;
    let mut dirs = BuildScriptDirectives { out_dir: out_dir.clone(), ..Default::default() };
    if !meta.has_build_rs {
        return Ok(dirs);
    }

    let build_bin = work_dir.join("build_script_build");
    let build_src = crate_dir.join("build.rs");
    let (code, stdout, stderr, timed_out) = run_command_with_timeout(
        Command::new(&tools.rustc_bin)
            .arg("--edition=2021")
            .arg("-C")
            .arg("panic=unwind")
            .arg("-o")
            .arg(&build_bin)
            .arg(&build_src),
        child_timeout(),
    )
    .map_err(|e| format!("compile build.rs: {e}"))?;
    if timed_out || code != Some(0) {
        return Err(format!("build.rs compile failed (timed_out={timed_out}):\n{stderr}"));
    }

    let mut run = Command::new(&build_bin);
    run.current_dir(crate_dir)
        .env("RUSTC", &tools.rustc_bin)
        .env("HOST", "x86_64-unknown-linux-gnu")
        .env("TARGET", "x86_64-unknown-linux-gnu")
        .env("PROFILE", "debug")
        .env("OPT_LEVEL", "0")
        .env("DEBUG", "true")
        .env("NUM_JOBS", "1")
        .env("CARGO_CFG_TARGET_ARCH", "x86_64")
        .env("CARGO_CFG_TARGET_OS", "linux")
        .env("CARGO_CFG_TARGET_ENV", "gnu")
        .env("CARGO_CFG_TARGET_FAMILY", "unix")
        .env("CARGO_CFG_TARGET_ENDIAN", "little")
        .env("CARGO_CFG_TARGET_POINTER_WIDTH", "64")
        .env("CARGO_CFG_UNIX", "");
    for feat in &meta.features {
        run.env(format!("CARGO_FEATURE_{}", feat.to_ascii_uppercase().replace('-', "_")), "1");
    }
    apply_cargo_pkg_env(&mut run, meta, crate_dir, &out_dir);

    let (run_code, run_stdout, run_stderr, run_timed_out) =
        run_command_with_timeout(&mut run, child_timeout())
            .map_err(|e| format!("run build.rs: {e}"))?;
    if run_timed_out || run_code != Some(0) {
        return Err(format!(
            "build.rs failed (code={run_code:?}, timed_out={run_timed_out}):\n{run_stderr}"
        ));
    }
    let _ = stdout;
    for line in run_stdout.lines() {
        if let Some(val) =
            line.strip_prefix("cargo:rustc-cfg=").or_else(|| line.strip_prefix("cargo::rustc-cfg="))
        {
            dirs.cfgs.push(val.trim().to_string());
        } else if let Some(val) = line
            .strip_prefix("cargo:rustc-check-cfg=")
            .or_else(|| line.strip_prefix("cargo::rustc-check-cfg="))
        {
            dirs.check_cfgs.push(val.trim().to_string());
        }
    }
    Ok(dirs)
}

/// Build the `#![no_std]` `anneal_rt` crate as an `rlib`.
pub fn build_anneal_rt_rlib(
    tools: &ToolchainPaths,
    work_dir: &Path,
    for_miri: bool,
) -> Result<PathBuf, String> {
    let src = work_dir.join("anneal_rt.rs");
    fs::write(&src, ANNEAL_RT_CRATE_SRC).map_err(|e| format!("write anneal_rt.rs: {e}"))?;
    let rlib = work_dir.join(if for_miri { "libanneal_rt_miri.rlib" } else { "libanneal_rt.rlib" });
    let mut cmd = if for_miri {
        let mut c = Command::new(&tools.miri_bin);
        c.env("MIRI_BE_RUSTC", "target").arg("--sysroot").arg(&tools.miri_sysroot);
        c
    } else {
        Command::new(&tools.rustc_bin)
    };
    let (code, _stdout, stderr, timed_out) = run_command_with_timeout(
        cmd.arg("--edition=2021")
            .arg("-C")
            .arg("debug-assertions=no")
            .arg("--crate-name=anneal_rt")
            .arg("--crate-type=rlib")
            .arg("-o")
            .arg(&rlib)
            .arg(&src),
        child_timeout(),
    )
    .map_err(|e| format!("compile anneal_rt: {e}"))?;
    if timed_out || code != Some(0) {
        return Err(format!("anneal_rt compile failed (timed_out={timed_out}):\n{stderr}"));
    }
    Ok(rlib)
}

/// Compilation profile options for [`compile_target_rlib`].
#[derive(Clone, Copy, Debug)]
pub struct TargetCompileOpts<'a> {
    pub opt_level: &'a str,
    pub ub_checks: bool,
    pub with_seam_cfg: bool,
    pub for_miri: bool,
}

/// Build a staged real crate (`rlib`) under uniform `-C debug-assertions=no`.
pub fn compile_target_rlib(
    tools: &ToolchainPaths,
    crate_dir: &Path,
    meta: &CrateMeta,
    dirs: &BuildScriptDirectives,
    out_rlib: &Path,
    opts: TargetCompileOpts<'_>,
) -> Result<Result<(), String>, String> {
    let lib_rs = crate_dir.join("src/lib.rs");
    let crate_ident = meta.name.replace('-', "_");
    let mut cmd = if opts.for_miri {
        let mut c = Command::new(&tools.miri_bin);
        c.env("MIRI_BE_RUSTC", "target").arg("--sysroot").arg(&tools.miri_sysroot);
        c
    } else {
        Command::new(&tools.rustc_bin)
    };
    cmd.arg(format!("--edition={}", meta.edition))
        .arg("--crate-type=rlib")
        .arg(format!("--crate-name={crate_ident}"))
        .arg("-C")
        .arg(format!("opt-level={}", opts.opt_level))
        .arg("-C")
        .arg("debug-assertions=no")
        .arg("-C")
        .arg("overflow-checks=no");
    if opts.ub_checks {
        cmd.arg("-Z").arg("ub-checks=yes");
    }
    if opts.with_seam_cfg {
        cmd.arg("--cfg").arg("anneal_harness");
    }
    cmd.arg("--check-cfg").arg("cfg(anneal_harness)");
    for f in &meta.features {
        cmd.arg("--cfg").arg(format!("feature=\"{f}\""));
    }
    for cfg in &dirs.cfgs {
        cmd.arg("--cfg").arg(cfg);
    }
    for chk in &dirs.check_cfgs {
        cmd.arg("--check-cfg").arg(chk);
    }
    apply_cargo_pkg_env(&mut cmd, meta, crate_dir, &dirs.out_dir);
    let (code, _stdout, stderr, timed_out) =
        run_command_with_timeout(cmd.arg("-o").arg(out_rlib).arg(&lib_rs), child_timeout())
            .map_err(|e| format!("compile target rlib: {e}"))?;
    if !timed_out && code == Some(0) {
        Ok(Ok(()))
    } else if timed_out {
        Ok(Err(format!("compile target rlib timed out:\n{stderr}")))
    } else {
        Ok(Err(stderr))
    }
}

/// Compile and execute a driver `bin` against `rustc` (`O0`, `O3`, or
/// `O3 -Zub-checks=yes`) with bounded child timeouts.
pub fn run_rustc_driver(
    tools: &ToolchainPaths,
    driver_src: &Path,
    work_dir: &Path,
    externs: &[(&str, &Path)],
    opt_level: &str,
    ub_checks: bool,
    layout_seed: Option<u64>,
) -> Result<ExecOutcome, String> {
    let bin_path = work_dir.join(format!("driver_o{opt_level}_{ub_checks}"));
    let mut cmd = Command::new(&tools.rustc_bin);
    cmd.arg("--edition=2021")
        .arg("-C")
        .arg(format!("opt-level={opt_level}"))
        .arg("-C")
        .arg("panic=abort")
        .arg("-C")
        .arg("overflow-checks=no")
        .arg("-C")
        .arg("debug-assertions=no");
    if ub_checks {
        cmd.arg("-Z").arg("ub-checks=yes");
    }
    if let Some(seed) = layout_seed {
        cmd.arg("-Z").arg("randomize-layout=yes").arg("-Z").arg(format!("layout-seed={seed}"));
    }
    for (name, path) in externs {
        cmd.arg("--extern").arg(format!("{name}={}", path.display()));
    }
    let timeout = child_timeout();
    let (c_code, c_stdout, c_stderr, c_timed_out) =
        run_command_with_timeout(cmd.arg("-o").arg(&bin_path).arg(driver_src), timeout)
            .map_err(|e| format!("compile driver: {e}"))?;
    if c_timed_out || c_code != Some(0) {
        return Ok(ExecOutcome {
            compile_ok: false,
            miri_unsupported: false,
            timed_out: c_timed_out,
            exit_code: c_code.unwrap_or(1),
            stdout: c_stdout,
            stderr: c_stderr,
        });
    }
    let (r_code, r_stdout, r_stderr, r_timed_out) =
        run_command_with_timeout(&mut Command::new(&bin_path), timeout)
            .map_err(|e| format!("run driver: {e}"))?;
    Ok(ExecOutcome {
        compile_ok: true,
        miri_unsupported: false,
        timed_out: r_timed_out,
        exit_code: r_code.unwrap_or(-1),
        stdout: r_stdout,
        stderr: r_stderr,
    })
}

/// Execute a driver `bin` inside pinned `miri` with uniform
/// `-C debug-assertions=no` and bounded child timeout.
pub fn run_miri_driver(
    tools: &ToolchainPaths,
    driver_src: &Path,
    externs: &[(&str, &Path)],
    miri_flags: &[&str],
    layout_seed: Option<u64>,
) -> Result<ExecOutcome, String> {
    let mut cmd = Command::new(&tools.miri_bin);
    cmd.arg("--sysroot")
        .arg(&tools.miri_sysroot)
        .arg("--edition=2021")
        .arg("-C")
        .arg("debug-assertions=no")
        .arg("-C")
        .arg("overflow-checks=no");
    for flag in miri_flags {
        cmd.arg(flag);
    }
    if let Some(seed) = layout_seed {
        cmd.arg("-Z").arg("randomize-layout=yes").arg("-Z").arg(format!("layout-seed={seed}"));
    }
    for (name, path) in externs {
        cmd.arg("--extern").arg(format!("{name}={}", path.display()));
    }
    let (code, stdout, stderr, timed_out) =
        run_command_with_timeout(cmd.arg(driver_src), child_timeout())
            .map_err(|e| format!("run miri: {e}"))?;
    let has_compile_code = stderr.contains("could not compile")
        || stderr.lines().any(|l| {
            let t = l.trim_start();
            t.starts_with("error[E") || t.starts_with("error: internal compiler error")
        });
    let has_miri_runtime_diag = stderr.contains("error: Undefined Behavior:")
        || stderr.contains("error: unsupported operation:");
    let has_runtime_panic = stderr.contains("the evaluated program panicked")
        || stderr
            .lines()
            .any(|l| l.trim_start().starts_with("thread '") && l.contains("panicked at"));
    let compile_ok = !timed_out
        && !has_compile_code
        && (has_miri_runtime_diag || has_runtime_panic || !stderr.contains("aborting due to"));
    let miri_unsupported = stderr.to_ascii_lowercase().contains("unsupported operation:");
    Ok(ExecOutcome {
        compile_ok,
        miri_unsupported,
        timed_out,
        exit_code: code.unwrap_or(-1),
        stdout,
        stderr,
    })
}
