// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Concrete `SandboxBackend` implementations:
//! - `RootfsBwrap`: default CI & Linux local sandbox over verified read-only
//!   rootfs.
//! - `NixBwrap`: Docker-free offline Linux local fallback binding host
//!   Nix/toolchain paths read-only inside `bwrap >= 0.11.0`.
//! - `OciContainer`: `docker`/`podman` `--network=none --read-only` fallback.
//! - `NativeTainted`: unsandboxed local inner-loop debugging, stamped
//!   `[TAINTED: native unsandboxed]`.
//! - `DarwinSeatbelt`: extensible hook returning structured
//!   unsupported-platform error on non-macOS hosts.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read as _;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use anneal_ci_cas_ghcr::load_oci_env_for_rootfs;

use crate::staging::stage_source_tree;
use crate::{
    BackendKind, SCRUBBED_ENV_VARS, SandboxBackend, SandboxError, SandboxResult, SandboxSpec,
    TAINTED_BANNER,
};

/// Default allowlisted PATH inside sandboxes when not explicitly overridden.
const DEFAULT_SANDBOX_PATH: &str = "/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin";
/// Canonical Nix profile bin directory added to `NixBwrap`'s default PATH.
const NIX_PROFILE_BIN: &str = "/nix/var/nix/profiles/default/bin";
/// Optional NixOS system profile bin directory added to `NixBwrap`'s default
/// PATH when present.
const NIX_SYSTEM_SW_BIN: &str = "/run/current-system/sw/bin";
/// Canonical directories always scanned when `disable_lean_elab = true`
/// (`spec/EXTERNAL_CONTRACTS.md` §3.3).
const LEAN_MASK_STATIC_DIRS: &[&str] = &[
    "/opt/anneal-lean/bin",
    "/opt/anneal-nix/lean-toolchain/bin",
    "/opt/lean/bin",
    "/usr/local/bin",
    "/usr/bin",
    "/bin",
];
/// Minimum bubblewrap version required for `NixBwrap` (`spec/SPEC.md` §2.1(7)).
const MIN_NIX_BWRAP_VERSION: (u32, u32, u32) = (0, 11, 0);

/// Default CI & Linux local backend: `bwrap --unshare-all --die-with-parent
/// --new-session --clearenv --cap-drop ALL --unshare-net`
/// over a verified read-only extracted rootfs directory.
#[derive(Debug, Clone, Default)]
pub struct RootfsBwrap {
    pub bwrap_path: Option<PathBuf>,
}

impl RootfsBwrap {
    pub fn new(bwrap_path: Option<PathBuf>) -> Self {
        Self { bwrap_path }
    }
}

impl SandboxBackend for RootfsBwrap {
    fn kind(&self) -> BackendKind {
        BackendKind::RootfsBwrap
    }

    fn execute(&self, spec: &SandboxSpec) -> Result<SandboxResult, SandboxError> {
        let Some(rootfs_dir) = &spec.rootfs_dir else {
            return Err(SandboxError::InvalidConfig(
                "RootfsBwrap requires a verified `rootfs_dir`".to_string(),
            ));
        };
        if !rootfs_dir.is_dir() {
            return Err(SandboxError::InvalidConfig(format!(
                "rootfs_dir `{}` does not exist or is not a directory",
                rootfs_dir.display()
            )));
        }
        let bwrap = resolve_bwrap_path(self.bwrap_path.as_deref(), spec.bwrap_path.as_deref());
        run_bwrap_sandbox(BackendKind::RootfsBwrap, &bwrap, Some(rootfs_dir), spec)
    }
}

/// Docker-free offline Linux local fallback binding host Nix/toolchain
/// directories read-only
/// inside unprivileged `/usr/bin/bwrap >= 0.11.0`.
#[derive(Debug, Clone, Default)]
pub struct NixBwrap {
    pub bwrap_path: Option<PathBuf>,
}

impl NixBwrap {
    pub fn new(bwrap_path: Option<PathBuf>) -> Self {
        Self { bwrap_path }
    }
}

impl SandboxBackend for NixBwrap {
    fn kind(&self) -> BackendKind {
        BackendKind::NixBwrap
    }

    fn execute(&self, spec: &SandboxSpec) -> Result<SandboxResult, SandboxError> {
        let bwrap = resolve_bwrap_path(self.bwrap_path.as_deref(), spec.bwrap_path.as_deref());
        verify_bwrap_min_version(&bwrap, MIN_NIX_BWRAP_VERSION)?;
        run_bwrap_sandbox(BackendKind::NixBwrap, &bwrap, None, spec)
    }
}

/// Docker/Podman `--network=none --read-only` fallback backend.
#[derive(Debug, Clone)]
pub struct OciContainer {
    pub runtime_bin: PathBuf,
}

impl Default for OciContainer {
    fn default() -> Self {
        Self {
            runtime_bin: detect_oci_runtime(),
        }
    }
}

impl OciContainer {
    pub fn with_runtime(runtime_bin: impl Into<PathBuf>) -> Self {
        Self {
            runtime_bin: runtime_bin.into(),
        }
    }
}

impl SandboxBackend for OciContainer {
    fn kind(&self) -> BackendKind {
        BackendKind::OciContainer
    }

    fn execute(&self, spec: &SandboxSpec) -> Result<SandboxResult, SandboxError> {
        validate_spec_common(spec)?;
        let Some(image) = &spec.oci_image else {
            return Err(SandboxError::InvalidConfig(
                "OciContainer backend requires `oci_image`".to_string(),
            ));
        };

        let staged = stage_source_tree(spec)?;
        prepare_scratch_subdirs(spec)?;
        let env_map = build_sanitized_env(spec);

        let mut cmd = Command::new(&self.runtime_bin);
        cmd.args([
            "run",
            "--rm",
            "--network=none",
            "--read-only",
            "--cap-drop=ALL",
            "--security-opt=no-new-privileges:true",
            "--tmpfs",
            "/tmp:rw,nosuid,nodev",
        ]);
        cmd.arg("-v")
            .arg(format!("{}:{}:ro", staged.work_dir.display(), spec.work_mount));
        cmd.arg("-v")
            .arg(format!("{}:{}:rw", spec.scratch_dir.display(), spec.scratch_mount));

        for blob in &spec.data_blobs {
            cmd.arg("-v")
                .arg(format!("{}:{}:ro", blob.host_path.display(), blob.sandbox_path));
        }
        for ro in &spec.extra_ro_mounts {
            cmd.arg("-v")
                .arg(format!("{}:{}:ro", ro.host_path.display(), ro.sandbox_path));
        }
        for rw in &spec.extra_rw_mounts {
            cmd.arg("-v")
                .arg(format!("{}:{}:rw", rw.host_path.display(), rw.sandbox_path));
        }

        let cwd = spec.cwd.as_deref().unwrap_or(&spec.work_mount);
        cmd.arg("-w").arg(cwd);
        for (k, v) in &env_map {
            cmd.arg("-e").arg(format!("{k}={v}"));
        }
        cmd.arg(image);
        cmd.args(&spec.command);

        run_command_with_timeout(cmd, spec.timeout, BackendKind::OciContainer, false)
    }
}

/// Opt-in unsandboxed local debugging backend.
///
/// Unconditionally prints `[TAINTED: native unsandboxed]` to stdout and marks
/// every
/// `SandboxResult` as `tainted = true` (never publishable).
#[derive(Debug, Clone, Default)]
pub struct NativeTainted;

impl SandboxBackend for NativeTainted {
    fn kind(&self) -> BackendKind {
        BackendKind::NativeTainted
    }

    fn execute(&self, spec: &SandboxSpec) -> Result<SandboxResult, SandboxError> {
        validate_spec_common(spec)?;
        let staged = stage_source_tree(spec)?;
        prepare_scratch_subdirs(spec)?;
        let abs_work_dir = make_absolute_path(&staged.work_dir);
        let abs_scratch_dir = make_absolute_path(&spec.scratch_dir);
        let mut env_map = build_sanitized_env(spec);
        translate_native_env_paths(
            &mut env_map,
            &spec.work_mount,
            &abs_work_dir,
            &spec.scratch_mount,
            &abs_scratch_dir,
        );
        // Point HOME / TMPDIR to host scratch subdirs when running unsandboxed,
        // while
        // passing read-only host Nix fetcher cache seed (if present) for
        // offline flake eval.
        if let Some(host_nix_cache) = detect_host_nix_cache_dir() {
            env_map
                .entry("ANNEAL_NIX_CACHE_SEED".to_string())
                .or_insert_with(|| host_nix_cache.display().to_string());
        }
        env_map.insert(
            "HOME".to_string(),
            abs_scratch_dir.join("home").display().to_string(),
        );
        env_map.insert(
            "TMPDIR".to_string(),
            abs_scratch_dir.join("tmp").display().to_string(),
        );
        fs::create_dir_all(spec.scratch_dir.join("tmp")).map_err(|source| SandboxError::Io {
            path: Some(spec.scratch_dir.join("tmp")),
            source,
        })?;

        let translated_cmd = translate_native_command(spec, &abs_work_dir, &abs_scratch_dir);

        println!("{TAINTED_BANNER}");

        let mut cmd = Command::new(&translated_cmd[0]);
        cmd.args(&translated_cmd[1..]);
        cmd.current_dir(&abs_work_dir);
        cmd.env_clear();
        for (k, v) in &env_map {
            cmd.env(k, v);
        }

        let mut res = run_command_with_timeout(cmd, spec.timeout, BackendKind::NativeTainted, true)?;
        let mut tagged_stdout = format!("{TAINTED_BANNER}\n");
        tagged_stdout.push_str(&res.stdout);
        res.stdout = tagged_stdout;
        res.tainted = true;
        Ok(res)
    }
}

/// Extensible macOS `sandbox-exec` / Seatbelt backend hook.
///
/// Fails closed with [`SandboxError::UnsupportedPlatform`] on non-macOS hosts.
#[derive(Debug, Clone, Default)]
pub struct DarwinSeatbelt;

impl SandboxBackend for DarwinSeatbelt {
    fn kind(&self) -> BackendKind {
        BackendKind::DarwinSeatbelt
    }

    fn execute(&self, _spec: &SandboxSpec) -> Result<SandboxResult, SandboxError> {
        #[cfg(not(target_os = "macos"))]
        {
            Err(SandboxError::UnsupportedPlatform {
                backend: BackendKind::DarwinSeatbelt,
                detail: format!(
                    "DarwinSeatbelt requires macOS (`sandbox-exec`), current target OS is `{}`",
                    std::env::consts::OS
                ),
            })
        }
        #[cfg(target_os = "macos")]
        {
            Err(SandboxError::UnsupportedPlatform {
                backend: BackendKind::DarwinSeatbelt,
                detail: "DarwinSeatbelt sandbox-exec profile integration is not yet enabled on this runner"
                    .to_string(),
            })
        }
    }
}

fn resolve_bwrap_path(backend_override: Option<&Path>, spec_override: Option<&Path>) -> PathBuf {
    if let Some(p) = spec_override {
        return p.to_path_buf();
    }
    if let Some(p) = backend_override {
        return p.to_path_buf();
    }
    let default_path = PathBuf::from("/usr/bin/bwrap");
    if default_path.exists() {
        default_path
    } else {
        PathBuf::from("bwrap")
    }
}

fn detect_host_nix_cache_dir() -> Option<PathBuf> {
    if let Ok(xdg) = std::env::var("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        let cand = PathBuf::from(xdg).join("nix");
        if cand.is_dir() {
            return Some(cand);
        }
    }
    if let Ok(home) = std::env::var("HOME")
        && !home.is_empty()
    {
        let cand = PathBuf::from(home).join(".cache/nix");
        if cand.is_dir() {
            return Some(cand);
        }
    }
    None
}

fn detect_oci_runtime() -> PathBuf {
    for candidate in ["podman", "docker"] {
        if Command::new(candidate)
            .arg("--version")
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|s| s.success())
        {
            return PathBuf::from(candidate);
        }
    }
    PathBuf::from("docker")
}

/// Parse `bubblewrap X.Y.Z` output into `(major, minor, patch)`.
pub fn parse_bwrap_version(stdout: &str) -> Option<(u32, u32, u32)> {
    for token in stdout.split_whitespace() {
        let mut nums = token.split('.');
        if let (Some(maj), Some(min), Some(pat)) = (nums.next(), nums.next(), nums.next())
            && let (Ok(a), Ok(b), Ok(c)) = (
                maj.parse::<u32>(),
                min.parse::<u32>(),
                pat.trim_end_matches(|ch: char| !ch.is_ascii_digit()).parse::<u32>(),
            )
        {
            return Some((a, b, c));
        }
    }
    None
}

fn verify_bwrap_min_version(bwrap: &Path, min: (u32, u32, u32)) -> Result<(u32, u32, u32), SandboxError> {
    let out = Command::new(bwrap)
        .arg("--version")
        .output()
        .map_err(|source| SandboxError::Io {
            path: Some(bwrap.to_path_buf()),
            source,
        })?;
    if !out.status.success() {
        return Err(SandboxError::InvalidConfig(format!(
            "`{} --version` failed with status {:?}",
            bwrap.display(),
            out.status.code()
        )));
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let Some(ver) = parse_bwrap_version(&text) else {
        return Err(SandboxError::InvalidConfig(format!(
            "could not parse bwrap version from `{}`",
            text.trim()
        )));
    };
    if ver < min {
        return Err(SandboxError::InvalidConfig(format!(
            "bwrap version {}.{}.{} is below required minimum {}.{}.{}",
            ver.0, ver.1, ver.2, min.0, min.1, min.2
        )));
    }
    Ok(ver)
}

fn validate_spec_common(spec: &SandboxSpec) -> Result<(), SandboxError> {
    if spec.command.is_empty() {
        return Err(SandboxError::InvalidConfig(
            "sandbox command argv must not be empty".to_string(),
        ));
    }
    if !spec.source_dir.is_dir() {
        return Err(SandboxError::InvalidConfig(format!(
            "source_dir `{}` does not exist or is not a directory",
            spec.source_dir.display()
        )));
    }
    if spec.timeout.is_zero() {
        return Err(SandboxError::InvalidConfig(
            "sandbox timeout must be > 0".to_string(),
        ));
    }
    Ok(())
}

fn prepare_scratch_subdirs(spec: &SandboxSpec) -> Result<(), SandboxError> {
    fs::create_dir_all(&spec.scratch_dir).map_err(|source| SandboxError::Io {
        path: Some(spec.scratch_dir.clone()),
        source,
    })?;
    fs::create_dir_all(spec.scratch_dir.join("home")).map_err(|source| SandboxError::Io {
        path: Some(spec.scratch_dir.join("home")),
        source,
    })?;

    // Create canonical nextest target subdir under host scratch_dir if it falls
    // under scratch_mount.
    let scratch_prefix = format!("{}/", spec.scratch_mount.trim_end_matches('/'));
    if let Some(rel_nextest) = spec.nextest_target_dir.strip_prefix(&scratch_prefix) {
        let host_nextest = spec.scratch_dir.join(rel_nextest);
        fs::create_dir_all(&host_nextest).map_err(|source| SandboxError::Io {
            path: Some(host_nextest),
            source,
        })?;
    }
    Ok(())
}

/// Build strict allowlisted environment map and unconditionally scrub GitHub
/// Actions runtime
/// credential variables (`spec/SPEC.md` §1(1)).
pub fn build_sanitized_env(spec: &SandboxSpec) -> BTreeMap<String, String> {
    build_sanitized_env_with_oci(BackendKind::NativeTainted, &BTreeMap::new(), spec)
}

/// Resolved sanitized environment variables paired with raw OCI image
/// `config.Env` entries.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SanitizedEnv {
    pub env: BTreeMap<String, String>,
    pub oci_env: BTreeMap<String, String>,
}

/// Build strict allowlisted environment map for a specific backend, merging
/// optional OCI image
/// `config.Env` (for `RootfsBwrap`) and Nix profile `PATH` (for `NixBwrap`)
/// while unconditionally
/// scrubbing GitHub Actions runtime credentials (`ACTIONS_*`, `GITHUB_TOKEN`).
pub fn build_sanitized_env_for_backend(
    kind: BackendKind,
    rootfs_dir: Option<&Path>,
    spec: &SandboxSpec,
) -> Result<SanitizedEnv, SandboxError> {
    let mut oci_env = match (kind, rootfs_dir) {
        (BackendKind::RootfsBwrap, Some(dir)) => load_oci_env_for_rootfs(dir)?,
        _ => BTreeMap::new(),
    };
    for (k, v) in &spec.oci_env {
        oci_env.insert(k.clone(), v.clone());
    }
    let env = build_sanitized_env_with_oci(kind, &oci_env, spec);
    Ok(SanitizedEnv { env, oci_env })
}

fn build_sanitized_env_with_oci(
    kind: BackendKind,
    oci_env: &BTreeMap<String, String>,
    spec: &SandboxSpec,
) -> BTreeMap<String, String> {
    let mut env = BTreeMap::new();
    env.insert("PATH".to_string(), default_path_for_backend(kind));
    env.insert(
        "HOME".to_string(),
        format!("{}/home", spec.scratch_mount.trim_end_matches('/')),
    );
    env.insert("TMPDIR".to_string(), "/tmp".to_string());
    env.insert("LANG".to_string(), "C.UTF-8".to_string());

    // Propagate OCI image `config.Env` (`PATH`, `RUSTUP_HOME`, `CARGO_HOME`,
    // `NIX_CONFIG`, etc.)
    // while keeping sandbox writable `HOME` / `TMPDIR` intact unless explicitly
    // overridden in `spec.env_vars`.
    for (k, v) in oci_env {
        if is_scrubbed_env_var(k) || k == "HOME" || k == "TMPDIR" {
            continue;
        }
        env.insert(k.clone(), v.clone());
    }

    for (k, v) in &spec.env_vars {
        if is_scrubbed_env_var(k) {
            continue;
        }
        env.insert(k.clone(), v.clone());
    }

    // Belt-and-suspenders case-insensitive final scrub pass.
    env.retain(|k, _| !is_scrubbed_env_var(k));

    if spec.disable_lean_elab
        && let Some(path_val) = env.get("PATH").cloned()
    {
        let filtered: Vec<&str> = path_val
            .split(':')
            .filter(|dir| {
                let lower = dir.to_ascii_lowercase();
                !lower.contains("elan") && !lower.contains("lean")
            })
            .collect();
        env.insert("PATH".to_string(), filtered.join(":"));
    }

    env
}

fn default_path_for_backend(kind: BackendKind) -> String {
    if kind == BackendKind::NixBwrap {
        let mut parts = vec![NIX_PROFILE_BIN];
        if Path::new(NIX_SYSTEM_SW_BIN).is_dir() {
            parts.push(NIX_SYSTEM_SW_BIN);
        }
        parts.push(DEFAULT_SANDBOX_PATH);
        parts.join(":")
    } else {
        DEFAULT_SANDBOX_PATH.to_string()
    }
}

/// Returns true iff `key` is a forbidden GitHub Actions / runtime credential
/// variable.
pub fn is_scrubbed_env_var(key: &str) -> bool {
    SCRUBBED_ENV_VARS
        .iter()
        .any(|&f| f.eq_ignore_ascii_case(key))
}

fn make_absolute_path(path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map(|cwd| cwd.join(path))
            .unwrap_or_else(|_| path.to_path_buf())
    }
}

fn translate_mount_prefix(value: &str, mount: &str, host_str: &str) -> Option<String> {
    let norm_mount = mount.trim_end_matches('/');
    if norm_mount.is_empty() {
        return None;
    }
    let norm_host = if host_str == "/" {
        "/"
    } else {
        host_str.trim_end_matches('/')
    };
    if value == norm_mount {
        return Some(norm_host.to_string());
    }
    let prefix = format!("{norm_mount}/");
    if let Some(rest) = value.strip_prefix(&prefix) {
        return Some(format!("{norm_host}/{rest}"));
    }
    None
}

fn translate_native_arg(
    arg: &str,
    work_mount: &str,
    work_str: &str,
    scratch_mount: &str,
    scratch_str: &str,
) -> (String, Option<PathBuf>) {
    if let Some(translated) = translate_mount_prefix(arg, work_mount, work_str) {
        return (translated.clone(), Some(PathBuf::from(translated)));
    }
    if let Some(translated) = translate_mount_prefix(arg, scratch_mount, scratch_str) {
        return (translated, None);
    }
    if let Some((lhs, rhs)) = arg.split_once('=') {
        if let Some(translated_rhs) = translate_mount_prefix(rhs, work_mount, work_str) {
            return (format!("{lhs}={translated_rhs}"), None);
        }
        if let Some(translated_rhs) = translate_mount_prefix(rhs, scratch_mount, scratch_str) {
            return (format!("{lhs}={translated_rhs}"), None);
        }
    }
    (arg.to_string(), None)
}

/// Translate canonical `/work/...` and `/scratch/...` arguments for
/// [`NativeTainted`] execution,
/// and append `--work-dir <source_dir>` (and `--scratch-dir <scratch_dir>` when
/// accepted by a
/// translated driver script) if not already supplied
/// (`spec/EXTERNAL_CONTRACTS.md` §3.4).
pub fn translate_native_command(
    spec: &SandboxSpec,
    abs_work_dir: &Path,
    abs_scratch_dir: &Path,
) -> Vec<String> {
    let work_str = abs_work_dir.to_string_lossy().into_owned();
    let scratch_str = abs_scratch_dir.to_string_lossy().into_owned();

    let mut translated = Vec::with_capacity(spec.command.len() + 4);
    let mut translated_work_scripts: Vec<PathBuf> = Vec::new();
    let mut has_work_dir_flag = false;
    let mut has_scratch_dir_flag = false;

    for arg in &spec.command {
        if arg == "--work-dir" || arg.starts_with("--work-dir=") {
            has_work_dir_flag = true;
        }
        if arg == "--scratch-dir" || arg.starts_with("--scratch-dir=") {
            has_scratch_dir_flag = true;
        }
        let (out_arg, work_path) = translate_native_arg(
            arg,
            &spec.work_mount,
            &work_str,
            &spec.scratch_mount,
            &scratch_str,
        );
        if let Some(p) = work_path {
            translated_work_scripts.push(p);
        }
        translated.push(out_arg);
    }

    let mut script_accepts_work_dir = false;
    let mut script_accepts_scratch_dir = false;
    for script in &translated_work_scripts {
        if script.is_file()
            && let Ok(contents) = fs::read_to_string(script)
        {
            if contents.contains("--work-dir") {
                script_accepts_work_dir = true;
            }
            if contents.contains("--scratch-dir") {
                script_accepts_scratch_dir = true;
            }
        }
    }

    let insert_pos = translated
        .iter()
        .position(|a| a == "--")
        .unwrap_or(translated.len());
    let mut extra_flags = Vec::new();
    if !has_work_dir_flag && script_accepts_work_dir {
        extra_flags.push("--work-dir".to_string());
        extra_flags.push(work_str);
    }
    if !has_scratch_dir_flag && script_accepts_scratch_dir {
        extra_flags.push("--scratch-dir".to_string());
        extra_flags.push(scratch_str);
    }
    if !extra_flags.is_empty() {
        translated.splice(insert_pos..insert_pos, extra_flags);
    }

    translated
}

fn translate_native_env_paths(
    env_map: &mut BTreeMap<String, String>,
    work_mount: &str,
    abs_work_dir: &Path,
    scratch_mount: &str,
    abs_scratch_dir: &Path,
) {
    let work_str = abs_work_dir.to_string_lossy().into_owned();
    let scratch_str = abs_scratch_dir.to_string_lossy().into_owned();
    for (k, v) in env_map.iter_mut() {
        if k == "PATH" || k == "HOME" || k == "TMPDIR" {
            continue;
        }
        if let Some(new_v) = translate_mount_prefix(v, work_mount, &work_str) {
            *v = new_v;
        } else if let Some(new_v) = translate_mount_prefix(v, scratch_mount, &scratch_str) {
            *v = new_v;
        }
    }
}

fn run_bwrap_sandbox(
    kind: BackendKind,
    bwrap: &Path,
    rootfs_dir: Option<&Path>,
    spec: &SandboxSpec,
) -> Result<SandboxResult, SandboxError> {
    validate_spec_common(spec)?;
    let staged = stage_source_tree(spec)?;
    prepare_scratch_subdirs(spec)?;
    let SanitizedEnv {
        env: env_map,
        oci_env,
    } = build_sanitized_env_for_backend(kind, rootfs_dir, spec)?;

    let mut cmd = Command::new(bwrap);
    cmd.args([
        "--unshare-all",
        "--die-with-parent",
        "--new-session",
        "--clearenv",
        "--cap-drop",
        "ALL",
        "--unshare-net",
    ]);

    let mut host_ro_roots: Vec<(PathBuf, String)> = Vec::new();
    let is_rootfs_bwrap = rootfs_dir.is_some();
    let mut rootfs_nix_store: Option<PathBuf> = None;
    let mut _synthesized_passwd_guard: Option<tempfile::NamedTempFile> = None;
    if let Some(rootfs) = rootfs_dir {
        cmd.args(["--tmpfs", "/"]);
        let mut mount_targets: BTreeSet<String> = BTreeSet::from([
            "/proc".to_string(),
            "/dev".to_string(),
            "/tmp".to_string(),
            normalize_sandbox_path(&spec.work_mount),
            normalize_sandbox_path(&spec.scratch_mount),
        ]);
        let nix_store_cand = rootfs.join("nix/store");
        if nix_store_cand.is_dir() {
            mount_targets.insert("/nix/store".to_string());
            rootfs_nix_store = Some(nix_store_cand);
        }
        let rootfs_passwd = rootfs.join("etc/passwd");
        if rootfs_passwd.is_file()
            && let Some((uid, gid)) = current_effective_uid_gid()
            && !rootfs_passwd_has_uid(&rootfs_passwd, uid)
        {
            use std::io::Write as _;
            let mut contents = fs::read_to_string(&rootfs_passwd).map_err(|source| {
                SandboxError::Io {
                    path: Some(rootfs_passwd.clone()),
                    source,
                }
            })?;
            if !contents.is_empty() && !contents.ends_with('\n') {
                contents.push('\n');
            }
            let home_dir = format!("{}/home", spec.scratch_mount.trim_end_matches('/'));
            contents.push_str(&format!("runner:x:{uid}:{gid}:runner:{home_dir}:/bin/sh\n"));
            let mut tmp_passwd =
                tempfile::NamedTempFile::new().map_err(|source| SandboxError::Io {
                    path: None,
                    source,
                })?;
            tmp_passwd
                .write_all(contents.as_bytes())
                .and_then(|()| tmp_passwd.flush())
                .map_err(|source| SandboxError::Io {
                    path: Some(tmp_passwd.path().to_path_buf()),
                    source,
                })?;
            mount_targets.insert("/etc/passwd".to_string());
            _synthesized_passwd_guard = Some(tmp_passwd);
        }
        for blob in &spec.data_blobs {
            mount_targets.insert(normalize_sandbox_path(&blob.sandbox_path));
        }
        for ro in &spec.extra_ro_mounts {
            mount_targets.insert(normalize_sandbox_path(&ro.sandbox_path));
        }
        for rw in &spec.extra_rw_mounts {
            mount_targets.insert(normalize_sandbox_path(&rw.sandbox_path));
        }
        let mount_ancestors = collect_mount_ancestors(&mount_targets);
        bind_rootfs_tree(
            &mut cmd,
            rootfs,
            "",
            &mount_targets,
            &mount_ancestors,
        )?;
        if let Some(tmp_passwd) = &_synthesized_passwd_guard {
            cmd.arg("--ro-bind")
                .arg(tmp_passwd.path())
                .arg("/etc/passwd");
        }
        if let Some(nix_store_lower) = &rootfs_nix_store {
            // Stage a writable per-invocation copy of `<rootfs>/nix/store`
            // inside scratch
            // (hardlink-first via `cp -al`, falling back to `cp -a` across
            // filesystems) and
            // bind it RW at `/nix/store`. Works on all `bwrap` versions
            // (including Ubuntu 24.04
            // `bwrap 0.9.0` which lacks `--overlay-src`) while keeping the
            // cached rootfs untouched.
            let writable_store = spec.scratch_dir.join("nix-store");
            if writable_store.exists() {
                let _ = fs::remove_dir_all(&writable_store);
            }
            let hardlink_ok = Command::new("cp")
                .arg("-al")
                .arg(nix_store_lower)
                .arg(&writable_store)
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .is_ok_and(|s| s.success());
            if !hardlink_ok {
                let _ = fs::remove_dir_all(&writable_store);
                let copy_status = Command::new("cp")
                    .arg("-a")
                    .arg(nix_store_lower)
                    .arg(&writable_store)
                    .status()
                    .map_err(|source| SandboxError::Io {
                        path: Some(writable_store.clone()),
                        source,
                    })?;
                if !copy_status.success() {
                    return Err(SandboxError::Io {
                        path: Some(writable_store),
                        source: std::io::Error::other(format!(
                            "failed to stage writable /nix/store copy from `{}`",
                            nix_store_lower.display()
                        )),
                    });
                }
            }
            cmd.arg("--bind").arg(&writable_store).arg("/nix/store");
        }
        host_ro_roots.push((rootfs.to_path_buf(), "/".to_string()));
    } else {
        // NixBwrap: minimal read-only host runtime bind-mounts over a tmpfs
        // root.
        cmd.args(["--tmpfs", "/"]);
        let host_candidates = [
            "/nix",
            "/run/current-system",
            "/usr",
            "/bin",
            "/sbin",
            "/lib",
            "/lib64",
            "/etc/alternatives",
            "/etc/ld.so.cache",
            "/etc/ld.so.conf",
            "/etc/ld.so.conf.d",
            "/etc/ssl",
            "/etc/ca-certificates",
            "/etc/passwd",
            "/etc/group",
            "/etc/nsswitch.conf",
        ];
        for cand in host_candidates {
            let p = Path::new(cand);
            if p.exists() {
                cmd.arg("--ro-bind").arg(p).arg(cand);
                host_ro_roots.push((p.to_path_buf(), cand.to_string()));
            }
        }
        if let Some(host_nix_cache) = detect_host_nix_cache_dir() {
            cmd.arg("--ro-bind")
                .arg(&host_nix_cache)
                .arg("/opt/nix-cache/nix");
            host_ro_roots.push((host_nix_cache, "/opt/nix-cache/nix".to_string()));
        }
    }

    cmd.args(["--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]);

    // Canonical read-only source checkout at `/work`.
    cmd.arg("--ro-bind")
        .arg(&staged.work_dir)
        .arg(&spec.work_mount);

    // Canonical writable scratch at `/scratch` (containing
    // `/scratch/ws-nextest-extracted/target`).
    cmd.arg("--bind")
        .arg(&spec.scratch_dir)
        .arg(&spec.scratch_mount);

    // Read-only data blobs at declared canonical paths.
    for blob in &spec.data_blobs {
        if !blob.host_path.exists() {
            return Err(SandboxError::InvalidConfig(format!(
                "data blob host path `{}` does not exist",
                blob.host_path.display()
            )));
        }
        cmd.arg("--ro-bind")
            .arg(&blob.host_path)
            .arg(&blob.sandbox_path);
        host_ro_roots.push((blob.host_path.clone(), blob.sandbox_path.clone()));
    }

    for ro in &spec.extra_ro_mounts {
        cmd.arg("--ro-bind")
            .arg(&ro.host_path)
            .arg(&ro.sandbox_path);
        host_ro_roots.push((ro.host_path.clone(), ro.sandbox_path.clone()));
    }

    for rw in &spec.extra_rw_mounts {
        fs::create_dir_all(&rw.host_path).map_err(|source| SandboxError::Io {
            path: Some(rw.host_path.clone()),
            source,
        })?;
        cmd.arg("--bind").arg(&rw.host_path).arg(&rw.sandbox_path);
    }

    // If `disable_lean_elab = true`, mask any `lean` or `lake` binaries visible
    // inside mounted
    // canonical Lean directories or PATH directories by overlaying `/dev/null`
    // read-only over them!
    if spec.disable_lean_elab {
        let masked_paths =
            find_lean_lake_sandbox_paths(&host_ro_roots, &env_map, &oci_env, &spec.env_vars);
        for sandbox_bin in masked_paths {
            cmd.arg("--ro-bind").arg("/dev/null").arg(sandbox_bin);
        }
    }

    if is_rootfs_bwrap {
        // Lock the tmpfs root directory skeleton strictly read-only after all
        // mountpoints exist.
        cmd.args(["--remount-ro", "/"]);
    }

    let cwd = spec.cwd.as_deref().unwrap_or(&spec.work_mount);
    cmd.arg("--chdir").arg(cwd);

    for (k, v) in &env_map {
        cmd.arg("--setenv").arg(k).arg(v);
    }

    cmd.arg("--");
    cmd.args(&spec.command);

    // Also clear host env on the bwrap command itself so nothing leaks even
    // before `--clearenv`.
    cmd.env_clear();

    run_command_with_timeout(cmd, spec.timeout, kind, false)
}

fn current_effective_uid_gid() -> Option<(u32, u32)> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    let mut uid = None;
    let mut gid = None;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("Uid:") {
            uid = rest.split_whitespace().nth(1).and_then(|s| s.parse::<u32>().ok());
        } else if let Some(rest) = line.strip_prefix("Gid:") {
            gid = rest.split_whitespace().nth(1).and_then(|s| s.parse::<u32>().ok());
        }
    }
    Some((uid?, gid?))
}

fn rootfs_passwd_has_uid(passwd_path: &Path, uid: u32) -> bool {
    let Ok(contents) = fs::read_to_string(passwd_path) else {
        return false;
    };
    let uid_str = uid.to_string();
    contents.lines().any(|line| {
        let trimmed = line.trim();
        !trimmed.is_empty()
            && !trimmed.starts_with('#')
            && trimmed.split(':').nth(2) == Some(uid_str.as_str())
    })
}

fn normalize_sandbox_path(path: &str) -> String {
    let trimmed = path.trim_end_matches('/');
    if trimmed.is_empty() {
        "/".to_string()
    } else if trimmed.starts_with('/') {
        trimmed.to_string()
    } else {
        format!("/{trimmed}")
    }
}

fn collect_mount_ancestors(targets: &BTreeSet<String>) -> BTreeSet<String> {
    let mut ancestors = BTreeSet::new();
    for target in targets {
        let mut cur = target.as_str();
        while let Some((parent, _)) = cur.rsplit_once('/') {
            if parent.is_empty() {
                break;
            }
            ancestors.insert(parent.to_string());
            cur = parent;
        }
    }
    ancestors
}

fn bind_rootfs_tree(
    cmd: &mut Command,
    host_dir: &Path,
    rel_prefix: &str,
    mount_targets: &BTreeSet<String>,
    mount_ancestors: &BTreeSet<String>,
) -> Result<(), SandboxError> {
    let mut entries: Vec<(String, PathBuf)> = Vec::new();
    let rd = fs::read_dir(host_dir).map_err(|source| SandboxError::Io {
        path: Some(host_dir.to_path_buf()),
        source,
    })?;
    for entry_res in rd {
        let entry = entry_res.map_err(|source| SandboxError::Io {
            path: Some(host_dir.to_path_buf()),
            source,
        })?;
        let name = entry.file_name().to_string_lossy().into_owned();
        entries.push((name, entry.path()));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    for (name, host_path) in entries {
        let sb_path = if rel_prefix.is_empty() {
            format!("/{name}")
        } else {
            format!("/{rel_prefix}/{name}")
        };
        if mount_targets.contains(&sb_path) {
            continue;
        }
        let meta = fs::symlink_metadata(&host_path).map_err(|source| SandboxError::Io {
            path: Some(host_path.clone()),
            source,
        })?;
        if meta.file_type().is_symlink() {
            let target = fs::read_link(&host_path).map_err(|source| SandboxError::Io {
                path: Some(host_path.clone()),
                source,
            })?;
            cmd.arg("--symlink").arg(target).arg(&sb_path);
        } else if meta.file_type().is_dir() && mount_ancestors.contains(&sb_path) {
            cmd.arg("--dir").arg(&sb_path);
            let next_rel = sb_path.trim_start_matches('/');
            bind_rootfs_tree(cmd, &host_path, next_rel, mount_targets, mount_ancestors)?;
        } else {
            cmd.arg("--ro-bind").arg(&host_path).arg(&sb_path);
        }
    }
    Ok(())
}

/// Locate any `lean` or `lake` binary inside mounted read-only paths so we can
/// mask them with `/dev/null`.
pub fn find_lean_lake_sandbox_paths(
    mounts: &[(PathBuf, String)],
    sanitized_env: &BTreeMap<String, String>,
    oci_env: &BTreeMap<String, String>,
    raw_env: &BTreeMap<String, String>,
) -> Vec<String> {
    let mut path_dirs: Vec<String> = Vec::new();
    for src in [
        sanitized_env.get("PATH"),
        oci_env.get("PATH"),
        raw_env.get("PATH"),
    ]
    .into_iter()
    .flatten()
    {
        for dir in src.split(':') {
            if !dir.is_empty() && !path_dirs.iter().any(|d| d == dir) {
                path_dirs.push(dir.to_string());
            }
        }
    }
    for extra in LEAN_MASK_STATIC_DIRS {
        if !path_dirs.iter().any(|d| d == extra) {
            path_dirs.push((*extra).to_string());
        }
    }

    let mut masked = Vec::new();
    for (host_base, sandbox_base) in mounts {
        let sb_norm = sandbox_base.trim_end_matches('/');
        for dir in &path_dirs {
            let rel_dir = if sb_norm.is_empty() {
                dir.trim_start_matches('/')
            } else if dir == sb_norm {
                ""
            } else if let Some(rest) = dir.strip_prefix(&format!("{sb_norm}/")) {
                rest
            } else {
                continue;
            };
            let host_dir = resolve_in_mount(host_base, rel_dir);
            for tool in ["lean", "lake"] {
                let candidate = host_dir.join(tool);
                if candidate.exists() || fs::symlink_metadata(&candidate).is_ok() {
                    let sb_tool = format!("{}/{tool}", dir.trim_end_matches('/'));
                    if !masked.contains(&sb_tool) {
                        masked.push(sb_tool);
                    }
                }
            }
        }
    }
    masked
}

/// Resolve `rel_dir` within `host_base`, re-rooting absolute in-container
/// symlinks against `host_base`
/// when traversing rootfs mounts.
fn resolve_in_mount(host_base: &Path, rel_dir: &str) -> PathBuf {
    if rel_dir.is_empty() {
        return host_base.to_path_buf();
    }
    let mut cur = host_base.to_path_buf();
    let mut remaining: Vec<String> = rel_dir
        .split('/')
        .filter(|s| !s.is_empty())
        .map(ToString::to_string)
        .collect();
    let mut hops = 0usize;
    let mut idx = 0usize;

    while idx < remaining.len() && hops < 16 {
        let seg = &remaining[idx];
        idx += 1;
        cur.push(seg);
        if let Ok(meta) = fs::symlink_metadata(&cur)
            && meta.file_type().is_symlink()
            && let Ok(target) = fs::read_link(&cur)
        {
            hops += 1;
            let mut next_segs: Vec<String> = Vec::new();
            if target.is_absolute() {
                cur = host_base.to_path_buf();
            } else {
                cur.pop();
            }
            for comp in target.components() {
                match comp {
                    Component::Normal(s) => next_segs.push(s.to_string_lossy().into_owned()),
                    Component::ParentDir => {
                        if cur != host_base {
                            cur.pop();
                        }
                    }
                    Component::CurDir | Component::RootDir | Component::Prefix(_) => {}
                }
            }
            next_segs.extend_from_slice(&remaining[idx..]);
            remaining = next_segs;
            idx = 0;
        }
    }
    cur
}

/// Spawn `cmd`, capture stdout/stderr concurrently without pipe deadlock, and
/// enforce wall-clock
/// `timeout` (killing the child / unshared PID namespace on expiry).
fn run_command_with_timeout(
    mut cmd: Command,
    timeout: Duration,
    backend: BackendKind,
    tainted: bool,
) -> Result<SandboxResult, SandboxError> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let start = Instant::now();
    let mut child = cmd.spawn().map_err(|source| SandboxError::SpawnFailed {
        backend,
        source,
    })?;

    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();

    let (status_code, timed_out, stdout_bytes, stderr_bytes) = std::thread::scope(|scope| {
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

        let mut timed_out = false;
        let exit_status = loop {
            match child.try_wait() {
                Ok(Some(status)) => break Ok(status),
                Ok(None) => {
                    if start.elapsed() >= timeout {
                        timed_out = true;
                        let _ = child.kill();
                        break child.wait();
                    }
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(e) => break Err(e),
            }
        };

        let out_bytes = out_handle.join().unwrap_or_default();
        let err_bytes = err_handle.join().unwrap_or_default();
        (exit_status, timed_out, out_bytes, err_bytes)
    });

    let status = status_code.map_err(|source| SandboxError::Io { path: None, source })?;
    let exit_code = if timed_out {
        124
    } else {
        status.code().unwrap_or(-1)
    };

    Ok(SandboxResult {
        exit_code,
        stdout: String::from_utf8_lossy(&stdout_bytes).into_owned(),
        stderr: String::from_utf8_lossy(&stderr_bytes).into_owned(),
        timed_out,
        tainted,
        backend,
        duration_ms: start.elapsed().as_millis() as u64,
    })
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used)]
mod passwd_tests {
    use super::*;

    #[test]
    fn current_effective_uid_gid_reads_proc_status() {
        let (uid, gid) = current_effective_uid_gid().expect("Linux /proc/self/status Uid/Gid");
        assert!(uid < u32::MAX && gid < u32::MAX);
    }

    #[test]
    fn rootfs_passwd_has_uid_matches_exact_uid_column() {
        let tmp = tempfile::NamedTempFile::new().unwrap();
        fs::write(
            tmp.path(),
            "root:x:0:0:root:/root:/bin/bash\nubuntu:x:1000:1000:Ubuntu:/home/ubuntu:/bin/bash\n",
        )
        .unwrap();
        assert!(rootfs_passwd_has_uid(tmp.path(), 0));
        assert!(rootfs_passwd_has_uid(tmp.path(), 1000));
        assert!(!rootfs_passwd_has_uid(tmp.path(), 1001));
    }
}
