// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unified sandbox isolation backends and safe artifact unpacker for
//! `anneal-ci`.
//!
//! Backends:
//! - [`RootfsBwrap`]: Default CI & Linux local sandbox (`bwrap --unshare-all
//!   --die-with-parent --new-session --clearenv --cap-drop ALL --unshare-net`)
//!   over a verified read-only extracted rootfs.
//! - [`NixBwrap`]: Docker-free offline Linux local fallback binding host
//!   Nix/toolchain paths read-only inside unprivileged `/usr/bin/bwrap >=
//!   0.11.0`.
//! - [`OciContainer`]: `docker`/`podman` `--network=none --read-only` fallback.
//! - [`NativeTainted`]: Opt-in unsandboxed local debugging, printing `[TAINTED:
//!   native unsandboxed]` and marking results non-publishable.
//! - [`DarwinSeatbelt`]: Extensible macOS `sandbox-exec` hook failing closed on
//!   non-macOS hosts.

pub mod backends;
pub mod staging;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;

use anneal_ci_cas_ghcr::{ArchiveCompression, CasError, ExtractReport, extract_verified_archive_file};
use serde::{Deserialize, Serialize};
use thiserror::Error;

pub use backends::{
    DarwinSeatbelt, NativeTainted, NixBwrap, OciContainer, RootfsBwrap, SanitizedEnv,
    build_sanitized_env, build_sanitized_env_for_backend, find_lean_lake_sandbox_paths,
    is_scrubbed_env_var, parse_bwrap_version, translate_native_command,
};
pub use staging::{StagedWorkspace, stage_source_tree, validate_subset_inputs};

/// Banner printed to stdout when running under [`NativeTainted`].
pub const TAINTED_BANNER: &str = "[TAINTED: native unsandboxed]";

/// Canonical mount points (`spec/EXTERNAL_CONTRACTS.md` §3.3).
pub const CANONICAL_WORK_MOUNT: &str = "/work";
pub const CANONICAL_SCRATCH_MOUNT: &str = "/scratch";
pub const CANONICAL_NEXTEST_TARGET_DIR: &str = "/scratch/ws-nextest-extracted/target";

/// GitHub Actions / runtime credential variables unconditionally scrubbed
/// before entering any sandbox.
pub const SCRUBBED_ENV_VARS: &[&str] = &[
    "ACTIONS_CACHE_URL",
    "ACTIONS_RESULTS_URL",
    "ACTIONS_RUNTIME_TOKEN",
    "ACTIONS_RUNTIME_URL",
    "GITHUB_TOKEN",
    "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
    "ACTIONS_ID_TOKEN_REQUEST_URL",
];

#[derive(Debug, Error)]
pub enum SandboxError {
    #[error("invalid sandbox configuration: {0}")]
    InvalidConfig(String),

    #[error("Tier-2 input isolation violation: {0}")]
    InputIsolationViolation(String),

    #[error("unsafe path `{path}`: {reason}")]
    UnsafePath { path: PathBuf, reason: String },

    #[error("unsupported platform for backend `{backend:?}`: {detail}")]
    UnsupportedPlatform {
        backend: BackendKind,
        detail: String,
    },

    #[error("failed to spawn sandbox `{backend:?}`: {source}")]
    SpawnFailed {
        backend: BackendKind,
        #[source]
        source: std::io::Error,
    },

    #[error("verified artifact unpack failed: {0}")]
    ArtifactUnpack(#[from] CasError),

    #[error("sandbox I/O error ({path:?}): {source}")]
    Io {
        path: Option<PathBuf>,
        #[source]
        source: std::io::Error,
    },
}

/// Supported sandbox execution backend kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BackendKind {
    RootfsBwrap,
    NixBwrap,
    OciContainer,
    NativeTainted,
    DarwinSeatbelt,
}

/// Read-only bind mount specification (`host_path` -> `sandbox_path`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadOnlyMount {
    pub host_path: PathBuf,
    pub sandbox_path: String,
}

/// Read-write bind mount specification (`host_path` -> `sandbox_path`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadWriteMount {
    pub host_path: PathBuf,
    pub sandbox_path: String,
}

/// Complete specification for executing a command inside an isolated sandbox.
#[derive(Debug, Clone)]
pub struct SandboxSpec {
    pub source_dir: PathBuf,
    pub work_mount: String,
    pub scratch_dir: PathBuf,
    pub scratch_mount: String,
    pub nextest_target_dir: String,
    pub rootfs_dir: Option<PathBuf>,
    pub oci_image: Option<String>,
    pub bwrap_path: Option<PathBuf>,
    pub data_blobs: Vec<ReadOnlyMount>,
    pub extra_ro_mounts: Vec<ReadOnlyMount>,
    pub extra_rw_mounts: Vec<ReadWriteMount>,
    pub key_inputs: Option<Vec<String>>,
    pub read_inputs: Option<Vec<String>>,
    pub omit_root_cargo_toml: bool,
    pub disable_lean_elab: bool,
    pub command: Vec<String>,
    pub cwd: Option<String>,
    /// Optional OCI image `config.Env` variables propagated before explicit
    /// `env_vars`
    /// (unconditionally scrubbed of GitHub Actions runtime credentials).
    pub oci_env: BTreeMap<String, String>,
    pub env_vars: BTreeMap<String, String>,
    pub timeout: Duration,
}

impl SandboxSpec {
    /// Create a canonical sandbox specification with standard `/work`,
    /// `/scratch`, and
    /// `/scratch/ws-nextest-extracted/target` mounts.
    pub fn new(
        source_dir: impl Into<PathBuf>,
        scratch_dir: impl Into<PathBuf>,
        command: Vec<String>,
    ) -> Self {
        Self {
            source_dir: source_dir.into(),
            work_mount: CANONICAL_WORK_MOUNT.to_string(),
            scratch_dir: scratch_dir.into(),
            scratch_mount: CANONICAL_SCRATCH_MOUNT.to_string(),
            nextest_target_dir: CANONICAL_NEXTEST_TARGET_DIR.to_string(),
            rootfs_dir: None,
            oci_image: None,
            bwrap_path: None,
            data_blobs: Vec::new(),
            extra_ro_mounts: Vec::new(),
            extra_rw_mounts: Vec::new(),
            key_inputs: None,
            read_inputs: None,
            omit_root_cargo_toml: false,
            disable_lean_elab: false,
            command,
            cwd: None,
            oci_env: BTreeMap::new(),
            env_vars: BTreeMap::new(),
            timeout: Duration::from_secs(1800),
        }
    }
}

/// Outcome of a sandboxed (or tainted native) execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SandboxResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    pub timed_out: bool,
    pub tainted: bool,
    pub backend: BackendKind,
    pub duration_ms: u64,
}

impl SandboxResult {
    /// Returns true iff execution succeeded cleanly inside a non-tainted
    /// sandbox without timeout.
    pub fn is_publishable(&self) -> bool {
        !self.tainted && !self.timed_out && self.exit_code == 0
    }
}

/// Unified trait implemented by all sandbox backends.
pub trait SandboxBackend: Send + Sync {
    fn kind(&self) -> BackendKind;
    fn execute(&self, spec: &SandboxSpec) -> Result<SandboxResult, SandboxError>;
}

/// Construct a concrete [`SandboxBackend`] from its [`BackendKind`].
pub fn build_backend(kind: BackendKind) -> Box<dyn SandboxBackend> {
    match kind {
        BackendKind::RootfsBwrap => Box::new(RootfsBwrap::default()),
        BackendKind::NixBwrap => Box::new(NixBwrap::default()),
        BackendKind::OciContainer => Box::new(OciContainer::default()),
        BackendKind::NativeTainted => Box::new(NativeTainted),
        BackendKind::DarwinSeatbelt => Box::new(DarwinSeatbelt),
    }
}

/// Verify an artifact archive on disk (`O_NOFOLLOW`, `S_ISREG`, exact
/// byte-for-byte SHA-256)
/// and unpack it safely into `dest_dir`, rejecting
/// symlink/hardlink/`..`/setuid/device attacks
/// before consumer sandbox entry.
pub fn unpack_verified_artifact(
    archive_path: &Path,
    expected_sha256: &str,
    compression: ArchiveCompression,
    dest_dir: &Path,
) -> Result<ExtractReport, SandboxError> {
    extract_verified_archive_file(archive_path, expected_sha256, compression, dest_dir)
        .map_err(SandboxError::from)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use std::fs;
    use std::io;

    #[test]
    fn live_bwrap_enforces_erofs_enetunreach_capeff_zero_and_scrubbed_env() {
        let src = tempfile::tempdir().unwrap();
        let scratch = tempfile::tempdir().unwrap();
        fs::write(src.path().join("hello.txt"), b"readonly-data").unwrap();

        let script = r#"
set -u
# 1. Verify /work is readable and EROFS on write
cat /work/hello.txt >/dev/null || exit 10
if touch /work/should_fail 2>/dev/null; then
  echo "FAIL: /work was writable" >&2
  exit 11
fi

# 2. Verify /scratch and /scratch/ws-nextest-extracted/target are writable
echo ok > /scratch/ws-nextest-extracted/target/probe.txt || exit 12

# 3. Verify CapEff == 0000000000000000
cap_eff=$(awk '/^CapEff:/ {print $2}' /proc/self/status)
echo "CAP_EFF=$cap_eff"
if [ "$cap_eff" != "0000000000000000" ]; then
  echo "FAIL: non-zero CapEff=$cap_eff" >&2
  exit 13
fi

# 4. Verify all ACTIONS_* and GITHUB_TOKEN vars are scrubbed
for v in ACTIONS_CACHE_URL ACTIONS_RESULTS_URL ACTIONS_RUNTIME_TOKEN ACTIONS_RUNTIME_URL GITHUB_TOKEN ACTIONS_ID_TOKEN_REQUEST_TOKEN ACTIONS_ID_TOKEN_REQUEST_URL; do
  eval "val=\${$v:-}"
  if [ -n "$val" ]; then
    echo "FAIL: env $v leaked" >&2
    exit 14
  fi
done
echo "ENV_ALLOW=$CUSTOM_OK"

# 5. Verify --unshare-net disables external network access (ENETUNREACH)
if command -v python3 >/dev/null 2>&1; then
  python3 -c '
import socket, errno, sys
s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
s.settimeout(1.0)
try:
    s.connect(("1.1.1.1", 80))
    sys.exit(15)
except OSError as e:
    assert e.errno in (errno.ENETUNREACH, errno.EHOSTUNREACH, errno.EACCES, errno.EPERM), f"unexpected errno {e.errno}"
    print(f"NET_BLOCKED_ERRNO={e.errno}")
' || exit 16
fi
"#;

        let mut spec = SandboxSpec::new(
            src.path(),
            scratch.path(),
            vec!["/bin/sh".to_string(), "-c".to_string(), script.to_string()],
        );
        // Attempt to inject every scrubbed var + one allowlisted var.
        for &forbidden in SCRUBBED_ENV_VARS {
            spec.env_vars
                .insert(forbidden.to_string(), "super-secret-token".to_string());
        }
        spec.env_vars
            .insert("CUSTOM_OK".to_string(), "allowed-val".to_string());

        let backend = NixBwrap::default();
        let res = backend.execute(&spec).unwrap();
        assert_eq!(
            res.exit_code, 0,
            "bwrap isolation probe failed:\nstdout:\n{}\nstderr:\n{}",
            res.stdout, res.stderr
        );
        assert!(res.stdout.contains("CAP_EFF=0000000000000000"));
        assert!(res.stdout.contains("ENV_ALLOW=allowed-val"));
        assert!(res.is_publishable());
        assert_eq!(
            fs::read_to_string(scratch.path().join("ws-nextest-extracted/target/probe.txt"))
                .unwrap()
                .trim(),
            "ok"
        );
    }

    #[test]
    fn live_bwrap_enforces_omit_root_cargo_toml_and_subset_staging() {
        let src = tempfile::tempdir().unwrap();
        let scratch = tempfile::tempdir().unwrap();

        fs::write(src.path().join("Cargo.toml"), b"[workspace]\nmembers = []\n").unwrap();
        fs::write(src.path().join("Cargo.lock"), b"version = 4\n").unwrap();
        fs::create_dir_all(src.path().join("trusted/rustc-capture")).unwrap();
        fs::write(
            src.path().join("trusted/rustc-capture/Cargo.toml"),
            b"[package]\nname = \"cap\"\n",
        )
        .unwrap();
        fs::create_dir_all(src.path().join("secret_other")).unwrap();
        fs::write(src.path().join("secret_other/hidden.txt"), b"do-not-mount").unwrap();

        // First verify mismatched read_inputs != key_inputs fails closed!
        let mut bad_spec = SandboxSpec::new(
            src.path(),
            scratch.path(),
            vec!["/bin/true".to_string()],
        );
        bad_spec.key_inputs = Some(vec!["trusted/rustc-capture/**".to_string()]);
        bad_spec.read_inputs = Some(vec!["secret_other/**".to_string()]);
        assert!(matches!(
            NixBwrap::default().execute(&bad_spec),
            Err(SandboxError::InputIsolationViolation(_))
        ));

        // Now verify matching subset + omit_root_cargo_toml = true!
        let script = r##"
[ ! -e /work/Cargo.toml ] || exit 20
[ -f /work/trusted/rustc-capture/Cargo.toml ] || exit 21
[ ! -e /work/secret_other/hidden.txt ] || exit 22
[ -f /scratch/Cargo.lock ] || exit 23
echo "# writable" >> /scratch/Cargo.lock || exit 24
"##;
        let mut spec = SandboxSpec::new(
            src.path(),
            scratch.path(),
            vec!["/bin/sh".to_string(), "-c".to_string(), script.to_string()],
        );
        spec.key_inputs = Some(vec!["trusted/rustc-capture/**".to_string()]);
        spec.read_inputs = Some(vec!["trusted/rustc-capture/**".to_string()]);
        spec.omit_root_cargo_toml = true;

        let res = NixBwrap::default().execute(&spec).unwrap();
        assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
    }

    #[test]
    fn live_bwrap_disable_lean_elab_masks_lean_and_lake_binaries() {
        let src = tempfile::tempdir().unwrap();
        let scratch = tempfile::tempdir().unwrap();
        let fake_tools = tempfile::tempdir().unwrap();
        let fake_bin = fake_tools.path().join("bin");
        fs::create_dir_all(&fake_bin).unwrap();
        for tool in ["lean", "lake"] {
            let p = fake_bin.join(tool);
            fs::write(&p, b"#!/bin/sh\necho SHOULD_BE_MASKED\n").unwrap();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt as _;
                fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
            }
        }

        let script = r#"
if /opt/tools/bin/lean 2>/dev/null; then
  echo "FAIL: lean executed" >&2
  exit 30
fi
if /opt/tools/bin/lake 2>/dev/null; then
  echo "FAIL: lake executed" >&2
  exit 31
fi
echo "MASKED_OK"
"#;
        let mut spec = SandboxSpec::new(
            src.path(),
            scratch.path(),
            vec!["/bin/sh".to_string(), "-c".to_string(), script.to_string()],
        );
        spec.extra_ro_mounts.push(ReadOnlyMount {
            host_path: fake_tools.path().to_path_buf(),
            sandbox_path: "/opt/tools".to_string(),
        });
        spec.env_vars.insert(
            "PATH".to_string(),
            "/opt/tools/bin:/usr/bin:/bin".to_string(),
        );
        spec.disable_lean_elab = true;

        let res = NixBwrap::default().execute(&spec).unwrap();
        assert_eq!(
            res.exit_code, 0,
            "stdout={} stderr={}",
            res.stdout, res.stderr
        );
        assert!(res.stdout.contains("MASKED_OK"));
    }

    #[test]
    fn live_bwrap_enforces_wall_clock_timeout() {
        let src = tempfile::tempdir().unwrap();
        let scratch = tempfile::tempdir().unwrap();
        let mut spec = SandboxSpec::new(
            src.path(),
            scratch.path(),
            vec!["/bin/sleep".to_string(), "30".to_string()],
        );
        spec.timeout = Duration::from_millis(200);

        let res = NixBwrap::default().execute(&spec).unwrap();
        assert!(res.timed_out);
        assert_eq!(res.exit_code, 124);
        assert!(!res.is_publishable());
        assert!(res.duration_ms < 5_000);
    }

    #[test]
    fn native_tainted_marks_result_and_darwin_seatbelt_fails_closed_on_linux() {
        let src = tempfile::tempdir().unwrap();
        let scratch = tempfile::tempdir().unwrap();
        let spec = SandboxSpec::new(
            src.path(),
            scratch.path(),
            vec!["/bin/echo".to_string(), "hi".to_string()],
        );

        let native_res = NativeTainted.execute(&spec).unwrap();
        assert!(native_res.tainted);
        assert!(!native_res.is_publishable());
        assert!(native_res.stdout.contains(TAINTED_BANNER));

        #[cfg(not(target_os = "macos"))]
        {
            let err = DarwinSeatbelt.execute(&spec).unwrap_err();
            assert!(matches!(err, SandboxError::UnsupportedPlatform { .. }));
        }
    }

    #[test]
    fn unpack_verified_artifact_checks_sha256_and_rejects_symlinks() {
        let tmp = tempfile::tempdir().unwrap();
        let mut tar_bytes = Vec::new();
        {
            let mut b = tar::Builder::new(&mut tar_bytes);
            let mut h = tar::Header::new_gnu();
            h.set_entry_type(tar::EntryType::Regular);
            h.set_mode(0o644);
            h.set_size(4);
            h.set_cksum();
            b.append_data(&mut h, "bin/a", &b"1234"[..]).unwrap();
            b.finish().unwrap();
        }
        let archive_path = tmp.path().join("bundle.tar");
        fs::write(&archive_path, &tar_bytes).unwrap();
        let digest = anneal_ci_cas_ghcr::sha256_digest_prefixed(&tar_bytes);

        let dest = tmp.path().join("unpacked");
        let rep = unpack_verified_artifact(&archive_path, &digest, ArchiveCompression::None, &dest)
            .unwrap();
        assert_eq!(rep.files_extracted, 1);
        assert_eq!(fs::read(dest.join("bin/a")).unwrap(), b"1234");

        // Symlinked archive path MUST fail closed (O_NOFOLLOW)!
        #[cfg(unix)]
        {
            let sym_archive = tmp.path().join("symlink.tar");
            std::os::unix::fs::symlink(&archive_path, &sym_archive).unwrap();
            let err = unpack_verified_artifact(
                &sym_archive,
                &digest,
                ArchiveCompression::None,
                &tmp.path().join("unpacked2"),
            )
            .unwrap_err();
            assert!(matches!(err, SandboxError::ArtifactUnpack(_)));
        }

        // Verify parse_bwrap_version helper
        assert_eq!(parse_bwrap_version("bubblewrap 0.12.0\n"), Some((0, 12, 0)));
        let _ = io::empty();
    }

    #[test]
    fn rootfs_bwrap_propagates_oci_config_env_and_scrubs_gha_tokens() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("src");
        let scratch = tmp.path().join("scratch");
        let rootfs = tmp.path().join("rootfs");
        let vendor_blob = tmp.path().join("vendor-blob");
        fs::create_dir_all(&src).unwrap();
        fs::create_dir_all(&scratch).unwrap();
        fs::create_dir_all(rootfs.join("etc")).unwrap();
        fs::create_dir_all(rootfs.join("opt/anneal-lean/bin")).unwrap();
        let rootfs_lean = rootfs.join("opt/anneal-lean/bin/lean");
        fs::write(&rootfs_lean, b"#!/bin/sh\necho LEAK\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            fs::set_permissions(&rootfs_lean, fs::Permissions::from_mode(0o755)).unwrap();
        }
        fs::create_dir_all(&vendor_blob).unwrap();
        fs::write(vendor_blob.join("marker.txt"), b"vendored-ok\n").unwrap();

        // Place OCI image `config.Env` sidecar alongside `rootfs/` including
        // poisoned GHA creds.
        fs::write(
            tmp.path().join("oci-env.json"),
            br#"{
                "config": {
                    "Env": [
                        "PATH=/opt/anneal-lean/bin:/opt/anneal-rust/bin:/opt/cargo/bin:/usr/bin:/bin",
                        "RUSTUP_HOME=/opt/rustup",
                        "CARGO_HOME=/opt/cargo",
                        "NIX_CONFIG=experimental-features = nix-command flakes",
                        "GITHUB_TOKEN=leaked-from-oci",
                        "ACTIONS_RUNTIME_TOKEN=leaked-runtime",
                        "ACTIONS_ID_TOKEN_REQUEST_TOKEN=leaked-oidc"
                    ]
                }
            }"#,
        )
        .unwrap();

        let script = r#"
echo "PATH=$PATH"
echo "RUSTUP_HOME=${RUSTUP_HOME:-}"
echo "CARGO_HOME=${CARGO_HOME:-}"
echo "NIX_CONFIG=${NIX_CONFIG:-}"
echo "GITHUB_TOKEN=${GITHUB_TOKEN:-}"
echo "ACTIONS_RUNTIME_TOKEN=${ACTIONS_RUNTIME_TOKEN:-}"
echo "ACTIONS_ID_TOKEN_REQUEST_TOKEN=${ACTIONS_ID_TOKEN_REQUEST_TOKEN:-}"
echo "BLOB=$(cat /opt/anneal-cargo-vendor/marker.txt)"
if touch /root_write_should_fail 2>/dev/null; then
  echo "FAIL: root was writable" >&2
  exit 50
fi
if touch /opt/opt_write_should_fail 2>/dev/null; then
  echo "FAIL: /opt was writable" >&2
  exit 51
fi
echo "ROOTFS_RO_OK"
"#;
        let mut spec = SandboxSpec::new(
            &src,
            &scratch,
            vec!["/bin/sh".to_string(), "-c".to_string(), script.to_string()],
        );
        spec.rootfs_dir = Some(rootfs.clone());
        spec.data_blobs.push(ReadOnlyMount {
            host_path: vendor_blob,
            sandbox_path: "/opt/anneal-cargo-vendor".to_string(),
        });
        for host_dir in ["/usr", "/bin", "/lib", "/lib64"] {
            let p = Path::new(host_dir);
            if p.exists() {
                spec.extra_ro_mounts.push(ReadOnlyMount {
                    host_path: p.to_path_buf(),
                    sandbox_path: host_dir.to_string(),
                });
            }
        }

        let res = RootfsBwrap::default().execute(&spec).unwrap();
        assert_eq!(res.exit_code, 0, "stderr={}", res.stderr);
        assert!(
            res.stdout
                .contains("PATH=/opt/anneal-lean/bin:/opt/anneal-rust/bin:/opt/cargo/bin:/usr/bin:/bin"),
            "stdout={}",
            res.stdout
        );
        assert!(res.stdout.contains("RUSTUP_HOME=/opt/rustup"));
        assert!(res.stdout.contains("CARGO_HOME=/opt/cargo"));
        assert!(
            res.stdout
                .contains("NIX_CONFIG=experimental-features = nix-command flakes")
        );
        assert!(res.stdout.contains("GITHUB_TOKEN=\n"));
        assert!(res.stdout.contains("ACTIONS_RUNTIME_TOKEN=\n"));
        assert!(res.stdout.contains("ACTIONS_ID_TOKEN_REQUEST_TOKEN=\n"));
        assert!(res.stdout.contains("BLOB=vendored-ok"));
        assert!(res.stdout.contains("ROOTFS_RO_OK"));

        // With `disable_lean_elab = true`, OCI PATH strips
        // `/opt/anneal-lean/bin` AND masks `/opt/anneal-lean/bin/lean`,
        // while still keeping `/opt/anneal-rust/bin`, `/opt/cargo/bin`, and
        // `RUSTUP_HOME=/opt/rustup`!
        let mut masked_spec = spec;
        masked_spec.disable_lean_elab = true;
        masked_spec.command = vec![
            "/bin/sh".to_string(),
            "-c".to_string(),
            r#"
if /opt/anneal-lean/bin/lean 2>/dev/null; then
  echo "FAIL: rootfs lean executed" >&2
  exit 52
fi
echo "PATH=$PATH"
echo "RUSTUP_HOME=$RUSTUP_HOME"
echo "ROOTFS_LEAN_MASKED"
"#
            .to_string(),
        ];
        let res_masked = RootfsBwrap::default().execute(&masked_spec).unwrap();
        assert_eq!(res_masked.exit_code, 0, "stderr={}", res_masked.stderr);
        assert!(res_masked.stdout.contains("ROOTFS_LEAN_MASKED"));
        assert!(!res_masked.stdout.contains("/opt/anneal-lean/bin"));
        assert!(
            res_masked
                .stdout
                .contains("PATH=/opt/anneal-rust/bin:/opt/cargo/bin:/usr/bin:/bin")
        );
        assert!(res_masked.stdout.contains("RUSTUP_HOME=/opt/rustup"));
    }

    #[test]
    fn live_bwrap_disable_lean_elab_masks_all_canonical_lean_dirs_and_path() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("src");
        let scratch = tmp.path().join("scratch");
        fs::create_dir_all(&src).unwrap();
        fs::create_dir_all(&scratch).unwrap();

        let dirs = [
            ("anneal_lean", "/opt/anneal-lean/bin"),
            ("anneal_nix", "/opt/anneal-nix/lean-toolchain/bin"),
            ("opt_lean", "/opt/lean/bin"),
            ("custom_path", "/opt/custom-path/bin"),
        ];
        let mut spec = SandboxSpec::new(
            &src,
            &scratch,
            vec![
                "/bin/sh".to_string(),
                "-c".to_string(),
                r#"
for d in /opt/anneal-lean/bin /opt/anneal-nix/lean-toolchain/bin /opt/lean/bin /opt/custom-path/bin; do
  if "$d/lean" 2>/dev/null; then
    echo "FAIL: $d/lean executed" >&2
    exit 40
  fi
  if "$d/lake" 2>/dev/null; then
    echo "FAIL: $d/lake executed" >&2
    exit 41
  fi
done
echo "ALL_LEAN_DIRS_MASKED"
"#
                .to_string(),
            ],
        );

        for (local_name, sb_dir) in dirs {
            let host_dir = tmp.path().join(local_name);
            fs::create_dir_all(&host_dir).unwrap();
            for tool in ["lean", "lake"] {
                let bin = host_dir.join(tool);
                fs::write(&bin, b"#!/bin/sh\necho LEAKED\n").unwrap();
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt as _;
                    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
                }
            }
            spec.extra_ro_mounts.push(ReadOnlyMount {
                host_path: host_dir,
                sandbox_path: sb_dir.to_string(),
            });
        }
        spec.env_vars.insert(
            "PATH".to_string(),
            "/opt/custom-path/bin:/usr/bin:/bin".to_string(),
        );
        spec.disable_lean_elab = true;

        let res = NixBwrap::default().execute(&spec).unwrap();
        assert_eq!(res.exit_code, 0, "stdout={} stderr={}", res.stdout, res.stderr);
        assert!(res.stdout.contains("ALL_LEAN_DIRS_MASKED"));
    }

    #[test]
    fn live_nix_bwrap_includes_nix_profile_bin_in_path() {
        let src = tempfile::tempdir().unwrap();
        let scratch = tempfile::tempdir().unwrap();
        let spec = SandboxSpec::new(
            src.path(),
            scratch.path(),
            vec![
                "/bin/sh".to_string(),
                "-c".to_string(),
                "echo PATH=$PATH".to_string(),
            ],
        );
        let res = NixBwrap::default().execute(&spec).unwrap();
        assert_eq!(res.exit_code, 0, "stderr={}", res.stderr);
        assert!(
            res.stdout.contains("/nix/var/nix/profiles/default/bin"),
            "NixBwrap PATH missing nix profile bin: {}",
            res.stdout
        );
    }

    #[test]
    fn native_tainted_translates_work_paths_and_injects_work_dir_for_drivers() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("repo");
        let scratch = tmp.path().join("scratch");
        fs::create_dir_all(src.join("checks")).unwrap();
        fs::create_dir_all(&scratch).unwrap();
        fs::write(src.join("hello.txt"), b"native-work-ok\n").unwrap();
        fs::write(
            src.join("checks/probe.py"),
            r#"
import argparse, pathlib
ap = argparse.ArgumentParser()
ap.add_argument("--work-dir", type=pathlib.Path, default=pathlib.Path("/work"))
ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch"))
args = ap.parse_args()
print("WORK_CONTENT=" + (args.work_dir / "hello.txt").read_text().strip())
print("SCRATCH_EXISTS=" + str(args.scratch_dir.is_dir()))
"#,
        )
        .unwrap();

        // 1. Canonical manifest command without explicit `--work-dir`
        let spec_default = SandboxSpec::new(
            &src,
            &scratch,
            vec![
                "python3".to_string(),
                "-I".to_string(),
                "-B".to_string(),
                "/work/checks/probe.py".to_string(),
            ],
        );
        let res1 = NativeTainted.execute(&spec_default).unwrap();
        assert_eq!(res1.exit_code, 0, "stderr={}", res1.stderr);
        assert!(res1.stdout.contains("WORK_CONTENT=native-work-ok"));
        assert!(res1.stdout.contains("SCRATCH_EXISTS=True"));

        // 2. Explicit `--work-dir /work` and `--scratch-dir=/scratch`
        let spec_explicit = SandboxSpec::new(
            &src,
            &scratch,
            vec![
                "python3".to_string(),
                "-I".to_string(),
                "-B".to_string(),
                "/work/checks/probe.py".to_string(),
                "--work-dir".to_string(),
                "/work".to_string(),
                "--scratch-dir=/scratch".to_string(),
            ],
        );
        let res2 = NativeTainted.execute(&spec_explicit).unwrap();
        assert_eq!(res2.exit_code, 0, "stderr={}", res2.stderr);
        assert!(res2.stdout.contains("WORK_CONTENT=native-work-ok"));
        assert!(res2.stdout.contains("SCRATCH_EXISTS=True"));
    }
}
