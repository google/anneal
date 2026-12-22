// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end containment and negative escape tests for `ExecSeal` Tier 1
//! (`linux_bwrap`) and Tier 2 (`linux_landlock_seccomp`).
//!
//! Some tests live in domain submodules under `tests/sandbox_escape/`, which
//! share this file's helpers and imports through `use super::*`. The three
//! tests that `ci/run_anneal_check.sh` selects by exact name keep thin
//! `#[test]` wrappers here (delegating to submodules) so that their names keep
//! no module prefix.

#![cfg(target_os = "linux")]

use std::collections::BTreeMap;
use std::env;
use std::ffi::CString;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anneal_testkit::{ToolchainEnv, lean_prefix};
use cargo_anneal::sandbox::{
    ActiveSandbox, MountSpec, PathMapper, SandboxPolicy, SandboxRuntime, create_dir_mode,
    force_tier1_runtime, force_tier2_runtime, make_tree_writable, set_mode,
    validate_and_promote_olean, validate_inspector_result,
};
use cargo_anneal::{Checker, SandboxMode, default_lean_path};

use self::escape_probe::run_child_escape_probe;

const PROBE_ENV: &str = "ANNEAL_SANDBOX_ESCAPE_PROBE";

fn repo_root() -> PathBuf {
    ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))
        .expect("resolve anneal repo root")
}

fn installed_lean() -> PathBuf {
    if let Some(p) = env::var_os("ANNEAL_LEAN") {
        let path = PathBuf::from(p);
        if path.is_file() {
            return path;
        }
    }
    // Keep `cargo_anneal::default_lean_path()` so fallback selection stays
    // pinned to `LOCKED_LEAN_SHA256`.
    default_lean_path()
}

#[test]
fn sandbox_escape_vectors_blocked_in_tier1_and_tier2() {
    vectors::sandbox_escape_vectors_blocked_in_tier1_and_tier2();
}

#[test]
fn wall_clock_timeout_kills_process_group_in_tier1_and_tier2() {
    timeout_and_pid1::wall_clock_timeout_kills_process_group_in_tier1_and_tier2();
}

#[test]
fn tier1_as_pid1_prevents_post_exit_out_writes() {
    timeout_and_pid1::tier1_as_pid1_prevents_post_exit_out_writes();
}

#[path = "sandbox_escape/escape_probe.rs"]
mod escape_probe;
#[path = "sandbox_escape/live_lean.rs"]
mod live_lean;
#[path = "sandbox_escape/prefix_and_seccomp.rs"]
mod prefix_and_seccomp;
#[path = "sandbox_escape/timeout_and_pid1.rs"]
mod timeout_and_pid1;
#[path = "sandbox_escape/vectors.rs"]
mod vectors;

fn elf64_bytes(phoff: u64, entsz: u16, phnum: u16, body: &[u8]) -> Vec<u8> {
    let mut bytes = vec![0u8; 64 + body.len()];
    bytes[0..4].copy_from_slice(b"\x7fELF");
    bytes[4] = 2;
    bytes[5] = 1;
    bytes[32..40].copy_from_slice(&phoff.to_le_bytes());
    bytes[54..56].copy_from_slice(&entsz.to_le_bytes());
    bytes[56..58].copy_from_slice(&phnum.to_le_bytes());
    bytes[64..].copy_from_slice(body);
    bytes
}

fn pt_interp_phdr(p_offset: u64, p_filesz: u64) -> [u8; 56] {
    let mut phdr = [0u8; 56];
    phdr[0..4].copy_from_slice(&3u32.to_le_bytes());
    phdr[8..16].copy_from_slice(&p_offset.to_le_bytes());
    phdr[32..40].copy_from_slice(&p_filesz.to_le_bytes());
    phdr
}

#[test]
fn hardening_sandbox_policy_caps_promotion_and_copy_readonly_guards() {
    use std::{
        collections::BTreeSet,
        os::unix::fs::{MetadataExt, symlink},
    };

    use cargo_anneal::sandbox::{
        MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES as MAX_CAP, copy_readonly_file,
        validate_and_promote_olean_set, validate_max_inspector_result_bytes,
        validate_toolchain_mount_dir,
    };

    assert_eq!(ActiveSandbox::LinuxBwrap.as_str(), "linux_bwrap");
    assert_eq!(ActiveSandbox::LinuxLandlockSeccomp.as_str(), "linux_landlock_seccomp");
    assert_eq!(ActiveSandbox::None.as_str(), "none");

    assert_eq!(validate_max_inspector_result_bytes(1), Ok(1));
    assert_eq!(validate_max_inspector_result_bytes(MAX_CAP), Ok(MAX_CAP));
    assert!(validate_max_inspector_result_bytes(0).unwrap_err().contains("at least 1"));
    assert!(
        validate_max_inspector_result_bytes(MAX_CAP + 1)
            .unwrap_err()
            .contains("exceeds hard ceiling")
    );
    assert!(
        validate_toolchain_mount_dir(Path::new("rel/prefix"), None, "prefix")
            .unwrap_err()
            .message
            .contains("refusing non-absolute")
    );

    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let src = d.join("src.txt");
    fs::write(&src, b"readonly-body").unwrap();
    let copied = d.join("nested/dir/copied.txt");
    copy_readonly_file(&src, &copied, "stage").unwrap();
    let meta = fs::symlink_metadata(&copied).unwrap();
    assert_eq!((meta.nlink(), meta.permissions().mode() & 0o777), (1, 0o444));
    assert_eq!(fs::read(&copied).unwrap(), b"readonly-body");
    let sym_dst = d.join("sym-dst");
    symlink(&src, &sym_dst).unwrap();
    assert!(
        copy_readonly_file(&src, &sym_dst, "stage").unwrap_err().message.contains("cannot write")
    );

    let (out, dest) = (d.join("out"), d.join("dest"));
    fs::create_dir(&out).unwrap();
    fs::write(out.join("A.olean"), b"olean\x02ok").unwrap();
    fs::write(out.join("A.ir"), b"discard").unwrap();
    let promo = BTreeSet::from(["A.olean".to_owned()]);
    let disc = BTreeSet::from(["A.ir".to_owned()]);
    validate_and_promote_olean_set(&out, &promo, &disc, "A.olean", &dest).unwrap();
    assert!(!out.join("A.ir").exists());
    assert_eq!(fs::metadata(dest.join("A.olean")).unwrap().permissions().mode() & 0o777, 0o444);
    fs::write(out.join("A.olean"), b"olean\x02ok").unwrap();
    fs::write(out.join("rogue.txt"), b"x").unwrap();
    assert!(
        validate_and_promote_olean_set(&out, &promo, &disc, "A.olean", &dest)
            .unwrap_err()
            .message
            .contains("rogue.txt")
    );
}

#[test]
fn hardening_parse_elf64_pt_interp_and_symlink_resolution_guards() {
    use std::os::unix::fs::symlink;

    use cargo_anneal::sandbox::{parse_elf64_pt_interp, resolve_pt_interp_paths};

    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let write = |name: &str, data: Vec<u8>| {
        let p = d.join(name);
        fs::write(&p, data).unwrap();
        p
    };

    let err_has = |name: &str, data: Vec<u8>, needle: &str| {
        let e = parse_elf64_pt_interp(&write(name, data)).unwrap_err();
        assert!(e.contains(needle), "{name}: expected {needle:?} in {e}");
    };
    err_has("short", vec![0; 16], "smaller than an ELF64 header");
    let mut bad_magic = elf64_bytes(64, 56, 0, &[]);
    bad_magic[0] = b'X';
    err_has("notelf", bad_magic, "is not an ELF binary");
    let mut wrong = elf64_bytes(64, 56, 0, &[]);
    wrong[4] = 1;
    err_has("elf32", wrong, "not little-endian ELF64");
    let mut big_end = elf64_bytes(64, 56, 0, &[]);
    big_end[5] = 2;
    err_has("elfbe", big_end, "not little-endian ELF64");
    let static_elf = write("static", elf64_bytes(64, 56, 0, &[]));
    assert_eq!(parse_elf64_pt_interp(&static_elf).unwrap(), None);
    assert!(resolve_pt_interp_paths(&static_elf).unwrap().is_empty());

    err_has("smallent", elf64_bytes(64, 32, 1, &[0u8; 32]), "invalid ELF64 e_phentsize");
    err_has("phdroob", elf64_bytes(64, 56, 1, &[]), "out of bounds");

    err_has("zsz", elf64_bytes(64, 56, 1, &pt_interp_phdr(120, 0)), "invalid PT_INTERP size 0");
    let mut huge_body = pt_interp_phdr(120, 4097).to_vec();
    huge_body.extend(std::iter::repeat_n(b'a', 4096));
    huge_body.push(0);
    err_has("huge", elf64_bytes(64, 56, 1, &huge_body), "invalid PT_INTERP size 4097");
    err_has("eof", elf64_bytes(64, 56, 1, &pt_interp_phdr(120, 4)), "past EOF");

    let mut empty_cstr = pt_interp_phdr(120, 4).to_vec();
    empty_cstr.extend_from_slice(b"\0abc");
    err_has("emptyc", elf64_bytes(64, 56, 1, &empty_cstr), "empty PT_INTERP");
    let mut nonutf8 = pt_interp_phdr(120, 4).to_vec();
    nonutf8.extend_from_slice(b"\xff\0ab");
    err_has("badutf8", elf64_bytes(64, 56, 1, &nonutf8), "non-UTF-8 PT_INTERP");

    let real_ld = write("ld-real.so", vec![]);
    let link_ld = d.join("ld-link.so");
    symlink(&real_ld, &link_ld).unwrap();
    let mut interp = link_ld.as_os_str().as_bytes().to_vec();
    interp.push(0);
    let mut payload = pt_interp_phdr(120, interp.len() as u64).to_vec();
    payload.extend_from_slice(&interp);
    let dyn_elf = write("dyn", elf64_bytes(64, 56, 1, &payload));
    assert_eq!(parse_elf64_pt_interp(&dyn_elf).unwrap(), Some(link_ld.clone()));
    assert_eq!(
        resolve_pt_interp_paths(&dyn_elf).unwrap(),
        vec![link_ld, fs::canonicalize(&real_ld).unwrap()]
    );
}
