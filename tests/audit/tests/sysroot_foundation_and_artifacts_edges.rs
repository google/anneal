// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verify `verify_sysroot_foundation_dir` manifest hashing, module filtering,
//! identifier validation, symlink/file-type/permission guards, and
//! `ModuleArtifacts` wire framing.

#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use anneal_audit::{
    IR_PARTS, ModuleArtifacts, OLEAN_PARTS, PARTS, sha256_bytes, verify_sysroot_foundation_dir,
};

/// Compute the canonical sysroot manifest SHA-256 over sorted
/// `"{rel}:{sha256}\n"` lines for `(rel, bytes)` entries.
fn manifest_sha(entries: &[(&str, &[u8])]) -> String {
    let mut sorted: BTreeMap<&str, String> = BTreeMap::new();
    for (rel, bytes) in entries {
        assert!(sorted.insert(rel, sha256_bytes(bytes)).is_none(), "duplicate {rel}");
    }
    let mut manifest = String::new();
    for (rel, sha) in &sorted {
        manifest.push_str(rel);
        manifest.push(':');
        manifest.push_str(sha);
        manifest.push('\n');
    }
    sha256_bytes(manifest.as_bytes())
}

fn write_rel(base: &Path, rel: &str, bytes: &[u8]) {
    let path = base.join(rel);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(&path, bytes).unwrap();
}

fn setup_empty_pkgs(lib_dir: &Path) {
    for pkg in ["Init", "Std", "Lean"] {
        fs::create_dir_all(lib_dir.join(pkg)).unwrap();
    }
}

#[test]
fn canonical_manifest_framing_case_tolerance_and_empty_subsets() {
    let tmp = tempfile::tempdir().unwrap();
    let lib_dir = tmp.path().join("lib/lean");
    setup_empty_pkgs(&lib_dir);

    let entries: Vec<(&str, &[u8])> = vec![
        ("Init.olean", b"init-olean"),
        ("Init.olean.server", b"init-srv"),
        ("Init.olean.private", b"init-priv"),
        ("Init/Core.olean", b"init-core"),
        ("Std.ir", b"std-ir"),
        ("Std/Data/Extra.olean", b"std-extra"),
        ("Lean.ir.sig", b"lean-irsig"),
        ("Lean/Elab/Stub.olean", b"lean-stub"),
    ];
    for (rel, bytes) in &entries {
        write_rel(&lib_dir, rel, bytes);
    }

    let expected_sha = manifest_sha(&entries);
    let mods = verify_sysroot_foundation_dir(&lib_dir, &BTreeSet::new(), &expected_sha).unwrap();
    assert_eq!(mods, vec!["Init", "Init.Core", "Lean.Elab.Stub", "Std.Data.Extra"]);

    // Case-insensitive digest comparison accepts uppercase hex.
    let upper = expected_sha.to_ascii_uppercase();
    assert_eq!(verify_sysroot_foundation_dir(&lib_dir, &BTreeSet::new(), &upper).unwrap(), mods);

    // Absent `Std/` or `Lean/` subsets (empty directories) are tolerated.
    let empty_subset_dir = tmp.path().join("subset/lib/lean");
    setup_empty_pkgs(&empty_subset_dir);
    write_rel(&empty_subset_dir, "Init.olean", b"only-init");
    let sub_sha = manifest_sha(&[("Init.olean", b"only-init")]);
    assert_eq!(
        verify_sysroot_foundation_dir(&empty_subset_dir, &BTreeSet::new(), &sub_sha).unwrap(),
        vec!["Init"]
    );
}

#[test]
fn foundation_filtering_ignores_non_olean_outputs_and_detects_single_byte_flips() {
    let tmp = tempfile::tempdir().unwrap();
    let lib_dir = tmp.path().join("lib/lean");
    setup_empty_pkgs(&lib_dir);

    let entries: Vec<(&str, &[u8])> = vec![
        ("Init.olean", b"init-o"),
        ("Init/Core.olean", b"core-o"),
        ("Init/Core.olean.server", b"core-s"),
        ("Init/Core.olean.private", b"core-p"),
        ("Std.ir", b"std-ir"),
        ("Std/Data/Extra.olean", b"extra-o"),
        ("Lean/Elab/Stub.ir.sig", b"stub-sig"),
        ("Lean/Elab/Stub.olean", b"stub-o"),
    ];
    for (rel, bytes) in &entries {
        write_rel(&lib_dir, rel, bytes);
    }

    let foundation =
        BTreeSet::from(["Init".to_owned(), "Init.Core".to_owned(), "MissingMod".to_owned()]);
    let expected_sha = manifest_sha(&entries);
    let mods = verify_sysroot_foundation_dir(&lib_dir, &foundation, &expected_sha).unwrap();
    assert_eq!(mods, vec!["Lean.Elab.Stub", "Std.Data.Extra"]);

    // A 1-byte flip in any of the 5 PARTS under Init/Std/Lean fails closed.
    let probe_files = [
        ("olean", "Init/Core.olean"),
        ("olean.server", "Init/Core.olean.server"),
        ("olean.private", "Init/Core.olean.private"),
        ("ir.sig", "Lean/Elab/Stub.ir.sig"),
        ("ir", "Std.ir"),
    ];
    assert_eq!(probe_files.len(), PARTS.len());
    for (part, rel) in probe_files {
        let p = lib_dir.join(rel);
        let orig = fs::read(&p).unwrap();
        let mut flipped = orig.clone();
        flipped[0] ^= 0xff;
        fs::write(&p, &flipped).unwrap();

        let err = verify_sysroot_foundation_dir(&lib_dir, &foundation, &expected_sha).unwrap_err();
        assert_eq!(err.code, 1, "part={part}: {err:?}");
        assert_eq!(err.phase, "sysroot-foundation", "part={part}: {err:?}");
        assert!(err.message.contains("manifest SHA-256 mismatch"), "part={part}: {err:?}");

        fs::write(&p, &orig).unwrap();
    }
}

#[test]
fn foreign_dirs_and_non_part_suffixes_are_ignored_while_bad_idents_fail_closed() {
    let tmp = tempfile::tempdir().unwrap();
    let lib_dir = tmp.path().join("lib/lean");
    setup_empty_pkgs(&lib_dir);

    let canonical = [("Init/Core.olean", &b"core-bytes"[..])];
    write_rel(&lib_dir, "Init/Core.olean", b"core-bytes");
    // Foreign sibling dir & non-PARTS files must neither alter digest nor mods.
    write_rel(&lib_dir, "Custom/Mod.olean", b"ignored-foreign");
    write_rel(&lib_dir, "Init/README.txt", b"ignored-txt");
    write_rel(&lib_dir, "Std/Mod.ilean", b"ignored-ilean");
    write_rel(&lib_dir, "Lean/Mod.olean2", b"ignored-suffix");

    let expected_sha = manifest_sha(&canonical);
    let mods = verify_sysroot_foundation_dir(&lib_dir, &BTreeSet::new(), &expected_sha).unwrap();
    assert_eq!(mods, vec!["Init.Core"]);

    // Invalid sysroot module identifiers fail closed in `sysroot-foundation`.
    for (rel, bad_ident) in [
        ("Init/bad-name.olean", "Init.bad-name"),
        ("Std/123.olean", "Std.123"),
        ("Lean/_leading.olean", "Lean._leading"),
    ] {
        let bad_path = lib_dir.join(rel);
        write_rel(&lib_dir, rel, b"bad");
        let err =
            verify_sysroot_foundation_dir(&lib_dir, &BTreeSet::new(), &expected_sha).unwrap_err();
        assert_eq!(err.code, 1, "{rel}: {err:?}");
        assert_eq!(err.phase, "sysroot-foundation", "{rel}: {err:?}");
        assert!(
            err.message.contains(&format!("invalid sysroot module identifier: {bad_ident}")),
            "{rel}: {err:?}"
        );
        fs::remove_file(&bad_path).unwrap();
    }
}

#[cfg(unix)]
#[test]
fn unix_symlink_file_type_and_permission_guards_fail_closed() {
    use std::{
        os::unix::fs::{PermissionsExt, symlink},
        process::Command,
    };

    struct ModeRestoreGuard {
        path: PathBuf,
        mode: u32,
    }

    impl Drop for ModeRestoreGuard {
        fn drop(&mut self) {
            let _ = fs::set_permissions(&self.path, fs::Permissions::from_mode(self.mode));
        }
    }

    let tmp = tempfile::tempdir().unwrap();
    let expected_sha = "0".repeat(64);

    // 1. Symlinked top-level `Init.olean` and symlinked top-level `Std` dir.
    let lib_sym_file = tmp.path().join("sym-file/lib/lean");
    setup_empty_pkgs(&lib_sym_file);
    let real_target = tmp.path().join("real.olean");
    fs::write(&real_target, b"x").unwrap();
    symlink(&real_target, lib_sym_file.join("Init.olean")).unwrap();
    let err =
        verify_sysroot_foundation_dir(&lib_sym_file, &BTreeSet::new(), &expected_sha).unwrap_err();
    assert_eq!(err.code, 1);
    assert_eq!(err.phase, "sysroot-foundation");
    assert!(err.message.contains("symlink forbidden in sysroot"), "{err:?}");

    let lib_sym_dir = tmp.path().join("sym-dir/lib/lean");
    fs::create_dir_all(lib_sym_dir.join("Init")).unwrap();
    fs::create_dir_all(lib_sym_dir.join("Lean")).unwrap();
    let real_pkg = tmp.path().join("real-pkg");
    fs::create_dir_all(&real_pkg).unwrap();
    symlink(&real_pkg, lib_sym_dir.join("Std")).unwrap();
    let err =
        verify_sysroot_foundation_dir(&lib_sym_dir, &BTreeSet::new(), &expected_sha).unwrap_err();
    assert_eq!(err.code, 1);
    assert_eq!(err.phase, "sysroot-foundation");
    assert!(err.message.contains("symlink forbidden in sysroot"), "{err:?}");

    // 2. Unexpected file type: dir `Init.olean` and FIFO `Lean/pipe.olean`.
    let lib_bad_type = tmp.path().join("bad-type/lib/lean");
    setup_empty_pkgs(&lib_bad_type);
    fs::create_dir_all(lib_bad_type.join("Init.olean")).unwrap();
    let err =
        verify_sysroot_foundation_dir(&lib_bad_type, &BTreeSet::new(), &expected_sha).unwrap_err();
    assert_eq!(err.code, 1);
    assert_eq!(err.phase, "sysroot-foundation");
    assert!(err.message.contains("unexpected file type in sysroot"), "{err:?}");

    let lib_fifo = tmp.path().join("fifo/lib/lean");
    setup_empty_pkgs(&lib_fifo);
    let fifo_path = lib_fifo.join("Lean/pipe.olean");
    let mkfifo_status = Command::new("mkfifo").arg(&fifo_path).status().unwrap();
    assert!(mkfifo_status.success(), "mkfifo failed for {}", fifo_path.display());
    let err =
        verify_sysroot_foundation_dir(&lib_fifo, &BTreeSet::new(), &expected_sha).unwrap_err();
    assert_eq!(err.code, 1);
    assert_eq!(err.phase, "sysroot-foundation");
    assert!(err.message.contains("unexpected file type in sysroot"), "{err:?}");

    // 3. `0o000` permissions on `Init` (only assert when kernel enforces DAC).
    let lib_perm = tmp.path().join("perm/lib/lean");
    setup_empty_pkgs(&lib_perm);
    let locked_init = lib_perm.join("Init");
    fs::write(locked_init.join("Core.olean"), b"locked").unwrap();
    fs::set_permissions(&locked_init, fs::Permissions::from_mode(0o000)).unwrap();
    let _restore = ModeRestoreGuard { path: locked_init.clone(), mode: 0o755 };
    if fs::read_dir(&locked_init).is_err() {
        let err =
            verify_sysroot_foundation_dir(&lib_perm, &BTreeSet::new(), &expected_sha).unwrap_err();
        assert_eq!(err.code, 1);
        assert_eq!(err.phase, "sysroot-foundation");
        assert!(
            err.message.contains("cannot inspect sysroot")
                || err.message.contains("cannot walk sysroot"),
            "{err:?}"
        );
    }
}

#[test]
fn module_artifacts_enforces_mandatory_olean_and_canonical_wire_ordering() {
    let missing_olean = BTreeMap::from([
        ("olean.server", "Mod.olean.server".to_owned()),
        ("ir", "Mod.ir".to_owned()),
    ]);
    let err = ModuleArtifacts::from_available(&missing_olean, "stage", || {
        "missing primary olean".to_owned()
    })
    .unwrap_err();
    assert_eq!(err.code, 2);
    assert_eq!(err.phase, "stage");
    assert_eq!(err.message, "missing primary olean");

    let mut full = BTreeMap::new();
    for part in IR_PARTS.iter().rev().chain(OLEAN_PARTS.iter().rev()) {
        full.insert(*part, format!("Mod.{part}"));
    }
    let artifacts =
        ModuleArtifacts::from_available(&full, "stage", || unreachable!("olean exists")).unwrap();
    assert_eq!(artifacts.olean_parts, vec!["Mod.olean", "Mod.olean.server", "Mod.olean.private"]);
    assert_eq!(artifacts.ir_parts, vec!["Mod.ir.sig", "Mod.ir"]);
    let wire = artifacts.to_wire();
    assert_eq!(wire[0], artifacts.olean_parts.as_slice());
    assert_eq!(wire[1], artifacts.ir_parts.as_slice());
}
