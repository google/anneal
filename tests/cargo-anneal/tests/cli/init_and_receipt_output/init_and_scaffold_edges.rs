// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Edge tests for `cargo anneal init`: license header stripping, manifest
// validation, ancestor/symlink traversal, atomicity, and profile/select flags.

use std::{fs, path::Path, process::Output};

use super::*;

const PKG_TOML: &str = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";

fn run_init(dir: &Path, args: &[&str], color_env: Option<(&str, &str)>) -> Output {
    let mut cmd = command(Route::Direct, dir);
    cmd.env_remove("CARGO_TERM_COLOR").env_remove("CLICOLOR_FORCE").env_remove("NO_COLOR");
    if let Some((key, val)) = color_env {
        cmd.env(key, val);
    }
    cmd.arg("init").args(args).output().unwrap()
}

fn check_init_ok(dir: &Path, args: &[&str], out_needles: &[&str]) -> String {
    let out = run_init(dir, args, None);
    assert_eq!(out.status.code(), Some(0), "args={args:?}: {out:?}");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    for needle in out_needles {
        assert!(stdout.contains(needle), "stdout missing `{needle}`:\n{stdout}");
    }
    stdout
}

fn check_init_err(dir: &Path, args: &[&str], err_needle: &str) {
    let out = run_init(dir, args, None);
    assert_eq!(out.status.code(), Some(1), "args={args:?}: {out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains(err_needle), "stderr missing `{err_needle}`:\n{stderr}");
}

#[test]
fn standalone_strip_license_header_defaults_and_color_envs() {
    for color_env in [
        None,
        Some(("CARGO_TERM_COLOR", "always")),
        Some(("CLICOLOR_FORCE", "1")),
        Some(("NO_COLOR", "1")),
    ] {
        let project = tempfile::tempdir().unwrap();
        let out = run_init(project.path(), &["--standalone"], color_env);
        assert_eq!(out.status.code(), Some(0), "env={color_env:?}: {out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("cargo anneal verify --request ./request.json")
                || stdout.contains("cargo anneal verify --request request.json"),
            "unexpected standalone stdout ({color_env:?}):\n{stdout}"
        );

        let lib_rs = fs::read_to_string(project.path().join("lib.rs")).unwrap();
        assert!(!lib_rs.contains("// Copyright"), "header survived in lib.rs:\n{lib_rs}");
        assert!(lib_rs.starts_with("pub fn "), "expected leading Rust item:\n{lib_rs}");

        for lean_name in ["Spec.lean", "Proof.lean"] {
            let lean_src = fs::read_to_string(project.path().join(lean_name)).unwrap();
            assert!(!lean_src.contains("-- Copyright"), "header survived in {lean_name}");
            assert!(
                lean_src.starts_with("module\n"),
                "{lean_name} should start cleanly with `module\\n`:\n{lean_src}"
            );
        }

        let req_raw = fs::read_to_string(project.path().join("request.json")).unwrap();
        let req_json: serde_json::Value = serde_json::from_str(&req_raw).unwrap();
        assert_eq!(req_json["schema_version"], 1, "{req_json}");
        assert_eq!(req_json["compilation"]["source_files"], serde_json::json!(["lib.rs"]));
    }
}

#[test]
fn manifest_comment_parsing_select_profile_and_default_proof_dir() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // Package manifest with [workspace] and inline comment after [package].
    let commented_toml =
        "[workspace]\n[package] # inline comment\nname = \"demo\"\nversion = \"0.1.0\"\n";
    fs::write(root.join("Cargo.toml"), commented_toml).unwrap();
    let v1_dir = root.join("v1_proof");
    let v1_out =
        check_init_ok(root, &["--profile", "v1", "--proof-dir", v1_dir.to_str().unwrap()], &[]);
    assert!(!v1_out.contains("mir_profile_version = 2"), "v1 stdout mentioned v2:\n{v1_out}");
    let v1_spec = fs::read_to_string(v1_dir.join("Spec.lean")).unwrap();
    let v1_proof = fs::read_to_string(v1_dir.join("Proof.lean")).unwrap();
    assert!(v1_spec.contains("def specs : Specs where"), "{v1_spec}");
    assert!(v1_proof.contains("bodyVerified_of_safe"), "{v1_proof}");

    let v2_dir = root.join("v2_proof");
    let v2_out = check_init_ok(
        root,
        &["--profile", "v2", "--proof-dir", v2_dir.to_str().unwrap()],
        &["mir_profile_version = 2", "--profile v1"],
    );
    assert!(v2_out.contains("Spec.lean") && v2_out.contains("Proof.lean"), "{v2_out}");
    let v2_proof = fs::read_to_string(v2_dir.join("Proof.lean")).unwrap();
    assert!(v2_proof.contains("BodyVerifiedV2") && v2_proof.contains("execProgV2"), "{v2_proof}");

    // CR in `--select` must fail closed as empty or multiline.
    check_init_err(root, &["--select", "a\rb"], "empty or multiline");

    // Non-UTF-8 Cargo.toml must fail with `cannot read`.
    let non_utf8 = root.join("bad_utf8.toml");
    fs::write(&non_utf8, b"\xff\xfe").unwrap();
    check_init_err(root, &["--manifest-path", non_utf8.to_str().unwrap()], "cannot read");

    // Default proof_dir resolves to `<manifest_dir>/proof` when omitted.
    let sub = root.join("sub");
    fs::create_dir_all(&sub).unwrap();
    let sub_toml = sub.join("Cargo.toml");
    fs::write(&sub_toml, PKG_TOML).unwrap();
    check_init_ok(root, &["--manifest-path", "sub/Cargo.toml"], &["sub/Cargo.toml", "sub/proof"]);
    assert!(sub.join("proof/Spec.lean").is_file());
    assert!(sub.join("proof/Proof.lean").is_file());

    // Unreadable Cargo.toml (0o000) fails cleanly under non-root enforcement.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let locked = root.join("locked.toml");
        fs::write(&locked, PKG_TOML).unwrap();
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).unwrap();
        if fs::read_to_string(&locked).is_err() {
            check_init_err(root, &["--manifest-path", locked.to_str().unwrap()], "cannot read");
        }
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o644)).unwrap();
    }
}

#[test]
fn proof_dir_ancestors_trailing_slash_symlinks_and_write_atomicity() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("Cargo.toml"), PKG_TOML).unwrap();

    // Multi-level missing directory creation succeeds.
    check_init_ok(root, &["--proof-dir", "a/b/c"], &["a/b/c"]);
    assert!(root.join("a/b/c/Spec.lean").is_file());
    assert!(root.join("a/b/c/Proof.lean").is_file());

    // Leaf `..` components and non-directory ancestors fail closed.
    for parent_path in ["..", "a/b/.."] {
        check_init_err(root, &["--proof-dir", parent_path], "ending in '..'");
    }
    let regular_file = root.join("not_a_dir");
    fs::write(&regular_file, b"file").unwrap();
    let under_file = format!("{}/nested", regular_file.display());
    check_init_err(root, &["--proof-dir", &under_file], "found non-directory");

    #[cfg(unix)]
    {
        use std::os::unix::fs::{PermissionsExt, symlink};

        // Symlinked existing ancestor dir is allowed for nested proof paths.
        let real_parent = root.join("real_parent");
        fs::create_dir_all(&real_parent).unwrap();
        let sym_parent = root.join("sym_parent");
        symlink(&real_parent, &sym_parent).unwrap();
        let nested_via_sym = format!("{}/nested/proof", sym_parent.display());
        check_init_ok(root, &["--proof-dir", &nested_via_sym], &[]);
        assert!(real_parent.join("nested/proof/Spec.lean").is_file());
        assert!(real_parent.join("nested/proof/Proof.lean").is_file());

        // Dangling symlink ancestor fails with ancestor inspection error.
        let dangling_anc = root.join("dangling_anc");
        symlink(root.join("does_not_exist"), &dangling_anc).unwrap();
        let under_dangling = format!("{}/proof", dangling_anc.display());
        check_init_err(
            root,
            &["--proof-dir", &under_dangling],
            "cannot inspect symlink directory ancestor",
        );

        // Symlink-to-file ancestor fails with `found non-directory`.
        let sym_file = root.join("sym_file");
        symlink(&regular_file, &sym_file).unwrap();
        let under_sym_file = format!("{}/proof", sym_file.display());
        check_init_err(root, &["--proof-dir", &under_sym_file], "found non-directory");

        // Trailing slash on a leaf symlink still checks the symlink itself.
        let leaf_target = root.join("leaf_target");
        fs::create_dir_all(&leaf_target).unwrap();
        let leaf_sym = root.join("leaf_sym");
        symlink(&leaf_target, &leaf_sym).unwrap();
        let trailing_leaf_sym = format!("{}/", leaf_sym.display());
        check_init_err(root, &["--proof-dir", &trailing_leaf_sym], "refusing symlink directory");
        assert!(!leaf_target.join("Spec.lean").exists());

        // Pre-existing dangling symlink at Proof.lean aborts atomically.
        let atomic_dir = root.join("atomic_dangling");
        fs::create_dir_all(&atomic_dir).unwrap();
        let dangling_proof = atomic_dir.join("Proof.lean");
        symlink(root.join("missing_target"), &dangling_proof).unwrap();
        check_init_err(
            root,
            &["--proof-dir", atomic_dir.to_str().unwrap()],
            "refusing to overwrite existing file",
        );
        assert!(!atomic_dir.join("Spec.lean").exists());

        // Read-only proof dir fails with `cannot write` leaving no files.
        let ro_dir = root.join("ro_proof");
        fs::create_dir_all(&ro_dir).unwrap();
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555)).unwrap();
        let probe_err =
            fs::OpenOptions::new().write(true).create_new(true).open(ro_dir.join(".probe"));
        if probe_err.is_err() {
            check_init_err(root, &["--proof-dir", ro_dir.to_str().unwrap()], "cannot write");
            assert!(!ro_dir.join("Spec.lean").exists());
            assert!(!ro_dir.join("Proof.lean").exists());
        }
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755)).unwrap();
    }
}
