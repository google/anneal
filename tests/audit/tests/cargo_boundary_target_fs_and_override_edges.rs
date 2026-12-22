// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verify `check_cargo_boundary` target `path` validation, multi-hop
//! `local_package_closure` lockfile isolation, member manifest shape checks,
//! multi-segment member symlink checks, and root override rejection.

#![forbid(unsafe_code)]

use std::{fs, path::Path};

use anneal_audit::check_cargo_boundary;

fn write_file(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, body).unwrap();
}

fn lock_header(pkgs: &[&str]) -> String {
    let mut out = String::from("version = 4\n");
    for name in pkgs {
        out.push_str(&format!("\n[[package]]\nname = \"{name}\"\nversion = \"0.1.0\"\n"));
    }
    out
}

fn init_base_workspace(root: &Path, members: &[&str], exclude: &[&str], lock_pkgs: &[&str]) {
    let members_toml: Vec<String> = members.iter().map(|m| format!("\"{m}\"")).collect();
    let excl_toml: Vec<String> = exclude.iter().map(|e| format!("\"{e}\"")).collect();
    write_file(
        &root.join("Cargo.toml"),
        &format!(
            "[workspace]\nresolver = \"2\"\nmembers = [{}]\nexclude = [{}]\n",
            members_toml.join(", "),
            excl_toml.join(", "),
        ),
    );
    write_file(&root.join("Cargo.lock"), &lock_header(lock_pkgs));
    write_file(
        &root.join("trusted/rustc-capture/Cargo.toml"),
        "[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
}

#[test]
fn target_path_non_string_and_lexical_escapes_fail_closed() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    init_base_workspace(root, &["trusted/rustc-capture"], &[], &["anneal-rustc-capture"]);
    let cap_toml = root.join("trusted/rustc-capture/Cargo.toml");

    for (label, suffix, needle) in [
        ("lib-path-int", "[lib]\npath = 123\n", "invalid lib.path"),
        ("test-path-bool", "[[test]]\nname = \"t\"\npath = true\n", "invalid test.path"),
        ("empty", "[lib]\npath = \"\"\n", "escapes member directory"),
        ("trailing-slash", "[lib]\npath = \"src/\"\n", "escapes member directory"),
        ("backslash", "[lib]\npath = \"src\\\\lib.rs\"\n", "escapes member directory"),
        ("dot", "[lib]\npath = \".\"\n", "escapes member directory"),
        ("dot-slash", "[lib]\npath = \"./\"\n", "escapes member directory"),
        ("parent-dir", "[lib]\npath = \"a/../../outside.rs\"\n", "escapes member directory"),
    ] {
        write_file(
            &cap_toml,
            &format!(
                "[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
                 edition = \"2024\"\n{suffix}"
            ),
        );
        let err = check_cargo_boundary(root).unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err:?}");
        assert_eq!(err.phase, "cargo-boundary", "{label}: {err:?}");
        assert!(err.message.contains(needle), "{label}: {err:?}");
    }
}

#[test]
fn target_path_on_disk_fs_checks_and_positive_targets() {
    // 1. Positive: clean absent leaf, non-Tools example, and Tools proc-macro.
    let pos_tmp = tempfile::tempdir().unwrap();
    let pos = pos_tmp.path();
    init_base_workspace(
        pos,
        &["trusted/rustc-capture", "tests/m"],
        &["tools/pm"],
        &["anneal-rustc-capture", "test-m"],
    );
    write_file(
        &pos.join("tests/m/Cargo.toml"),
        "[package]\nname = \"test-m\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         publish = false\n\n[lib]\npath = \"src/future.rs\"\n\n\
         [[example]]\nname = \"ex\"\nproc-macro = false\ncrate-type = [\"cdylib\"]\n\
         path = \"examples/ex.rs\"\n",
    );
    write_file(&pos.join("tests/m/examples/ex.rs"), "");
    write_file(
        &pos.join("tools/pm/Cargo.toml"),
        "[package]\nname = \"pm\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         publish = false\n\n[lib]\nproc-macro = true\n\n\
         [[bin]]\nname = \"toolbin\"\ncrate-type = [\"proc-macro\"]\n",
    );
    write_file(&pos.join("tools/pm/Cargo.lock"), &lock_header(&["pm"]));
    check_cargo_boundary(pos).unwrap();

    // 2. Negative: regular file in place of intermediate dir `src/`.
    let file_tmp = tempfile::tempdir().unwrap();
    let froot = file_tmp.path();
    init_base_workspace(
        froot,
        &["trusted/rustc-capture", "tests/m"],
        &[],
        &["anneal-rustc-capture", "test-m"],
    );
    write_file(
        &froot.join("tests/m/Cargo.toml"),
        "[package]\nname = \"test-m\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         publish = false\n\n[lib]\npath = \"src/lib.rs\"\n",
    );
    write_file(&froot.join("tests/m/src"), "not a directory");
    let err = check_cargo_boundary(froot).unwrap_err();
    assert_eq!(err.code, 1);
    assert!(err.message.contains("has non-directory component"), "{err:?}");

    // 3. Negative: directory in place of target leaf file.
    let dir_tmp = tempfile::tempdir().unwrap();
    let droot = dir_tmp.path();
    init_base_workspace(
        droot,
        &["trusted/rustc-capture", "tests/m"],
        &[],
        &["anneal-rustc-capture", "test-m"],
    );
    write_file(
        &droot.join("tests/m/Cargo.toml"),
        "[package]\nname = \"test-m\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         publish = false\n\n[lib]\npath = \"src\"\n",
    );
    fs::create_dir_all(droot.join("tests/m/src")).unwrap();
    let err = check_cargo_boundary(droot).unwrap_err();
    assert_eq!(err.code, 1);
    assert!(err.message.contains("must be a regular file"), "{err:?}");

    // 4. Negative (Unix): symlinked intermediate directory in target path.
    #[cfg(unix)]
    {
        let sym_tmp = tempfile::tempdir().unwrap();
        let sroot = sym_tmp.path();
        init_base_workspace(
            sroot,
            &["trusted/rustc-capture", "tests/m"],
            &[],
            &["anneal-rustc-capture", "test-m"],
        );
        write_file(
            &sroot.join("tests/m/Cargo.toml"),
            "[package]\nname = \"test-m\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
             publish = false\n\n[lib]\npath = \"src/lib.rs\"\n",
        );
        let outside = sroot.join("outside");
        write_file(&outside.join("lib.rs"), "");
        std::os::unix::fs::symlink(&outside, sroot.join("tests/m/src")).unwrap();
        let err = check_cargo_boundary(sroot).unwrap_err();
        assert_eq!(err.code, 1);
        assert!(err.message.contains("traverses disallowed symlink"), "{err:?}");
    }
}

#[test]
fn multi_hop_local_package_closure_and_excluded_lock_isolation() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    init_base_workspace(
        root,
        &["trusted/rustc-capture", "trusted/c", "tests/b", "tests/a"],
        &["crates/x", "crates/y"],
        &["anneal-rustc-capture", "pkg-c", "pkg-b", "pkg-a"],
    );
    write_file(
        &root.join("trusted/c/Cargo.toml"),
        "[package]\nname = \"pkg-c\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &root.join("tests/b/Cargo.toml"),
        "[package]\nname = \"pkg-b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         publish = false\n\n[dependencies]\npkg-c = { path = \"../../trusted/c\" }\n",
    );
    write_file(
        &root.join("tests/a/Cargo.toml"),
        "[package]\nname = \"pkg-a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         publish = false\n\n[dev-dependencies]\npkg-b = { path = \"../b\" }\n",
    );
    write_file(
        &root.join("crates/y/Cargo.toml"),
        "[package]\nname = \"pkg-y\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(&root.join("crates/y/Cargo.lock"), &lock_header(&["pkg-y"]));
    write_file(
        &root.join("crates/x/Cargo.toml"),
        "[package]\nname = \"pkg-x\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         \n[dependencies]\npkg-y = { path = \"../y\" }\n",
    );
    write_file(&root.join("crates/x/Cargo.lock"), &lock_header(&["pkg-x", "pkg-y"]));
    check_cargo_boundary(root).unwrap();

    // Excluded crate names leaked source-less into root Cargo.lock fail closed.
    write_file(
        &root.join("Cargo.lock"),
        &lock_header(&["anneal-rustc-capture", "pkg-c", "pkg-b", "pkg-a", "pkg-x"]),
    );
    let err = check_cargo_boundary(root).unwrap_err();
    assert_eq!(err.code, 1);
    assert!(err.message.contains("untrusted local package without source in Cargo.lock: pkg-x"));

    // Restore root lockfile and leak `pkg-a` into `crates/x/Cargo.lock`.
    write_file(
        &root.join("Cargo.lock"),
        &lock_header(&["anneal-rustc-capture", "pkg-c", "pkg-b", "pkg-a"]),
    );
    write_file(&root.join("crates/x/Cargo.lock"), &lock_header(&["pkg-x", "pkg-y", "pkg-a"]));
    let err = check_cargo_boundary(root).unwrap_err();
    assert_eq!(err.code, 1);
    assert!(err.message.contains("untrusted local package without source in Cargo.lock: pkg-a"));
}

#[test]
fn member_metadata_table_shape_nested_symlink_and_root_overrides() {
    // 1. Empty `package.name` and non-table `[dependencies]`.
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    init_base_workspace(
        root,
        &["trusted/rustc-capture", "tests/m"],
        &[],
        &["anneal-rustc-capture", "test-m"],
    );
    write_file(
        &root.join("tests/m/Cargo.toml"),
        "[package]\nname = \"\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    );
    let err = check_cargo_boundary(root).unwrap_err();
    assert_eq!(err.code, 1);
    assert!(err.message.contains("missing package.name in tests/m"), "{err:?}");

    write_file(
        &root.join("tests/m/Cargo.toml"),
        "dependencies = \"serde\"\n\n[package]\nname = \"test-m\"\nversion = \"0.1.0\"\n\
         edition = \"2024\"\npublish = false\n",
    );
    let err = check_cargo_boundary(root).unwrap_err();
    assert_eq!(err.code, 1);
    assert!(err.message.contains("invalid dependencies in tests/m/Cargo.toml"), "{err:?}");

    // 2. Multi-segment excluded member with symlinked parent `crates/nested`.
    #[cfg(unix)]
    {
        let sym_tmp = tempfile::tempdir().unwrap();
        let sroot = sym_tmp.path();
        init_base_workspace(
            sroot,
            &["trusted/rustc-capture"],
            &["crates/nested/pkg"],
            &["anneal-rustc-capture"],
        );
        let real_nested = sroot.join("real_nested");
        write_file(
            &real_nested.join("pkg/Cargo.toml"),
            "[package]\nname = \"nested-pkg\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        );
        write_file(&real_nested.join("pkg/Cargo.lock"), &lock_header(&["nested-pkg"]));
        fs::create_dir_all(sroot.join("crates")).unwrap();
        std::os::unix::fs::symlink(&real_nested, sroot.join("crates/nested")).unwrap();
        let err = check_cargo_boundary(sroot).unwrap_err();
        assert_eq!(err.code, 1);
        assert!(err.message.contains("disallowed symlink in member path crates/nested/pkg"));
    }

    // 3. Root `.cargo/config.toml` and case-variant override entries.
    for (label, rel, is_dir) in [
        ("dot-cargo-config", ".cargo/config.toml", false),
        ("mixed-case-cargo", ".CaRgO", true),
        ("upper-rust-toolchain", "RUST-TOOLCHAIN.toml", false),
    ] {
        let ov_tmp = tempfile::tempdir().unwrap();
        let oroot = ov_tmp.path();
        init_base_workspace(oroot, &["trusted/rustc-capture"], &[], &["anneal-rustc-capture"]);
        let p = oroot.join(rel);
        if is_dir {
            fs::create_dir_all(&p).unwrap();
        } else {
            write_file(&p, "");
        }
        let err = check_cargo_boundary(oroot).unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err:?}");
        assert!(
            err.message.contains("forbidden Cargo/toolchain override at repository root"),
            "{label}: {err:?}"
        );
    }
}
