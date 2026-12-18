// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{fs, path::Path};

use anneal_audit::{check_cargo_boundary, sha256_file, verify_bundled_resources};

use super::*;

fn mk_pkg(root: &Path, rel: &str, name: &str, extra: &str) {
    let dir = root.join(rel);
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{extra}"),
    )
    .unwrap();
}

fn mk_ws(root: &Path) {
    fs::create_dir_all(root).unwrap();
    fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nresolver = \"2\"\nmembers = [\"trusted/rustc-capture\"]\nexclude = []\n",
    )
    .unwrap();
    fs::write(
        root.join("Cargo.lock"),
        "version = 4\n\n[[package]]\nname = \"rustc-capture\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    fs::write(root.join("flake.nix"), "{}\n").unwrap();
    fs::write(root.join("flake.lock"), "{}\n").unwrap();
    mk_pkg(root, "trusted/rustc-capture", "rustc-capture", "");
}

fn assert_cb_err(root: &Path, code: i32, needle: &str) {
    let err = check_cargo_boundary(root).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (code, "cargo-boundary"), "{err}");
    assert!(err.message.contains(needle), "expected {needle:?} in {err}");
}

#[test]
fn member_target_proc_macro_and_path_escape_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let r = tmp.path();
    mk_ws(r);

    // Explicit `proc-macro = false` and normal crate-type/path are allowed.
    mk_pkg(
        r,
        "trusted/rustc-capture",
        "rustc-capture",
        "[lib]\nproc-macro = false\ncrate-type = [\"rlib\"]\npath = \"src/lib.rs\"\n",
    );
    check_cargo_boundary(r).unwrap();

    for (extra, needle) in [
        ("[lib]\nproc-macro = \"no\"\n", "disallowed proc-macro target (lib.proc-macro)"),
        ("[[bench]]\nproc_macro = true\n", "disallowed proc-macro target (bench.proc_macro)"),
        (
            "[[example]]\ncrate-type = [\"proc-macro\"]\n",
            "disallowed proc-macro crate-type (example.crate-type)",
        ),
        (
            "[[test]]\ncrate_type = [\"cdylib\", \"proc-macro\"]\n",
            "disallowed proc-macro crate-type (test.crate_type)",
        ),
        ("[[bin]]\ncrate-type = \"proc-macro\"\n", "invalid bin.crate-type"),
        ("[[bin]]\ncrate-type = [1]\n", "invalid bin.crate-type entry"),
        ("[[example]]\npath = 42\n", "invalid example.path"),
        ("[[test]]\npath = \"../outside.rs\"\n", "escapes member directory"),
        ("[[bench]]\npath = \"/abs/b.rs\"\n", "escapes member directory"),
        ("[PaTcH.crates-io]\nfoo = { path = \"x\" }\n", "disallowed [PaTcH] section"),
        ("[REPLACE]\n\"foo:0.1.0\" = { path = \"x\" }\n", "disallowed [REPLACE] section"),
        ("[workspace]\n", "disallowed [workspace] section in member crate"),
        ("workspace = \"..\"\n", "disallowed package.build or package.workspace"),
    ] {
        mk_pkg(r, "trusted/rustc-capture", "rustc-capture", extra);
        assert_cb_err(r, 1, needle);
    }

    fs::write(
        r.join("trusted/rustc-capture/Cargo.toml"),
        "[package]\nname = \"\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    assert_cb_err(r, 1, "missing package.name");

    mk_pkg(r, "trusted/rustc-capture", "rustc-capture", "");
    fs::write(
        r.join("Cargo.toml"),
        "[workspace]\nresolver = \"2\"\nmembers = [\"trusted/rustc-capture\", \"tests/t\"]\n",
    )
    .unwrap();
    mk_pkg(r, "tests/t", "test-pkg", "");
    assert_cb_err(r, 1, "non-trusted test crate must set publish = false");
}

#[test]
fn dep_table_registry_cfg_and_excluded_subworkspace_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let r_buf = tmp.path().join("repo");
    let r = r_buf.as_path();
    mk_ws(r);

    fs::write(
        r.join("trusted/rustc-capture/Cargo.toml"),
        "dependencies = \"bad\"\n[package]\nname = \"rustc-capture\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    assert_cb_err(r, 1, "invalid dependencies");

    fs::create_dir_all(tmp.path().join("out")).unwrap();
    fs::create_dir_all(r.join("vendor/v")).unwrap();
    fs::create_dir_all(r.join("trusted/unreg")).unwrap();
    for (extra, needle) in [
        (
            "[dependencies]\nx = { version = \"1\", registry = \"alt\" }\n",
            "disallowed git or custom-registry dependency",
        ),
        ("[dev_dependencies]\nx = { path = 42 }\n", "non-string path dependency"),
        ("[build_dependencies]\nx = { path = \"../missing\" }\n", "target does not exist"),
        (
            "[target.'cfg(unix)'.dependencies]\nx = { path = \"../../../out\" }\n",
            "escapes checkout",
        ),
        (
            "[target.'cfg(unix)'.dev-dependencies]\nx = { path = \"../../vendor/v\" }\n",
            "points outside",
        ),
        ("[dependencies]\nx = { path = \"../unreg\" }\n", "points to non-member crate"),
    ] {
        mk_pkg(r, "trusted/rustc-capture", "rustc-capture", extra);
        assert_cb_err(r, 1, needle);
    }

    #[cfg(unix)]
    {
        fs::write(
            r.join("Cargo.toml"),
            "[workspace]\nresolver = \"2\"\nmembers = [\"trusted/rustc-capture\", \"trusted/d\"]\n",
        )
        .unwrap();
        mk_pkg(
            r,
            "trusted/rustc-capture",
            "rustc-capture",
            "[dependencies]\nd = { path = \"../d\" }\n",
        );
        let real_toml = tmp.path().join("real-Cargo.toml");
        fs::write(&real_toml, "[package]\nname = \"d\"\nversion = \"0.1.0\"\n").unwrap();
        fs::create_dir_all(r.join("trusted/d")).unwrap();
        symlink(&real_toml, r.join("trusted/d/Cargo.toml")).unwrap();
        assert_cb_err(r, 1, "expected a regular file");
        fs::remove_dir_all(r.join("trusted/d")).unwrap();
    }

    mk_ws(r);
    // Reject extra root `[package]`, misplaced zone crates, and `[workspace]`.
    let hdr = "[workspace]\nresolver = \"2\"\n";
    fs::write(
        r.join("Cargo.toml"),
        format!("{hdr}members = [\"trusted/rustc-capture\"]\n[package]\nname=\"x\"\n"),
    )
    .unwrap();
    assert_cb_err(r, 1, "root Cargo.toml may contain only [workspace]");

    for (zone_dir, needle) in [
        ("crates/c", "crates/ crate must be in workspace.exclude"),
        ("tools/t", "tools/ crate must be in workspace.exclude"),
    ] {
        fs::write(
            r.join("Cargo.toml"),
            format!("{hdr}members = [\"trusted/rustc-capture\", \"{zone_dir}\"]\n"),
        )
        .unwrap();
        assert_cb_err(r, 1, needle);
    }

    mk_pkg(r, "crates/c", "c", "[workspace]\nresolver = \"2\"\nmembers = []\n");
    fs::write(
        r.join("Cargo.toml"),
        format!("{hdr}members = [\"trusted/rustc-capture\"]\nexclude = [\"crates/c\"]\n"),
    )
    .unwrap();
    assert_cb_err(r, 1, "disallowed [workspace] in excluded crate outside tools/");
    fs::remove_dir_all(r.join("crates")).unwrap();

    // `tools/sub` subworkspace validation and proc-macro admission.
    fs::write(
        r.join("Cargo.toml"),
        format!("{hdr}members = [\"trusted/rustc-capture\"]\nexclude = [\"tools/sub\"]\n"),
    )
    .unwrap();
    fs::create_dir_all(r.join("tools/sub")).unwrap();
    for (sub_toml, needle) in [
        ("[workspace]\nresolver = \"1\"\nmembers = [\"p\"]\n", "resolver must be \"2\""),
        (
            "[workspace]\nresolver = \"2\"\nmembers = [\"p\"]\nexclude = [\"x\"]\n",
            "must not declare workspace.exclude",
        ),
        (
            "[workspace]\nresolver = \"2\"\nmembers = [\"../esc\"]\n",
            "unclean member path in tools/sub/Cargo.toml",
        ),
        (
            "[workspace]\nresolver = \"2\"\nmembers = [\"p/\"]\n",
            "unclean member path in tools/sub/Cargo.toml",
        ),
        (
            "[workspace]\nresolver = \"2\"\nmembers = [\"a\\\\b\"]\n",
            "unclean member path in tools/sub/Cargo.toml",
        ),
    ] {
        fs::write(r.join("tools/sub/Cargo.toml"), sub_toml).unwrap();
        assert_cb_err(r, 1, needle);
    }

    fs::write(
        r.join("tools/sub/Cargo.toml"),
        "[workspace]\nresolver = \"2\"\nmembers = [\"pm\"]\n",
    )
    .unwrap();
    mk_pkg(r, "tools/sub/pm", "tool-pm", "publish = false\n[lib]\nproc-macro = true\n");
    assert_cb_err(r, 1, "missing required Cargo.lock");

    fs::write(
        r.join("tools/sub/Cargo.lock"),
        "version = 4\n\n[[package]]\nname = \"tool-pm\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();
    check_cargo_boundary(r).unwrap();

    // Nested tool override and unregistered manifests/locks fail closed.
    fs::write(r.join("tools/rust-toolchain.custom"), b"nightly").unwrap();
    assert_cb_err(r, 1, "forbidden Cargo/toolchain override under tools/");
    fs::remove_file(r.join("tools/rust-toolchain.custom")).unwrap();

    fs::create_dir_all(r.join("tools/stray")).unwrap();
    fs::write(r.join("tools/stray/Cargo.lock"), "version = 4\n").unwrap();
    assert_cb_err(r, 1, "unregistered Cargo.lock under tools/");
    fs::remove_dir_all(r.join("tools/stray")).unwrap();

    fs::write(r.join("crates"), b"not-a-dir").unwrap();
    assert_cb_err(r, 1, "crates/ must be a regular directory");
    fs::remove_file(r.join("crates")).unwrap();

    fs::create_dir_all(r.join("crates/stray")).unwrap();
    fs::write(r.join("crates/stray/CARGO.TOML"), "[package]\nname=\"s\"\nversion=\"0.1.0\"\n")
        .unwrap();
    assert_cb_err(r, 1, "unregistered Cargo manifest under crates/");
    #[cfg(unix)]
    {
        fs::remove_file(r.join("crates/stray/CARGO.TOML")).unwrap();
        symlink(r.join("Cargo.toml"), r.join("crates/stray/link")).unwrap();
        assert_cb_err(r, 1, "disallowed symlink under crates/");
    }
}

#[test]
fn cargo_lock_root_manifest_and_override_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let r = tmp.path();
    mk_ws(r);

    for ovr in ["rust-toolchain.custom", ".GITMODULES"] {
        fs::write(r.join(ovr), b"x").unwrap();
        assert_cb_err(r, 1, "forbidden Cargo/toolchain override at repository root:");
        fs::remove_file(r.join(ovr)).unwrap();
    }

    // `Cargo.lock` schema, source, checksum, and directory edges.
    for (lock_txt, needle) in [
        ("version = 4\nextra = true\n", "malformed Cargo.lock"),
        ("version = 3\n", "Cargo.lock must have version = 4"),
        (
            "version = 4\n[[package]]\nname = \"dep\"\nversion = \"1.0.0\"\n\
             source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
             checksum = \"zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz\"\n",
            "missing or invalid checksum in Cargo.lock for dep",
        ),
        (
            "version = 4\n[[package]]\nname = \"dep\"\nversion = \"1.0.0\"\n\
             source = \"git+https://example.com/dep.git\"\n",
            "untrusted dependency source in Cargo.lock for dep",
        ),
        (
            "version = 4\n[[package]]\nname = \"rustc-capture\"\nversion = \"0.1.0\"\n\
             checksum = \"0000000000000000000000000000000000000000000000000000000000000000\"\n",
            "untrusted local package without source in Cargo.lock: rustc-capture",
        ),
        (
            "version = 4\n[[package]]\nname = \"rogue\"\nversion = \"0.1.0\"\n",
            "untrusted local package without source in Cargo.lock: rogue",
        ),
    ] {
        fs::write(r.join("Cargo.lock"), lock_txt).unwrap();
        assert_cb_err(r, 1, needle);
    }

    fs::remove_file(r.join("Cargo.lock")).unwrap();
    fs::create_dir(r.join("Cargo.lock")).unwrap();
    assert_cb_err(r, 1, "expected a regular file");
    fs::remove_dir(r.join("Cargo.lock")).unwrap();
    mk_ws(r);

    let d_toml = sha256_file(&r.join("Cargo.toml"), "t").unwrap();
    let d_lock = sha256_file(&r.join("Cargo.lock"), "t").unwrap();
    let d_nix = sha256_file(&r.join("flake.nix"), "t").unwrap();
    let d_flk = sha256_file(&r.join("flake.lock"), "t").unwrap();
    let valid_mf = format!(
        "# header\n\n{d_toml} *Cargo.toml\n{d_lock}  Cargo.lock\n\
         {d_nix}  flake.nix\n{d_flk}  flake.lock\n"
    );
    let mf = r.join("trusted/root-manifest.sha256");
    fs::write(&mf, &valid_mf).unwrap();
    check_cargo_boundary(r).unwrap();

    for (bad_mf, needle) in [
        (format!("{d_toml}  Cargo.toml\rextra\n"), "malformed line in root-manifest.sha256"),
        (format!("   \n{valid_mf}"), "malformed line in root-manifest.sha256"),
        (format!("{d_toml}  ./Cargo.toml\n"), "malformed line in root-manifest.sha256"),
        (format!("{valid_mf}{d_toml}  Cargo.toml\n"), "invalid or duplicate entry"),
        (format!("{d_lock}  Cargo.toml\n"), "root TCB manifest digest mismatch for Cargo.toml"),
        (
            format!("{d_lock}  Cargo.lock\n{d_nix}  flake.nix\n{d_flk}  flake.lock\n"),
            "missing required entry: Cargo.toml",
        ),
        (
            format!("{d_toml}  Cargo.toml\n{d_nix}  flake.nix\n{d_flk}  flake.lock\n"),
            "missing required entry: Cargo.lock",
        ),
        (
            format!("{d_toml}  Cargo.toml\n{d_lock}  Cargo.lock\n{d_flk}  flake.lock\n"),
            "missing required entry: flake.nix",
        ),
        (
            format!("{d_toml}  Cargo.toml\n{d_lock}  Cargo.lock\n{d_nix}  flake.nix\n"),
            "missing required entry: flake.lock",
        ),
    ] {
        fs::write(&mf, bad_mf).unwrap();
        assert_cb_err(r, 1, needle);
    }

    #[cfg(unix)]
    {
        fs::write(&mf, &valid_mf).unwrap();
        let target = tmp.path().join("ext.nix");
        fs::write(&target, b"{}\n").unwrap();
        fs::remove_file(r.join("flake.nix")).unwrap();
        symlink(&target, r.join("flake.nix")).unwrap();
        assert_cb_err(r, 1, "expected a regular file");
        fs::remove_file(r.join("flake.nix")).unwrap();
        fs::write(r.join("flake.nix"), "{}\n").unwrap();
    }

    fs::remove_file(&mf).unwrap();
    fs::create_dir(&mf).unwrap();
    assert_cb_err(r, 1, "expected a regular file");
}

#[test]
fn bundled_resources_extra_hygiene_and_parity_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let r = tmp.path().join("repo");
    copy_canonical_bundle_tree(&repo_root(), &r);
    verify_bundled_resources(&r).unwrap();

    // Legacy destination paths fail even if created as directories.
    let legacy = r.join(anneal_audit::bundle::LEGACY_BUNDLE_DESTINATION);
    fs::create_dir(&legacy).unwrap();
    let err = verify_bundled_resources(&r).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "bundle-manifest"));
    assert!(err.message.contains("legacy checked-in bundled_resources.rs must be absent"), "{err}");
    fs::remove_dir(&legacy).unwrap();

    // Missing pinned trusted library lock fails with bundle-manifest policy.
    let lib_lock = r.join("trusted/audit/library-lock.json");
    fs::remove_file(&lib_lock).unwrap();
    let err_miss = verify_bundled_resources(&r).unwrap_err();
    assert_eq!((err_miss.code, err_miss.phase.as_str()), (1, "bundle-manifest"));
    assert!(err_miss.message.contains("missing canonical bundle source"), "{err_miss}");
}
