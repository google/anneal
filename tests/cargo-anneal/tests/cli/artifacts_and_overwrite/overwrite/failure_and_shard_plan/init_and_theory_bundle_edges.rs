// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Edge tests for `cargo_anneal::bundle` (`theory_bundle.rs` manifest loading,
// bundle parsing/rendering, and packaged destination prep) and `cargo-anneal
// init` (TOML detection, relative paths, symlinked ancestors, and rollbacks).

use std::{fs, path::Path};

use cargo_anneal::bundle::{
    PACKAGED_THEORY_BUNDLE_DESTINATION, THEORY_BUNDLE_MANIFEST, TheoryBundleEntry,
    TheoryBundleManifest, load_theory_bundle_manifest, parse_bundled_theory,
    prepare_packaged_theory_destination, render_bundled_theory,
};
use sha2::{Digest, Sha256};

use super::super::super::*;

fn sha256_hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for byte in digest {
        write!(&mut out, "{byte:02x}").unwrap();
    }
    out
}

fn seed_theory_workspace(root: &Path) -> String {
    let files = [
        ("theory/Anneal/MirWp.lean", "-- mir wp fixture\n"),
        ("theory/Anneal/Sub/Mod_2.lean", "-- nested module fixture\n"),
    ];
    let mut entries = Vec::with_capacity(files.len());
    for (rel, body) in files {
        let path = root.join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, body.as_bytes()).unwrap();
        entries
            .push(TheoryBundleEntry { path: rel.to_owned(), sha256: sha256_hex(body.as_bytes()) });
    }
    let manifest = TheoryBundleManifest { schema_version: 1, modules: entries };
    let manifest_json = format!("{}\n", serde_json::to_string_pretty(&manifest).unwrap());
    let manifest_path = root.join(THEORY_BUNDLE_MANIFEST);
    fs::create_dir_all(manifest_path.parent().unwrap()).unwrap();
    fs::write(&manifest_path, manifest_json.as_bytes()).unwrap();
    sha256_hex(manifest_json.as_bytes())
}

#[test]
fn load_theory_bundle_manifest_and_path_validation_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let expected_sha = seed_theory_workspace(root);

    let (manifest_sha, manifest) = load_theory_bundle_manifest(root).unwrap();
    assert_eq!(manifest_sha, expected_sha);
    assert_eq!(manifest.schema_version, 1);
    assert_eq!(manifest.modules.len(), 2);
    assert_eq!(manifest.modules[1].path, "theory/Anneal/Sub/Mod_2.lean");

    let manifest_path = root.join(THEORY_BUNDLE_MANIFEST);
    let valid_bytes = fs::read(&manifest_path).unwrap();
    let write_manifest = |raw: &str| fs::write(&manifest_path, raw.as_bytes()).unwrap();

    for (raw, needle) in [
        ("{not json", "malformed theory/bundle-manifest.json"),
        (r#"{"schema_version":1,"modules":[],"extra":1}"#, "malformed theory/bundle-manifest.json"),
        (
            r#"{"schema_version":2,"modules":[]}"#,
            "unsupported schema_version 2 in theory/bundle-manifest.json",
        ),
        (r#"{"schema_version":1,"modules":[]}"#, "must list at least one theory module"),
    ] {
        write_manifest(raw);
        let err = load_theory_bundle_manifest(root).unwrap_err().to_string();
        assert!(err.contains(needle), "raw={raw}: {err}");
    }

    let ok_sha = &manifest.modules[0].sha256;
    let entry_json = |p: &str, s: &str| {
        let m = TheoryBundleManifest {
            schema_version: 1,
            modules: vec![TheoryBundleEntry { path: p.to_owned(), sha256: s.to_owned() }],
        };
        serde_json::to_value(m).unwrap()
    };

    for (path, needle) in [
        ("./theory/Anneal/MirWp.lean", "invalid relative theory bundle path"),
        ("theory/Anneal/../MirWp.lean", "invalid relative theory bundle path"),
        ("/abs/theory/Anneal/MirWp.lean", "invalid relative theory bundle path"),
        ("trusted/Anneal/MirWp.lean", "must reside under theory/Anneal/"),
        ("theory/Anneal/MirWp.txt", "must end in .lean"),
        ("theory/Anneal.lean", "must name a module under theory/Anneal/"),
        ("theory/Other/MirWp.lean", "must name a module under theory/Anneal/"),
        ("theory/Anneal/2Bad.lean", "must name a module under theory/Anneal/"),
        ("theory/Anneal/_lead.lean", "must name a module under theory/Anneal/"),
        ("theory/Anneal/Bad-Name.lean", "must name a module under theory/Anneal/"),
        ("theory/Anneal/Other.lean", "missing required theory module: theory/Anneal/MirWp.lean"),
    ] {
        write_manifest(&entry_json(path, ok_sha).to_string());
        let err = load_theory_bundle_manifest(root).unwrap_err().to_string();
        assert!(err.contains(needle), "path={path}: {err}");
    }

    // Duplicate and unsorted entries fail closed before digest checks.
    let m0 = serde_json::to_value(&manifest.modules[0]).unwrap();
    let m1 = serde_json::to_value(&manifest.modules[1]).unwrap();
    for (pair, needle) in [
        (vec![m0.clone(), m0.clone()], "duplicate theory bundle path"),
        (vec![m1, m0], "unsorted theory bundle entry"),
    ] {
        let payload = serde_json::json!({"schema_version": 1, "modules": pair});
        write_manifest(&payload.to_string());
        let err = load_theory_bundle_manifest(root).unwrap_err().to_string();
        assert!(err.contains(needle), "{err}");
    }

    // Uppercase or truncated SHA-256 hex digests fail closed.
    for bad_sha in [ok_sha.to_ascii_uppercase(), ok_sha[..63].to_owned(), "g".repeat(64)] {
        write_manifest(&entry_json("theory/Anneal/MirWp.lean", &bad_sha).to_string());
        let err = load_theory_bundle_manifest(root).unwrap_err().to_string();
        assert!(err.contains("invalid lowercase SHA-256 in theory/bundle-manifest.json"), "{err}");
    }

    // Non-regular/symlink manifest fails closed (`validate_bundle_source`).
    #[cfg(unix)]
    {
        let outside = tmp.path().join("outside-manifest.json");
        fs::write(&outside, &valid_bytes).unwrap();
        fs::remove_file(&manifest_path).unwrap();
        std::os::unix::fs::symlink(&outside, &manifest_path).unwrap();
        let err = load_theory_bundle_manifest(root).unwrap_err().to_string();
        assert!(err.contains("regular file"), "{err}");
    }
}

#[test]
fn parse_and_render_bundled_theory_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let manifest_sha = seed_theory_workspace(root);

    let rendered = render_bundled_theory(root).unwrap();
    assert!(rendered.ends_with('\n'));
    let parsed = parse_bundled_theory(&rendered).unwrap();
    assert_eq!(parsed.schema_version, 1);
    assert_eq!(parsed.manifest_sha256, manifest_sha);
    assert_eq!(parsed.modules[0].content, "-- mir wp fixture\n");
    assert_eq!(parsed.modules[1].path, "theory/Anneal/Sub/Mod_2.lean");

    // `parse_bundled_theory` schema, unknown field, digest, and empty guards.
    for (raw, needle) in [
        ("{not json", "malformed bundled_theory.json"),
        (
            r#"{"schema_version":1,"manifest_sha256":"","modules":[],"extra":true}"#,
            "malformed bundled_theory.json",
        ),
        (
            r#"{"schema_version":2,"manifest_sha256":"","modules":[]}"#,
            "unsupported schema_version 2 in bundled_theory.json",
        ),
    ] {
        let err = parse_bundled_theory(raw).unwrap_err().to_string();
        assert!(err.contains(needle), "{err}");
    }

    let mut bad_msha = parsed.clone();
    bad_msha.manifest_sha256 = parsed.manifest_sha256.to_ascii_uppercase();
    let err =
        parse_bundled_theory(&serde_json::to_string(&bad_msha).unwrap()).unwrap_err().to_string();
    assert!(err.contains("invalid manifest_sha256 in bundled_theory.json"), "{err}");

    let mut empty = parsed.clone();
    empty.modules.clear();
    let err =
        parse_bundled_theory(&serde_json::to_string(&empty).unwrap()).unwrap_err().to_string();
    assert!(err.contains("bundled_theory.json must list at least one theory module"), "{err}");

    let mut bad_mod_sha = parsed.clone();
    bad_mod_sha.modules[0].sha256 = bad_mod_sha.modules[0].sha256.to_ascii_uppercase();
    let err = parse_bundled_theory(&serde_json::to_string(&bad_mod_sha).unwrap())
        .unwrap_err()
        .to_string();
    assert!(err.contains("invalid lowercase SHA-256 in bundled_theory.json"), "{err}");

    let mut tampered = parsed;
    tampered.modules[1].content.push_str("-- drift\n");
    let err =
        parse_bundled_theory(&serde_json::to_string(&tampered).unwrap()).unwrap_err().to_string();
    assert!(err.contains("embedded theory bundle SHA-256 mismatch"), "{err}");

    // `render_bundled_theory` rejects drifted, symlinked, or missing sources.
    let sub_src = root.join("theory/Anneal/Sub/Mod_2.lean");
    fs::write(&sub_src, b"-- modified on disk\n").unwrap();
    let err = render_bundled_theory(root).unwrap_err().to_string();
    assert!(err.contains("theory bundle manifest SHA-256 mismatch for"), "{err}");

    #[cfg(unix)]
    {
        let outside = tmp.path().join("outside-src.lean");
        fs::write(&outside, b"-- nested module fixture\n").unwrap();
        fs::remove_file(&sub_src).unwrap();
        std::os::unix::fs::symlink(&outside, &sub_src).unwrap();
        let err = render_bundled_theory(root).unwrap_err().to_string();
        assert!(err.contains("regular file"), "{err}");
    }

    fs::remove_file(&sub_src).unwrap();
    let err = render_bundled_theory(root).unwrap_err().to_string();
    assert!(err.contains("missing canonical bundle source"), "{err}");
}

#[test]
fn prepare_packaged_theory_destination_guards() {
    let tmp = tempfile::tempdir().unwrap();

    // Missing `trusted/cargo-anneal` parent fails closed cleanly.
    let no_crate = tmp.path().join("no_crate");
    fs::create_dir_all(&no_crate).unwrap();
    let err = prepare_packaged_theory_destination(&no_crate).unwrap_err().to_string();
    assert!(err.contains("bundle parent must be a regular directory"), "{err}");

    // Creates `trusted/cargo-anneal/packaged` when absent and reports `None`,
    // then `Some(perms)` once the target regular file exists.
    let ok_root = tmp.path().join("ok_root");
    fs::create_dir_all(ok_root.join("trusted/cargo-anneal")).unwrap();
    let (dest, perms) = prepare_packaged_theory_destination(&ok_root).unwrap();
    assert_eq!(dest, ok_root.join(PACKAGED_THEORY_BUNDLE_DESTINATION));
    assert!(perms.is_none());
    assert!(ok_root.join("trusted/cargo-anneal/packaged").is_dir());

    fs::write(&dest, b"{}\n").unwrap();
    let (dest2, perms2) = prepare_packaged_theory_destination(&ok_root).unwrap();
    assert_eq!(dest2, dest);
    assert!(perms2.is_some());

    // Directory at destination or regular file at `packaged/` parent fails.
    fs::remove_file(&dest).unwrap();
    fs::create_dir(&dest).unwrap();
    let err = prepare_packaged_theory_destination(&ok_root).unwrap_err().to_string();
    assert!(err.contains("bundle destination must be a regular file"), "{err}");

    let file_parent = tmp.path().join("file_parent");
    fs::create_dir_all(file_parent.join("trusted/cargo-anneal")).unwrap();
    fs::write(file_parent.join("trusted/cargo-anneal/packaged"), b"not-dir").unwrap();
    let err = prepare_packaged_theory_destination(&file_parent).unwrap_err().to_string();
    assert!(err.contains("bundle parent must be a regular directory"), "{err}");

    #[cfg(unix)]
    {
        let target_dir = tmp.path().join("outside_pkg");
        fs::create_dir(&target_dir).unwrap();
        let sym_pkg = tmp.path().join("sym_pkg");
        fs::create_dir_all(sym_pkg.join("trusted/cargo-anneal")).unwrap();
        std::os::unix::fs::symlink(&target_dir, sym_pkg.join("trusted/cargo-anneal/packaged"))
            .unwrap();
        let err = prepare_packaged_theory_destination(&sym_pkg).unwrap_err().to_string();
        assert!(err.contains("bundle parent must be a regular directory"), "{err}");

        let target_file = tmp.path().join("outside_theory.json");
        fs::write(&target_file, b"{}\n").unwrap();
        fs::remove_dir(&dest).unwrap();
        std::os::unix::fs::symlink(&target_file, &dest).unwrap();
        let err = prepare_packaged_theory_destination(&ok_root).unwrap_err().to_string();
        assert!(err.contains("bundle destination must be a regular file"), "{err}");
    }
}

#[test]
fn init_cli_manifest_ancestor_symlinks_and_standalone_edges() {
    // Comment handling in TOML table scanning, explicit `--manifest-path
    // Cargo.toml`, and `--standalone` default `.` destination.
    for route in [Route::Direct, Route::Cargo] {
        let ws_meta = tempfile::tempdir().unwrap();
        let wp = ws_meta.path();
        fs::write(wp.join("Cargo.toml"), "[workspace]\n[package.metadata]\nk = 1\n").unwrap();
        let out = command(route, wp).arg("init").output().unwrap();
        assert_result(&out, 1, "", "virtual workspace without [package]");

        let ws_dot_meta = tempfile::tempdir().unwrap();
        let wmp = ws_dot_meta.path();
        fs::write(wmp.join("Cargo.toml"), "[workspace.metadata]\nk = 1\n").unwrap();
        let out = command(route, wmp).arg("init").output().unwrap();
        assert_result(&out, 0, "Initialized Anneal proof files:", "");

        let trailing_comment = tempfile::tempdir().unwrap();
        let tcp = trailing_comment.path();
        fs::write(
            tcp.join("Cargo.toml"),
            "[workspace]\n[package] # inline comment\nname = \"a\"\n",
        )
        .unwrap();
        let out =
            command(route, tcp).args(["init", "--manifest-path", "Cargo.toml"]).output().unwrap();
        assert_result(&out, 0, "--proof-dir proof", "");
        assert!(tcp.join("proof/Spec.lean").is_file() && tcp.join("proof/Proof.lean").is_file());

        let sa = tempfile::tempdir().unwrap();
        let sap = sa.path();
        let out = command(route, sap).args(["init", "--standalone"]).output().unwrap();
        assert_result(&out, 0, "cargo anneal verify --request ./request.json", "");
        let lib_rs = fs::read_to_string(sap.join("lib.rs")).unwrap();
        let spec_lean = fs::read_to_string(sap.join("Spec.lean")).unwrap();
        let proof_lean = fs::read_to_string(sap.join("Proof.lean")).unwrap();
        assert!(!lib_rs.starts_with("// Copyright"), "{lib_rs}");
        assert!(!spec_lean.starts_with("-- Copyright"), "{spec_lean}");
        assert!(!proof_lean.starts_with("-- Copyright"), "{proof_lean}");
    }

    // Symlinked ancestor vs non-dir, broken ancestor, trailing slash, and
    // rollback when `Proof.lean` cannot be created.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let tmp = tempfile::tempdir().unwrap();
        let p = tmp.path();
        fs::write(p.join("Cargo.toml"), "[package]\nname=\"s\"\nversion=\"0.1.0\"\n").unwrap();

        let real_parent = p.join("real_parent");
        fs::create_dir(&real_parent).unwrap();
        symlink(&real_parent, p.join("sym_anc")).unwrap();
        let nested = p.join("sym_anc/new_leaf");
        let ok =
            command(Route::Direct, p).args(["init", "--proof-dir"]).arg(&nested).output().unwrap();
        assert_result(&ok, 0, "Initialized Anneal proof files:", "");
        assert!(real_parent.join("new_leaf/Spec.lean").is_file());

        // Trailing slash on final symlink must still be rejected as symlink.
        let sym_dir = p.join("sym_dir");
        symlink(&real_parent, &sym_dir).unwrap();
        let with_slash = format!("{}/", sym_dir.display());
        let out =
            command(Route::Direct, p).args(["init", "--proof-dir", &with_slash]).output().unwrap();
        assert_result(&out, 1, "", "refusing symlink directory");

        // Intermediate file, symlink-to-file, and dangling symlink ancestors.
        let reg_file = p.join("reg_file");
        fs::write(&reg_file, b"x").unwrap();
        symlink(&reg_file, p.join("sym_file")).unwrap();
        symlink(p.join("missing_target"), p.join("broken_anc")).unwrap();
        for (rel, needle) in [
            ("reg_file/sub", "found non-directory"),
            ("sym_file/sub", "found non-directory"),
            ("broken_anc/sub", "cannot inspect symlink directory ancestor"),
        ] {
            let out =
                command(Route::Direct, p).args(["init", "--proof-dir", rel]).output().unwrap();
            assert_result(&out, 1, "", needle);
        }

        // Dangling `Proof.lean` symlink blocks write with no `Spec.lean`.
        let partial = p.join("dangling_proof");
        fs::create_dir(&partial).unwrap();
        symlink(p.join("never_written"), partial.join("Proof.lean")).unwrap();
        let out = command(Route::Direct, p)
            .args(["init", "--proof-dir", partial.to_str().unwrap()])
            .output()
            .unwrap();
        assert_result(&out, 1, "", "refusing to overwrite existing file");
        assert!(!partial.join("Spec.lean").exists() && !p.join("never_written").exists());

        // Non-root read-only destination fails cleanly without leaving files.
        // Safety: `geteuid()` has no side effects.
        if unsafe { libc::geteuid() } != 0 {
            use std::os::unix::fs::PermissionsExt;
            let ro = p.join("ro_dir");
            fs::create_dir(&ro).unwrap();
            fs::set_permissions(&ro, fs::Permissions::from_mode(0o555)).unwrap();
            let out = command(Route::Direct, p)
                .args(["init", "--proof-dir", "ro_dir/sub"])
                .output()
                .unwrap();
            fs::set_permissions(&ro, fs::Permissions::from_mode(0o755)).unwrap();
            assert_result(&out, 1, "", "cannot create directory");
        }
    }
}
