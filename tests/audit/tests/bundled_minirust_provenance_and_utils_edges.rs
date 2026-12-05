// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust regression coverage for `verify_bundled_resources` MiniRust and
//! correspondence-inventory provenance checks, `anneal_audit::bundle` helpers,
//! topological sorting, identifier/path predicates, and file staging.

#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

use anneal_audit::{
    ImportEdge, Json,
    bundle::{
        BundleError, CORRESPONDENCE_ADAPTER_DIR, CORRESPONDENCE_PROOF_DIR,
        MINIRUST_UPSTREAM_PIN_PATH, PACKAGED_BUNDLE_DESTINATION, PROVENANCE_SOURCES,
        THEORY_BUNDLE_MANIFEST, TRUSTED_BUNDLE_SOURCES, embedded_theory_bundle,
        load_theory_bundle_manifest, validate_destination_path,
    },
    is_clean_relative_path, is_lean_ident, is_sha256_hex, regular, sha256_bytes,
    stage_regular_file, topo_sort_modules, verify_bundled_resources,
};
use serde_json::json;

fn repo_root() -> PathBuf {
    fs::canonicalize(Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")).unwrap()
}

fn clone_canonical_bundle_tree(checkout: &Path, root: &Path) {
    let (_, manifest) = load_theory_bundle_manifest(checkout).unwrap();
    let extras = [
        "trusted/cargo-anneal/build.rs",
        "trusted/cargo-anneal/src/trusted_bundle.rs",
        "trusted/cargo-anneal/src/theory_bundle.rs",
    ];
    for rel in TRUSTED_BUNDLE_SOURCES
        .iter()
        .chain(PROVENANCE_SOURCES.iter())
        .copied()
        .chain(std::iter::once(THEORY_BUNDLE_MANIFEST))
        .chain(manifest.modules.iter().map(|entry| entry.path.as_str()))
        .chain(extras)
    {
        let dst = root.join(rel);
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        fs::copy(checkout.join(rel), dst).unwrap();
    }
}

fn assert_bundle_policy(root: &Path, needle: &str) {
    let err = verify_bundled_resources(root).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "bundle-manifest"), "{needle}: {err}");
    assert!(err.message.contains(needle), "expected {needle:?} in: {err}");
}

#[test]
fn verify_bundled_resources_rejects_minirust_pin_and_correspondence_inventory_tampers() {
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let root = base.join("repo");
    clone_canonical_bundle_tree(&repo_root(), &root);
    verify_bundled_resources(&root).unwrap();

    let mr_path = root.join(MINIRUST_UPSTREAM_PIN_PATH);
    let orig_bytes = fs::read(&mr_path).unwrap();
    let orig_text = String::from_utf8(orig_bytes.clone()).unwrap();
    let orig_json: Json = serde_json::from_slice(&orig_bytes).unwrap();

    // Missing and duplicate-key checks on `vendor/minirust/UPSTREAM_PIN.json`.
    fs::remove_file(&mr_path).unwrap();
    assert_bundle_policy(
        &root,
        "missing canonical bundle source: vendor/minirust/UPSTREAM_PIN.json",
    );

    let hex_a = "a".repeat(64);
    let dup_raw = orig_text.replacen(
        "\"LICENSE-APACHE\":",
        &format!("\"LICENSE-APACHE\": \"{hex_a}\", \"LICENSE-APACHE\":"),
        1,
    );
    assert_ne!(dup_raw, orig_text);
    fs::write(&mr_path, dup_raw.as_bytes()).unwrap();
    assert_bundle_policy(&root, "duplicate files entry");

    let mut mutated = orig_json.clone();
    mutated["upstream_repo"] = json!("");
    fs::write(&mr_path, serde_json::to_vec(&mutated).unwrap()).unwrap();
    assert_bundle_policy(&root, "empty provenance metadata field");

    mutated = orig_json.clone();
    mutated["commit"] = json!("");
    fs::write(&mr_path, serde_json::to_vec(&mutated).unwrap()).unwrap();
    assert_bundle_policy(&root, "empty provenance metadata field");

    for field in ["tarball_sha256", "manifest_sha256"] {
        mutated = orig_json.clone();
        mutated[field] = json!("not-hex");
        fs::write(&mr_path, serde_json::to_vec(&mutated).unwrap()).unwrap();
        assert_bundle_policy(&root, "invalid SHA-256 metadata field");
    }

    mutated = orig_json.clone();
    mutated["file_count"] = json!(0);
    fs::write(&mr_path, serde_json::to_vec(&mutated).unwrap()).unwrap();
    assert_bundle_policy(&root, "invalid file_count");

    mutated = orig_json.clone();
    mutated["file_count"] = json!(mutated["files"].as_object().unwrap().len() + 1);
    fs::write(&mr_path, serde_json::to_vec(&mutated).unwrap()).unwrap();
    assert_bundle_policy(&root, "invalid file_count");

    mutated = orig_json.clone();
    mutated["files"].as_object_mut().unwrap().insert(String::new(), json!(hex_a));
    mutated["file_count"] = json!(mutated["files"].as_object().unwrap().len());
    fs::write(&mr_path, serde_json::to_vec(&mutated).unwrap()).unwrap();
    assert_bundle_policy(&root, "invalid files provenance record");

    mutated = orig_json;
    mutated["files"].as_object_mut().unwrap().insert("extra.md".to_owned(), json!("BADHEX"));
    mutated["file_count"] = json!(mutated["files"].as_object().unwrap().len());
    fs::write(&mr_path, serde_json::to_vec(&mutated).unwrap()).unwrap();
    assert_bundle_policy(&root, "invalid files provenance record");

    fs::write(&mr_path, &orig_bytes).unwrap();
    verify_bundled_resources(&root).unwrap();

    // Unlisted `.lean` files fail `verify_correspondence_lean_inventory`.
    for (rel, dir_label) in [
        ("trusted/correspondence/Trusted/Unlisted.lean", CORRESPONDENCE_ADAPTER_DIR),
        ("correspondence/Anneal/Unlisted.lean", CORRESPONDENCE_PROOF_DIR),
    ] {
        let extra = root.join(rel);
        fs::write(&extra, b"prelude\n").unwrap();
        assert_bundle_policy(
            &root,
            &format!("correspondence provenance inventory mismatch under {dir_label}"),
        );
        fs::remove_file(&extra).unwrap();
    }

    #[cfg(unix)]
    {
        use std::{os::unix::fs::symlink, process::Command};

        let outside = base.join("outside_minirust.json");
        fs::write(&outside, &orig_bytes).unwrap();
        fs::remove_file(&mr_path).unwrap();
        symlink(&outside, &mr_path).unwrap();
        assert_bundle_policy(&root, "bundle source must be a regular file");
        fs::remove_file(&mr_path).unwrap();
        fs::write(&mr_path, &orig_bytes).unwrap();

        for (rel, dir_label) in [
            ("trusted/correspondence/Trusted/fifo", CORRESPONDENCE_ADAPTER_DIR),
            ("correspondence/Anneal/fifo", CORRESPONDENCE_PROOF_DIR),
        ] {
            let fifo = root.join(rel);
            assert!(Command::new("mkfifo").arg(&fifo).status().unwrap().success());
            assert_bundle_policy(&root, &format!("non-regular file under {dir_label}"));
            fs::remove_file(&fifo).unwrap();
        }
    }
}

#[test]
fn embedded_theory_and_destination_path_validation() {
    let bundled = embedded_theory_bundle().unwrap();
    assert_eq!(bundled.schema_version, 1);
    assert!(!bundled.modules.is_empty());
    assert!(bundled.modules.iter().any(|m| m.path == "theory/Anneal/MirWp.lean"));

    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let root = base.join("ws");
    fs::create_dir_all(root.join("trusted/cargo-anneal/packaged")).unwrap();

    let (dest, perms) = validate_destination_path(&root, PACKAGED_BUNDLE_DESTINATION).unwrap();
    assert!(perms.is_none());
    assert_eq!(dest, root.join(PACKAGED_BUNDLE_DESTINATION));

    fs::write(&dest, b"// ok\n").unwrap();
    assert!(validate_destination_path(&root, PACKAGED_BUNDLE_DESTINATION).unwrap().1.is_some());

    let assert_dest_policy = |needle: &str| {
        let Err(BundleError::Policy(msg)) =
            validate_destination_path(&root, PACKAGED_BUNDLE_DESTINATION)
        else {
            panic!("expected policy error matching {needle:?}");
        };
        assert!(msg.contains(needle), "expected {needle:?} in {msg}");
    };

    fs::remove_file(&dest).unwrap();
    fs::create_dir(&dest).unwrap();
    assert_dest_policy("bundle destination must be a regular file");
    fs::remove_dir(&dest).unwrap();

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let outside = base.join("outside.rs");
        fs::write(&outside, b"// outside\n").unwrap();
        symlink(&outside, &dest).unwrap();
        assert_dest_policy("bundle destination must be a regular file");
        fs::remove_file(&dest).unwrap();

        let pkg_dir = root.join("trusted/cargo-anneal/packaged");
        let outside_dir = base.join("outside_pkg");
        fs::create_dir_all(&outside_dir).unwrap();
        fs::remove_dir(&pkg_dir).unwrap();
        symlink(&outside_dir, &pkg_dir).unwrap();
        assert_dest_policy("bundle parent must be a regular directory");
    }
}

fn imp(module: &str) -> ImportEdge {
    ImportEdge { module: module.to_owned(), import_all: false, is_exported: true, is_meta: false }
}

#[test]
fn topo_sort_modules_orders_waves_ignores_external_and_rejects_cycles() {
    let imports = BTreeMap::from([
        ("Root".to_owned(), vec![imp("Init.Core")]),
        ("B".to_owned(), vec![imp("Root")]),
        ("A".to_owned(), vec![imp("Root")]),
        ("Leaf".to_owned(), vec![imp("B"), imp("A"), imp("Std.Extra")]),
    ]);
    let order =
        topo_sort_modules(imports.keys().cloned().collect(), &imports, "bad cycle").unwrap();
    assert_eq!(order, vec!["Root", "A", "B", "Leaf"]);

    // 500-node chain exercises iterative traversal without stack overflow.
    const CHAIN_LEN: usize = 500;
    let mut chain = BTreeMap::new();
    let mut expected = Vec::with_capacity(CHAIN_LEN);
    for idx in 0..CHAIN_LEN {
        let name = format!("N{idx:03}");
        let deps = if idx == 0 { Vec::new() } else { vec![imp(&format!("N{:03}", idx - 1))] };
        chain.insert(name.clone(), deps);
        expected.push(name);
    }
    assert_eq!(
        topo_sort_modules(chain.keys().cloned().collect(), &chain, "cycle").unwrap(),
        expected
    );

    let self_loop = BTreeMap::from([("Self".to_owned(), vec![imp("Self")])]);
    let err_self = topo_sort_modules(BTreeSet::from(["Self".to_owned()]), &self_loop, "self cycle")
        .unwrap_err();
    assert_eq!((err_self.code, err_self.phase.as_str()), (1, "preflight"));
    assert_eq!(err_self.message, "self cycle");

    let tri = BTreeMap::from([
        ("X".to_owned(), vec![imp("Y")]),
        ("Y".to_owned(), vec![imp("Z")]),
        ("Z".to_owned(), vec![imp("X")]),
    ]);
    let err_tri = topo_sort_modules(tri.keys().cloned().collect(), &tri, "tri cycle").unwrap_err();
    assert_eq!(
        (err_tri.code, err_tri.phase.as_str(), err_tri.message.as_str()),
        (1, "preflight", "tri cycle")
    );
}

#[test]
fn identifier_digest_path_and_regular_file_staging_edges() {
    for valid in ["A", "Mir_Wp2", "v1"] {
        assert!(is_lean_ident(valid), "expected valid ident: {valid:?}");
    }
    for invalid in ["", "_a", "2a", "a-b", "a.b", "\u{03B1}"] {
        assert!(!is_lean_ident(invalid), "expected invalid ident: {invalid:?}");
    }

    let valid_hex = sha256_bytes(b"payload");
    assert!(is_sha256_hex(&valid_hex));
    assert!(!is_sha256_hex(&valid_hex.to_ascii_uppercase()));
    assert!(!is_sha256_hex(&valid_hex[..63]));
    assert!(!is_sha256_hex(&format!("{valid_hex}0")));
    assert!(!is_sha256_hex(&format!("g{}", &valid_hex[1..])));

    for invalid in ["", ".", "..", "/a", "a/", "a//b", "a\\b", "a\0b"] {
        assert!(!is_clean_relative_path(invalid), "expected unclean path: {invalid:?}");
    }
    assert!(is_clean_relative_path("a/b/c.lean"));

    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let src = base.join("src.lean");
    let data = b"def ok : Nat := 1\n";
    fs::write(&src, data).unwrap();
    regular(&src, "stage").unwrap();

    let dst = base.join("nested/out/src.lean");
    let got_sha = stage_regular_file(&src, &dst, "stage").unwrap();
    assert_eq!(got_sha, sha256_bytes(data));
    assert_eq!(fs::read(&dst).unwrap(), data);

    let err_missing = stage_regular_file(&base.join("missing.lean"), &dst, "stage").unwrap_err();
    assert_eq!((err_missing.code, err_missing.phase.as_str()), (2, "stage"));

    let dir_src = base.join("dir_src");
    fs::create_dir(&dir_src).unwrap();
    assert_eq!(regular(&dir_src, "stage").unwrap_err().code, 1);

    #[cfg(unix)]
    {
        use std::{os::unix::fs::symlink, process::Command};

        let link_src = base.join("link.lean");
        symlink(&src, &link_src).unwrap();
        assert_eq!(regular(&link_src, "stage").unwrap_err().code, 1);
        assert_eq!(stage_regular_file(&link_src, &dst, "stage").unwrap_err().code, 1);

        let fifo = base.join("fifo.lean");
        assert!(Command::new("mkfifo").arg(&fifo).status().unwrap().success());
        assert_eq!(regular(&fifo, "stage").unwrap_err().code, 1);
        assert_eq!(stage_regular_file(&fifo, &dst, "stage").unwrap_err().code, 1);
    }
}
