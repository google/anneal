// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::io;

use anneal_audit::bundle::{
    BundleError, BundledTheory, THEORY_BUNDLE_MANIFEST, load_theory_bundle_manifest,
    parse_bundled_theory, prepare_packaged_theory_destination, render_bundled_theory,
    validate_destination_path,
};

use super::*;

#[cfg(unix)]
fn unix_symlink(src: &Path, dst: &Path) {
    std::os::unix::fs::symlink(src, dst).unwrap();
}

fn seed_theory_tree(root: &Path) -> Vec<(String, String, String)> {
    let files = [
        ("theory/Anneal/MirWp.lean", "-- mir wp fixture\n"),
        ("theory/Anneal/Sub/Helper_2.lean", "-- helper fixture\n"),
    ];
    let mut records = Vec::new();
    for (rel, body) in files {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(&p, body.as_bytes()).unwrap();
        records.push((rel.to_owned(), sha256_bytes(body.as_bytes()), body.to_owned()));
    }
    records
}

fn write_manifest(root: &Path, payload: &serde_json::Value) -> Vec<u8> {
    let bytes = format!("{}\n", serde_json::to_string_pretty(payload).unwrap()).into_bytes();
    let manifest_path = root.join(THEORY_BUNDLE_MANIFEST);
    fs::create_dir_all(manifest_path.parent().unwrap()).unwrap();
    fs::write(&manifest_path, &bytes).unwrap();
    bytes
}

fn valid_manifest_value(entries: &[(String, String, String)]) -> serde_json::Value {
    let mods: Vec<serde_json::Value> =
        entries.iter().map(|(p, sha, _)| json!({ "path": p, "sha256": sha })).collect();
    json!({ "schema_version": 1, "modules": mods })
}

fn assert_bundle_policy_err<T: std::fmt::Debug>(res: Result<T, BundleError>, needle: &str) {
    let err = res.expect_err("expected BundleError::Policy");
    assert!(matches!(err, BundleError::Policy(_)), "unexpected error variant: {err:?}");
    let msg = err.to_string();
    assert!(msg.contains(needle), "expected {needle:?} in {msg:?}");
}

#[test]
fn load_theory_bundle_manifest_valid_and_rejections() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let entries = seed_theory_tree(root);
    let valid_sha = entries[0].1.clone();
    let valid_val = valid_manifest_value(&entries);
    let raw_bytes = write_manifest(root, &valid_val);

    let (got_sha, got_manifest) = load_theory_bundle_manifest(root).unwrap();
    assert_eq!(got_sha, sha256_bytes(&raw_bytes));
    assert_eq!(got_manifest.schema_version, 1);
    assert_eq!(got_manifest.modules.len(), 2);
    assert_eq!(got_manifest.modules[0].path, "theory/Anneal/MirWp.lean");
    assert_eq!(got_manifest.modules[1].path, "theory/Anneal/Sub/Helper_2.lean");

    // Malformed JSON and unknown fields at manifest root or entry level.
    fs::write(root.join(THEORY_BUNDLE_MANIFEST), b"{not json\n").unwrap();
    assert_bundle_policy_err(load_theory_bundle_manifest(root), "malformed");

    let entry = |p: &str| json!({ "path": p, "sha256": valid_sha });
    for bad_shape in [
        json!({ "schema_version": 2, "modules": [entry("theory/Anneal/MirWp.lean")] }),
        json!({
            "schema_version": 1,
            "extra_root": true,
            "modules": [entry("theory/Anneal/MirWp.lean")],
        }),
        json!({
            "schema_version": 1,
            "modules": [{ "path": "theory/Anneal/MirWp.lean", "sha256": valid_sha, "extra": 1 }],
        }),
    ] {
        write_manifest(root, &bad_shape);
        assert_bundle_policy_err(load_theory_bundle_manifest(root), "bundle-manifest.json");
    }

    let cases: Vec<(serde_json::Value, &str)> = vec![
        (json!({ "schema_version": 1, "modules": [] }), "must list at least one"),
        (
            json!({ "schema_version": 1, "modules": [entry("theory/Anneal/Other.lean")] }),
            "missing required theory module",
        ),
        (
            json!({ "schema_version": 1, "modules": [
                { "path": "theory/Anneal/MirWp.lean", "sha256": valid_sha },
                { "path": "theory/Anneal/MirWp.lean", "sha256": valid_sha },
            ] }),
            "duplicate theory bundle path",
        ),
        (
            json!({ "schema_version": 1, "modules": [
                { "path": "theory/Anneal/Z.lean", "sha256": valid_sha },
                { "path": "theory/Anneal/MirWp.lean", "sha256": valid_sha },
            ] }),
            "unsorted theory bundle entry",
        ),
    ];
    for (payload, needle) in cases {
        write_manifest(root, &payload);
        assert_bundle_policy_err(load_theory_bundle_manifest(root), needle);
    }

    let bad_paths = [
        ("theory/Anneal/../MirWp.lean", "invalid relative theory bundle path"),
        ("/theory/Anneal/MirWp.lean", "invalid relative theory bundle path"),
        ("./theory/Anneal/MirWp.lean", "invalid relative theory bundle path"),
        ("trusted/Anneal/MirWp.lean", "must reside under theory/Anneal/"),
        ("theory/Anneal/MirWp.txt", "must end in .lean"),
        ("theory/Anneal.lean", "must name a module under theory/Anneal/"),
        ("theory/Other/Foo.lean", "must name a module under theory/Anneal/"),
        ("theory/Anneal/1Bad.lean", "must name a module under theory/Anneal/"),
        ("theory/Anneal/_Bad.lean", "must name a module under theory/Anneal/"),
        ("theory/Anneal/Sub/bad-mod.lean", "must name a module under theory/Anneal/"),
    ];
    for (bad_path, needle) in bad_paths {
        let payload = json!({
            "schema_version": 1,
            "modules": [{ "path": bad_path, "sha256": valid_sha }],
        });
        write_manifest(root, &payload);
        assert_bundle_policy_err(load_theory_bundle_manifest(root), needle);
    }

    let bad_shas = ["A".repeat(64), "a".repeat(63), format!("{}g", "a".repeat(63))];
    for bad_sha in bad_shas {
        let payload = json!({
            "schema_version": 1,
            "modules": [{ "path": "theory/Anneal/MirWp.lean", "sha256": bad_sha }],
        });
        write_manifest(root, &payload);
        assert_bundle_policy_err(load_theory_bundle_manifest(root), "invalid lowercase SHA-256");
    }
}

#[test]
fn parse_and_render_bundled_theory_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let entries = seed_theory_tree(root);
    let manifest_bytes = write_manifest(root, &valid_manifest_value(&entries));

    let rendered = render_bundled_theory(root).unwrap();
    assert!(rendered.ends_with('\n'), "rendered bundled theory must end with newline");
    assert_eq!(rendered, render_bundled_theory(root).unwrap(), "render must be deterministic");

    let parsed = parse_bundled_theory(&rendered).unwrap();
    assert_eq!(parsed.schema_version, 1);
    assert_eq!(parsed.manifest_sha256, sha256_bytes(&manifest_bytes));
    assert_eq!(parsed.modules.len(), 2);
    assert_eq!(parsed.modules[0].content, entries[0].2);
    assert_eq!(parsed.modules[1].content, entries[1].2);

    assert_bundle_policy_err(parse_bundled_theory("{bad json"), "malformed bundled_theory.json");

    let base_val: serde_json::Value = serde_json::from_str(&rendered).unwrap();
    for (mutator, needle) in [
        (
            Box::new(|v: &mut serde_json::Value| v["schema_version"] = json!(2))
                as Box<dyn Fn(&mut serde_json::Value)>,
            "unsupported schema_version",
        ),
        (
            Box::new(|v: &mut serde_json::Value| v["unknown_root"] = json!(1)),
            "malformed bundled_theory.json",
        ),
        (
            Box::new(|v: &mut serde_json::Value| v["modules"][0]["unknown_mod"] = json!(1)),
            "malformed bundled_theory.json",
        ),
        (
            Box::new(|v: &mut serde_json::Value| v["manifest_sha256"] = json!("A".repeat(64))),
            "invalid manifest_sha256",
        ),
        (
            Box::new(|v: &mut serde_json::Value| v["manifest_sha256"] = json!("a".repeat(63))),
            "invalid manifest_sha256",
        ),
        (
            Box::new(|v: &mut serde_json::Value| {
                v["manifest_sha256"] = json!(format!("{}g", "a".repeat(63)))
            }),
            "invalid manifest_sha256",
        ),
        (Box::new(|v: &mut serde_json::Value| v["modules"] = json!([])), "must list at least one"),
        (
            Box::new(|v: &mut serde_json::Value| v["modules"][0]["sha256"] = json!("A".repeat(64))),
            "invalid lowercase SHA-256 in bundled_theory.json",
        ),
        (
            Box::new(|v: &mut serde_json::Value| {
                let first = v["modules"][0].clone();
                v["modules"].as_array_mut().unwrap().push(first);
            }),
            "duplicate theory bundle path",
        ),
        (
            Box::new(|v: &mut serde_json::Value| v["modules"].as_array_mut().unwrap().swap(0, 1)),
            "unsorted theory bundle entry",
        ),
        (
            Box::new(|v: &mut serde_json::Value| {
                v["modules"][0]["path"] = json!("theory/Anneal/../MirWp.lean");
            }),
            "invalid relative theory bundle path",
        ),
        (
            Box::new(|v: &mut serde_json::Value| {
                v["modules"][0]["content"] = json!("-- tampered payload\n");
            }),
            "embedded theory bundle SHA-256 mismatch",
        ),
    ] {
        let mut bad = base_val.clone();
        mutator(&mut bad);
        assert_bundle_policy_err(parse_bundled_theory(&bad.to_string()), needle);
    }

    // Confirm tampered struct fails through typed `BundledTheory` too.
    let mut tampered: BundledTheory = parsed;
    tampered.modules.pop();
    tampered.modules[0].path = "theory/Anneal/Other.lean".to_owned();
    assert_bundle_policy_err(
        parse_bundled_theory(&serde_json::to_string(&tampered).unwrap()),
        "missing required theory module",
    );

    // Disk error paths during `render_bundled_theory`.
    let mir_wp = root.join("theory/Anneal/MirWp.lean");
    fs::write(&mir_wp, b"-- drifted bytes\n").unwrap();
    assert_bundle_policy_err(
        render_bundled_theory(root),
        "theory bundle manifest SHA-256 mismatch",
    );

    // Matching manifest SHA-256 on non-UTF-8 bytes hits `BundleError::Io`.
    let non_utf8 = [0xff_u8, 0xfe, 0x00];
    fs::write(&mir_wp, non_utf8).unwrap();
    let bad_utf8_manifest = valid_manifest_value(&[
        ("theory/Anneal/MirWp.lean".to_owned(), sha256_bytes(&non_utf8), String::new()),
        entries[1].clone(),
    ]);
    write_manifest(root, &bad_utf8_manifest);
    let io_err = render_bundled_theory(root).expect_err("non-UTF-8 must fail");
    assert!(
        matches!(io_err, BundleError::Io(ref e) if e.kind() == io::ErrorKind::InvalidData),
        "expected InvalidData IO error, got {io_err:?}"
    );

    // Restore valid SHA manifest, then test dir / missing / symlink sources.
    write_manifest(root, &valid_manifest_value(&entries));
    fs::remove_file(&mir_wp).unwrap();
    assert_bundle_policy_err(render_bundled_theory(root), "missing canonical bundle source");

    fs::create_dir(&mir_wp).unwrap();
    assert_bundle_policy_err(render_bundled_theory(root), "bundle source must be a regular file");
    fs::remove_dir(&mir_wp).unwrap();

    #[cfg(unix)]
    {
        let outside = tmp.path().join("outside_mir.lean");
        fs::write(&outside, entries[0].2.as_bytes()).unwrap();
        unix_symlink(&outside, &mir_wp);
        assert_bundle_policy_err(
            render_bundled_theory(root),
            "bundle source must be a regular file",
        );
    }
}

#[test]
fn prepare_packaged_theory_destination_and_source_guards() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir_all(root.join("trusted/cargo-anneal")).unwrap();

    let (dest, perms) = prepare_packaged_theory_destination(&root).unwrap();
    assert!(perms.is_none());
    assert!(root.join("trusted/cargo-anneal/packaged").is_dir());

    fs::write(&dest, b"{}\n").unwrap();
    let (dest_existing, perms_existing) = prepare_packaged_theory_destination(&root).unwrap();
    assert_eq!(dest_existing, dest);
    assert_eq!(perms_existing.unwrap(), dest.symlink_metadata().unwrap().permissions());

    // Reject directory at destination file path and non-clean relative path.
    fs::remove_file(&dest).unwrap();
    fs::create_dir(&dest).unwrap();
    assert_bundle_policy_err(
        prepare_packaged_theory_destination(&root),
        "bundle destination must be a regular file",
    );
    fs::remove_dir(&dest).unwrap();
    assert_bundle_policy_err(
        validate_destination_path(&root, "../escape.json"),
        "invalid relative bundle parent path",
    );

    #[cfg(unix)]
    {
        let outside_dir = tmp.path().join("outside_dir");
        fs::create_dir_all(&outside_dir).unwrap();
        let outside_file = outside_dir.join("bundled_theory.json");
        fs::write(&outside_file, b"{}\n").unwrap();

        unix_symlink(&outside_file, &dest);
        assert_bundle_policy_err(
            prepare_packaged_theory_destination(&root),
            "bundle destination must be a regular file",
        );
        fs::remove_file(&dest).unwrap();

        let pkg_dir = root.join("trusted/cargo-anneal/packaged");
        fs::remove_dir(&pkg_dir).unwrap();
        unix_symlink(&outside_dir, &pkg_dir);
        assert_bundle_policy_err(
            prepare_packaged_theory_destination(&root),
            "bundle parent must be a regular directory",
        );
        fs::remove_file(&pkg_dir).unwrap();

        let trusted_dir = root.join("trusted");
        fs::remove_dir_all(&trusted_dir).unwrap();
        unix_symlink(&outside_dir, &trusted_dir);
        assert_bundle_policy_err(
            prepare_packaged_theory_destination(&root),
            "bundle parent must be a regular directory",
        );
    }
}

#[test]
fn scan_lean_tree_nested_artifacts_and_empty_roots() {
    let tmp = tempfile::tempdir().unwrap();
    let anneal_root = tmp.path().join("theory");
    fs::create_dir_all(&anneal_root).unwrap();

    // Empty `Anneal` root omits `Anneal.lean`; empty `Trusted` rejects.
    assert!(scan_lean_tree(&anneal_root, "Anneal").unwrap().is_empty());

    let empty_trusted = tmp.path().join("empty_trusted");
    fs::create_dir_all(&empty_trusted).unwrap();
    let err = scan_lean_tree(&empty_trusted, "Trusted").unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{err}");
    assert!(err.message.contains("missing Trusted.lean umbrella"), "{err}");

    let empty_custom = tmp.path().join("empty_custom");
    fs::create_dir_all(&empty_custom).unwrap();
    assert!(scan_lean_tree(&empty_custom, "Custom").unwrap().is_empty());

    // Nested module maps cleanly to dotted Lean module name.
    fs::create_dir_all(anneal_root.join("Anneal/Sub")).unwrap();
    let nested = anneal_root.join("Anneal/Sub/Mod_2.lean");
    fs::write(&nested, b"prelude\n").unwrap();
    let mods = scan_lean_tree(&anneal_root, "Anneal").unwrap();
    assert_eq!(mods.get("Anneal.Sub.Mod_2"), Some(&nested));

    // Reject compiled artifacts with `.olean.*` / `.ir*` suffixes.
    for ext in ["olean.private", "olean.server", "ir", "ir.sig"] {
        let art = anneal_root.join(format!("Anneal/Sub/Mod_2.{ext}"));
        fs::write(&art, b"artifact").unwrap();
        let art_err = scan_lean_tree(&anneal_root, "Anneal").unwrap_err();
        assert_eq!((art_err.code, art_err.phase.as_str()), (1, "snapshot"), "{art_err}");
        assert!(art_err.message.contains("compiled artifact in source root"), "{art_err}");
        fs::remove_file(&art).unwrap();
    }

    // Invalid intermediate directory component fails mapping.
    fs::create_dir_all(anneal_root.join("Anneal/bad-dir")).unwrap();
    fs::write(anneal_root.join("Anneal/bad-dir/Mod.lean"), b"prelude\n").unwrap();
    let bad_dir_err = scan_lean_tree(&anneal_root, "Anneal").unwrap_err();
    assert!(bad_dir_err.message.contains("unmappable Lean source"), "{bad_dir_err}");
}
