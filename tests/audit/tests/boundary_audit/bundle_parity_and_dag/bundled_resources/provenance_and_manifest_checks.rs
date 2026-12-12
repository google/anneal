// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Correspondence provenance inventory and theory bundle manifest checks.

use anneal_audit::{
    bundle::{
        CANDIDATE_LEAN_MANIFEST, CandidateLeanManifest, THEORY_BUNDLE_MANIFEST,
        TheoryBundleManifest, load_candidate_lean_manifest,
    },
    verify_bundled_resources,
};

use super::*;

/// Verifies correspondence provenance tracking, drifted embedded theory/
/// bundle sources, and fail-closed `theory/bundle-manifest.json` rejections.
pub(super) fn check_provenance_and_manifest(
    tmp_dir: &Path,
    root: &Path,
    manifest: &TheoryBundleManifest,
    expect_policy: &dyn Fn(&str),
) {
    // 8. Symlinked `PROVENANCE_SOURCES` file -> policy rejection (code 1).
    let prov = root.join("trusted/correspondence/Trusted/Correspondence.lean");
    let outside_prov = tmp_dir.join("outside-Correspondence.lean");
    fs::rename(&prov, &outside_prov).unwrap();
    symlink(&outside_prov, &prov).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&prov).unwrap();
    fs::rename(&outside_prov, &prov).unwrap();
    verify_bundled_resources(root).unwrap();

    // 9. Extra untracked `.lean` file in `correspondence/` -> policy rejection
    // (code 1) so Pass 2 certified files cannot silently drift out of the
    // provenance inventory.
    let extra_corr = root.join("correspondence/Anneal/ExtraProof.lean");
    fs::write(&extra_corr, b"prelude\n").unwrap();
    expect_policy("correspondence provenance inventory mismatch");
    fs::remove_file(&extra_corr).unwrap();
    verify_bundled_resources(root).unwrap();

    // 10. Extra untracked `.lean` file in `trusted/correspondence/` -> policy
    // rejection (code 1).
    let extra_trusted_corr = root.join("trusted/correspondence/Trusted/ExtraAdapter.lean");
    fs::write(&extra_trusted_corr, b"prelude\n").unwrap();
    expect_policy("correspondence provenance inventory mismatch");
    fs::remove_file(&extra_trusted_corr).unwrap();
    verify_bundled_resources(root).unwrap();

    // 11. Drifted theory source vs compiled-in `EMBEDDED_THEORY_BUNDLE_JSON`
    // -> policy rejection (code 1), without touching
    // `theory/bundle-manifest.json`.
    let manifest_path = root.join(THEORY_BUNDLE_MANIFEST);
    let original_manifest_bytes = fs::read(&manifest_path).unwrap();
    let source = root.join("theory/Anneal/MirWp.lean");
    let orig_mir_wp = fs::read(&source).unwrap();
    let drifted_mir_wp = format!("{}\n-- drifted\n", String::from_utf8_lossy(&orig_mir_wp));
    fs::write(&source, drifted_mir_wp.as_bytes()).unwrap();
    expect_policy("embedded cargo-anneal EMBEDDED_THEORY_BUNDLE_JSON differs");
    fs::write(&source, &orig_mir_wp).unwrap();
    verify_bundled_resources(root).unwrap();

    // 12. Theory manifest fail-closed rejections: legacy sha256 field,
    // duplicate entry, unsorted entry, out-of-tree / path-traversal / umbrella
    // paths, missing required `MirWp.lean`, unknown JSON field, wrong schema,
    // symlink, and missing manifest.
    let write_manifest = |m: &TheoryBundleManifest| {
        fs::write(&manifest_path, format!("{}\n", serde_json::to_string_pretty(m).unwrap()))
            .unwrap();
    };

    fs::write(
        &manifest_path,
        format!(
            "{{\"schema_version\": 2, \"modules\": [{{\"path\": \"theory/Anneal/MirWp.lean\", \"sha256\": \"{}\"}}]}}\n",
            "0".repeat(64)
        ),
    )
    .unwrap();
    expect_policy("malformed theory/bundle-manifest.json");

    let mut dup = manifest.clone();
    let first = dup.modules[0].clone();
    dup.modules.push(first);
    write_manifest(&dup);
    expect_policy("duplicate theory bundle path");

    let mut unsorted = manifest.clone();
    unsorted.modules.swap(0, 1);
    write_manifest(&unsorted);
    expect_policy("unsorted theory bundle entry");

    let mut out_of_tree = manifest.clone();
    out_of_tree.modules[0].path = "trusted/lean/Trusted.lean".to_owned();
    write_manifest(&out_of_tree);
    expect_policy("must reside under theory/Anneal/");

    let mut traversal = manifest.clone();
    traversal.modules[0].path = "theory/Anneal/../Trusted.lean".to_owned();
    write_manifest(&traversal);
    expect_policy("invalid relative theory bundle path");

    let mut umbrella = manifest.clone();
    umbrella.modules[0].path = "theory/Anneal.lean".to_owned();
    write_manifest(&umbrella);
    expect_policy("must name a module under theory/Anneal/");

    let mut missing_mir_wp = manifest.clone();
    missing_mir_wp.modules.retain(|entry| entry.path != "theory/Anneal/MirWp.lean");
    write_manifest(&missing_mir_wp);
    expect_policy("missing required theory module: theory/Anneal/MirWp.lean");

    let mut wrong_schema = manifest.clone();
    wrong_schema.schema_version = 1;
    write_manifest(&wrong_schema);
    expect_policy("unsupported schema_version 1");

    fs::write(&manifest_path, b"{\"schema_version\": 2, \"modules\": [], \"extra\": true}\n")
        .unwrap();
    expect_policy("malformed theory/bundle-manifest.json");

    fs::remove_file(&manifest_path).unwrap();
    expect_policy("missing canonical bundle source: theory/bundle-manifest.json");

    let outside_manifest = tmp_dir.join("outside-manifest.json");
    fs::write(&outside_manifest, &original_manifest_bytes).unwrap();
    symlink(&outside_manifest, &manifest_path).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&manifest_path).unwrap();
    fs::write(&manifest_path, &original_manifest_bytes).unwrap();
    verify_bundled_resources(root).unwrap();

    // 13. Drifted canonical trusted source vs compiled-in `cargo_anneal`
    // bundle -> policy rejection (code 1). Pass 2 provenance sources are not
    // compiled into `cargo-anneal`, so editing them does not.
    let trusted_entry = root.join("trusted/lean/Trusted.lean");
    let orig_trusted_entry = fs::read(&trusted_entry).unwrap();
    let drifted_entry = format!("{}\n-- drifted\n", String::from_utf8_lossy(&orig_trusted_entry));
    fs::write(&trusted_entry, drifted_entry).unwrap();
    expect_policy("embedded cargo-anneal BUNDLE entry trusted/lean/Trusted.lean differs");
    fs::write(&trusted_entry, &orig_trusted_entry).unwrap();
    verify_bundled_resources(root).unwrap();

    let orig_prov = fs::read(&prov).unwrap();
    fs::write(&prov, format!("{}\n-- drifted\n", String::from_utf8_lossy(&orig_prov))).unwrap();
    verify_bundled_resources(root).unwrap();
    fs::write(&prov, &orig_prov).unwrap();
    verify_bundled_resources(root).unwrap();

    // 14. Missing `PROVENANCE_SOURCES` file -> policy rejection (code 1).
    fs::remove_file(&prov).unwrap();
    expect_policy(
        "missing canonical bundle source: trusted/correspondence/Trusted/Correspondence.lean",
    );
    fs::write(&prov, &orig_prov).unwrap();
    verify_bundled_resources(root).unwrap();

    // 15. `trusted/lean/candidate-manifest.json` fail-closed rejections:
    // symlink, missing, malformed/unknown fields, wrong schema, traversal,
    // `Vetted` namespace, unsorted, duplicate, vetted tier declaration,
    // stable cartridge in `cartridges.lock.json`, and unregistered `.lean`
    // file.
    let cand_manifest_path = root.join(CANDIDATE_LEAN_MANIFEST);
    let orig_cand_bytes = fs::read(&cand_manifest_path).unwrap();
    let cand_manifest = load_candidate_lean_manifest(root).unwrap();
    let write_cand = |m: &CandidateLeanManifest| {
        fs::write(&cand_manifest_path, format!("{}\n", serde_json::to_string_pretty(m).unwrap()))
            .unwrap();
    };

    let outside_cand = tmp_dir.join("outside-candidate-manifest.json");
    fs::write(&outside_cand, &orig_cand_bytes).unwrap();
    fs::remove_file(&cand_manifest_path).unwrap();
    expect_policy("missing canonical bundle source: trusted/lean/candidate-manifest.json");
    symlink(&outside_cand, &cand_manifest_path).unwrap();
    expect_policy("bundle source must be a regular file");
    fs::remove_file(&cand_manifest_path).unwrap();
    fs::write(&cand_manifest_path, &orig_cand_bytes).unwrap();
    verify_bundled_resources(root).unwrap();

    let mut wrong_cand_schema = cand_manifest.clone();
    wrong_cand_schema.schema_version = 2;
    write_cand(&wrong_cand_schema);
    expect_policy("unsupported schema_version 2");

    fs::write(&cand_manifest_path, b"{\"schema_version\": 1, \"modules\": [], \"extra\": 1}\n")
        .unwrap();
    expect_policy("malformed trusted/lean/candidate-manifest.json");

    let mut cand_traversal = cand_manifest.clone();
    cand_traversal.modules[0] = "trusted/lean/Trusted/../Trusted.lean".to_owned();
    write_cand(&cand_traversal);
    expect_policy("invalid relative candidate Lean path");

    let mut cand_vetted_ns = cand_manifest.clone();
    cand_vetted_ns.modules[0] = "trusted/lean/Trusted/Vetted/X.lean".to_owned();
    write_cand(&cand_vetted_ns);
    expect_policy("must not target vetted namespace");

    let mut cand_dup = cand_manifest.clone();
    let first_cand = cand_dup.modules[0].clone();
    cand_dup.modules.push(first_cand);
    write_cand(&cand_dup);
    expect_policy("duplicate candidate Lean path");

    let mut cand_unsorted = cand_manifest.clone();
    cand_unsorted.modules.swap(0, 1);
    write_cand(&cand_unsorted);
    expect_policy("unsorted candidate Lean entry");

    fs::write(&cand_manifest_path, &orig_cand_bytes).unwrap();
    verify_bundled_resources(root).unwrap();

    // Candidate file claiming `vetted` trust tier fails closed.
    let mir_ast_path = root.join("trusted/lean/Trusted/MirAst.lean");
    let orig_mir_ast = fs::read(&mir_ast_path).unwrap();
    let vetted_mir_ast = String::from_utf8(orig_mir_ast.clone())
        .unwrap()
        .replace("-- anneal-trust-tier: candidate:mir_ast", "-- anneal-trust-tier: vetted");
    fs::write(&mir_ast_path, vetted_mir_ast).unwrap();
    expect_policy("must not declare `vetted` trust tier");
    fs::write(&mir_ast_path, &orig_mir_ast).unwrap();
    verify_bundled_resources(root).unwrap();

    // Candidate module belonging to a `vetted` (stable) cartridge in
    // `cartridges.lock.json` fails closed.
    let lock_path = root.join("trusted/locks/cartridges.lock.json");
    let orig_lock = fs::read(&lock_path).unwrap();
    let vetted_lock = String::from_utf8(orig_lock.clone())
        .unwrap()
        .replace("\"candidate:mir_ast\"", "\"vetted\"");
    fs::write(&lock_path, vetted_lock).unwrap();
    expect_policy("belongs to vetted (stable) cartridge");
    fs::write(&lock_path, &orig_lock).unwrap();
    verify_bundled_resources(root).unwrap();

    // Extra unregistered `.lean` file under `trusted/lean/` fails closed.
    let extra_trusted = root.join("trusted/lean/Trusted/Unregistered.lean");
    fs::write(&extra_trusted, b"-- anneal-trust-tier: candidate:mir_ast\n").unwrap();
    expect_policy("trusted/lean inventory mismatch");
    fs::remove_file(&extra_trusted).unwrap();
    verify_bundled_resources(root).unwrap();
}

// Covers packaged destinations, `embedded_theory_bundle`, and remaining edges.
#[test]
fn verifies_packaged_destinations_embedded_theory_and_provenance_edges() {
    use anneal_audit::bundle::*;
    use serde_json::{Value, json};

    let checkout = repo_root();
    let (man_sha, man) = load_theory_bundle_manifest(&checkout).unwrap();
    let embedded = embedded_theory_bundle().unwrap();
    assert_eq!((embedded.schema_version, embedded.manifest_sha256), (1, man_sha));
    assert_eq!(embedded.modules.len(), man.modules.len());
    for (e, m) in embedded.modules.iter().zip(&man.modules) {
        assert_eq!((&e.path, &e.sha256), (&m.path, &m.sha256));
    }

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    let manifest = copy_canonical_bundle_tree(&checkout, &root);
    let pkg_root = tmp.path().join("pkg-repo");
    fs::create_dir_all(pkg_root.join("trusted/cargo-anneal")).unwrap();
    let (th_dst, th_perms) = prepare_packaged_theory_destination(&pkg_root).unwrap();
    fs::remove_dir(pkg_root.join("trusted/cargo-anneal/packaged")).unwrap();
    let (rs_dst, rs_perms) = prepare_packaged_bundle_destination(&pkg_root).unwrap();
    assert!(th_perms.is_none() && rs_perms.is_none());
    fs::write(&th_dst, b"{}").unwrap();
    fs::write(&rs_dst, b"{}").unwrap();
    assert!(prepare_packaged_theory_destination(&pkg_root).unwrap().1.is_some());
    assert!(prepare_packaged_bundle_destination(&pkg_root).unwrap().1.is_some());
    for dst in [&th_dst, &rs_dst] {
        fs::remove_file(dst).unwrap();
        fs::create_dir(dst).unwrap();
    }
    let check_err = |res: Result<(PathBuf, Option<fs::Permissions>), BundleError>, needle: &str| {
        assert!(res.unwrap_err().to_string().contains(needle), "expected {needle:?}");
    };
    let (dst_err, par_err) = ("bundle destination must be", "bundle parent must be");
    check_err(prepare_packaged_theory_destination(&pkg_root), dst_err);
    check_err(prepare_packaged_bundle_destination(&pkg_root), dst_err);
    #[cfg(unix)]
    {
        fs::remove_dir(&rs_dst).unwrap();
        symlink(root.join(THEORY_BUNDLE_MANIFEST), &rs_dst).unwrap();
        check_err(prepare_packaged_bundle_destination(&pkg_root), dst_err);
        fs::remove_dir_all(pkg_root.join("trusted/cargo-anneal/packaged")).unwrap();
        symlink(tmp.path(), pkg_root.join("trusted/cargo-anneal/packaged")).unwrap();
        check_err(prepare_packaged_bundle_destination(&pkg_root), par_err);
        fs::remove_dir_all(pkg_root.join("trusted/cargo-anneal")).unwrap();
        symlink(tmp.path(), pkg_root.join("trusted/cargo-anneal")).unwrap();
        check_err(prepare_packaged_theory_destination(&pkg_root), par_err);
        check_err(prepare_packaged_bundle_destination(&pkg_root), par_err);
        assert!(!tmp.path().join("packaged").exists());
    }
    fs::write(root.join("correspondence/README.md"), b"doc\n").unwrap();
    verify_bundled_resources(&root).unwrap();
    #[cfg(unix)]
    {
        let sock = root.join("correspondence/sock");
        let _listener = std::os::unix::net::UnixListener::bind(&sock).unwrap();
        let err = verify_bundled_resources(&root).unwrap_err();
        assert!(err.code == 1 && err.message.contains("non-regular file"), "{err}");
        fs::remove_file(&sock).unwrap();
    }
    let mr_path = root.join(MINIRUST_UPSTREAM_PIN_PATH);
    let orig_mr: Value = serde_json::from_slice(&fs::read(&mr_path).unwrap()).unwrap();
    let rec = "invalid files provenance record";
    type Mut = fn(&mut Value);
    let cases: &[(&str, Mut)] = &[
        ("empty provenance metadata", |v| v["upstream_repo"] = json!("")),
        ("empty provenance metadata", |v| v["commit"] = json!("")),
        ("invalid SHA-256 metadata", |v| v["tarball_sha256"] = json!("bad")),
        ("invalid SHA-256 metadata", |v| v["manifest_sha256"] = json!("bad")),
        ("invalid file_count", |v| (v["file_count"], v["files"]) = (json!(0), json!({}))),
        ("invalid file_count", |v| v["file_count"] = json!(999)),
        (rec, |v| (v["file_count"], v["files"]) = (json!(1), json!({"": "0".repeat(64)}))),
        (rec, |v| (v["file_count"], v["files"]) = (json!(1), json!({"a.rs": "bad"}))),
    ];
    for (needle, mutate) in cases {
        let mut pin = orig_mr.clone();
        mutate(&mut pin);
        fs::write(&mr_path, serde_json::to_vec(&pin).unwrap()).unwrap();
        let err = verify_bundled_resources(&root).unwrap_err();
        assert!(err.code == 1 && err.message.contains(needle), "expected {needle:?}: {err}");
    }
    for (path, sha, needle) in [
        ("theory/Other/MirWp.lean", &manifest.modules[0].sha256, "must name a module"),
        (&manifest.modules[0].path, &"0".repeat(63), "lowercase SHA-256"),
    ] {
        let mut m = manifest.clone();
        (m.modules[0].path, m.modules[0].sha256) = (path.to_owned(), sha.to_owned());
        fs::write(root.join(THEORY_BUNDLE_MANIFEST), serde_json::to_vec(&m).unwrap()).unwrap();
        let err = load_theory_bundle_manifest(&root).unwrap_err();
        assert!(err.to_string().contains(needle), "expected {needle:?}: {err}");
    }
}
