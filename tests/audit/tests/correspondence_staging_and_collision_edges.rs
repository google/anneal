// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust coverage for `Checker::run_correspondence_with_closure`
//! pre-preflight staging, umbrella checks, non-Lean/artifact exclusions, vendor
//! module-role collisions, and `Checker::run` pre-Lean phase ordering.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

use anneal_audit::{Checker, MiriClosureEntry, TrustTier};

fn nonexistent_lean() -> PathBuf {
    PathBuf::from("/nonexistent/lean")
}

fn new_isolated_checker(root: &Path) -> Checker {
    let lean = nonexistent_lean();
    Checker::new_with_env(root, Some(lean.as_path()), std::iter::empty()).unwrap()
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

fn write_valid_pass2_trees(base: &Path) {
    write_file(&base.join("trusted/correspondence/Trusted/Correspondence.lean"), "-- umbrella\n");
    write_file(
        &base.join("correspondence/Anneal/MirCorrespondenceProof.lean"),
        "-- correspondence umbrella\n",
    );
}

fn dummy_closure_entry(module: &str) -> MiriClosureEntry {
    MiriClosureEntry {
        module: module.to_owned(),
        path: format!("{}.lean", module.replace('.', "/")),
        olean_sha256: "0".repeat(64),
        olean_server_sha256: None,
        olean_private_sha256: None,
    }
}

fn run_pass2_closure(
    checker: &mut Checker,
    vendor_dir: &Path,
    closure_entries: &[MiriClosureEntry],
) -> anneal_audit::Failure {
    checker
        .run_correspondence_with_closure(
            &BTreeMap::<String, TrustTier>::new(),
            vendor_dir,
            "commit",
            closure_entries,
            &BTreeMap::new(),
        )
        .unwrap_err()
}

#[test]
fn correspondence_dirs_must_be_regular_directories_before_lean() {
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let vendor_dir = base.join("vendor/lean-miri");
    fs::create_dir_all(&vendor_dir).unwrap();

    // 1. Missing `trusted/correspondence` fails in `"snapshot"`.
    let mut checker = new_isolated_checker(&base);
    let missing_err = run_pass2_closure(&mut checker, &vendor_dir, &[]);
    assert_eq!((missing_err.code, missing_err.phase.as_str()), (1, "snapshot"));
    assert!(missing_err.message.contains("expected regular source directory"), "{missing_err}");
    assert!(!checker.execution_began());

    // 2. Regular file at `trusted/correspondence` fails in `"snapshot"`.
    write_file(&base.join("trusted/correspondence"), "not a dir\n");
    let mut file_checker = new_isolated_checker(&base);
    let file_err = run_pass2_closure(&mut file_checker, &vendor_dir, &[]);
    assert_eq!((file_err.code, file_err.phase.as_str()), (1, "snapshot"));
    assert!(file_err.message.contains("expected regular source directory"), "{file_err}");
    assert!(!file_checker.execution_began());
    fs::remove_file(base.join("trusted/correspondence")).unwrap();

    // 3. Valid `trusted/correspondence` with regular file at `correspondence`.
    write_file(&base.join("trusted/correspondence/Trusted/Correspondence.lean"), "-- umbrella\n");
    write_file(&base.join("correspondence"), "not a dir\n");
    let mut corr_file_checker = new_isolated_checker(&base);
    let corr_file_err = run_pass2_closure(&mut corr_file_checker, &vendor_dir, &[]);
    assert_eq!((corr_file_err.code, corr_file_err.phase.as_str()), (1, "snapshot"));
    assert!(corr_file_err.message.contains("expected regular source directory"), "{corr_file_err}");
    assert!(!corr_file_checker.execution_began());

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        fs::remove_file(base.join("correspondence")).unwrap();
        let real_corr = base.join("real_corr");
        write_file(&real_corr.join("Anneal/MirCorrespondenceProof.lean"), "-- ok\n");
        symlink(&real_corr, base.join("correspondence")).unwrap();
        let mut sym_corr = new_isolated_checker(&base);
        let sym_err = run_pass2_closure(&mut sym_corr, &vendor_dir, &[]);
        assert_eq!((sym_err.code, sym_err.phase.as_str()), (1, "snapshot"));
        assert!(sym_err.message.contains("expected regular source directory"), "{sym_err}");
        assert!(!sym_corr.execution_began());

        fs::remove_file(base.join("correspondence")).unwrap();
        fs::remove_dir_all(base.join("trusted/correspondence")).unwrap();
        let real_tc = base.join("real_tc");
        write_file(&real_tc.join("Trusted/Correspondence.lean"), "-- ok\n");
        symlink(&real_tc, base.join("trusted/correspondence")).unwrap();
        fs::create_dir_all(base.join("correspondence")).unwrap();
        let mut sym_tc = new_isolated_checker(&base);
        let sym_tc_err = run_pass2_closure(&mut sym_tc, &vendor_dir, &[]);
        assert_eq!((sym_tc_err.code, sym_tc_err.phase.as_str()), (1, "snapshot"));
        assert!(sym_tc_err.message.contains("expected regular source directory"), "{sym_tc_err}");
        assert!(!sym_tc.execution_began());
    }
}

#[test]
fn correspondence_requires_both_umbrellas_and_rejects_unmappable_modules() {
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let vendor_dir = base.join("vendor/lean-miri");
    fs::create_dir_all(&vendor_dir).unwrap();
    fs::create_dir_all(base.join("correspondence")).unwrap();

    // Missing `Trusted/Correspondence.lean` even when `Trusted/Helper.lean`
    // is present.
    write_file(&base.join("trusted/correspondence/Trusted/Helper.lean"), "-- helper\n");
    let mut checker = new_isolated_checker(&base);
    let err = run_pass2_closure(&mut checker, &vendor_dir, &[]);
    assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"));
    assert!(
        err.message
            .contains("missing Trusted/Correspondence.lean umbrella in trusted/correspondence"),
        "{err}"
    );
    assert!(!checker.execution_began());

    // Valid `Trusted/Correspondence.lean` + `Anneal/Helper.lean` without
    // `Anneal/MirCorrespondenceProof.lean`.
    write_file(&base.join("trusted/correspondence/Trusted/Correspondence.lean"), "-- umbrella\n");
    write_file(&base.join("correspondence/Anneal/Helper.lean"), "-- helper\n");
    let mut corr_checker = new_isolated_checker(&base);
    let corr_err = run_pass2_closure(&mut corr_checker, &vendor_dir, &[]);
    assert_eq!((corr_err.code, corr_err.phase.as_str()), (1, "snapshot"));
    assert!(
        corr_err.message.contains("missing Anneal/MirCorrespondenceProof.lean in correspondence"),
        "{corr_err}"
    );
    assert!(!corr_checker.execution_began());

    // Empty `correspondence/` directory also fails umbrella check.
    fs::remove_dir_all(base.join("correspondence/Anneal")).unwrap();
    let empty_err = run_pass2_closure(&mut corr_checker, &vendor_dir, &[]);
    assert_eq!((empty_err.code, empty_err.phase.as_str()), (1, "snapshot"));
    assert!(
        empty_err.message.contains("missing Anneal/MirCorrespondenceProof.lean in correspondence"),
        "{empty_err}"
    );

    // Wrong namespace prefix inside `correspondence/` fails unmappable check.
    write_file(&base.join("correspondence/Trusted/WrongRoot.lean"), "-- bad\n");
    let wrong_ns = run_pass2_closure(&mut corr_checker, &vendor_dir, &[]);
    assert_eq!((wrong_ns.code, wrong_ns.phase.as_str()), (1, "snapshot"));
    assert!(
        wrong_ns.message.contains("unmappable Lean source: Trusted/WrongRoot.lean"),
        "{wrong_ns}"
    );
    assert!(!corr_checker.execution_began());
}

#[test]
fn correspondence_forbids_non_lean_files_and_compiled_artifacts() {
    for (rel_path, needle) in [
        ("trusted/correspondence/foundation-lock.json", "unexpected non-Lean file in source tree"),
        ("correspondence/bundle-manifest.json", "unexpected non-Lean file in source tree"),
        ("trusted/correspondence/Trusted/Mod.olean", "compiled artifact in source root"),
        ("trusted/correspondence/Trusted/Mod.olean.server", "compiled artifact in source root"),
        ("correspondence/Anneal/Mod.ir.sig", "compiled artifact in source root"),
        ("correspondence/Anneal/Mod.ilean", "compiled artifact in source root"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(dir.path()).unwrap();
        let vendor_dir = base.join("vendor/lean-miri");
        fs::create_dir_all(&vendor_dir).unwrap();
        write_valid_pass2_trees(&base);
        write_file(&base.join(rel_path), "payload\n");

        let mut checker = new_isolated_checker(&base);
        let err = run_pass2_closure(&mut checker, &vendor_dir, &[]);
        assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{rel_path}: {err}");
        assert!(err.message.contains(needle), "{rel_path}: {err}");
        assert!(!checker.execution_began());
    }
}

#[test]
fn correspondence_rejects_vendor_closure_module_collisions_before_preflight() {
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let vendor_dir = base.join("vendor/lean-miri");
    fs::create_dir_all(&vendor_dir).unwrap();
    write_valid_pass2_trees(&base);
    write_file(&base.join("trusted/correspondence/Trusted/SubMod.lean"), "-- sub\n");

    for colliding in ["Trusted.Correspondence", "Anneal.MirCorrespondenceProof", "Trusted.SubMod"] {
        let mut checker = new_isolated_checker(&base);
        let entries = [dummy_closure_entry("Miri.Safe"), dummy_closure_entry(colliding)];
        let err = run_pass2_closure(&mut checker, &vendor_dir, &entries);
        assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{colliding}: {err}");
        assert!(
            err.message.contains(&format!("overlapping module role for {colliding}")),
            "{colliding}: {err}"
        );
        assert!(!checker.execution_began());
    }

    // Disjoint vendor entry passes snapshot/collision gates and reaches tool
    // admission (`code == 2`, `phase == "admission"`) on `/nonexistent/lean`.
    let mut checker = new_isolated_checker(&base);
    let non_colliding = [dummy_closure_entry("Miri.Execution")];
    let adm_err = run_pass2_closure(&mut checker, &vendor_dir, &non_colliding);
    assert_eq!((adm_err.code, adm_err.phase.as_str()), (2, "admission"), "{adm_err}");
    assert!(!checker.execution_began());
}

#[test]
fn checker_run_enforces_miri_cache_cargo_boundary_snapshot_admission_order() {
    // 1. In-checkout `miri_cache_dir` fails in `"miri-pin"` before Cargo or
    //    `trusted/lean` checks even when Cargo manifests are invalid.
    {
        let dir = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(dir.path()).unwrap();
        write_file(&base.join("Cargo.toml"), "[package]\nname = \"broken\"\n");
        let mut checker = new_isolated_checker(&base);
        checker.set_miri_cache_dir(Some(base.join("cache")));
        let err = checker.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "miri-pin"), "{err}");
        assert!(!checker.execution_began());
    }

    // 2. Cargo surface without `trusted/root-manifest.sha256` fails in
    //    `"cargo-boundary"` before `trusted/lean` is scanned.
    {
        let dir = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(dir.path()).unwrap();
        write_file(&base.join("Cargo.toml"), "[workspace]\n");
        write_file(&base.join("trusted/rustc-capture/Cargo.toml"), "[package]\n");
        let mut checker = new_isolated_checker(&base);
        let err = checker.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "cargo-boundary"), "{err}");
        assert!(!checker.execution_began());
    }

    // 3. Lean-only checkout (`set_require_mir_wp(false)`, no Cargo surface):
    //    missing `trusted/lean` fails in `"snapshot"` (`require_correspondence`
    //    does not bypass Pass 1 snapshot).
    {
        let dir = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(dir.path()).unwrap();
        let mut checker = new_isolated_checker(&base);
        checker.set_require_mir_wp(false);
        checker.set_require_correspondence(true);
        let err = checker.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{err}");
        assert!(!checker.execution_began());
    }

    // 4. Valid `trusted/lean/Trusted.lean` reaches `tool_admission()` cleanly
    //    after staging `"Trusted"`, failing closed in `"tool-snapshot"`.
    {
        let dir = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(dir.path()).unwrap();
        write_file(&base.join("trusted/lean/Trusted.lean"), "-- pass1 umbrella\n");
        let mut checker = new_isolated_checker(&base);
        checker.set_require_mir_wp(false);
        checker.set_require_correspondence(true);
        let err = checker.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "tool-snapshot"), "{err}");
        assert!(err.message.contains("TrustedBoundary.lean"), "{err}");
        assert!(checker.modules().contains_key("Trusted"));
        assert!(!checker.execution_began());
    }
}
