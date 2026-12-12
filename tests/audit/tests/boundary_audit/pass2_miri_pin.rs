// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The pinned `lean-miri` upstream and source lock, vendor constant
//! namespaces, and kernel checking of vendored modules.

use super::*;

/// Verifies that `verify_upstream_pin` and `Checker::run()` enforce
/// `vendor/lean-miri/UPSTREAM_PIN.json` and reject whole-directory deletion,
/// missing manifests, modified or unlisted `.lean` files, symlinks,
/// unauthorized `patched_files`, and invalid `execution_machine_closure`
/// entries with policy exit code `1`.
#[test]
fn verifies_upstream_pin_and_rejects_tampering() {
    let checkout = repo_root();
    let pin = anneal_audit::verify_upstream_pin(&checkout.join("vendor/lean-miri")).unwrap();
    assert_eq!(pin.schema_version, 2);
    assert_eq!(pin.vendor_tree.file_count, 608);
    assert_eq!(pin.patched_files.len(), 13);
    assert_eq!(pin.execution_machine_closure.len(), 160);

    // 1. Deleting `vendor/` in a repository checkout fails `Checker::run()`
    // with policy exit code `1` (`miri-pin`).
    let mut fix_missing_dir = TempFixture::new(None);
    copy_cargo_workspace(&fix_missing_dir.root);
    let err_no_vendor =
        fix_missing_dir.check_expected(Some(1), Some("miri-pin"), Some(false)).unwrap_err();
    assert!(
        err_no_vendor.message.contains("expected regular vendor directory"),
        "unexpected error: {err_no_vendor}"
    );

    // Prepare a mutable copy of `vendor/lean-miri` for tampering tests.
    let tmp = tempfile::tempdir().unwrap();
    let vendor_copy = tmp.path().join("vendor/lean-miri");
    copy_dir_all(&checkout.join("vendor/lean-miri"), &vendor_copy).unwrap();
    let pin = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap();

    // 2. Modified `.lean` file digest mismatch is rejected.
    let target_lean = vendor_copy.join("Miri.lean");
    let orig_lean = fs::read(&target_lean).unwrap();
    fs::write(&target_lean, b"-- tampered\n").unwrap();
    let err_tamper = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
    assert_eq!(err_tamper.code, 1);
    assert!(
        err_tamper.message.contains("vendor file SHA-256 mismatch for Miri.lean"),
        "unexpected error: {err_tamper}"
    );
    fs::write(&target_lean, &orig_lean).unwrap();

    // 2b. Patched `.lean` files are verified against `patched_sha256`, never
    // exempted from on-disk digest checking.
    for patched_rel in ["Miri/Interpreter/Call.lean", "Miri/Memory/Allocation.lean"] {
        let patched_lean = vendor_copy.join(patched_rel);
        let orig_patched = fs::read(&patched_lean).unwrap();
        let expected_patched_sha = &pin
            .patched_files
            .iter()
            .find(|p| p.path == patched_rel)
            .unwrap_or_else(|| panic!("{patched_rel} must be listed in patched_files"))
            .patched_sha256;
        fs::write(&patched_lean, b"-- tampered patched file\n").unwrap();
        let err_patched_tamper = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
        assert_eq!(err_patched_tamper.code, 1);
        assert!(
            err_patched_tamper.message.contains(&format!(
                "vendor file SHA-256 mismatch for {patched_rel}: expected {expected_patched_sha}"
            )),
            "unexpected error: {err_patched_tamper}"
        );
        fs::write(&patched_lean, &orig_patched).unwrap();
    }

    // 3. Unlisted `.lean` file is rejected.
    let rogue_lean = vendor_copy.join("Miri/Rogue.lean");
    fs::write(&rogue_lean, b"def x := 1\n").unwrap();
    let err_unlisted = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
    assert_eq!(err_unlisted.code, 1);
    assert!(
        err_unlisted.message.contains("unlisted Lean file in vendor/lean-miri: Miri/Rogue.lean"),
        "unexpected error: {err_unlisted}"
    );
    fs::remove_file(&rogue_lean).unwrap();

    // 3b. Unlisted non-`.lean` file (e.g. a pre-compiled `.olean`) is rejected.
    let rogue_olean = vendor_copy.join("Miri/Rogue.olean");
    fs::write(&rogue_olean, b"fake-olean-bytes").unwrap();
    let err_rogue_olean = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
    assert_eq!(err_rogue_olean.code, 1);
    assert!(
        err_rogue_olean.message.contains("unlisted file in vendor/lean-miri: Miri/Rogue.olean"),
        "unexpected error: {err_rogue_olean}"
    );
    fs::remove_file(&rogue_olean).unwrap();

    // 3c. Deleted pinned `.lean` file is rejected.
    fs::remove_file(&target_lean).unwrap();
    let err_deleted_lean = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
    assert_eq!(err_deleted_lean.code, 1);
    assert!(
        err_deleted_lean.message.contains("missing pinned .lean file in vendor/lean-miri"),
        "unexpected error: {err_deleted_lean}"
    );
    fs::write(&target_lean, &orig_lean).unwrap();

    // 3d. Deleted pinned auxiliary file is rejected.
    let target_aux = vendor_copy.join("LICENSE-MIT");
    let orig_aux = fs::read(&target_aux).unwrap();
    fs::remove_file(&target_aux).unwrap();
    let err_deleted_aux = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
    assert_eq!(err_deleted_aux.code, 1);
    assert!(
        err_deleted_aux.message.contains("missing pinned auxiliary file in vendor/lean-miri"),
        "unexpected error: {err_deleted_aux}"
    );
    fs::write(&target_aux, &orig_aux).unwrap();

    // 4. Symlink inside `vendor/lean-miri` is rejected.
    #[cfg(unix)]
    {
        let link_path = vendor_copy.join("Miri/Symlink.lean");
        std::os::unix::fs::symlink(&target_lean, &link_path).unwrap();
        let err_symlink = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
        assert_eq!(err_symlink.code, 1);
        assert!(
            err_symlink.message.contains("symlink forbidden in vendor/lean-miri"),
            "unexpected error: {err_symlink}"
        );
        fs::remove_file(&link_path).unwrap();
    }

    // 5. Modifying `UPSTREAM_PIN.json` without updating
    // `LOCKED_UPSTREAM_PIN_SHA256` is rejected before JSON parsing (both for
    // structured edits and malformed JSON). Structural pin-bytes checks
    // (`patched_files`, `vendor_tree`, `execution_machine_closure`) are
    // covered directly via `verify_upstream_pin_bytes` in `miri_pin.rs`.
    let pin_path = vendor_copy.join("UPSTREAM_PIN.json");
    let orig_pin_bytes = fs::read(&pin_path).unwrap();
    let mut pin_notes_json: Json = serde_json::from_slice(&orig_pin_bytes).unwrap();
    pin_notes_json["notes"].as_array_mut().unwrap().push(json!("extra note"));
    fs::write(&pin_path, serde_json::to_vec(&pin_notes_json).unwrap()).unwrap();
    let err_pin_sha = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
    assert_eq!(err_pin_sha.code, 1);
    assert!(
        err_pin_sha.message.contains("UPSTREAM_PIN.json SHA-256 differs from locked digest"),
        "unexpected error: {err_pin_sha}"
    );

    fs::write(&pin_path, b"{not valid json").unwrap();
    let err_bad_json_sha = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
    assert_eq!(err_bad_json_sha.code, 1);
    assert!(
        err_bad_json_sha.message.contains("UPSTREAM_PIN.json SHA-256 differs from locked digest"),
        "unexpected error: {err_bad_json_sha}"
    );

    // 6. Missing `UPSTREAM_PIN.json` is rejected with policy exit code `1`.
    fs::remove_file(&pin_path).unwrap();
    let err_missing_pin = anneal_audit::verify_upstream_pin(&vendor_copy).unwrap_err();
    assert_eq!(err_missing_pin.code, 1);
    assert!(
        err_missing_pin.message.contains("missing UPSTREAM_PIN.json"),
        "unexpected error: {err_missing_pin}"
    );
}

#[path = "pass2_miri_pin/source_lock.rs"]
mod source_lock;
#[path = "pass2_miri_pin/vendor_namespaces.rs"]
mod vendor_namespaces;

// Proves `expected_source_digests`, `ensure_miri_cache_outside_checkout` edges,
// `verify_upstream_pin` socket/perm guards, and uncovered `source-lock` edges.
#[test]
fn verifies_digests_cache_containment_and_remaining_pin_edges() {
    use anneal_audit::*;
    use serde_json::{Value, json};

    let vendor_src = repo_root().join("vendor/lean-miri");
    let pin = verify_upstream_pin(&vendor_src).unwrap();
    let digests = pin.expected_source_digests();
    assert_eq!(digests.len(), pin.vendor_tree.file_count);
    let pf = pin.patched_files.iter().find(|p| p.path == "Miri/Interpreter/Call.lean").unwrap();
    assert_ne!(pf.patched_sha256, pf.upstream_sha256);
    assert_eq!(digests.get(&pf.path), Some(&pf.patched_sha256));
    let unpatched = pin.vendor_tree.files.iter().find(|f| f.patched_sha256.is_none()).unwrap();
    assert_eq!(digests.get(&unpatched.path), Some(&unpatched.sha256));

    let tmp = tempfile::tempdir().unwrap();
    let out = fs::canonicalize(tmp.path()).unwrap();
    let e = ensure_miri_cache_outside_checkout(&out.join("missing"), &out).unwrap_err();
    assert!(e.code == 2 && e.message.contains("cannot canonicalize checkout"), "{e}");

    let repo = out.join("repo");
    fs::create_dir_all(repo.join("sub")).unwrap();
    fs::write(repo.join("reg"), b"x").unwrap();
    ensure_miri_cache_outside_checkout(&repo, Path::new("rel-outside-cache")).unwrap();
    for bad in [repo.join("no-such/sub"), repo.join("reg/sub")] {
        let e = ensure_miri_cache_outside_checkout(&repo, &bad).unwrap_err();
        assert!(e.code == 1 && e.message.contains("must reside outside"), "{}: {e}", bad.display());
    }
    let empty_vendor = out.join("ev/vendor");
    fs::create_dir_all(&empty_vendor).unwrap();
    let e = verify_upstream_pin(&empty_vendor.join("lean-miri")).unwrap_err();
    assert!(e.code == 1 && e.message.contains("expected regular vendor/lean-miri"), "{e}");

    #[cfg(unix)]
    {
        use std::os::unix::{
            fs::{PermissionsExt as _, symlink},
            net::UnixListener,
        };
        let repo_link = out.join("repo-link");
        symlink(&repo, &repo_link).unwrap();
        for (co, cd) in [(&repo_link, repo.join("in")), (&repo, repo_link.join("sub"))] {
            let e = ensure_miri_cache_outside_checkout(co, &cd).unwrap_err();
            assert!(e.code == 1 && e.message.contains("must reside outside"), "{e}");
        }
        symlink(&empty_vendor, repo.join("in-link")).unwrap();
        symlink(repo.join("in-link"), out.join("esc")).unwrap();
        let e = ensure_miri_cache_outside_checkout(&repo, &out.join("esc/sub")).unwrap_err();
        assert!(e.code == 1 && e.message.contains("must not traverse a symlink inside"), "{e}");
        let (sib_repo, sib_nest) = (out.join("sib/repo"), out.join("sib/nested"));
        fs::create_dir_all(sib_repo.join("inner")).unwrap();
        fs::create_dir_all(&sib_nest).unwrap();
        symlink("../repo/inner", sib_nest.join("rel-in")).unwrap();
        let e =
            ensure_miri_cache_outside_checkout(&sib_repo, &sib_nest.join("rel-in")).unwrap_err();
        assert!(e.code == 1 && e.message.contains("must reside outside"), "{e}");

        let vc = out.join("vendor/lean-miri");
        copy_dir_all(&vendor_src, &vc).unwrap();
        let _listener = UnixListener::bind(vc.join("sock.lean")).unwrap();
        let e = verify_upstream_pin(&vc).unwrap_err();
        assert!(e.code == 1 && e.message.contains("non-regular file in vendor/lean-miri"), "{e}");
        fs::remove_file(vc.join("sock.lean")).unwrap();
        let pp = vc.join("UPSTREAM_PIN.json");
        let mode = fs::metadata(&pp).unwrap().permissions();
        fs::set_permissions(&pp, fs::Permissions::from_mode(0o000)).unwrap();
        if fs::read(&pp).is_err() {
            let e = verify_upstream_pin(&vc).unwrap_err();
            assert!(e.code == 2 && e.message.contains("cannot read UPSTREAM_PIN.json"), "{e}");
        }
        fs::set_permissions(&pp, mode).unwrap();
    }

    let sl = fs::read(vendor_src.join("upstream/source-lock.json")).unwrap();
    let mut lock: Value = serde_json::from_slice(&sl).unwrap();
    lock["files"][0]["component"] = json!("rustc_1");
    verify_source_lock_bytes(&serde_json::to_vec(&lock).unwrap()).unwrap();
    lock["files"][0]["path"] = json!("upstream/a ");
    let e = verify_source_lock_bytes(&serde_json::to_vec(&lock).unwrap()).unwrap_err();
    assert!(e.code == 1 && e.message.contains("invalid `files` path"), "{e}");
}
