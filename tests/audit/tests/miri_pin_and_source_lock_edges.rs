// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust edge tests for `miri_pin`: `UpstreamPin::expected_source_digests`,
//! locked constants, `verify_upstream_pin` container/type guards,
//! `verify_source_lock_bytes` untested branches, and
//! `ensure_miri_cache_outside_checkout` relative-path and symlink-hop limits.

#![forbid(unsafe_code)]

#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::{
    collections::BTreeSet,
    env,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_audit::{
    Json, LOCKED_MIRI_COMMIT, LOCKED_PATCHED_MIRI_FILES, LOCKED_UPSTREAM_PIN_SHA256, TOOLCHAIN,
    ensure_miri_cache_outside_checkout, sha256_file, verify_source_lock_bytes, verify_upstream_pin,
};
use serde_json::json;

const REL_SUBPROC_ENV: &str = "ANNEAL_TEST_MIRI_REL_CHILD";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().to_path_buf()
}

fn copy_dir_all(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let ty = entry.file_type().unwrap();
        if ty.is_dir() {
            copy_dir_all(&entry.path(), &dst.join(entry.file_name()));
        } else {
            fs::copy(entry.path(), dst.join(entry.file_name())).unwrap();
        }
    }
}

fn assert_miri_err(
    res: Result<impl std::fmt::Debug, anneal_audit::Failure>,
    code: i32,
    needle: &str,
    label: &str,
) {
    let err = res.unwrap_err();
    assert_eq!(err.code, code, "{label}: {err}");
    assert_eq!(err.phase, "miri-pin", "{label}: {err}");
    assert!(err.message.contains(needle), "{label}: expected {needle:?} in {err}");
}

#[test]
fn expected_source_digests_and_locked_constants_match_live_vendor_tree() {
    let vendor_root = repo_root().join("vendor/lean-miri");
    let pin = verify_upstream_pin(&vendor_root).unwrap();

    assert_eq!(pin.commit, LOCKED_MIRI_COMMIT);
    assert_eq!(
        sha256_file(&vendor_root.join("UPSTREAM_PIN.json"), "test").unwrap(),
        LOCKED_UPSTREAM_PIN_SHA256
    );
    assert_eq!(pin.build_lean_toolchain, TOOLCHAIN);

    let locked_patched: BTreeSet<&str> = LOCKED_PATCHED_MIRI_FILES.iter().copied().collect();
    let pin_patched: BTreeSet<&str> = pin.patched_files.iter().map(|p| p.path.as_str()).collect();
    assert_eq!(locked_patched.len(), 13);
    assert_eq!(pin_patched, locked_patched);

    let digests = pin.expected_source_digests();
    assert_eq!(digests.len(), pin.vendor_tree.file_count);
    assert_eq!(digests.len(), 608);

    for pf in &pin.patched_files {
        assert_ne!(pf.patched_sha256, pf.upstream_sha256, "{}", pf.path);
        assert_eq!(digests.get(&pf.path), Some(&pf.patched_sha256), "{}", pf.path);
    }

    let miri_entry = pin
        .vendor_tree
        .files
        .iter()
        .find(|e| e.path == "Miri.lean")
        .expect("Miri.lean must be in vendor_tree");
    assert!(miri_entry.patched_sha256.is_none());
    assert_eq!(digests.get("Miri.lean"), Some(&miri_entry.sha256));

    for (rel, expected_sha) in &digests {
        let actual_sha = sha256_file(&vendor_root.join(rel), "test").unwrap();
        assert_eq!(&actual_sha, expected_sha, "digest mismatch for {rel}");
    }
}

#[test]
fn verify_upstream_pin_container_and_type_checks() {
    let live_vendor = repo_root().join("vendor/lean-miri");

    // Trailing slash on a regular `vendor/lean-miri/` directory succeeds.
    let mut with_slash = OsString::from(live_vendor.as_os_str());
    with_slash.push("/");
    verify_upstream_pin(Path::new(&with_slash)).unwrap();

    let tmp = tempfile::tempdir().unwrap();
    let vendor_copy = tmp.path().join("vendor/lean-miri");
    copy_dir_all(&live_vendor, &vendor_copy);
    verify_upstream_pin(&vendor_copy).unwrap();

    // Missing and regular-file `vendor_root` fail with code 1.
    assert_miri_err(
        verify_upstream_pin(&tmp.path().join("vendor/missing")),
        1,
        "expected regular vendor/lean-miri directory",
        "missing vendor_root",
    );
    let file_vendor = tmp.path().join("vendor-file");
    fs::write(&file_vendor, b"not-a-dir").unwrap();
    assert_miri_err(
        verify_upstream_pin(&file_vendor),
        1,
        "expected regular vendor/lean-miri directory",
        "regular file vendor_root",
    );

    #[cfg(unix)]
    {
        // Symlinked `vendor_root` fails in bare, trailing `/`, and `/.` forms.
        let sym_vendor_root = tmp.path().join("sym-lean-miri");
        symlink(&vendor_copy, &sym_vendor_root).unwrap();
        for suffix in ["", "/", "/."] {
            let mut raw = OsString::from(sym_vendor_root.as_os_str());
            raw.push(suffix);
            assert_miri_err(
                verify_upstream_pin(Path::new(&raw)),
                1,
                "expected regular vendor/lean-miri directory",
                &format!("symlinked vendor_root ({suffix:?})"),
            );
        }

        // Symlinked `vendor/` parent directory fails.
        let sym_parent_holder = tmp.path().join("sym-parent-case");
        fs::create_dir(&sym_parent_holder).unwrap();
        let sym_vendor_parent = sym_parent_holder.join("vendor");
        symlink(tmp.path().join("vendor"), &sym_vendor_parent).unwrap();
        assert_miri_err(
            verify_upstream_pin(&sym_vendor_parent.join("lean-miri")),
            1,
            "expected regular vendor directory",
            "symlinked vendor/ parent",
        );

        // `UPSTREAM_PIN.json` as symlink fails.
        let pin_path = vendor_copy.join("UPSTREAM_PIN.json");
        let saved_pin = tmp.path().join("saved-UPSTREAM_PIN.json");
        fs::rename(&pin_path, &saved_pin).unwrap();
        symlink(&saved_pin, &pin_path).unwrap();
        assert_miri_err(
            verify_upstream_pin(&vendor_copy),
            1,
            "expected regular file for UPSTREAM_PIN.json",
            "symlinked UPSTREAM_PIN.json",
        );
        fs::remove_file(&pin_path).unwrap();
        fs::rename(&saved_pin, &pin_path).unwrap();
    }

    // `UPSTREAM_PIN.json` as directory fails.
    let pin_path = vendor_copy.join("UPSTREAM_PIN.json");
    let orig_pin_bytes = fs::read(&pin_path).unwrap();
    fs::remove_file(&pin_path).unwrap();
    fs::create_dir(&pin_path).unwrap();
    assert_miri_err(
        verify_upstream_pin(&vendor_copy),
        1,
        "expected regular file for UPSTREAM_PIN.json",
        "directory UPSTREAM_PIN.json",
    );
    fs::remove_dir(&pin_path).unwrap();
    fs::write(&pin_path, &orig_pin_bytes).unwrap();
    verify_upstream_pin(&vendor_copy).unwrap();

    // Non-regular file (`mkfifo`) inside `vendor/lean-miri/` fails with code 1.
    #[cfg(unix)]
    {
        let fifo = vendor_copy.join("Miri/probe.fifo");
        let status = Command::new("mkfifo").arg(&fifo).status().unwrap();
        assert!(status.success(), "mkfifo failed: {status}");
        assert_miri_err(
            verify_upstream_pin(&vendor_copy),
            1,
            "non-regular file in vendor/lean-miri",
            "fifo in vendor/lean-miri",
        );
    }
}

#[test]
fn verify_source_lock_bytes_remaining_branches() {
    let lock_bytes =
        fs::read(repo_root().join("vendor/lean-miri/upstream/source-lock.json")).unwrap();
    let base: Json = serde_json::from_slice(&lock_bytes).unwrap();
    verify_source_lock_bytes(&lock_bytes).unwrap();

    let check_err = |mutated: &Json, needle: &str, label: &str| {
        let bytes = serde_json::to_vec(mutated).unwrap();
        assert_miri_err(verify_source_lock_bytes(&bytes), 1, needle, label);
    };

    // 1. Empty `supporting_files`.
    let mut empty_sup = base.clone();
    empty_sup["supporting_files"] = json!([]);
    check_err(
        &empty_sup,
        "upstream/source-lock.json `supporting_files` must not be empty",
        "empty supporting_files",
    );

    // 2. Intra-section duplicate path in `files`.
    let mut dup_files = base.clone();
    let first_file = dup_files["files"][0].clone();
    dup_files["files"].as_array_mut().unwrap().push(first_file);
    check_err(&dup_files, "duplicate `files` path", "duplicate files path");

    // 3. `is_valid_source_component` in `files`: `"rustc_abi_2"` accepted vs
    // `"rustc_"`, `"rustc_A"`, `"rustc-abi"` rejected.
    let mut valid_comp = base.clone();
    valid_comp["files"][0]["component"] = json!("rustc_abi_2");
    verify_source_lock_bytes(&serde_json::to_vec(&valid_comp).unwrap()).unwrap();

    for bad_comp in ["rustc_", "rustc_A", "rustc-abi"] {
        let mut bad = base.clone();
        bad["files"][0]["component"] = json!(bad_comp);
        check_err(&bad, "invalid `files` component name", bad_comp);
    }

    // 4. Invalid `files` path (`../escape`, `a//b`) and `sha256` (`not-hex`).
    for bad_path in ["../escape", "a//b"] {
        let mut bad = base.clone();
        bad["files"][0]["path"] = json!(bad_path);
        check_err(&bad, "invalid `files` path", bad_path);
    }
    let mut bad_sha = base.clone();
    bad_sha["files"][0]["sha256"] = json!("not-hex");
    check_err(&bad_sha, "invalid `files` sha256", "bad files sha256");

    // 5. Unknown field in `rustc_upstream_resolution_file`.
    let mut unknown_res = base.clone();
    unknown_res["external_dependencies"]["rustc_upstream_resolution_file"]["extra"] = json!(true);
    check_err(
        &unknown_res,
        "malformed upstream/source-lock.json",
        "unknown field in rustc_upstream_resolution_file",
    );

    // 6. `SourceLockCargoPackage` with unset `default_features`/`optional`.
    let mut optional_none = base.clone();
    optional_none["external_dependencies"]["cargo_packages"][0]
        .as_object_mut()
        .unwrap()
        .remove("default_features");
    optional_none["external_dependencies"]["cargo_packages"][0]
        .as_object_mut()
        .unwrap()
        .remove("optional");
    let parsed_none =
        verify_source_lock_bytes(&serde_json::to_vec(&optional_none).unwrap()).unwrap();
    assert_eq!(parsed_none.external_dependencies.cargo_packages[0].default_features, None);
    assert_eq!(parsed_none.external_dependencies.cargo_packages[0].optional, None);

    // 7. `SourceLockPins` (`aes`, `miri`, `rustc_apfloat`) field guards.
    for pin_name in ["aes", "miri", "rustc_apfloat"] {
        for (field, val) in [
            ("archive_path", json!("../bad")),
            ("archive_sha256", json!("bad")),
            ("tree", json!("not-oid")),
            ("extracted_root", json!("../bad")),
        ] {
            let mut bad_pin = base.clone();
            bad_pin["pins"][pin_name][field] = val;
            check_err(
                &bad_pin,
                &format!("invalid `{pin_name}` pin record"),
                &format!("{pin_name}.{field}"),
            );
        }
    }
}

#[test]
fn ensure_miri_cache_outside_checkout_edges() {
    if env::var_os(REL_SUBPROC_ENV).is_some() {
        ensure_miri_cache_outside_checkout(Path::new("repo"), Path::new("outside-cache")).unwrap();
        assert_miri_err(
            ensure_miri_cache_outside_checkout(Path::new("repo"), Path::new("repo/cache")),
            1,
            "Miri .olean cache directory must reside outside the repository checkout",
            "relative cache inside relative checkout",
        );
        return;
    }

    let tmp = tempfile::tempdir().unwrap();

    // 1. Non-existent checkout fails with operational code 2.
    assert_miri_err(
        ensure_miri_cache_outside_checkout(
            &tmp.path().join("no-such-checkout"),
            &tmp.path().join("cache"),
        ),
        2,
        "cannot canonicalize checkout",
        "nonexistent checkout",
    );

    // 2. Relative checkout + relative cache_dir (inside vs outside) in isolated
    // child cwd.
    let rel_work = tmp.path().join("rel-work");
    fs::create_dir_all(rel_work.join("repo")).unwrap();
    let exe = env::current_exe().unwrap();
    let rel_out = Command::new(&exe)
        .env_clear()
        .env(REL_SUBPROC_ENV, "1")
        .current_dir(&rel_work)
        .args(["--exact", "ensure_miri_cache_outside_checkout_edges", "--nocapture"])
        .output()
        .unwrap();
    assert!(
        rel_out.status.success(),
        "relative cwd child failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&rel_out.stdout),
        String::from_utf8_lossy(&rel_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&rel_out.stdout).contains("test result: ok. 1 passed"),
        "expected child stdout to report 1 passed test: {}",
        String::from_utf8_lossy(&rel_out.stdout)
    );

    // 3. `MAX_SYMLINK_HOPS = 40` boundary: 40-hop chain succeeds, 41-hop fails.
    #[cfg(unix)]
    {
        let base = fs::canonicalize(tmp.path()).unwrap();
        let checkout = base.join("checkout");
        let outside = base.join("outside");
        let real_target = outside.join("real-target");
        fs::create_dir_all(&checkout).unwrap();
        fs::create_dir_all(&real_target).unwrap();

        let make_chain = |prefix: &str, hops: usize| -> PathBuf {
            let mut prev = real_target.clone();
            for i in 1..=hops {
                let link = outside.join(format!("{prefix}-{i}"));
                symlink(&prev, &link).unwrap();
                prev = link;
            }
            prev
        };

        let chain_40 = make_chain("hop40", 40);
        ensure_miri_cache_outside_checkout(&checkout, &chain_40).unwrap();

        let chain_41 = make_chain("hop41", 41);
        assert_miri_err(
            ensure_miri_cache_outside_checkout(&checkout, &chain_41),
            1,
            "symlink loop",
            "41-hop symlink chain",
        );
    }
}
