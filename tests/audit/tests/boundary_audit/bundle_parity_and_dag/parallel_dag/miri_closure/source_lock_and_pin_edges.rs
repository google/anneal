// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Pure-Rust edge tests for `expected_source_digests`, Miri cache containment,
// `verify_upstream_pin`, and `verify_source_lock_bytes`.

use super::*;

#[test]
fn expected_source_digests_distinguishes_patched_and_unpatched_entries() {
    let pin = anneal_audit::verify_upstream_pin(&repo_root().join("vendor/lean-miri")).unwrap();
    let digests = pin.expected_source_digests();
    assert_eq!(digests.len(), pin.vendor_tree.file_count);
    assert_eq!(pin.patched_files.len(), anneal_audit::LOCKED_PATCHED_MIRI_FILES.len());

    let mut patched_paths = BTreeSet::new();
    for pf in &pin.patched_files {
        assert_ne!(pf.patched_sha256, pf.upstream_sha256);
        assert_eq!(digests.get(&pf.path), Some(&pf.patched_sha256));
        assert!(patched_paths.insert(pf.path.as_str()));
    }
    let mut unpatched_checked = 0usize;
    for entry in &pin.vendor_tree.files {
        if !patched_paths.contains(entry.path.as_str()) {
            assert!(entry.patched_sha256.is_none());
            assert_eq!(digests.get(&entry.path), Some(&entry.sha256));
            unpatched_checked += 1;
        }
    }
    assert_eq!(unpatched_checked + patched_paths.len(), pin.vendor_tree.file_count);
}

fn assert_outside_err(
    checkout: &Path,
    cache_dir: &Path,
    expected_code: i32,
    needle: &str,
    label: &str,
) {
    let err = ensure_miri_cache_outside_checkout(checkout, cache_dir).unwrap_err();
    assert_eq!(err.code, expected_code, "{label}: {err}");
    assert_eq!(err.phase, "miri-pin", "{label}: {err}");
    assert!(err.message.contains(needle), "{label}: expected {needle:?} in {err}");
}

#[test]
fn miri_cache_containment_handles_lexical_only_excess_parent_notdir_and_perms() {
    let tmp = tempfile::Builder::new().prefix("anneal-pin-edges-").tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let repo = base.join("repo");
    let ok_out = base.join("ok-cache");
    fs::create_dir_all(repo.join("sub")).unwrap();
    fs::create_dir_all(&ok_out).unwrap();

    // Missing checkout fails operationally (`code == 2`), not as policy.
    assert_outside_err(
        &base.join("missing-checkout"),
        &ok_out,
        2,
        "cannot canonicalize checkout",
        "missing_checkout",
    );

    // Non-existent intermediate segment followed by `..` must keep walking
    // instead of stopping early on `NotFound`.
    ensure_miri_cache_outside_checkout(&repo, &repo.join("ghost/../../ok-cache")).unwrap();

    // `ENOTDIR` (`NotADirectory`) beneath a regular file must neither abort
    // outside paths nor misclassify inside paths as operational failures.
    let out_reg = base.join("out-reg-file");
    let in_reg = repo.join("in-reg-file");
    fs::write(&out_reg, b"file").unwrap();
    fs::write(&in_reg, b"file").unwrap();
    ensure_miri_cache_outside_checkout(&repo, &out_reg.join("sub")).unwrap();
    assert_outside_err(
        &repo,
        &in_reg.join("sub"),
        1,
        "must reside outside the repository checkout",
        "inside_enotdir",
    );

    #[cfg(unix)]
    check_unix_cache_containment_edges(&base, &repo);
}

#[cfg(unix)]
fn check_unix_cache_containment_edges(base: &Path, repo: &Path) {
    use std::os::unix::fs::PermissionsExt as _;

    struct ModeGuard<'a>(&'a Path);
    impl Drop for ModeGuard<'_> {
        fn drop(&mut self) {
            let _ = fs::set_permissions(self.0, fs::Permissions::from_mode(0o755));
        }
    }

    let out = base.join("outside");
    let deep = out.join("deep/two");
    fs::create_dir_all(&deep).unwrap();
    let deep_link = base.join("deep-link");
    symlink(&deep, &deep_link).unwrap();

    // Lexical containment catches `base/deep-link/../repo/sub` even though
    // symlink resolution lands outside `repo`, including after excess `/..`.
    let lex_in = deep_link.join("../repo/sub");
    assert_outside_err(repo, &lex_in, 1, "must reside outside", "lexical_only");
    let lex_no_root = lex_in.strip_prefix("/").unwrap();
    let excess_lex = PathBuf::from(format!("{}/{}", "/..".repeat(20), lex_no_root.display()));
    assert_outside_err(repo, &excess_lex, 1, "must reside outside", "excess_lex");

    // Excess leading `/..` in a symlink target must clamp at `/` too.
    let repo_sub = repo.join("sub");
    let repo_no_root = repo_sub.strip_prefix("/").unwrap();
    let root_dotdot = out.join("root-dotdot");
    symlink(format!("{}/{}", "/..".repeat(20), repo_no_root.display()), &root_dotdot).unwrap();
    assert_outside_err(repo, &root_dotdot, 1, "must reside outside", "resolved_excess_dotdot");
    let ok_no_root = out.join("ok-target").strip_prefix("/").unwrap().to_path_buf();
    ensure_miri_cache_outside_checkout(
        repo,
        &PathBuf::from(format!("{}/{}", "/..".repeat(20), ok_no_root.display())),
    )
    .unwrap();

    // Multi-segment relative symlink targets preserve order and handle
    // leading `./` (`CurDir`) and `NotFound + ..` before symlinks.
    fs::create_dir_all(out.join("a")).unwrap();
    fs::create_dir_all(out.join("c/d")).unwrap();
    fs::create_dir_all(out.join("d")).unwrap();
    symlink(&repo_sub, out.join("a/b")).unwrap();
    symlink(&repo_sub, out.join("d/c")).unwrap();
    let order_in = out.join("order-in");
    let order_ok = out.join("order-ok");
    symlink("a/b", &order_in).unwrap();
    symlink("c/d", &order_ok).unwrap();
    assert_outside_err(repo, &order_in, 1, "must reside outside", "order_in");
    ensure_miri_cache_outside_checkout(repo, &order_ok).unwrap();

    symlink("./a/b", out.join("cur-in")).unwrap();
    symlink("./c/d", out.join("cur-ok")).unwrap();
    assert_outside_err(repo, &out.join("cur-in"), 1, "must reside outside", "cur_in");
    ensure_miri_cache_outside_checkout(repo, &out.join("cur-ok")).unwrap();

    symlink(&repo_sub, out.join("link-to-repo")).unwrap();
    assert_outside_err(
        repo,
        &out.join("ghost/../link-to-repo"),
        1,
        "must reside outside",
        "notfound_then_link",
    );

    // Unsearchable intermediate dir fails operationally unless privileged.
    let locked = out.join("locked");
    fs::create_dir_all(&locked).unwrap();
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).unwrap();
    let _guard = ModeGuard(&locked);
    if matches!(
        fs::symlink_metadata(locked.join("sub")),
        Err(ref e) if e.kind() == std::io::ErrorKind::PermissionDenied
    ) {
        assert_outside_err(repo, &locked.join("sub"), 2, "cannot inspect", "locked_dir");
    }
}

#[test]
fn upstream_pin_and_nosymlink_cache_path_edge_cases() {
    let checkout = repo_root();
    let real_vendor_miri = checkout.join("vendor/lean-miri");
    let tmp = tempfile::Builder::new().prefix("anneal-up-pin-").tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();

    // Existing `vendor/` dir with missing `vendor/lean-miri` is policy `1`.
    let missing_vendor = base.join("missing/vendor");
    fs::create_dir_all(&missing_vendor).unwrap();
    let err_missing =
        anneal_audit::verify_upstream_pin(&missing_vendor.join("lean-miri")).unwrap_err();
    assert_eq!(err_missing.code, 1);
    assert_eq!(err_missing.phase, "miri-pin");
    assert!(err_missing.message.contains("expected regular vendor/lean-miri directory"));

    #[cfg(unix)]
    {
        // Symlinked non-`vendor` parent and symlinked grandparent above a
        // regular `vendor/` dir must both verify, while symlinked
        // `UPSTREAM_PIN.json` must fail closed.
        let grand_real = base.join("grand-real");
        let grand_vendor_miri = grand_real.join("vendor/lean-miri");
        copy_dir_all(&real_vendor_miri, &grand_vendor_miri).unwrap();
        let grand_alias = base.join("grand-alias");
        symlink(&grand_real, &grand_alias).unwrap();
        anneal_audit::verify_upstream_pin(&grand_alias.join("vendor/lean-miri")).unwrap();

        let custom_alias = base.join("custom-alias");
        symlink(grand_real.join("vendor"), &custom_alias).unwrap();
        anneal_audit::verify_upstream_pin(&custom_alias.join("lean-miri")).unwrap();

        let pin_file = grand_vendor_miri.join("UPSTREAM_PIN.json");
        fs::remove_file(&pin_file).unwrap();
        symlink(real_vendor_miri.join("UPSTREAM_PIN.json"), &pin_file).unwrap();
        let err_sym_pin = anneal_audit::verify_upstream_pin(&grand_vendor_miri).unwrap_err();
        assert_eq!(err_sym_pin.code, 1);
        assert_eq!(err_sym_pin.phase, "miri-pin");
        assert!(err_sym_pin.message.contains("expected regular file for UPSTREAM_PIN.json"));
    }

    // Exercise `prepare_nosymlink_cache_path_state` purely in Rust via
    // `Checker::verify_and_stage_miri_entries` with a pre-populated cache.
    let checkout_dir = base.join("fake-checkout");
    let vendor_dir = base.join("fake-vendor");
    let valid_cache = base.join("valid-cache");
    fs::create_dir_all(&checkout_dir).unwrap();
    fs::create_dir_all(vendor_dir.join("Miri")).unwrap();
    fs::create_dir_all(valid_cache.join("Miri")).unwrap();
    let src_bytes = b"prelude\n";
    let src_sha = sha256_bytes(src_bytes);
    let olean_bytes = b"pure-rust-cache-hit";
    let olean_sha = sha256_bytes(olean_bytes);
    let mut expected_sources = BTreeMap::new();
    for tag in ["Tiny0", "Tiny1", "Tiny2", "Tiny3"] {
        let rel = format!("Miri/{tag}.lean");
        fs::write(vendor_dir.join(&rel), src_bytes).unwrap();
        fs::write(valid_cache.join(format!("Miri/{tag}.olean")), olean_bytes).unwrap();
        expected_sources.insert(rel, src_sha.clone());
    }
    let mk_entry = |module: &str, tag: &str| MiriClosureEntry {
        module: module.into(),
        path: format!("Miri/{tag}.lean"),
        olean_sha256: olean_sha.clone(),
        olean_server_sha256: None,
        olean_private_sha256: None,
    };

    let mut chk = Checker::new_with_env(&checkout_dir, Some(&base.join("lean")), []).unwrap();
    let mut stage_with_cache = |cache: PathBuf, entry: MiriClosureEntry| {
        chk.set_miri_cache_dir(Some(cache));
        chk.verify_and_stage_miri_entries(&vendor_dir, &[entry], &expected_sources)
    };
    stage_with_cache(valid_cache.clone(), mk_entry("Miri.Tiny0", "Tiny0")).unwrap();

    // Non-clean relative cache path (`.Miri` -> `/Miri.olean`) fails
    // before touching Lean.
    let err_rel = stage_with_cache(valid_cache.clone(), mk_entry(".Miri", "Tiny1")).unwrap_err();
    assert_eq!(err_rel.code, 1, "{err_rel}");
    assert_eq!(err_rel.phase, "miri-pin");
    assert!(err_rel.message.contains("invalid relative cache path"), "{err_rel}");

    // Trailing `/.` on a regular file or Unix symlink cache root must fail
    // with `policy` (`1`), not operational `ENOTDIR` or symlink dereference.
    let file_cache = base.join("file-cache");
    fs::write(&file_cache, b"not-a-dir").unwrap();
    let err_file_dot =
        stage_with_cache(file_cache.join("."), mk_entry("Miri.Tiny2", "Tiny2")).unwrap_err();
    assert_eq!(err_file_dot.code, 1, "{err_file_dot}");
    assert_eq!(err_file_dot.phase, "miri-pin");
    assert!(err_file_dot.message.contains("cache root must be a regular directory"));

    #[cfg(unix)]
    {
        let sym_cache = base.join("sym-cache");
        symlink(&valid_cache, &sym_cache).unwrap();
        let err_sym_dot =
            stage_with_cache(sym_cache.join("."), mk_entry("Miri.Tiny3", "Tiny3")).unwrap_err();
        assert_eq!(err_sym_dot.code, 1, "{err_sym_dot}");
        assert_eq!(err_sym_dot.phase, "miri-pin");
        assert!(err_sym_dot.message.contains("cache root must be a regular directory"));
    }
}

#[test]
fn source_lock_edge_clauses_and_phase_reporting() {
    let lock_bytes =
        fs::read(repo_root().join("vendor/lean-miri/upstream/source-lock.json")).unwrap();
    let assert_ok = |mutate: fn(&mut Json)| {
        let mut lock: Json = serde_json::from_slice(&lock_bytes).unwrap();
        mutate(&mut lock);
        anneal_audit::verify_source_lock_bytes(&serde_json::to_vec(&lock).unwrap()).unwrap();
    };
    let assert_reject = |needle: &str, mutate: Box<dyn FnOnce(&mut Json)>| {
        let mut lock: Json = serde_json::from_slice(&lock_bytes).unwrap();
        mutate(&mut lock);
        let err = anneal_audit::verify_source_lock_bytes(&serde_json::to_vec(&lock).unwrap())
            .unwrap_err();
        assert_eq!(err.code, 1, "{needle}: {err}");
        assert_eq!(err.phase, "miri-pin", "{needle}: {err}");
        assert!(err.message.contains(needle), "expected {needle:?} in {err}");
    };

    // Valid edge-case admissions not exercised by the pinned fixture itself.
    assert_ok(|v| v["files"][0]["component"] = json!("rustc_abi2"));
    assert_ok(|v| v["files"][0]["component"] = json!("rustc_2"));
    assert_ok(|v| v["external_dependencies"]["cargo_packages"][0]["features"] = json!([]));
    assert_ok(|v| v["acquisition"]["rustc_selected_archive_paths"]["count"] = json!(1));
    assert_ok(|v| {
        let mods = v["coverage_expected_rust_modules"].as_object_mut().unwrap();
        *mods.values_mut().next().unwrap() = json!(1);
    });

    // Empty `supporting_files` and intra-`files` duplicate paths.
    assert_reject(
        "upstream/source-lock.json `supporting_files` must not be empty",
        Box::new(|v| v["supporting_files"] = json!([])),
    );
    assert_reject(
        "duplicate `files` path",
        Box::new(|v| {
            let dup = v["files"][0].clone();
            v["files"].as_array_mut().unwrap().push(dup);
        }),
    );

    // Non-`rustc_` prefixes, separator characters, and trimmed path edges.
    for bad_comp in ["aes_extra", "miri_extra", "rustc_a-b", "rustcfoo"] {
        let comp = bad_comp.to_string();
        assert_reject(
            "invalid `files` component name",
            Box::new(move |v| v["files"][0]["component"] = json!(comp)),
        );
    }
    for padded in [" upstream/a", "upstream/a ", "\tupstream/a"] {
        let p = padded.to_string();
        assert_reject("invalid `files` path", Box::new(move |v| v["files"][0]["path"] = json!(p)));
    }
    assert_reject(
        "invalid `supporting_files` path",
        Box::new(|v| v["supporting_files"][0]["path"] = json!(" upstream/b")),
    );
    assert_reject(
        "invalid `rustc` pin record",
        Box::new(|v| v["pins"]["rustc"]["archive_path"] = json!("upstream/a ")),
    );
    assert_reject(
        "invalid coverage or feature metadata",
        Box::new(|v| v["coverage_roots"][0] = json!(" upstream/root")),
    );
}
