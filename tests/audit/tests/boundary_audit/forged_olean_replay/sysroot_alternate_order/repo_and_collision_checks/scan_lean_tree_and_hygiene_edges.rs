// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

use crate::*;

fn assert_snap_err(root: &Path, prefix: &str, needle: &str) {
    let err = scan_lean_tree(root, prefix).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{prefix}: {err}");
    assert!(err.message.contains(needle), "{prefix} missing {needle:?}: {err}");
}

#[test]
fn scan_lean_tree_rejects_missing_roots_non_regular_files_and_all_artifact_parts() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();

    // Missing root fails closed with `snapshot` code `1`.
    for prefix in ["Trusted", "Anneal", "Custom"] {
        assert_snap_err(&d.join("nonexistent"), prefix, "expected regular source directory");
    }

    // Valid nested `"Trusted"` and `"Anneal"` trees skip empty subdirs.
    let tr = d.join("trusted_ok");
    fs::create_dir_all(tr.join("Trusted/Sub_1")).unwrap();
    fs::create_dir_all(tr.join("Trusted/EmptySub")).unwrap();
    fs::write(tr.join("Trusted.lean"), b"prelude\n").unwrap();
    fs::write(tr.join("Trusted/Sub_1/Item_2.lean"), b"prelude\n").unwrap();
    fs::write(tr.join("lean-toolchain"), b"leanprover/lean4:v4.35.0\n").unwrap();
    fs::write(tr.join("foundation-lock.json"), b"{}\n").unwrap();
    let tr_mods = scan_lean_tree(&tr, "Trusted").unwrap();
    assert_eq!(
        tr_mods.keys().cloned().collect::<Vec<_>>(),
        vec!["Trusted".to_string(), "Trusted.Sub_1.Item_2".to_string()]
    );
    assert_eq!(tr_mods["Trusted.Sub_1.Item_2"], tr.join("Trusted/Sub_1/Item_2.lean"));

    let th = d.join("theory_ok");
    fs::create_dir_all(th.join("Anneal/Domain")).unwrap();
    fs::write(th.join("Anneal/Domain/Mod.lean"), b"prelude\n").unwrap();
    fs::write(th.join("bundle-manifest.json"), b"{}\n").unwrap();
    let th_mods = scan_lean_tree(&th, "Anneal").unwrap();
    assert_eq!(th_mods.keys().cloned().collect::<Vec<_>>(), vec!["Anneal.Domain.Mod".to_string()]);

    // Empty root rules: `"Anneal"`/`"Custom"` allow empty, `"Trusted"` fails
    // even if `lean-toolchain` and `foundation-lock.json` are present.
    let empty_custom = d.join("empty_custom");
    fs::create_dir_all(&empty_custom).unwrap();
    assert!(scan_lean_tree(&empty_custom, "Anneal").unwrap().is_empty());
    assert!(scan_lean_tree(&empty_custom, "Custom").unwrap().is_empty());

    let custom_no_umb = d.join("custom_no_umb");
    fs::create_dir_all(custom_no_umb.join("Custom")).unwrap();
    fs::write(custom_no_umb.join("Custom/Sub.lean"), b"prelude\n").unwrap();
    assert_snap_err(&custom_no_umb, "Custom", "missing Custom.lean umbrella");

    let file_root = d.join("file_root");
    fs::write(&file_root, b"x").unwrap();
    assert_snap_err(&file_root, "Trusted", "expected regular source directory");

    let tr_meta_only = d.join("tr_meta_only");
    fs::create_dir_all(&tr_meta_only).unwrap();
    fs::write(tr_meta_only.join("lean-toolchain"), b"v\n").unwrap();
    fs::write(tr_meta_only.join("foundation-lock.json"), b"{}\n").unwrap();
    assert_snap_err(&tr_meta_only, "Trusted", "missing Trusted.lean umbrella");

    // All `PARTS` plus `.ilean` fail as compiled artifacts at root and nested.
    for ext in PARTS.iter().copied().chain(std::iter::once("ilean")) {
        let art = d.join(format!("art_{}", ext.replace('.', "_")));
        fs::create_dir_all(art.join("Anneal/Sub")).unwrap();
        let rel = format!("Anneal/Sub/Mod.{ext}");
        fs::write(art.join(&rel), b"x").unwrap();
        assert_snap_err(&art, "Anneal", &format!("compiled artifact in source root: {rel}"));

        let root_art = d.join(format!("root_art_{}", ext.replace('.', "_")));
        fs::create_dir_all(root_art.join("Anneal")).unwrap();
        let root_rel = format!("Stray.{ext}");
        fs::write(root_art.join(&root_rel), b"x").unwrap();
        assert_snap_err(
            &root_art,
            "Anneal",
            &format!("compiled artifact in source root: {root_rel}"),
        );
    }

    #[cfg(unix)]
    {
        // Dangling symlinks and FIFOs inside source roots fail closed.
        let dang = d.join("dangling");
        fs::create_dir_all(dang.join("Anneal")).unwrap();
        symlink(d.join("missing.lean"), dang.join("Anneal/Dangling.lean")).unwrap();
        assert_snap_err(&dang, "Anneal", "unexpected symlink in source tree");

        let fifo_tree = d.join("fifo_tree");
        fs::create_dir_all(fifo_tree.join("Anneal")).unwrap();
        let fifo = fifo_tree.join("Anneal/Pipe.lean");
        assert!(Command::new("mkfifo").arg(&fifo).status().unwrap().success());
        assert_snap_err(&fifo_tree, "Anneal", "expected a regular file");
    }
}

#[test]
fn scan_lean_tree_rejects_unicode_bidi_control_bad_segments_and_nested_manifests() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();

    // Pure-ASCII `\u{...}` escapes verify NFC/NFD, bidi, zero-width, control,
    // dot, digit, and hyphen rejections across file and directory segments.
    let bad_rel_paths = [
        ("nfc", "Anneal/\u{00e9}.lean"),
        ("nfd", "Anneal/e\u{0301}.lean"),
        ("bidi", "Anneal/Foo\u{202e}Bar.lean"),
        ("zwsp", "Anneal/Foo\u{200b}.lean"),
        ("del_ctrl", "Anneal/Foo\u{007f}.lean"),
        ("lead_digit", "Anneal/1Mod.lean"),
        ("lead_underscore", "Anneal/_Priv.lean"),
        ("hidden_file", "Anneal/.hidden.lean"),
        ("embedded_dot", "Anneal/Foo.Bar.lean"),
        ("hyphen_file", "Anneal/Foo-Bar.lean"),
        ("bad_dir_hyphen", "Anneal/bad-dir/Good.lean"),
        ("bad_dir_digit", "Anneal/1Dir/Good.lean"),
        ("bad_dir_hidden", "Anneal/.hidden/Good.lean"),
        ("bad_dir_zwsp", "Anneal/Dir\u{200b}/Good.lean"),
        ("bad_dir_nfd", "Anneal/e\u{0301}/Good.lean"),
        ("lakefile_lean", "lakefile.lean"),
    ];
    for (tag, rel) in bad_rel_paths {
        let case = d.join(tag);
        let target = case.join(rel);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::write(&target, b"prelude\n").unwrap();
        assert_snap_err(&case, "Anneal", &format!("unmappable Lean source: {rel}"));
    }

    // Root-only non-Lean manifest allowlists are rejected in subdirectories.
    let nested_th = d.join("nested_th");
    fs::create_dir_all(nested_th.join("Anneal")).unwrap();
    fs::write(nested_th.join("Anneal/bundle-manifest.json"), b"{}\n").unwrap();
    assert_snap_err(
        &nested_th,
        "Anneal",
        "unexpected non-Lean file in source tree: Anneal/bundle-manifest.json",
    );

    for rel in ["Trusted/lean-toolchain", "Trusted/foundation-lock.json", ".lake/cache"] {
        let case = d.join(format!("nested_tr_{}", rel.replace(['/', '.', '-'], "_")));
        let target = case.join(rel);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::write(case.join("Trusted.lean"), b"prelude\n").unwrap();
        fs::write(&target, b"x").unwrap();
        assert_snap_err(
            &case,
            "Trusted",
            &format!("unexpected non-Lean file in source tree: {rel}"),
        );
    }

    let lake_toml = d.join("lake_toml");
    fs::create_dir_all(&lake_toml).unwrap();
    fs::write(lake_toml.join("lakefile.toml"), b"name = \"x\"\n").unwrap();
    assert_snap_err(&lake_toml, "Anneal", "unexpected non-Lean file in source tree: lakefile.toml");
}

#[test]
fn repo_checker_new_with_env_sanitization_accessors_and_pre_admission_gates() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();

    // `Checker::new_with_env` rejects missing or dangling-symlink roots.
    assert!(Checker::new_with_env(&d.join("missing"), None, []).is_err());

    let root = d.join("checkout");
    fs::create_dir_all(&root).unwrap();

    #[cfg(unix)]
    {
        let dang_root = d.join("dangling_root");
        symlink(d.join("missing"), &dang_root).unwrap();
        assert!(Checker::new_with_env(&dang_root, None, []).is_err());
    }

    let ambient = [
        ("LEAN_PATH", "/evil/lean"),
        ("LEAN_SRC_PATH", "/evil/src"),
        ("LAKE_HOME", "/evil/lake"),
        ("ELAN_HOME", "/evil/elan"),
        ("LD_LIBRARY_PATH", "/evil/lib"),
        ("DYLD_LIBRARY_PATH", "/evil/dylib"),
        ("PATH", "/evil/bin"),
        ("CUSTOM_DROP", "dropped"),
        ("HOME", "/tmp/home"),
        ("LANG", "C.UTF-8"),
    ]
    .into_iter()
    .map(|(k, v)| (k.to_string(), v.to_string()));

    let mut checker = Checker::new_with_env(&root, None, ambient).unwrap();
    for stripped in [
        "LEAN_PATH",
        "LEAN_SRC_PATH",
        "LAKE_HOME",
        "ELAN_HOME",
        "LD_LIBRARY_PATH",
        "DYLD_LIBRARY_PATH",
        "CUSTOM_DROP",
    ] {
        assert!(!checker.environment().contains_key(stripped), "leaked {stripped}");
    }
    assert_eq!(checker.environment().get("PATH").map(String::as_str), Some("/usr/bin:/bin"));
    assert_eq!(checker.environment().get("HOME").map(String::as_str), Some("/tmp/home"));
    assert_eq!(checker.environment().get("LANG").map(String::as_str), Some("C.UTF-8"));

    assert!(!checker.execution_began());
    assert!(checker.modules().is_empty());
    assert!(checker.theory_modules().is_empty());
    assert!(checker.stage().is_dir());
    #[cfg(unix)]
    assert_eq!(fs::symlink_metadata(checker.stage()).unwrap().permissions().mode() & 0o777, 0o700);

    // Pre-admission accessors and inspector requests fail closed (code `2`).
    let err_adm = checker.admitted().unwrap_err();
    assert_eq!((err_adm.code, err_adm.phase.as_str()), (2, "admission"), "{err_adm}");
    let err_adm_mut = checker.admitted_mut().unwrap_err();
    assert_eq!((err_adm_mut.code, err_adm_mut.phase.as_str()), (2, "admission"));
    let err_sys = checker.ensure_sysroot_foundation().unwrap_err();
    assert_eq!((err_sys.code, err_sys.phase.as_str()), (2, "admission"));
    let err_set_sys = checker.set_sysroot_foundation_for_test(Vec::new()).unwrap_err();
    assert_eq!((err_set_sys.code, err_set_sys.phase.as_str()), (2, "admission"));

    for req in [
        InspectorRequest::Preflight {
            sources: Vec::new(),
            base_trusted_sources: Vec::new(),
            allow_local_semireducible: false,
        },
        InspectorRequest::CorrespondencePreflight {
            search_path: Vec::new(),
            trusted: Vec::new(),
            theory: Vec::new(),
            vendor_miri: Vec::new(),
            base_trusted_sources: Vec::new(),
            sources: Vec::new(),
        },
        InspectorRequest::Audit {
            trusted: Vec::new(),
            theory: Vec::new(),
            module_tiers: BTreeMap::new(),
        },
        InspectorRequest::CorrespondenceAudit {
            search_path: Vec::new(),
            trusted: Vec::new(),
            corr_trusted: Vec::new(),
            theory: Vec::new(),
            corr_theory: Vec::new(),
            vendor_miri: Vec::new(),
            module_tiers: BTreeMap::new(),
        },
    ] {
        let err_insp = checker.inspect(req).unwrap_err();
        assert_eq!((err_insp.code, err_insp.phase.as_str()), (2, "admission"), "{err_insp}");
    }

    // `reset_stage()` wipes stale files and preserves owner-only permissions.
    let stale = checker.stage().join("stale.txt");
    fs::write(&stale, b"dirty").unwrap();
    checker.reset_stage().unwrap();
    assert!(!stale.exists());
    assert!(checker.stage().is_dir());
    #[cfg(unix)]
    assert_eq!(fs::symlink_metadata(checker.stage()).unwrap().permissions().mode() & 0o777, 0o700);
}

#[test]
fn repo_checker_run_stages_modules_and_fails_closed_before_tool_admission() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let bad_lean = d.join("nonexistent-lean");

    // Inside-checkout Miri cache fails before snapshot scanning or admission.
    let cache_root = d.join("cache_checkout");
    fs::create_dir_all(&cache_root).unwrap();
    let mut cache_chk = Checker::new_with_env(&cache_root, Some(&bad_lean), []).unwrap();
    cache_chk.set_miri_cache_dir(Some(cache_root.join("inside-cache")));
    let err_cache = cache_chk.run().unwrap_err();
    assert_eq!((err_cache.code, err_cache.phase.as_str()), (1, "miri-pin"), "{err_cache}");

    // Missing `trusted/lean/` fails in `snapshot` before probing `--lean`.
    let no_tr = d.join("no_trusted");
    fs::create_dir_all(&no_tr).unwrap();
    let mut no_tr_chk = Checker::new_with_env(&no_tr, Some(&bad_lean), []).unwrap();
    let err_no_tr = no_tr_chk.run().unwrap_err();
    assert_eq!((err_no_tr.code, err_no_tr.phase.as_str()), (1, "snapshot"), "{err_no_tr}");
    assert!(err_no_tr.message.contains("expected regular source directory"), "{err_no_tr}");

    // Dangling `theory` symlink must still be inspected and fail in `snapshot`.
    #[cfg(unix)]
    {
        let dang_th = d.join("dangling_theory");
        fs::create_dir_all(dang_th.join("trusted/lean")).unwrap();
        fs::write(dang_th.join("trusted/lean/Trusted.lean"), b"prelude\n").unwrap();
        symlink(d.join("missing_target"), dang_th.join("theory")).unwrap();
        let mut dang_chk = Checker::new_with_env(&dang_th, Some(&bad_lean), []).unwrap();
        let err_dang = dang_chk.run().unwrap_err();
        assert_eq!((err_dang.code, err_dang.phase.as_str()), (1, "snapshot"), "{err_dang}");
        assert!(err_dang.message.contains("expected regular source directory"), "{err_dang}");
    }

    // Valid trees stage `modules()` and `theory_modules()` before admission,
    // and `reset_stage()` clears both maps.
    let stage_root = d.join("stage_checkout");
    fs::create_dir_all(stage_root.join("trusted/lean/Trusted")).unwrap();
    fs::create_dir_all(stage_root.join("theory/Anneal")).unwrap();
    fs::write(stage_root.join("trusted/lean/Trusted.lean"), b"prelude\n").unwrap();
    fs::write(stage_root.join("trusted/lean/Trusted/Leaf.lean"), b"prelude\n").unwrap();
    fs::write(stage_root.join("theory/Anneal/Canary.lean"), b"prelude\n").unwrap();
    fs::write(stage_root.join("theory/bundle-manifest.json"), b"{}\n").unwrap();

    let mut stage_chk = Checker::new_with_env(&stage_root, Some(&bad_lean), []).unwrap();
    let stale_before_run = stage_chk.stage().join("stale_before_run.txt");
    fs::write(&stale_before_run, b"x").unwrap();
    let err_adm = stage_chk.run().unwrap_err();
    assert_eq!((err_adm.code, err_adm.phase.as_str()), (2, "tool-snapshot"), "{err_adm}");
    assert!(!stale_before_run.exists(), "Checker::run must reset stage upfront");
    assert_eq!(
        stage_chk.modules().keys().cloned().collect::<Vec<_>>(),
        vec!["Trusted".to_string(), "Trusted.Leaf".to_string()]
    );
    assert_eq!(
        stage_chk.theory_modules().keys().cloned().collect::<Vec<_>>(),
        vec!["Anneal.Canary".to_string()]
    );
    assert!(stage_chk.modules()["Trusted.Leaf"].starts_with(stage_chk.stage()));
    assert!(stage_chk.modules()["Trusted.Leaf"].is_file());
    assert!(stage_chk.theory_modules()["Anneal.Canary"].starts_with(stage_chk.stage()));
    assert!(stage_chk.theory_modules()["Anneal.Canary"].is_file());

    stage_chk.reset_stage().unwrap();
    assert!(stage_chk.modules().is_empty());
    assert!(stage_chk.theory_modules().is_empty());
}
