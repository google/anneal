// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::Path,
    time::Duration,
};

use cargo_anneal::{
    Checker,
    sandbox::{
        ActiveSandbox, DEFAULT_MAX_INSPECTOR_RESULT_BYTES, MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES,
        SandboxMode,
    },
    source_starts_with_module_keyword,
};

#[test]
fn module_keyword_scanner_handles_comments_bom_and_boundaries() {
    for valid in [
        &b"module\n"[..],
        b"   \t\r\nmodule",
        b"-- first line\n/- outer /- inner -/ -/\n-- second\nmodule--trailing",
        b"  module/-comment-/foo",
        b"module\tbar",
    ] {
        assert!(source_starts_with_module_keyword(valid), "expected true for {valid:?}");
    }
    for invalid in [
        &b""[..],
        b"   \n\t ",
        b"-- comment without newline",
        b"/- unterminated /- nested -/",
        b"module_name",
        b"modules\n",
        b"module.foo",
        b"import Init",
        b"\xef\xbb\xbfmodule\n",
    ] {
        assert!(!source_starts_with_module_keyword(invalid), "expected false for {invalid:?}");
    }
}

#[test]
fn checker_env_sanitization_getters_memory_bounds_and_stage_reset() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("proj");
    fs::create_dir(&root).unwrap();
    let fake_lean = tmp.path().join("bin/fake-lean");
    let ambient = vec![
        ("HOME".to_owned(), "/tmp/safe_home".to_owned()),
        ("TMPDIR".to_owned(), "/tmp/safe_tmp".to_owned()),
        ("LANG".to_owned(), "C.UTF-8".to_owned()),
        ("LC_ALL".to_owned(), "C".to_owned()),
        ("PATH".to_owned(), "/tmp/evil_bin".to_owned()),
        ("LEAN_PATH".to_owned(), "/tmp/evil_lean".to_owned()),
        ("LEAN_SRC_PATH".to_owned(), "/tmp/evil_src".to_owned()),
        ("ELAN_TOOLCHAIN".to_owned(), "nightly".to_owned()),
        ("LAKE_HOME".to_owned(), "/tmp/evil_lake".to_owned()),
        ("LD_PRELOAD".to_owned(), "/tmp/evil.so".to_owned()),
        ("LD_LIBRARY_PATH".to_owned(), "/tmp/evil_lib".to_owned()),
        ("DYLD_INSERT_LIBRARIES".to_owned(), "/tmp/evil.dylib".to_owned()),
    ];

    let mut c = Checker::new_with_env(&root, Some(&fake_lean), ambient).unwrap();
    assert_eq!(c.root(), fs::canonicalize(&root).unwrap());
    assert_eq!(c.lean(), fake_lean);
    assert_eq!(
        c.environment(),
        &BTreeMap::from([
            ("HOME".to_owned(), "/tmp/safe_home".to_owned()),
            ("LANG".to_owned(), "C.UTF-8".to_owned()),
            ("LC_ALL".to_owned(), "C".to_owned()),
            ("PATH".to_owned(), "/usr/bin:/bin".to_owned()),
            ("TMPDIR".to_owned(), "/tmp/safe_tmp".to_owned()),
        ])
    );

    // Relative `lean` resolves against cwd; missing admission fails closed.
    let rel_checker = Checker::new_with_env(&root, Some(Path::new("rel/lean")), []).unwrap();
    assert_eq!(rel_checker.lean(), env::current_dir().unwrap().join("rel/lean"));
    assert_eq!(rel_checker.sandbox_mode(), SandboxMode::PreferBwrapOrLandlock);
    assert_eq!(rel_checker.active_sandbox(), None);
    let adm_err = rel_checker.admitted().err().unwrap();
    assert_eq!((adm_err.code, adm_err.phase.as_str()), (2, "admission"));
    assert!(adm_err.message.contains("tool_admission must succeed"), "{adm_err}");
    let setup_err = rel_checker.write_setup_json("Foo", &[]).unwrap_err();
    assert_eq!((setup_err.code, setup_err.phase.as_str()), (2, "admission"));
    assert!(setup_err.message.contains("tool_admission must succeed"), "{setup_err}");

    // Sandbox mode, quorum, timeout, counters, and inspector result byte cap.
    assert!(!c.paranoid_quorum());
    c.set_paranoid_quorum(true);
    assert!(c.paranoid_quorum());
    c.set_sandbox_mode(SandboxMode::Unsandboxed);
    assert_eq!(c.active_sandbox(), Some(ActiveSandbox::None));
    c.set_sandbox_mode(SandboxMode::RequireBwrap);
    assert_eq!(c.active_sandbox(), None);
    c.set_child_timeout(Duration::from_secs(42));
    assert_eq!(c.child_timeout(), Duration::from_secs(42));
    assert_eq!((c.next_counter(), c.next_counter()), (1, 2));
    c.set_generated_modules(BTreeSet::from(["Proof.IdTree".to_owned()]));
    c.set_spec_preflight_mode_via_spec_preflight(true);

    assert_eq!(c.max_inspector_result_bytes(), DEFAULT_MAX_INSPECTOR_RESULT_BYTES);
    let err_zero = c.set_max_inspector_result_bytes(Some(0)).unwrap_err();
    assert_eq!((err_zero.code, err_zero.phase.as_str()), (2, "door1"));
    assert!(err_zero.message.contains("at least 1"), "{err_zero}");
    let over = MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES + 1;
    let err_max = c.set_max_inspector_result_bytes(Some(over)).unwrap_err();
    assert!(err_max.message.contains("hard ceiling"), "{err_max}");
    c.set_max_inspector_result_bytes(Some(4096)).unwrap();
    assert_eq!(c.max_inspector_result_bytes(), 4096);
    c.set_max_inspector_result_bytes(None).unwrap();
    assert_eq!(c.max_inspector_result_bytes(), DEFAULT_MAX_INSPECTOR_RESULT_BYTES);

    // Lean memory defaults & mode floors under pinned vs unpinned admission.
    assert_eq!(c.default_lean_memory_limit_mb(None), 2048);
    assert_eq!(c.default_lean_memory_limit_mb(Some("audit")), 4096);
    assert_eq!(c.default_lean_memory_limit_mb(Some("resolve-imports")), 2048);
    assert_eq!(c.default_lean_memory_limit_mb(Some("correspondence-preflight")), 8192);
    assert_eq!(c.default_lean_memory_limit_mb(Some("correspondence-audit")), 8192);
    c.set_lean_memory_limit_mb(Some(512));
    assert_eq!(c.effective_lean_memory_limit_mb(None), 512);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("target-audit")), 512);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("audit")), 4096);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("resolve-imports")), 512);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("correspondence-audit")), 8192);
    c.set_allow_unpinned_lean(true);
    assert!(c.allow_unpinned_lean());
    assert_eq!(c.default_lean_memory_limit_mb(Some("resolve-imports")), 4096);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("resolve-imports")), 4096);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("compile-inspector")), 4096);
    c.set_lean_memory_limit_mb(Some(16384));
    assert_eq!(c.effective_lean_memory_limit_mb(Some("correspondence-preflight")), 16384);

    // Cache stats/knobs + `reset_stage()` cleans read-only files & keeps 0o700.
    assert_eq!(c.olean_cache_stats(), (0, 0));
    c.set_use_olean_cache(false);
    c.set_no_rebuild_bundled(true);
    c.set_prebuilt_olean_dir(Some(tmp.path().join("prebuilt")));
    c.set_require_prebuilt_olean_dir(true);
    c.set_olean_disk_cache_dir(Some(tmp.path().join("disk_cache")));

    assert!(!c.execution_began());
    c.mark_execution_began();
    assert!(c.execution_began());
    let ro_dir = c.stage().join("ro");
    fs::create_dir(&ro_dir).unwrap();
    let ro_file = ro_dir.join("locked.olean");
    fs::write(&ro_file, b"data").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        assert_eq!(fs::metadata(c.stage()).unwrap().permissions().mode() & 0o777, 0o700);
        fs::set_permissions(&ro_file, fs::Permissions::from_mode(0o444)).unwrap();
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o500)).unwrap();
    }
    c.reset_stage().unwrap();
    assert!(!c.execution_began());
    assert!(!ro_dir.exists() && c.stage().is_dir());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        assert_eq!(fs::metadata(c.stage()).unwrap().permissions().mode() & 0o777, 0o700);
    }
    let mut c_mut = c;
    assert_eq!(c_mut.admitted_mut().err().unwrap().phase, "admission");
}

#[test]
fn export_target_oleans_guards_invalid_dest_symlinks_and_unledgered_files() {
    let tmp = tempfile::tempdir().unwrap();
    let c = Checker::new_with_env(tmp.path(), Some(&tmp.path().join("lean")), []).unwrap();

    // Missing `stage/lib` returns `Ok(false)` while clearing existing dest dir.
    let dest = tmp.path().join("export_out");
    fs::create_dir(&dest).unwrap();
    fs::write(dest.join("stale.olean"), b"stale").unwrap();
    assert!(!c.export_target_oleans(&dest).unwrap());
    assert!(!dest.exists());
    assert!(!c.export_target_oleans_gated(&dest, false).unwrap());

    // Invalid destination path leaves fail closed before touching filesystem.
    for bad in [
        Path::new(""),
        Path::new("."),
        Path::new(".."),
        Path::new("out/"),
        Path::new("out/."),
        Path::new("out/.."),
    ] {
        let err = c.export_target_oleans(bad).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "export-lean-lib"));
        assert!(err.message.contains("invalid export destination path"), "{bad:?}: {err}");
    }

    // Existing regular file destination fails closed without clobbering it.
    let reg_dest = tmp.path().join("regular_dest");
    fs::write(&reg_dest, b"keep-me").unwrap();
    let err_reg = c.export_target_oleans(&reg_dest).unwrap_err();
    assert_eq!((err_reg.code, err_reg.phase.as_str()), (2, "export-lean-lib"));
    assert!(err_reg.message.contains("unexpected non-directory destination"), "{err_reg}");
    assert_eq!(fs::read(&reg_dest).unwrap(), b"keep-me");

    // Non-`.olean*` files in `stage/lib` yield `Ok(false)` cleanly.
    let stage_lib = c.stage().join("lib");
    fs::create_dir(&stage_lib).unwrap();
    fs::write(stage_lib.join("ignored.txt"), b"notes").unwrap();
    assert!(!c.export_target_oleans(&dest).unwrap());
    fs::remove_dir_all(&stage_lib).unwrap();

    // Regular file at `stage/lib` fails closed.
    fs::write(&stage_lib, b"not-a-dir").unwrap();
    let err_lib_file = c.export_target_oleans(&dest).unwrap_err();
    assert!(err_lib_file.message.contains("unexpected non-directory"), "{err_lib_file}");
    fs::remove_file(&stage_lib).unwrap();

    // Unledgered `.olean` artifacts fail closed across both export modes.
    fs::create_dir(&stage_lib).unwrap();
    let unledgered = stage_lib.join("Rogue.olean");
    fs::write(&unledgered, b"forged").unwrap();
    let err_unl = c.export_target_oleans_gated(&dest, false).unwrap_err();
    assert_eq!((err_unl.code, err_unl.phase.as_str()), (2, "export-lean-lib"));
    assert!(err_unl.message.contains("unexpected unledgered artifact in lib"), "{err_unl}");
    fs::remove_file(&unledgered).unwrap();

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        // Symlinked destination fails closed without modifying link or target.
        let sym_dest = tmp.path().join("sym_dest");
        let real_dir = tmp.path().join("real_target_dir");
        fs::create_dir(&real_dir).unwrap();
        symlink(&real_dir, &sym_dest).unwrap();
        let err_sdest = c.export_target_oleans(&sym_dest).unwrap_err();
        assert!(err_sdest.message.contains("unexpected non-directory destination"), "{err_sdest}");

        // Symlink inside `stage/lib` fails closed.
        let sym_in_lib = stage_lib.join("Link.olean");
        symlink(&reg_dest, &sym_in_lib).unwrap();
        let err_slib = c.export_target_oleans(&dest).unwrap_err();
        assert!(err_slib.message.contains("unexpected symlink in lib"), "{err_slib}");
        fs::remove_file(&sym_in_lib).unwrap();

        // Symlinked `stage/lib` itself fails closed.
        fs::remove_dir_all(&stage_lib).unwrap();
        symlink(&real_dir, &stage_lib).unwrap();
        let err_lib_sym = c.export_target_oleans(&dest).unwrap_err();
        assert!(err_lib_sym.message.contains("unexpected non-directory"), "{err_lib_sym}");
    }
}
