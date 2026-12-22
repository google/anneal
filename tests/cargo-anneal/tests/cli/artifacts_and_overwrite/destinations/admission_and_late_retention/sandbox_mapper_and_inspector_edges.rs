// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    fs::{self, OpenOptions},
    path::{Path, PathBuf},
};

#[cfg(target_os = "linux")]
use cargo_anneal::sandbox::resolve_pt_interp_lib_dirs;
use cargo_anneal::sandbox::{
    ActiveSandbox, MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES, MountSpec, PathMapper, SandboxRuntime,
    validate_dedicated_lean_stdlib_dir, validate_dedicated_toolchain_lib_dir,
    validate_inspector_result, validate_inspector_result_with_cap,
    validate_max_inspector_result_bytes,
};

fn runtime_for(
    backend: ActiveSandbox,
    toolchain_dir: PathBuf,
    exec_lean: PathBuf,
    needs_nix_store: bool,
) -> SandboxRuntime {
    SandboxRuntime {
        backend,
        bwrap_path: None,
        bwrap_seccomp_active: true,
        bwrap_disable_userns: true,
        exec_lean,
        toolchain_dir,
        toolchain_ro_mounts: Vec::new(),
        extra_toolchain_mounts: Vec::new(),
        pt_interp_paths: Vec::new(),
        pt_interp_lib_dirs: Vec::new(),
        needs_nix_store,
        landlock_abi: 3,
    }
}

#[test]
fn path_mapper_prefix_disambiguation_backends_and_utf8_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let (short, deep) = (root.join("sub"), root.join("sub/nested/deep"));
    let (tc_dir, target_in) = (root.join("tc"), deep.join("real.lean"));
    fs::create_dir_all(&deep).unwrap();
    fs::create_dir_all(tc_dir.join("bin")).unwrap();
    fs::write(&target_in, b"-- ok\n").unwrap();

    let ro = vec![
        MountSpec { host: short.clone(), child: PathBuf::from("/m/short") },
        MountSpec { host: deep.clone(), child: PathBuf::from("/m/deep") },
    ];
    let rw_out = MountSpec { host: root.join("out"), child: PathBuf::from("/work/out") };
    let rw_tmp = MountSpec { host: root.join("tmp"), child: PathBuf::from("/work/tmp") };
    let exec_host = tc_dir.join("bin/lean");

    let rt_bwrap = runtime_for(ActiveSandbox::LinuxBwrap, tc_dir.clone(), exec_host.clone(), true);
    let m_bw = PathMapper::new(&rt_bwrap, &ro, &rw_out, &rw_tmp);

    // Longest-prefix mount wins over ancestor mount; exact root maps cleanly.
    assert_eq!(m_bw.map_path(&deep.join("f.lean")).unwrap(), PathBuf::from("/m/deep/f.lean"));
    assert_eq!(m_bw.map_path(&deep).unwrap(), PathBuf::from("/m/deep"));
    assert_eq!(m_bw.map_path(&short.join("x.lean")).unwrap(), PathBuf::from("/m/short/x.lean"));
    assert_eq!(m_bw.map_path(&exec_host).unwrap(), PathBuf::from("/toolchain/bin/lean"));
    assert_eq!(m_bw.map_path(&tc_dir).unwrap(), PathBuf::from("/toolchain"));
    assert_eq!(
        m_bw.map_path(Path::new("/nix/store/abc-lean/bin/lean")).unwrap(),
        PathBuf::from("/nix/store/abc-lean/bin/lean")
    );

    // Sibling prefix (`/sub2`) and disabled nix store fail closed.
    let sib_err = m_bw.map_path(&root.join("sub2/file.lean")).unwrap_err();
    assert_eq!((sib_err.code, sib_err.phase.as_str()), (2, "sandbox"));
    assert!(sib_err.message.contains("outside all mounted sandbox roots"), "{sib_err}");

    let rt_no_nix =
        runtime_for(ActiveSandbox::LinuxBwrap, tc_dir.clone(), PathBuf::from("/opt/lean"), false);
    let m_no_nix = PathMapper::new(&rt_no_nix, &ro, &rw_out, &rw_tmp);
    assert_eq!(
        m_no_nix.map_path(Path::new("/opt/lean")).unwrap(),
        PathBuf::from("/toolchain/bin/lean")
    );
    assert!(
        m_no_nix
            .map_path(Path::new("/nix/store/abc-lean/bin/lean"))
            .unwrap_err()
            .message
            .contains("outside all mounted")
    );

    // `ActiveSandbox::None` returns arbitrary host paths unchanged.
    let rt_none = runtime_for(ActiveSandbox::None, tc_dir.clone(), exec_host.clone(), false);
    let m_none = PathMapper::new(&rt_none, &ro, &rw_out, &rw_tmp);
    assert_eq!(m_none.map_path(Path::new("/etc/passwd")).unwrap(), PathBuf::from("/etc/passwd"));

    // Landlock maps mounted host paths directly and canonicalizes safe links.
    let rt_ll = runtime_for(ActiveSandbox::LinuxLandlockSeccomp, tc_dir, exec_host, false);
    let m_ll = PathMapper::new(&rt_ll, &ro, &rw_out, &rw_tmp);
    assert_eq!(m_ll.map_path(&target_in).unwrap(), target_in);

    #[cfg(unix)]
    {
        use std::{
            ffi::OsStr,
            os::unix::{ffi::OsStrExt as _, fs::symlink},
        };
        let link_in = root.join("link_to_real.lean");
        symlink(&target_in, &link_in).unwrap();
        assert_eq!(m_ll.map_path(&link_in).unwrap(), target_in);
        assert_eq!(m_bw.map_path(&link_in).unwrap(), PathBuf::from("/m/deep/real.lean"));

        let non_utf8 = deep.join(OsStr::from_bytes(b"bad_\xff.lean"));
        let utf8_err = m_bw.map_str(&non_utf8).unwrap_err();
        assert_eq!((utf8_err.code, utf8_err.phase.as_str()), (2, "sandbox"));
        assert!(utf8_err.message.contains("non-UTF-8 mapped sandbox path"), "{utf8_err}");
    }
}

#[test]
fn door1_inspector_result_cap_symlink_hardlink_dir_and_utf8_edges() {
    assert!(validate_max_inspector_result_bytes(0).unwrap_err().contains("at least 1"));
    let over = MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES + 1;
    assert!(validate_max_inspector_result_bytes(over).unwrap_err().contains("hard ceiling"));
    assert_eq!(validate_max_inspector_result_bytes(1).unwrap(), 1);
    assert_eq!(
        validate_max_inspector_result_bytes(MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES).unwrap(),
        MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES
    );

    let tmp = tempfile::tempdir().unwrap();
    let missing = tmp.path().join("missing_out");
    let err_scan = validate_inspector_result(&missing, "result.json").unwrap_err();
    assert_eq!((err_scan.code, err_scan.phase.as_str()), (2, "door1"));
    assert!(err_scan.message.contains("cannot scan"), "{err_scan}");

    let out = tmp.path().join("out");
    fs::create_dir(&out).unwrap();
    assert_eq!(validate_inspector_result(&out, "result.json").unwrap(), None);

    // Wrong single filename or directory at expected filename fails closed.
    let wrong = out.join("other.json");
    fs::write(&wrong, b"{}").unwrap();
    let err_name = validate_inspector_result(&out, "result.json").unwrap_err();
    assert_eq!((err_name.code, err_name.phase.as_str()), (2, "door1"));
    assert!(err_name.message.contains("unexpected inspector outputs"), "{err_name}");
    fs::remove_file(&wrong).unwrap();

    let res = out.join("result.json");
    fs::create_dir(&res).unwrap();
    let err_dir = validate_inspector_result(&out, "result.json").unwrap_err();
    assert!(err_dir.message.contains("is not a regular file"), "{err_dir}");
    fs::remove_dir(&res).unwrap();

    // Exact cap passes vs `cap + 1` fails cleanly.
    fs::write(&res, b"{\"v\":1}").unwrap();
    assert_eq!(
        validate_inspector_result_with_cap(&out, "result.json", 7).unwrap().as_deref(),
        Some(&b"{\"v\":1}"[..])
    );
    assert!(
        validate_inspector_result_with_cap(&out, "result.json", 6)
            .unwrap_err()
            .message
            .contains("exceeds size cap")
    );
    assert_eq!(
        validate_inspector_result(&out, "result.json").unwrap().as_deref(),
        Some(&b"{\"v\":1}"[..])
    );
    fs::remove_file(&res).unwrap();

    #[cfg(unix)]
    {
        use std::{
            ffi::OsStr,
            os::unix::{ffi::OsStrExt as _, fs::symlink},
        };
        // Hardlink count 2 fails closed.
        let backing = tmp.path().join("backing.json");
        fs::write(&backing, b"{}").unwrap();
        fs::hard_link(&backing, &res).unwrap();
        let err_hl = validate_inspector_result(&out, "result.json").unwrap_err();
        assert!(err_hl.message.contains("hardlink count 2 (expected 1)"), "{err_hl}");
        fs::remove_file(&res).unwrap();

        // Symlink inside `out` fails `O_NOFOLLOW` open.
        symlink(&backing, &res).unwrap();
        let err_sym = validate_inspector_result(&out, "result.json").unwrap_err();
        assert_eq!((err_sym.code, err_sym.phase.as_str()), (2, "door1"));
        assert!(err_sym.message.contains("rejected on open"), "{err_sym}");
        fs::remove_file(&res).unwrap();

        // Non-UTF-8 filename in `out` fails directory scan cleanly.
        let raw_path = out.join(OsStr::from_bytes(b"bad_\xff.json"));
        OpenOptions::new().create(true).write(true).truncate(true).open(&raw_path).unwrap();
        let err_utf8 = validate_inspector_result(&out, "result.json").unwrap_err();
        assert!(err_utf8.message.contains("non-UTF-8 filename in sandbox out dir"), "{err_utf8}");
        fs::remove_file(&raw_path).unwrap();
    }
}

#[test]
fn dedicated_lean_stdlib_and_toolchain_lib_validation_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let (stage, tc_lib, outside) =
        (root.join("stage"), root.join("tc/lib"), root.join("outside.txt"));
    fs::create_dir_all(&stage).unwrap();
    fs::write(&outside, b"secret").unwrap();

    // Build valid dedicated toolchain `lib/` + nested `lean/` stdlib tree.
    let lean_dir = tc_lib.join("lean");
    fs::create_dir_all(lean_dir.join("Init/sub_mod")).unwrap();
    fs::create_dir_all(lean_dir.join("cmake")).unwrap();
    fs::create_dir_all(tc_lib.join("clang/inc")).unwrap();
    fs::write(lean_dir.join("Init.olean"), b"o").unwrap();
    fs::write(lean_dir.join("Init/sub_mod/mod.ilean"), b"i").unwrap();
    fs::write(lean_dir.join("cmake/lean.cmake"), b"#").unwrap();
    fs::write(tc_lib.join("libleanshared.so.4"), b"s").unwrap();
    fs::write(tc_lib.join("libc++.modules.json"), b"{}").unwrap();
    fs::write(tc_lib.join("crtbegin.o"), b"o").unwrap();
    fs::write(tc_lib.join("clang/inc/stddef.h"), b"h").unwrap();

    #[cfg(unix)]
    std::os::unix::fs::symlink(tc_lib.join("crtbegin.o"), tc_lib.join("clang/crt.o")).unwrap();

    validate_dedicated_lean_stdlib_dir(&lean_dir, Some(&stage)).unwrap();
    validate_dedicated_toolchain_lib_dir(&tc_lib, Some(&stage)).unwrap();

    // Missing `lean/` subdir and `stage` overlap fail closed.
    let no_lean = root.join("empty_lib");
    fs::create_dir_all(&no_lean).unwrap();
    assert!(
        validate_dedicated_toolchain_lib_dir(&no_lean, Some(&stage))
            .unwrap_err()
            .message
            .contains("missing valid lean/ subdirectory")
    );
    assert!(
        validate_dedicated_toolchain_lib_dir(&tc_lib, Some(&tc_lib))
            .unwrap_err()
            .message
            .contains("overlapping staging directory")
    );

    // Top-level lowercase dir, hidden file, bad suffix in `lib/lean` fail.
    let lower_top = lean_dir.join("bad_top");
    fs::create_dir(&lower_top).unwrap();
    assert!(
        validate_dedicated_lean_stdlib_dir(&lean_dir, None)
            .unwrap_err()
            .message
            .contains("unexpected directory bad_top")
    );
    fs::remove_dir(&lower_top).unwrap();

    let hidden = lean_dir.join(".env");
    fs::write(&hidden, b"x").unwrap();
    assert!(
        validate_dedicated_lean_stdlib_dir(&lean_dir, None)
            .unwrap_err()
            .message
            .contains("refusing hidden entry .env")
    );
    fs::remove_file(&hidden).unwrap();

    let bad_ext = lean_dir.join("Init/note.txt");
    fs::write(&bad_ext, b"x").unwrap();
    assert!(
        validate_dedicated_lean_stdlib_dir(&lean_dir, None)
            .unwrap_err()
            .message
            .contains("unexpected file note.txt")
    );
    fs::remove_file(&bad_ext).unwrap();

    // Missing `Init.olean` fails stdlib marker check.
    fs::remove_file(lean_dir.join("Init.olean")).unwrap();
    assert!(
        validate_dedicated_lean_stdlib_dir(&lean_dir, None)
            .unwrap_err()
            .message
            .contains("missing Init.olean or Init/")
    );
    fs::write(lean_dir.join("Init.olean"), b"o").unwrap();

    // Unexpected subdir/file and hidden entry directly in `lib/` fail.
    let bad_sub = tc_lib.join("python3");
    fs::create_dir(&bad_sub).unwrap();
    assert!(
        validate_dedicated_toolchain_lib_dir(&tc_lib, None)
            .unwrap_err()
            .message
            .contains("unexpected subdirectory python3")
    );
    fs::remove_dir(&bad_sub).unwrap();

    let bad_obj = tc_lib.join("random.o");
    fs::write(&bad_obj, b"x").unwrap();
    assert!(
        validate_dedicated_toolchain_lib_dir(&tc_lib, None)
            .unwrap_err()
            .message
            .contains("unexpected file random.o")
    );
    fs::remove_file(&bad_obj).unwrap();

    #[cfg(unix)]
    {
        let esc = tc_lib.join("clang/escape.txt");
        std::os::unix::fs::symlink(&outside, &esc).unwrap();
        assert!(
            validate_dedicated_toolchain_lib_dir(&tc_lib, None)
                .unwrap_err()
                .message
                .contains("refusing escaping symlink")
        );
        fs::remove_file(&esc).unwrap();

        let esc_lean = lean_dir.join("Init/escape.olean");
        std::os::unix::fs::symlink(&outside, &esc_lean).unwrap();
        assert!(
            validate_dedicated_lean_stdlib_dir(&lean_dir, None)
                .unwrap_err()
                .message
                .contains("refusing escaping symlink")
        );
        fs::remove_file(&esc_lean).unwrap();
    }
}

#[cfg(target_os = "linux")]
#[test]
fn resolve_pt_interp_lib_dirs_custom_symlink_and_rejection_edges() {
    use std::os::unix::fs::symlink;

    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let (stage, custom_lib, link_lib) =
        (root.join("stage"), root.join("sysroot/lib"), root.join("link_lib"));
    fs::create_dir_all(&stage).unwrap();
    fs::create_dir_all(&custom_lib).unwrap();
    symlink(&custom_lib, &link_lib).unwrap();

    // Standard loader prefixes and relative paths produce empty output.
    let std_skipped = resolve_pt_interp_lib_dirs(
        &[
            PathBuf::from("rel/ld.so"),
            PathBuf::from("/lib64/ld-linux-x86-64.so.2"),
            PathBuf::from("/usr/lib/x86_64-linux-gnu/ld-linux.so.2"),
            PathBuf::from("/nix/store/abc-glibc/lib/ld-linux.so.2"),
        ],
        Some(&stage),
    )
    .unwrap();
    assert!(std_skipped.is_empty());

    // Valid custom sysroot + logical symlink deduplicate to canonical target.
    let resolved = resolve_pt_interp_lib_dirs(
        &[custom_lib.join("ld.so"), link_lib.join("ld.so")],
        Some(&stage),
    )
    .unwrap();
    assert_eq!(resolved, vec![custom_lib.clone()]);

    // Broad host dir, non-dir parent, and missing parent fail closed.
    let broad = resolve_pt_interp_lib_dirs(&[PathBuf::from("/tmp/ld.so")], None).unwrap_err();
    assert!(broad.message.contains("refusing broad host path"), "{broad}");

    let reg = root.join("not_a_dir");
    fs::write(&reg, b"x").unwrap();
    let not_dir = resolve_pt_interp_lib_dirs(&[reg.join("ld.so")], None).unwrap_err();
    assert!(not_dir.message.contains("is not a directory"), "{not_dir}");

    let missing = resolve_pt_interp_lib_dirs(&[root.join("no_such/ld.so")], None).unwrap_err();
    assert!(
        missing.message.contains("cannot canonicalize PT_INTERP parent directory"),
        "{missing}"
    );

    // Logical symlink inside `stage` fails logical directory validation.
    let bad_link = stage.join("ld_dir");
    symlink(&custom_lib, &bad_link).unwrap();
    let err_log = resolve_pt_interp_lib_dirs(&[bad_link.join("ld.so")], Some(&stage)).unwrap_err();
    assert!(err_log.message.contains("PT_INTERP logical loader library directory"), "{err_log}");
}
