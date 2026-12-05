// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `rustc_runner` discovery, `rustup` proxies, sysroot
//! verification, and invocation helpers.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    env,
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use anneal_itree_diff::rustc_runner::{
    atomic_write_file, build_child_path, canonicalize_preserving_rustup_proxy,
    canonicalize_preserving_rustup_proxy_with_suffix, compiler_matches_pinned_sysroot_with_suffix,
    exe_name, exe_name_for_suffix, is_rustup_executable_name, is_rustup_proxy_executable,
    join_dylib_path_with_existing, join_path_list_with_existing,
    parse_and_validate_host_target_triple, resolve_candidate_exe,
    resolve_candidate_exe_with_suffix, resolve_explicit_or_path_exe_with_suffix,
    resolve_rustup_env_for_sysroot_with_env, resolve_verified_backing_sysroot_with_suffix,
    sysroots_equivalent, sysroots_equivalent_with_suffix, target_os_from_triple,
    validate_host_target_matches_native_arch, validate_host_target_matches_platform,
};
use tempfile::TempDir;

#[cfg(unix)]
fn write_exec_stub(path: &Path, body: &str) {
    use std::io::Write;
    let mut child = Command::new("/bin/sh")
        .args(["-c", "cat > \"$1\" && chmod +x \"$1\"", "--"])
        .arg(path)
        .stdin(Stdio::piped())
        .spawn()
        .expect("spawn /bin/sh to stage stub");
    child.stdin.take().expect("stdin").write_all(body.as_bytes()).expect("write stub");
    assert!(child.wait().expect("wait stub writer").success());
}

#[test]
fn executable_resolution_and_suffix_edges() {
    assert_eq!(exe_name_for_suffix("rustc", ""), "rustc");
    assert_eq!(exe_name_for_suffix("rustc", ".exe"), "rustc.exe");
    assert_eq!(exe_name("rustc"), exe_name_for_suffix("rustc", env::consts::EXE_SUFFIX));

    let tmp = TempDir::new().expect("tempdir");
    let d1 = tmp.path().join("d1");
    let d2 = tmp.path().join("d2");
    let sub = tmp.path().join("sub");
    fs::create_dir_all(&d1).expect("d1");
    fs::create_dir_all(&d2).expect("d2");
    fs::create_dir_all(&sub).expect("sub");

    let bare_tool = d1.join("tool");
    let win_tool = d2.join("wintool.exe");
    let dotted_win = d2.join("tool.v2.exe");
    let sub_tool = sub.join("tool");
    fs::write(&bare_tool, b"a").expect("bare_tool");
    fs::write(&win_tool, b"b").expect("win_tool");
    fs::write(&dotted_win, b"c").expect("dotted_win");
    fs::write(&sub_tool, b"d").expect("sub_tool");

    assert_eq!(resolve_candidate_exe_with_suffix(&bare_tool, ""), Some(bare_tool.clone()));
    assert_eq!(resolve_candidate_exe(&bare_tool), Some(bare_tool.clone()));
    assert_eq!(resolve_candidate_exe_with_suffix(&d1, ""), None);
    assert_eq!(resolve_candidate_exe_with_suffix(&d1.join("absent"), ".exe"), None);

    // Extensionless fallback appends suffix; dotted names skip fallback.
    let win_stem = d2.join("wintool");
    assert_eq!(resolve_candidate_exe_with_suffix(&win_stem, ""), None);
    assert_eq!(resolve_candidate_exe_with_suffix(&win_stem, ".exe"), Some(win_tool.clone()));
    assert_eq!(resolve_candidate_exe_with_suffix(&d2.join("tool.v2"), ".exe"), None);

    let pv = env::join_paths([Path::new(""), d1.as_path(), d2.as_path()]).expect("join paths");
    assert_eq!(
        resolve_explicit_or_path_exe_with_suffix(OsStr::new("tool"), Some(&pv), ""),
        Some(bare_tool)
    );
    assert_eq!(
        resolve_explicit_or_path_exe_with_suffix(OsStr::new("wintool"), Some(&pv), ".exe"),
        Some(win_tool)
    );
    assert_eq!(resolve_explicit_or_path_exe_with_suffix(OsStr::new("tool"), None, ""), None);

    // Explicit slash/backslash paths never fall back to PATH.
    fs::create_dir_all(d1.join("nested")).expect("d1 nested");
    fs::write(d1.join("nested/tool"), b"n").expect("d1 nested tool");
    assert_eq!(
        resolve_explicit_or_path_exe_with_suffix(sub_tool.as_os_str(), Some(&pv), ""),
        Some(sub_tool)
    );
    assert_eq!(
        resolve_explicit_or_path_exe_with_suffix(OsStr::new("nested/tool"), Some(&pv), ""),
        None
    );
    #[cfg(unix)]
    {
        fs::write(d1.join("sub\\tool"), b"bs").expect("d1 backslash");
        assert_eq!(
            resolve_explicit_or_path_exe_with_suffix(OsStr::new("sub\\tool"), Some(&pv), ""),
            None
        );
    }
}

#[test]
fn host_target_parsing_and_platform_parity_edges() {
    for triple in [
        "x86_64-unknown-linux-gnu",
        "aarch64-apple-darwin",
        "riscv64gc-unknown-linux-gnu",
        "riscv64imac-unknown-none-elf",
        "loongarch64-unknown-linux-gnu",
        "powerpc64le-unknown-linux-gnu",
    ] {
        let vv = format!("rustc 1.90.0\nbinary: rustc\nhost:  {triple}  \n");
        assert_eq!(parse_and_validate_host_target_triple(&vv).expect("admitted"), triple);
    }

    let miss = parse_and_validate_host_target_triple("rustc 1.90.0\nhost:   \n").unwrap_err();
    assert!(miss.contains("missing `host:` triple"), "{miss}");

    for bad in ["x86_64 unknown-linux-gnu", "x86_64/linux", "x86_64\\win", "x86_64\x07-linux"] {
        let err = parse_and_validate_host_target_triple(&format!("host: {bad}\n")).unwrap_err();
        assert!(err.contains("invalid characters"), "{err}");
    }
    for unsupported in ["i686-unknown-linux-gnu", "powerpc64-unknown-linux-gnu"] {
        let err =
            parse_and_validate_host_target_triple(&format!("host: {unsupported}\n")).unwrap_err();
        assert!(err.contains("unsupported host target"), "{err}");
    }

    assert_eq!(target_os_from_triple("x86_64-linux-android"), Some("android"));
    assert_eq!(target_os_from_triple("aarch64-linux-androideabi"), Some("android"));
    assert_eq!(target_os_from_triple("aarch64-apple-darwin"), Some("macos"));
    assert_eq!(target_os_from_triple("x86_64-pc-windows-msvc"), Some("windows"));
    assert_eq!(target_os_from_triple("x86_64-unknown-linux-gnu"), Some("linux"));
    assert_eq!(target_os_from_triple("x86_64"), None);
    assert_eq!(target_os_from_triple("x86_64-unknown-none"), None);

    validate_host_target_matches_platform("riscv64gc-unknown-linux-gnu", "riscv64", "linux")
        .expect("riscv64gc normalizes to riscv64");
    validate_host_target_matches_platform("riscv64imac-unknown-linux-gnu", "riscv64", "linux")
        .expect("riscv64imac normalizes to riscv64");
    validate_host_target_matches_platform("powerpc64le-unknown-linux-gnu", "powerpc64", "linux")
        .expect("powerpc64le normalizes to powerpc64");

    let arch_err =
        validate_host_target_matches_platform("aarch64-unknown-linux-gnu", "x86_64", "linux")
            .unwrap_err();
    assert!(arch_err.contains("architecture mismatch"), "{arch_err}");

    let os_unknown =
        validate_host_target_matches_platform("x86_64-unknown-none", "x86_64", "linux")
            .unwrap_err();
    assert!(os_unknown.contains("cannot confirm host target"), "{os_unknown}");

    let os_err = validate_host_target_matches_platform("x86_64-apple-darwin", "x86_64", "linux")
        .unwrap_err();
    assert!(os_err.contains("OS mismatch"), "{os_err}");

    let other_arch = if env::consts::ARCH == "aarch64" { "x86_64" } else { "aarch64" };
    let nat_err =
        validate_host_target_matches_native_arch(&format!("{other_arch}-unknown-linux-gnu"))
            .unwrap_err();
    assert!(nat_err.contains("mismatch"), "{nat_err}");
}

#[cfg(unix)]
#[test]
fn rustup_proxy_detection_and_env_resolution_edges() {
    use std::os::unix::fs::symlink;

    assert!(is_rustup_executable_name(OsStr::new("rustup")));
    assert!(is_rustup_executable_name(OsStr::new("rustup.exe")));
    assert!(is_rustup_executable_name(OsStr::new("RUSTUP.EXE")));
    assert!(!is_rustup_executable_name(OsStr::new("rustc")));

    let tmp = TempDir::new().expect("tempdir");
    let cargo_bin = tmp.path().join("cargo/bin");
    let sr = tmp.path().join("rustup_home/toolchains/nightly-x86_64");
    let sr_bin = sr.join("bin");
    let standalone_sr = tmp.path().join("standalone");
    let home_dir = tmp.path().join("home");
    fs::create_dir_all(&cargo_bin).expect("cargo_bin");
    fs::create_dir_all(&sr_bin).expect("sr_bin");
    fs::create_dir_all(sr.join("lib")).expect("sr_lib");
    fs::create_dir_all(standalone_sr.join("lib")).expect("standalone_lib");
    fs::create_dir_all(home_dir.join(".rustup")).expect("home_rustup");

    let real_rustup = tmp.path().join("real/rustup");
    fs::create_dir_all(real_rustup.parent().expect("parent")).expect("real");
    fs::write(&real_rustup, b"proxy").expect("real_rustup");
    let proxy_rustc = cargo_bin.join("rustc");
    symlink(&real_rustup, &proxy_rustc).expect("proxy_rustc");
    let direct_rustc = sr_bin.join("rustc");
    fs::write(&direct_rustc, b"direct").expect("direct_rustc");

    assert!(is_rustup_proxy_executable(&proxy_rustc));
    assert!(!is_rustup_proxy_executable(&direct_rustc));
    assert!(!is_rustup_proxy_executable(&tmp.path().join("missing")));

    // Proxy resolves to sysroot concrete binary when available.
    let canon_direct = fs::canonicalize(&direct_rustc).expect("canon direct");
    assert_eq!(
        canonicalize_preserving_rustup_proxy(&proxy_rustc, Some(&sr), "rustc").expect("pinned"),
        canon_direct
    );

    // Without concrete sysroot binary, keep symlink leaf under canon parent.
    let canon_proxy_parent = fs::canonicalize(&cargo_bin).expect("canon cargo_bin");
    assert_eq!(
        canonicalize_preserving_rustup_proxy_with_suffix(&proxy_rustc, None, "rustc", "")
            .expect("preserve leaf"),
        canon_proxy_parent.join("rustc")
    );
    // Proxy named literally `rustup` collapses to target binary.
    let rustup_link = cargo_bin.join("rustup");
    symlink(&real_rustup, &rustup_link).expect("rustup_link");
    assert_eq!(
        canonicalize_preserving_rustup_proxy(&rustup_link, None, "rustc").expect("rustup leaf"),
        fs::canonicalize(&real_rustup).expect("canon rustup")
    );

    // <rustup_home>/toolchains/<tc> overrides ambient env even via symlink.
    let sr_alias = tmp.path().join("sr_alias");
    symlink(&sr, &sr_alias).expect("sr_alias");
    let mut env_map: BTreeMap<&str, OsString> = BTreeMap::from([
        ("RUSTUP_HOME", OsString::from("/ambient/rustup")),
        ("RUSTUP_TOOLCHAIN", OsString::from("stable")),
        ("HOME", home_dir.as_os_str().to_os_string()),
    ]);
    let canon_rustup_home = fs::canonicalize(tmp.path().join("rustup_home")).expect("canon home");
    assert_eq!(
        resolve_rustup_env_for_sysroot_with_env(&sr_alias, |k| env_map.get(k).cloned()),
        (Some(canon_rustup_home.into_os_string()), Some(OsString::from("nightly-x86_64")))
    );

    // Standalone sysroot uses RUSTUP_HOME then ~/.rustup, ignoring empty vars.
    assert_eq!(
        resolve_rustup_env_for_sysroot_with_env(&standalone_sr, |k| env_map.get(k).cloned()),
        (Some(OsString::from("/ambient/rustup")), Some(OsString::from("stable")))
    );
    env_map.insert("RUSTUP_HOME", OsString::new());
    env_map.insert("RUSTUP_TOOLCHAIN", OsString::new());
    assert_eq!(
        resolve_rustup_env_for_sysroot_with_env(&standalone_sr, |k| env_map.get(k).cloned()),
        (Some(home_dir.join(".rustup").into_os_string()), None)
    );
}

#[cfg(unix)]
#[test]
fn verified_backing_sysroot_compiler_parity_and_invocation_edges() {
    use std::os::unix::fs::symlink;

    let tmp = TempDir::new().expect("tempdir");
    let canon_root = fs::canonicalize(tmp.path()).expect("canon tmp");
    let backing_sr = canon_root.join("backing_sr");
    let wrap_sr = canon_root.join("wrap_sr");
    let outside = canon_root.join("outside");
    let other_sr = canon_root.join("other_sr");
    for d in [
        backing_sr.join("bin"),
        backing_sr.join("lib/rustlib"),
        wrap_sr.join("bin"),
        wrap_sr.join("lib/rustlib"),
        outside.clone(),
        other_sr.join("bin"),
        other_sr.join("lib"),
    ] {
        fs::create_dir_all(&d).expect("mkdir");
    }

    let stub_body = format!("#!/bin/sh\necho '{}'\n", backing_sr.display());
    write_exec_stub(&backing_sr.join("bin/rustc"), &stub_body);
    write_exec_stub(&wrap_sr.join("bin/rustc"), &stub_body);
    fs::write(backing_sr.join("lib/rustlib/core.rlib"), b"rlib").expect("core");
    fs::write(outside.join("leak.rlib"), b"leak").expect("leak");

    // Direct sysroot without external symlinks returns Ok(None).
    assert_eq!(
        resolve_verified_backing_sysroot_with_suffix(&backing_sr, "").expect("direct"),
        None
    );
    assert!(sysroots_equivalent(&backing_sr, &backing_sr).expect("self eq"));
    assert!(!sysroots_equivalent(&backing_sr, &other_sr).expect("distinct"));

    // Verified symlinkJoin wrapper delegates lib/rustlib into backing_sr.
    symlink(backing_sr.join("lib/rustlib/core.rlib"), wrap_sr.join("lib/rustlib/core.rlib"))
        .expect("core link");
    assert_eq!(
        resolve_verified_backing_sysroot_with_suffix(&wrap_sr, "").expect("verified"),
        Some(backing_sr.clone())
    );
    assert!(sysroots_equivalent(&wrap_sr, &backing_sr).expect("wrap->back"));
    assert!(sysroots_equivalent_with_suffix(&backing_sr, &wrap_sr, "").expect("back->wrap"));
    assert!(
        compiler_matches_pinned_sysroot_with_suffix(&backing_sr.join("bin/rustc"), &wrap_sr, "")
            .expect("pinned matches backing")
    );
    assert!(
        !compiler_matches_pinned_sysroot_with_suffix(&backing_sr.join("bin/rustc"), &other_sr, "")
            .expect("mismatch other")
    );

    // Any escaping symlink outside wrapper and backing invalidates delegation.
    let leak_link = wrap_sr.join("lib/leak.rlib");
    symlink(outside.join("leak.rlib"), &leak_link).expect("leak link");
    assert_eq!(resolve_verified_backing_sysroot_with_suffix(&wrap_sr, "").expect("escaped"), None);
    assert!(!sysroots_equivalent(&wrap_sr, &backing_sr).expect("escaped eq"));
    assert!(
        !compiler_matches_pinned_sysroot_with_suffix(&backing_sr.join("bin/rustc"), &wrap_sr, "")
            .expect("escaped compiler")
    );
    fs::remove_file(&leak_link).expect("rm leak");

    // Cargo.lock symlink probe works when lib/ itself has no direct symlinks.
    fs::remove_file(wrap_sr.join("lib/rustlib/core.rlib")).expect("rm core");
    fs::create_dir_all(backing_sr.join("lib/rustlib/src/rust")).expect("src_rust");
    fs::create_dir_all(wrap_sr.join("lib/rustlib/src/rust")).expect("wrap src_rust");
    fs::write(backing_sr.join("lib/rustlib/src/rust/Cargo.lock"), b"lock").expect("lock");
    symlink(
        backing_sr.join("lib/rustlib/src/rust/Cargo.lock"),
        wrap_sr.join("lib/rustlib/src/rust/Cargo.lock"),
    )
    .expect("lock symlink");
    assert_eq!(
        resolve_verified_backing_sysroot_with_suffix(&wrap_sr, "").expect("src lock"),
        Some(backing_sr.clone())
    );

    // A rustup proxy in bin/rustc must not act as a backing wrapper.
    let proxy_wrap = canon_root.join("proxy_wrap");
    fs::create_dir_all(proxy_wrap.join("bin")).expect("proxy_bin");
    fs::create_dir_all(proxy_wrap.join("lib/rustlib")).expect("proxy_lib");
    let fake_rustup = outside.join("rustup");
    write_exec_stub(&fake_rustup, &stub_body);
    symlink(&fake_rustup, proxy_wrap.join("bin/rustc")).expect("proxy rustc link");
    symlink(backing_sr.join("lib/rustlib/core.rlib"), proxy_wrap.join("lib/rustlib/core.rlib"))
        .expect("proxy core link");
    assert_eq!(resolve_verified_backing_sysroot_with_suffix(&proxy_wrap, "").expect("proxy"), None);

    // Invocation PATH/dylib list helpers and atomic_write_file.
    let p1 = canon_root.join("p1");
    let p2 = canon_root.join("p2");
    assert_eq!(join_path_list_with_existing(&p1, Some(OsStr::new(""))).expect("empty"), p1);
    let joined = join_path_list_with_existing(&p1, Some(p2.as_os_str())).expect("pair");
    assert_eq!(env::split_paths(&joined).collect::<Vec<PathBuf>>(), vec![p1.clone(), p2.clone()]);
    assert_eq!(join_dylib_path_with_existing(&p1, Some(p2.as_os_str())), joined);
    let child_path = build_child_path(&p1).expect("child_path");
    assert_eq!(env::split_paths(&child_path).next(), Some(p1));

    let dest = canon_root.join("stamp.txt");
    atomic_write_file(&dest, b"first").expect("write first");
    atomic_write_file(&dest, b"second").expect("overwrite second");
    assert_eq!(fs::read(&dest).expect("read"), b"second");
    let no_parent = atomic_write_file(Path::new(""), b"x").unwrap_err();
    assert!(no_parent.contains("no parent"), "{no_parent}");
}
