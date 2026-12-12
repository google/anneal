// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

use cargo_anneal::sandbox::{
    ActiveSandbox, DEFAULT_MAX_INSPECTOR_RESULT_BYTES, MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES,
    MAX_INSPECTOR_RESULT_BYTES, MountSpec, PathMapper, SandboxRuntime, validate_and_promote_olean,
    validate_and_promote_olean_set, validate_and_promote_olean_set_with_digests,
    validate_dedicated_lean_stdlib_dir, validate_dedicated_toolchain_lib_dir,
    validate_inspector_result, validate_inspector_result_with_cap,
    validate_max_inspector_result_bytes, validate_toolchain_mount_dir,
};
use sha2::{Digest as _, Sha256};

fn sha256_hex(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn assert_err_has<T: std::fmt::Debug>(res: Result<T, impl std::fmt::Display>, needle: &str) {
    let msg = res.expect_err("expected failure").to_string();
    assert!(msg.contains(needle), "expected error containing {needle:?}, got: {msg:?}");
}

fn test_runtime(
    backend: ActiveSandbox,
    tc_dir: PathBuf,
    exec_lean: PathBuf,
    needs_nix_store: bool,
) -> SandboxRuntime {
    SandboxRuntime {
        backend,
        bwrap_path: Some(PathBuf::from("/usr/bin/bwrap")),
        bwrap_seccomp_active: true,
        bwrap_disable_userns: true,
        exec_lean,
        toolchain_dir: tc_dir,
        toolchain_ro_mounts: Vec::new(),
        extra_toolchain_mounts: Vec::new(),
        pt_interp_paths: Vec::new(),
        pt_interp_lib_dirs: Vec::new(),
        needs_nix_store,
        landlock_abi: 3,
    }
}

#[cfg(unix)]
fn mkfifo_at(path: &Path) {
    use std::ffi::CString;
    let c_path = CString::new(path.to_str().unwrap()).unwrap();
    // SAFETY: `c_path` is NUL-terminated and points into our test tempdir.
    let rc = unsafe { libc::mkfifo(c_path.as_ptr(), 0o600) };
    assert_eq!(rc, 0, "mkfifo failed: {}", std::io::Error::last_os_error());
}

#[test]
fn validate_max_inspector_result_bytes_and_path_mapper_edges() {
    assert_eq!(MAX_INSPECTOR_RESULT_BYTES, DEFAULT_MAX_INSPECTOR_RESULT_BYTES);
    assert_eq!(DEFAULT_MAX_INSPECTOR_RESULT_BYTES, 64 * 1024 * 1024);
    assert_eq!(MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES, 1024 * 1024 * 1024);

    assert_err_has(validate_max_inspector_result_bytes(0), "at least 1");
    assert_eq!(validate_max_inspector_result_bytes(1).unwrap(), 1);
    assert_eq!(
        validate_max_inspector_result_bytes(DEFAULT_MAX_INSPECTOR_RESULT_BYTES).unwrap(),
        DEFAULT_MAX_INSPECTOR_RESULT_BYTES
    );
    assert_eq!(
        validate_max_inspector_result_bytes(MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES).unwrap(),
        MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES
    );
    assert_err_has(
        validate_max_inspector_result_bytes(MAX_CONFIGURABLE_INSPECTOR_RESULT_BYTES + 1),
        "exceeds hard ceiling",
    );

    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let tc_dir = root.join("tc");
    let exec_lean = tc_dir.join("bin/lean");
    let dir_a = root.join("a");
    let dir_a_sub = dir_a.join("sub");
    let dir_ab = root.join("ab");
    let out_dir = root.join("out");
    let work_dir = root.join("work");
    for d in [&dir_a_sub, &dir_ab, &out_dir, &work_dir] {
        fs::create_dir_all(d).unwrap();
    }
    let ro = [
        MountSpec { host: dir_a.clone(), child: PathBuf::from("/ro/a") },
        MountSpec { host: dir_a_sub.clone(), child: PathBuf::from("/ro/sub") },
    ];
    let rw_out = MountSpec { host: out_dir.clone(), child: PathBuf::from("/out") };
    let rw_tmp = MountSpec { host: work_dir.clone(), child: PathBuf::from("/work") };

    // Overlapping mounts pick longest host prefix; sibling /ab is excluded.
    let bwrap_rt = test_runtime(ActiveSandbox::LinuxBwrap, tc_dir.clone(), exec_lean.clone(), true);
    let bwrap_map = PathMapper::new(&bwrap_rt, &ro, &rw_out, &rw_tmp);
    assert_eq!(bwrap_map.map_str(&dir_a).unwrap(), "/ro/a");
    assert_eq!(bwrap_map.map_str(&dir_a.join("f.lean")).unwrap(), "/ro/a/f.lean");
    assert_eq!(bwrap_map.map_str(&dir_a_sub.join("g.lean")).unwrap(), "/ro/sub/g.lean");
    assert_eq!(bwrap_map.map_path(&tc_dir).unwrap(), Path::new("/toolchain"));
    assert_eq!(bwrap_map.map_path(&exec_lean).unwrap(), Path::new("/toolchain/bin/lean"));
    assert_eq!(bwrap_map.map_path(Path::new("/nix/store/x")).unwrap(), Path::new("/nix/store/x"));

    for outside in [dir_ab.join("secret"), PathBuf::from("/etc/passwd"), dir_a.join("../ab")] {
        assert_err_has(bwrap_map.map_path(&outside), "outside all mounted sandbox roots");
    }

    // Without needs_nix_store, /nix/store is outside mounted sandbox roots.
    let no_nix_rt =
        test_runtime(ActiveSandbox::LinuxBwrap, tc_dir.clone(), exec_lean.clone(), false);
    assert_err_has(
        PathMapper::new(&no_nix_rt, &ro, &rw_out, &rw_tmp).map_path(Path::new("/nix/store/x")),
        "outside all mounted sandbox roots",
    );

    // Tier 2 Landlock preserves host paths for mounts and rejects others.
    let ll_rt =
        test_runtime(ActiveSandbox::LinuxLandlockSeccomp, tc_dir.clone(), exec_lean.clone(), false);
    let ll_map = PathMapper::new(&ll_rt, &ro, &rw_out, &rw_tmp);
    assert_eq!(ll_map.map_path(&dir_a_sub.join("g.lean")).unwrap(), dir_a_sub.join("g.lean"));
    assert_err_has(ll_map.map_path(&dir_ab.join("secret")), "outside all mounted sandbox roots");

    // Unsandboxed returns paths verbatim without failing on outside targets.
    let none_rt = test_runtime(ActiveSandbox::None, tc_dir, exec_lean, false);
    assert_eq!(
        PathMapper::new(&none_rt, &ro, &rw_out, &rw_tmp).map_path(&dir_ab.join("secret")).unwrap(),
        dir_ab.join("secret")
    );

    #[cfg(unix)]
    {
        let inside_link = dir_a.join("link.lean");
        let outside_link = dir_a.join("escape.lean");
        let target_in = dir_a_sub.join("real.lean");
        let target_out = dir_ab.join("real.lean");
        fs::write(&target_in, b"").unwrap();
        fs::write(&target_out, b"").unwrap();
        std::os::unix::fs::symlink(&target_in, &inside_link).unwrap();
        std::os::unix::fs::symlink(&target_out, &outside_link).unwrap();
        assert_eq!(bwrap_map.map_path(&inside_link).unwrap(), Path::new("/ro/a/link.lean"));
        assert_eq!(bwrap_map.map_path(&outside_link).unwrap(), Path::new("/ro/a/escape.lean"));
        assert_eq!(ll_map.map_path(&inside_link).unwrap(), inside_link);
        // Unknown symlink outside any mount still canonicalizes back if safe.
        let unmounted_link = root.join("alias.lean");
        std::os::unix::fs::symlink(&target_in, &unmounted_link).unwrap();
        assert_eq!(bwrap_map.map_path(&unmounted_link).unwrap(), Path::new("/ro/sub/real.lean"));
        assert_eq!(ll_map.map_path(&unmounted_link).unwrap(), target_in);
    }
}

#[test]
fn mount_dir_and_dedicated_stdlib_lib_validators() {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let stage = root.join("stage");
    let dedicated = root.join("tc/prefix");
    fs::create_dir_all(&stage).unwrap();
    fs::create_dir_all(&dedicated).unwrap();

    assert_err_has(validate_toolchain_mount_dir(Path::new("rel/tc"), None, "tc"), "non-absolute");
    for broad in ["/", "/a", "/usr", "/usr/local", "/var", "/var/tmp", "/home", "/etc", "/tmp"] {
        assert_err_has(
            validate_toolchain_mount_dir(Path::new(broad), None, "tc"),
            "broad host path",
        );
    }
    // Overlaps with stage_root (equal, ancestor, descendant).
    for overlap in [stage.as_path(), root.as_path(), stage.join("sub").as_path()] {
        assert_err_has(
            validate_toolchain_mount_dir(overlap, Some(&stage), "tc"),
            "overlapping staging directory",
        );
    }
    let is_broad = |d: &Path| {
        let n = d.components().filter(|c| matches!(c, std::path::Component::Normal(_))).count();
        let list = "/bin /boot /dev /etc /home /mnt /media /opt /proc /root /run /sbin /srv \
                    /sys /tmp /usr /usr/bin /usr/local /usr/local/bin /usr/share /Users /var \
                    /var/tmp";
        n < 2 || list.split_ascii_whitespace().any(|b| d == Path::new(b))
    };
    let canon_home = std::env::var_os("HOME").filter(|v| !v.is_empty()).map(|v| {
        let r = PathBuf::from(v);
        fs::canonicalize(&r).unwrap_or(r)
    });
    if let Some(ref ch) = canon_home {
        let exp = if is_broad(ch) { "broad host path" } else { "HOME directory" };
        assert_err_has(validate_toolchain_mount_dir(ch, None, "tc"), exp);
    }
    if let Ok(cwd) = std::env::current_dir() {
        let cc = fs::canonicalize(&cwd).unwrap_or(cwd);
        let exp = if is_broad(&cc) {
            "broad host path"
        } else if canon_home.as_ref().is_some_and(|ch| ch.starts_with(&cc)) {
            "HOME directory"
        } else {
            "working directory"
        };
        assert_err_has(validate_toolchain_mount_dir(&cc, None, "tc"), exp);
    }
    validate_toolchain_mount_dir(&dedicated, Some(&stage), "tc").unwrap();

    // Lean stdlib validator (`lib/lean`).
    let lib_dir = dedicated.join("lib");
    let lib_lean = lib_dir.join("lean");
    fs::create_dir_all(&lib_lean).unwrap();
    assert_err_has(validate_dedicated_lean_stdlib_dir(&lib_lean, Some(&stage)), "Init.olean");
    fs::write(lib_lean.join("Init.olean"), b"olean\x02").unwrap();
    fs::create_dir_all(lib_lean.join("Init/Sub")).unwrap();
    fs::create_dir_all(lib_lean.join("cmake")).unwrap();
    fs::write(lib_lean.join("Init/Core.olean"), b"olean\x02").unwrap();
    fs::write(lib_lean.join("cmake/Lean.cmake"), b"").unwrap();
    fs::write(lib_lean.join("libliblean.so.1"), b"").unwrap();
    validate_dedicated_lean_stdlib_dir(&lib_lean, Some(&stage)).unwrap();

    // Toolchain lib validator (`lib/`).
    fs::create_dir_all(lib_dir.join("clang")).unwrap();
    fs::write(lib_dir.join("libstdc++.so.6"), b"").unwrap();
    fs::write(lib_dir.join("crtbegin.o"), b"").unwrap();
    fs::write(lib_dir.join("libc++.modules.json"), b"{}").unwrap();
    validate_dedicated_toolchain_lib_dir(&lib_dir, Some(&stage)).unwrap();

    // Reject hidden entries, unexpected subdirs, unexpected files, and escapes.
    let (bad_file, bad_dir, hidden) =
        (lib_lean.join("evil.txt"), lib_lean.join("lowercase"), lib_lean.join(".secret"));
    fs::write(&bad_file, b"x").unwrap();
    assert_err_has(validate_dedicated_lean_stdlib_dir(&lib_lean, None), "unexpected file");
    fs::remove_file(&bad_file).unwrap();
    fs::create_dir_all(&bad_dir).unwrap();
    assert_err_has(validate_dedicated_lean_stdlib_dir(&lib_lean, None), "unexpected directory");
    fs::remove_dir(&bad_dir).unwrap();
    fs::write(&hidden, b"x").unwrap();
    assert_err_has(validate_dedicated_lean_stdlib_dir(&lib_lean, None), "hidden entry");
    fs::remove_file(&hidden).unwrap();

    let (bad_sub, bad_lib_file) = (lib_dir.join("python3"), lib_dir.join("notes.txt"));
    fs::create_dir_all(&bad_sub).unwrap();
    assert_err_has(validate_dedicated_toolchain_lib_dir(&lib_dir, None), "unexpected subdirectory");
    fs::remove_dir(&bad_sub).unwrap();
    fs::write(&bad_lib_file, b"x").unwrap();
    assert_err_has(validate_dedicated_toolchain_lib_dir(&lib_dir, None), "unexpected file");
    fs::remove_file(&bad_lib_file).unwrap();

    #[cfg(unix)]
    {
        let outside = root.join("outside.olean");
        fs::write(&outside, b"olean\x02").unwrap();
        let esc = lib_lean.join("Escape.olean");
        std::os::unix::fs::symlink(&outside, &esc).unwrap();
        assert_err_has(validate_dedicated_lean_stdlib_dir(&lib_lean, None), "escaping symlink");
        fs::remove_file(&esc).unwrap();

        let esc_lib = lib_dir.join("clang/esc.a");
        std::os::unix::fs::symlink(&outside, &esc_lib).unwrap();
        assert_err_has(validate_dedicated_toolchain_lib_dir(&lib_dir, None), "escaping symlink");
        fs::remove_file(&esc_lib).unwrap();
    }
}

#[test]
fn door1_olean_and_set_promotion_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let out = tmp.path().join("out");
    let dst = tmp.path().join("dst");
    fs::create_dir_all(&out).unwrap();

    // Valid promotion hashes exact bytes, promotes atomically, and marks 0o444.
    let valid_bytes = b"olean\x02payload-bytes";
    fs::write(out.join("Foo.olean"), valid_bytes).unwrap();
    let dest_file = dst.join("nested/Foo.olean");
    let digest = validate_and_promote_olean(&out, "Foo.olean", &dest_file).unwrap();
    assert_eq!(digest, sha256_hex(valid_bytes));
    assert!(!out.join("Foo.olean").exists());
    assert_eq!(fs::read(&dest_file).unwrap(), valid_bytes);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        assert_eq!(fs::metadata(&dest_file).unwrap().permissions().mode() & 0o777, 0o444);
    }

    // Rejects empty dir, wrong name, bad header/magic, and dir target.
    let promote = || validate_and_promote_olean(&out, "Foo.olean", &dest_file);
    assert_err_has(promote(), "unexpected compiler");
    fs::write(out.join("Bar.olean"), valid_bytes).unwrap();
    assert_err_has(promote(), "unexpected compiler outputs");
    fs::remove_file(out.join("Bar.olean")).unwrap();
    fs::write(out.join("Foo.olean"), b"olean").unwrap();
    assert_err_has(promote(), "truncated");
    fs::write(out.join("Foo.olean"), b"olean\x03").unwrap();
    assert_err_has(promote(), "unsupported or malformed .olean header");
    fs::remove_file(out.join("Foo.olean")).unwrap();
    fs::create_dir_all(out.join("Foo.olean")).unwrap();
    assert_err_has(promote(), "not a regular file");
    fs::remove_dir_all(&out).unwrap();
    fs::create_dir_all(&out).unwrap();

    #[cfg(unix)]
    {
        let target = tmp.path().join("real.olean");
        fs::write(&target, valid_bytes).unwrap();
        let foo = out.join("Foo.olean");
        std::os::unix::fs::symlink(&target, &foo).unwrap();
        assert_err_has(promote(), "rejected on open");
        fs::remove_file(&foo).unwrap();
        std::fs::hard_link(&target, &foo).unwrap();
        assert_err_has(promote(), "hardlink count");
        fs::remove_file(&foo).unwrap();
        mkfifo_at(&foo);
        assert_err_has(promote(), "not a regular file");
        fs::remove_file(&foo).unwrap();
    }

    // Module set promotes allowed_promote with digests and discards .ir.
    let ps = BTreeSet::from(["M.olean".to_owned(), "M.olean.server".to_owned()]);
    let ds = BTreeSet::from(["M.ir".to_owned(), "M.ir.sig".to_owned()]);
    let set_dst = tmp.path().join("set_dst");
    fs::write(out.join("M.olean"), b"olean\x02mod").unwrap();
    fs::write(out.join("M.olean.server"), b"olean\x02srv").unwrap();
    fs::write(out.join("M.ir"), b"discarded-ir").unwrap();
    let map =
        validate_and_promote_olean_set_with_digests(&out, &ps, &ds, "M.olean", &set_dst).unwrap();
    for (f, bytes) in [("M.olean", b"olean\x02mod"), ("M.olean.server", b"olean\x02srv")] {
        assert_eq!(map.get(&set_dst.join(f)).map(String::as_str), Some(sha256_hex(bytes).as_str()));
    }
    assert!(!out.join("M.ir").exists() && !set_dst.join("M.ir").exists());

    // Missing required primary .olean or unexpected file promotes nothing.
    let fail_dst = tmp.path().join("fail_dst");
    fs::write(out.join("M.olean.server"), b"olean\x02srv").unwrap();
    assert_err_has(
        validate_and_promote_olean_set(&out, &ps, &ds, "M.olean", &fail_dst),
        "omitted required output M.olean",
    );
    fs::write(out.join("M.olean"), b"olean\x02mod").unwrap();
    fs::write(out.join("sneaky.txt"), b"x").unwrap();
    assert_err_has(
        validate_and_promote_olean_set(&out, &ps, &ds, "M.olean", &fail_dst),
        "unexpected compiler output sneaky.txt",
    );
    assert!(!fail_dst.exists());
}

#[test]
fn door2_inspector_result_validation_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let out = tmp.path().join("insp_out");
    fs::create_dir_all(&out).unwrap();

    assert_eq!(validate_inspector_result(&out, "result.json").unwrap(), None);
    let payload = br#"{"ok":123}"#;
    fs::write(out.join("result.json"), payload).unwrap();
    assert_eq!(
        validate_inspector_result_with_cap(&out, "result.json", 10).unwrap().unwrap(),
        payload
    );
    assert_err_has(validate_inspector_result_with_cap(&out, "result.json", 9), "exceeds size cap");
    assert_err_has(validate_inspector_result_with_cap(&out, "result.json", 0), "at least 1");

    fs::write(out.join("extra.json"), b"{}").unwrap();
    assert_err_has(validate_inspector_result(&out, "result.json"), "unexpected inspector outputs");
    fs::remove_file(out.join("extra.json")).unwrap();
    fs::remove_file(out.join("result.json")).unwrap();
    fs::write(out.join("other.json"), payload).unwrap();
    assert_err_has(validate_inspector_result(&out, "result.json"), "unexpected inspector outputs");
    fs::remove_file(out.join("other.json")).unwrap();

    #[cfg(unix)]
    {
        let target = tmp.path().join("outside.json");
        fs::write(&target, b"{}").unwrap();
        let sym = out.join("result.json");
        std::os::unix::fs::symlink(&target, &sym).unwrap();
        assert_err_has(validate_inspector_result(&out, "result.json"), "rejected on open");
        fs::remove_file(&sym).unwrap();

        mkfifo_at(&out.join("result.json"));
        assert_err_has(validate_inspector_result(&out, "result.json"), "not a regular file");
    }
}
