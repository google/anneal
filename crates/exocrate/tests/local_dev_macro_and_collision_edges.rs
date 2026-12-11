// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! External integration tests for `exocrate`: empty-prefix configs, 255-byte
//! path bounds, archive ancestor-file collisions, `Location::LocalDev`,
//! `Source::Local`, and destination/lock collision guards.

#![forbid(unsafe_code)]

use std::io::ErrorKind;

use exocrate::{
    Config, DynamicConfig, RemoteArchive, check_path_component, macro_util,
    verify_and_read_tar_zst_entries,
};

#[cfg(feature = "host-fetch")]
const FIXTURE_TAR_ZST: &[u8] = include_bytes!("my-tool-deps.tar.zst");

exocrate::config! {
    const EMPTY_FILES_CFG: Config = Config {
        rel_dir_path: [],
        versioned_files: &[],
    };
}

exocrate::config! {
    const TOOL_FILE_CFG: Config = Config {
        rel_dir_path: [".tool"],
        versioned_files: &["my-tool-deps.tar.zst"],
    };
}

fn wrap_raw_zstd(payload: &[u8]) -> Vec<u8> {
    const MAX_RAW_BLOCK: usize = 128 * 1024;
    let mut out = Vec::new();
    out.extend_from_slice(&0xFD2F_B528u32.to_le_bytes());
    out.push(0xA0);
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    let mut offset = 0;
    while offset < payload.len() {
        let end = (offset + MAX_RAW_BLOCK).min(payload.len());
        let chunk = &payload[offset..end];
        let is_last = end == payload.len();
        let header = ((chunk.len() as u32) << 3) | u32::from(is_last);
        out.extend_from_slice(&header.to_le_bytes()[..3]);
        out.extend_from_slice(chunk);
        offset = end;
    }
    out
}

type TarEntry<'a> = (&'a [u8], tar::EntryType, &'a [u8]);

fn build_raw_tar(entries: &[TarEntry<'_>]) -> Vec<u8> {
    let mut tar_bytes = Vec::new();
    {
        let mut builder = tar::Builder::new(&mut tar_bytes);
        for &(raw_name, entry_type, content) in entries {
            let mut header = tar::Header::new_gnu();
            header.set_entry_type(entry_type);
            header.set_mode(if entry_type.is_dir() { 0o755 } else { 0o644 });
            header.set_size(if entry_type.is_file() { content.len() as u64 } else { 0 });
            let name_field = &mut header.as_gnu_mut().unwrap().name;
            let copy_len = raw_name.len().min(name_field.len());
            name_field[..copy_len].copy_from_slice(&raw_name[..copy_len]);
            header.set_cksum();
            builder.append(&header, content).unwrap();
        }
        builder.finish().unwrap();
    }
    tar_bytes
}

#[test]
fn empty_prefix_max_component_and_remote_archive_edges() {
    assert!(EMPTY_FILES_CFG.rel_dir_path().is_empty());
    assert_eq!(EMPTY_FILES_CFG.version_slug().len(), 64);
    assert_eq!(TOOL_FILE_CFG.rel_dir_path(), &[".tool"]);
    assert_ne!(EMPTY_FILES_CFG.version_slug(), TOOL_FILE_CFG.version_slug());

    let single = Config::new(&[], "solo_v1");
    assert!(single.rel_dir_path().is_empty());
    assert_eq!(single.version_slug(), "solo_v1");

    let dyn_single = DynamicConfig::try_new(std::iter::empty::<&str>(), "solo_v1").unwrap();
    assert!(dyn_single.rel_dir_path().is_empty());
    assert_eq!(dyn_single.version_slug(), "solo_v1");

    let max_ok = "b".repeat(255);
    assert!(check_path_component(&max_ok).is_ok());
    assert_eq!(DynamicConfig::try_new([max_ok.as_str()], "v").unwrap().rel_dir_path(), &[max_ok]);
    let too_long = "b".repeat(256);
    assert!(check_path_component(&too_long).is_err());

    // Interior spaces/dots remain valid; spaced Windows stems are rejected.
    for valid in ["a.b c", "lpt10", "com10"] {
        assert!(check_path_component(valid).is_ok(), "expected valid: {valid:?}");
    }
    for invalid in ["lpt0", "COM0", "NUL .txt", "aux   .bin"] {
        assert!(check_path_component(invalid).is_err(), "expected invalid: {invalid:?}");
    }

    let remote = RemoteArchive {
        url: "https://example.invalid/tool.tar.zst",
        sha256: macro_util::decode_hex(EMPTY_FILES_CFG.version_slug()).unwrap(),
    };
    assert_eq!(
        std::str::from_utf8(&macro_util::encode_hex::<32, 64>(&remote.sha256)).unwrap(),
        EMPTY_FILES_CFG.version_slug()
    );
}

#[test]
fn archive_normalization_and_ancestor_file_collisions() {
    let normalized = wrap_raw_zstd(&build_raw_tar(&[
        (b"./dir/", tar::EntryType::Directory, b""),
        (b"dir//sub/", tar::EntryType::Directory, b""),
        (b"./dir//sub/hello.txt", tar::EntryType::Regular, b"world"),
    ]));
    let entries = verify_and_read_tar_zst_entries(normalized.as_slice(), None).unwrap();
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].path, "dir/sub/hello.txt");
    assert_eq!(entries[0].bytes, b"world");

    // Reject file placed beneath an existing file, absolute path, and dot file.
    for (bad_entries, label) in [
        (
            &[
                (b"bin/tool".as_slice(), tar::EntryType::Regular, b"bin".as_slice()),
                (b"bin/tool/sub".as_slice(), tar::EntryType::Regular, b"sub".as_slice()),
            ][..],
            "file-under-file",
        ),
        (&[(b"/etc/passwd".as_slice(), tar::EntryType::Regular, b"x".as_slice())][..], "absolute"),
        (&[(b"./".as_slice(), tar::EntryType::Regular, b"x".as_slice())][..], "dot-file"),
    ] {
        let tar_zst = wrap_raw_zstd(&build_raw_tar(bad_entries));
        let err = verify_and_read_tar_zst_entries(tar_zst.as_slice(), None).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::InvalidData, "{label}: {err}");
    }
}

#[cfg(feature = "host-fetch")]
#[test]
fn host_fetch_source_local_install_and_corruption_guards() {
    use std::fs;

    use exocrate::{Location, ResolvedOrInstalled, Source};

    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let archive = base.join("local.tar.zst");
    fs::write(&archive, FIXTURE_TAR_ZST).unwrap();

    let cache = base.join("cache");
    let cfg = Config::new(&[".exo"], "local_v1");
    let (dir1, st1) = cfg
        .resolve_installation_dir_or_install(
            Location::Custom(cache.clone()),
            Source::Local(archive.clone()),
        )
        .unwrap();
    assert_eq!(st1, ResolvedOrInstalled::NewlyInstalled);
    assert!(dir1.is_dir());

    let (dir2, st2) = cfg
        .resolve_installation_dir_or_install(
            Location::Custom(cache.clone()),
            Source::Local(archive),
        )
        .unwrap();
    assert_eq!((dir2, st2), (dir1.clone(), ResolvedOrInstalled::ResolvedExisting));
    assert_eq!(cfg.resolve_installation_dir(Location::Custom(cache.clone())).unwrap(), dir1);

    // Corrupt and missing `Source::Local` archives fail before promoting dst.
    let corrupt = base.join("corrupt.tar.zst");
    fs::write(&corrupt, b"not-zstd").unwrap();
    let cfg_bad = Config::new(&[".exo"], "bad_v1");
    assert!(
        cfg_bad
            .resolve_installation_dir_or_install(
                Location::Custom(cache.clone()),
                Source::Local(corrupt),
            )
            .is_err()
    );
    assert!(!cache.join(".exo/bad_v1").exists());

    let err_missing = cfg_bad
        .resolve_installation_dir_or_install(
            Location::Custom(cache.clone()),
            Source::Local(base.join("absent.tar.zst")),
        )
        .unwrap_err();
    assert_eq!(err_missing.kind(), ErrorKind::NotFound);
    assert!(!cache.join(".exo/bad_v1").exists());
}

#[cfg(feature = "host-fetch")]
#[test]
fn host_fetch_destination_ancestor_and_lock_collision_guards() {
    use std::fs;

    use exocrate::{Location, Source};

    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let archive = base.join("local.tar.zst");
    fs::write(&archive, FIXTURE_TAR_ZST).unwrap();

    // Existing regular file at destination fails closed without clobbering.
    let file_cache = base.join("file_cache");
    let cfg = DynamicConfig::try_new(["sub"], "v1").unwrap();
    fs::create_dir_all(file_cache.join("sub")).unwrap();
    let file_dst = file_cache.join("sub/v1");
    fs::write(&file_dst, b"keep-me").unwrap();
    assert_eq!(
        cfg.resolve_installation_dir(Location::Custom(file_cache.clone())).unwrap_err().kind(),
        ErrorKind::AlreadyExists
    );
    assert_eq!(
        cfg.resolve_installation_dir_or_install(
            Location::Custom(file_cache),
            Source::Local(archive.clone()),
        )
        .unwrap_err()
        .kind(),
        ErrorKind::AlreadyExists
    );
    assert_eq!(fs::read(&file_dst).unwrap(), b"keep-me");

    // Non-directory intermediate ancestor fails without promoting destination.
    let anc_cache = base.join("anc_cache");
    fs::create_dir_all(&anc_cache).unwrap();
    fs::write(anc_cache.join("sub"), b"blocking-file").unwrap();
    let err_anc = cfg
        .resolve_installation_dir_or_install(
            Location::Custom(anc_cache.clone()),
            Source::Local(archive.clone()),
        )
        .unwrap_err();
    assert!(
        matches!(err_anc.kind(), ErrorKind::NotADirectory | ErrorKind::AlreadyExists),
        "unexpected ancestor collision error: {err_anc}"
    );
    assert_eq!(fs::read(anc_cache.join("sub")).unwrap(), b"blocking-file");

    // Pre-existing directory lock path fails with InvalidInput.
    let lock_cache = base.join("lock_cache");
    fs::create_dir_all(lock_cache.join("sub/v1.lock")).unwrap();
    assert_eq!(
        cfg.resolve_installation_dir_or_install(
            Location::Custom(lock_cache.clone()),
            Source::Local(archive.clone()),
        )
        .unwrap_err()
        .kind(),
        ErrorKind::InvalidInput
    );
    assert!(!lock_cache.join("sub/v1").exists());

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        use exocrate::ResolvedOrInstalled;

        // Dangling dst symlink: resolve fails, install fails AlreadyExists.
        let sym_cache = base.join("sym_cache");
        fs::create_dir_all(sym_cache.join("sub")).unwrap();
        let sym_dst = sym_cache.join("sub/v1");
        symlink(base.join("missing_target"), &sym_dst).unwrap();
        assert_eq!(
            cfg.resolve_installation_dir(Location::Custom(sym_cache.clone())).unwrap_err().kind(),
            ErrorKind::NotFound
        );
        assert_eq!(
            cfg.resolve_installation_dir_or_install(
                Location::Custom(sym_cache.clone()),
                Source::Local(archive.clone()),
            )
            .unwrap_err()
            .kind(),
            ErrorKind::AlreadyExists
        );

        // Dangling symlink ancestor also fails with AlreadyExists.
        let anc_sym_cache = base.join("anc_sym_cache");
        fs::create_dir_all(&anc_sym_cache).unwrap();
        symlink(base.join("missing_anc"), anc_sym_cache.join("sub")).unwrap();
        assert_eq!(
            cfg.resolve_installation_dir_or_install(
                Location::Custom(anc_sym_cache),
                Source::Local(archive.clone()),
            )
            .unwrap_err()
            .kind(),
            ErrorKind::AlreadyExists
        );

        // Symlink to an existing directory resolves as ResolvedExisting.
        let dir_target = base.join("real_dir");
        fs::create_dir_all(&dir_target).unwrap();
        fs::remove_file(&sym_dst).unwrap();
        symlink(&dir_target, &sym_dst).unwrap();
        let (resolved, st) = cfg
            .resolve_installation_dir_or_install(
                Location::Custom(sym_cache.clone()),
                Source::Local(archive),
            )
            .unwrap();
        assert_eq!((resolved, st), (sym_dst.clone(), ResolvedOrInstalled::ResolvedExisting));
        assert_eq!(cfg.resolve_installation_dir(Location::Custom(sym_cache)).unwrap(), sym_dst);
    }
}

#[cfg(feature = "host-fetch")]
#[test]
fn host_fetch_local_dev_location_resolution() {
    use std::{env, fs, process::Command};

    use exocrate::{Location, ResolvedOrInstalled, Source};

    if let Some(mode) = env::var_os("ANNEAL_EXOCRATE_LOCAL_DEV_CHILD") {
        let base = fs::canonicalize(env::current_dir().unwrap()).unwrap();
        let archive = base.join("local.tar.zst");
        let cfg = Config::new(&[".exo_local"], "dev_v1");
        let expected = match mode.to_str().unwrap() {
            "manifest" => base.join("manifest_root/target/.exo_local/dev_v1"),
            "cwd" => base.join("target/.exo_local/dev_v1"),
            other => panic!("unexpected child mode: {other}"),
        };
        assert_eq!(
            cfg.resolve_installation_dir(Location::LocalDev).unwrap_err().kind(),
            ErrorKind::NotFound
        );
        let (installed, st) = cfg
            .resolve_installation_dir_or_install(Location::LocalDev, Source::Local(archive))
            .unwrap();
        assert_eq!((installed, st), (expected.clone(), ResolvedOrInstalled::NewlyInstalled));
        assert_eq!(cfg.resolve_installation_dir(Location::LocalDev).unwrap(), expected);
        return;
    }

    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    fs::write(base.join("local.tar.zst"), FIXTURE_TAR_ZST).unwrap();
    fs::create_dir_all(base.join("manifest_root")).unwrap();

    for (mode, manifest_env, expected_dir) in [
        (
            "manifest",
            base.join("manifest_root").into_os_string(),
            base.join("manifest_root/target/.exo_local/dev_v1"),
        ),
        ("cwd", std::ffi::OsString::new(), base.join("target/.exo_local/dev_v1")),
    ] {
        let out = Command::new(env::current_exe().unwrap())
            .current_dir(&base)
            .arg("--exact")
            .arg("host_fetch_local_dev_location_resolution")
            .arg("--nocapture")
            .env("ANNEAL_EXOCRATE_LOCAL_DEV_CHILD", mode)
            .env("CARGO_MANIFEST_DIR", manifest_env)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success(),
            "child {mode} failed: stdout={stdout} stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(stdout.contains("1 passed"), "child {mode} ran 0 tests: {stdout}");
        assert!(expected_dir.is_dir(), "child {mode} did not install {expected_dir:?}");
    }
}
