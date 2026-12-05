// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    io::ErrorKind,
    panic::{AssertUnwindSafe, catch_unwind},
};

use exocrate::{
    Config, DynamicConfig,
    macro_util::{decode_hex, encode_hex, pack},
};

#[test]
fn pack_and_hex_encoding_edges() {
    // Verify little-endian `pack` across 0..=16 bytes and 17-byte panic bound.
    assert_eq!(pack(""), 0);
    assert_eq!(pack("a"), 0x61);
    assert_eq!(pack("ab"), 0x6261);
    assert_eq!(pack("0123456789abcdef"), u128::from_le_bytes(*b"0123456789abcdef"));
    assert!(catch_unwind(|| pack("0123456789abcdefg")).is_err());

    // Verify `encode_hex` and `decode_hex` round-trip including boundary bytes.
    let mut raw = [0u8; 32];
    raw[0] = 0x00;
    raw[1] = 0x09;
    raw[2] = 0x0a;
    raw[3] = 0x0f;
    raw[4] = 0x90;
    raw[5] = 0xa0;
    raw[6] = 0xf0;
    raw[31] = 0xff;
    let encoded = encode_hex::<32, 64>(&raw);
    let encoded_str = std::str::from_utf8(&encoded).unwrap();
    assert_eq!(decode_hex(encoded_str), Some(raw));

    // Accept uppercase and mixed-case 64-char hex strings.
    let upper = encoded_str.to_ascii_uppercase();
    assert_eq!(decode_hex(&upper), Some(raw));
    let mixed = format!("{}{}", &upper[..32], &encoded_str[32..]);
    assert_eq!(decode_hex(&mixed), Some(raw));

    // Reject lengths != 64 and non-hex ASCII bounds in high and low nibbles.
    assert!(decode_hex("").is_none());
    assert!(decode_hex(&encoded_str[..63]).is_none());
    assert!(decode_hex(&format!("{encoded_str}0")).is_none());
    for bad_ch in ['/', ':', '@', 'G', '`', 'g'] {
        let bad_hi = format!("{bad_ch}{}", &encoded_str[1..]);
        let bad_lo = format!("0{bad_ch}{}", &encoded_str[2..]);
        assert!(decode_hex(&bad_hi).is_none(), "hi={bad_ch:?}");
        assert!(decode_hex(&bad_lo).is_none(), "lo={bad_ch:?}");
    }
}

#[test]
fn config_and_dynamic_config_validation_edges() {
    let cfg = Config::new(&["anneal", "tool"], "v1");
    assert_eq!(cfg.rel_dir_path(), &["anneal", "tool"]);
    assert_eq!(cfg.version_slug(), "v1");

    // Empty slice `rel_dir_path` is valid; component boundary at 255 vs 256.
    let empty_dirs: [&str; 0] = [];
    let dyn_empty = DynamicConfig::try_new(empty_dirs, "slug-ok").unwrap();
    assert!(dyn_empty.rel_dir_path().is_empty());
    assert_eq!(dyn_empty.version_slug(), "slug-ok");

    let max_comp = "a".repeat(255);
    let dyn_255 = DynamicConfig::try_new([max_comp.as_str(), "a b", "COM10"], "console").unwrap();
    assert_eq!(dyn_255.rel_dir_path().len(), 3);
    let too_long = "a".repeat(256);
    let err_256 = DynamicConfig::try_new([too_long.as_str()], "v1").unwrap_err();
    assert_eq!(err_256.kind(), ErrorKind::InvalidInput);
    assert!(err_256.to_string().contains("255 bytes"), "{err_256}");

    // Reject invalid components in both `rel_dir_path` and `version_slug`.
    let invalid_cases = [
        ("", "must not be empty"),
        (".", "must not be '.'"),
        ("..", "must not be '..'"),
        ("a/b", "path separator"),
        ("a\\b", "path separator"),
        ("a<b", "reserved on Windows"),
        ("a>b", "reserved on Windows"),
        ("a:b", "reserved on Windows"),
        ("a\"b", "reserved on Windows"),
        ("a|b", "reserved on Windows"),
        ("a?b", "reserved on Windows"),
        ("a*b", "reserved on Windows"),
        ("a\0b", "reserved on Windows"),
        ("a\x1fb", "ASCII control"),
        ("a\x7fb", "ASCII control"),
        ("dot.", "must not end with '.' or ' '"),
        ("space ", "must not end with '.' or ' '"),
        ("NUL", "Windows-reserved device name"),
        ("COM0", "Windows-reserved device name"),
        ("LPT9", "Windows-reserved device name"),
        ("con .txt", "Windows-reserved device name"),
        ("COM\u{00b9}", "Windows-reserved device name"),
        ("LPT\u{00b3}", "Windows-reserved device name"),
    ];
    for (bad, needle) in invalid_cases {
        let e_dir = DynamicConfig::try_new([bad], "ok").unwrap_err();
        assert_eq!(e_dir.kind(), ErrorKind::InvalidInput, "dir={bad:?}");
        assert!(e_dir.to_string().contains(needle), "dir={bad:?}: {e_dir}");
        let e_slug = DynamicConfig::try_new(["ok"], bad).unwrap_err();
        assert_eq!(e_slug.kind(), ErrorKind::InvalidInput, "slug={bad:?}");
        assert!(e_slug.to_string().contains(needle), "slug={bad:?}: {e_slug}");
    }

    assert!(catch_unwind(AssertUnwindSafe(|| Config::new(&["bad."], "v1"))).is_err());
    assert!(catch_unwind(AssertUnwindSafe(|| Config::new(&["ok"], "LPT\u{00b2}"))).is_err());
}

#[cfg(feature = "host-fetch")]
mod host_fetch_edges {
    use std::{fs, io::ErrorKind, path::Path, process::Command};

    use exocrate::{Config, DynamicConfig, Location, ResolvedOrInstalled, Source};
    use sha2::Digest as _;

    fn build_tar_zst(files: &[(&str, &[u8])]) -> (Vec<u8>, [u8; 32]) {
        let mut enc = zstd::stream::write::Encoder::new(Vec::new(), 0).unwrap();
        {
            let mut tar = tar::Builder::new(&mut enc);
            for (name, bytes) in files {
                let mut hdr = tar::Header::new_gnu();
                hdr.set_size(bytes.len() as u64);
                hdr.set_mode(0o644);
                hdr.set_cksum();
                tar.append_data(&mut hdr, name, *bytes).unwrap();
            }
            tar.finish().unwrap();
        }
        let archive = enc.finish().unwrap();
        let digest: [u8; 32] = sha2::Sha256::digest(&archive).into();
        (archive, digest)
    }

    #[cfg(target_os = "linux")]
    fn assert_user_global_ok(cache_root: &Path) {
        let archive_dir = tempfile::tempdir().unwrap();
        let (bytes, _) = build_tar_zst(&[("bin/tool.txt", b"ok\n")]);
        let archive_path = archive_dir.path().join("ok.tar.zst");
        fs::write(&archive_path, bytes).unwrap();

        let dyn_cfg = DynamicConfig::try_new(["exo", "ug"], "v1").unwrap();
        let (dir, state) = dyn_cfg
            .resolve_installation_dir_or_install(
                Location::UserGlobal,
                Source::Local(archive_path.clone()),
            )
            .unwrap();
        assert_eq!(state, ResolvedOrInstalled::NewlyInstalled);
        assert_eq!(dir, cache_root.join("exo/ug/v1"));
        assert_eq!(fs::read_to_string(dir.join("bin/tool.txt")).unwrap(), "ok\n");

        let stat_cfg = Config::new(&["exo", "ug"], "v1");
        assert_eq!(stat_cfg.resolve_installation_dir(Location::UserGlobal).unwrap(), dir);
        let (dir2, state2) = dyn_cfg
            .resolve_installation_dir_or_install(Location::UserGlobal, Source::Local(archive_path))
            .unwrap();
        assert_eq!(state2, ResolvedOrInstalled::ResolvedExisting);
        assert_eq!(dir2, dir);
    }

    #[cfg(target_os = "linux")]
    fn assert_user_global_home_fallback(home_root: &Path) {
        let archive_dir = tempfile::tempdir().unwrap();
        let (bytes, _) = build_tar_zst(&[("bin/home.txt", b"home\n")]);
        let archive_path = archive_dir.path().join("home.tar.zst");
        fs::write(&archive_path, bytes).unwrap();

        let stat_cfg = Config::new(&["exo", "home"], "v1");
        assert_eq!(
            stat_cfg.resolve_installation_dir(Location::UserGlobal).unwrap_err().kind(),
            ErrorKind::NotFound
        );
        let (dir, state) = stat_cfg
            .resolve_installation_dir_or_install(Location::UserGlobal, Source::Local(archive_path))
            .unwrap();
        assert_eq!(state, ResolvedOrInstalled::NewlyInstalled);
        assert_eq!(dir, home_root.join(".cache/exo/home/v1"));
        assert_eq!(stat_cfg.resolve_installation_dir(Location::UserGlobal).unwrap(), dir);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn user_global_location_resolution_edges() {
        if let Ok(mode) = std::env::var("EXOCRATE_SUBPROC_MODE") {
            match mode.as_str() {
                "xdg" => {
                    let cache = std::path::PathBuf::from(std::env::var("XDG_CACHE_HOME").unwrap());
                    assert_user_global_ok(&cache);
                }
                "home" => {
                    let home = std::path::PathBuf::from(std::env::var("HOME").unwrap());
                    assert_user_global_home_fallback(&home);
                }
                other => panic!("unexpected EXOCRATE_SUBPROC_MODE: {other}"),
            }
            return;
        }

        let exe = std::env::current_exe().unwrap();
        let filter = "host_fetch_edges::user_global_location_resolution_edges";
        let temp_cache = tempfile::tempdir().unwrap();
        let temp_home = tempfile::tempdir().unwrap();

        let xdg_out = Command::new(&exe)
            .args(["--exact", filter, "--nocapture"])
            .env("EXOCRATE_SUBPROC_MODE", "xdg")
            .env("XDG_CACHE_HOME", temp_cache.path())
            .output()
            .unwrap();
        let xdg_stdout = String::from_utf8_lossy(&xdg_out.stdout);
        assert!(xdg_out.status.success() && xdg_stdout.contains("1 passed"), "{xdg_out:?}");

        let home_out = Command::new(&exe)
            .args(["--exact", filter, "--nocapture"])
            .env_clear()
            .env("EXOCRATE_SUBPROC_MODE", "home")
            .env("HOME", temp_home.path())
            .output()
            .unwrap();
        let home_stdout = String::from_utf8_lossy(&home_out.stdout);
        assert!(home_out.status.success() && home_stdout.contains("1 passed"), "{home_out:?}");
    }

    #[test]
    fn sync_blocking_entries_lock_and_corrupt_archive_edges() {
        let temp = tempfile::tempdir().unwrap();
        let (valid_bytes, _) = build_tar_zst(&[("hello.txt", b"hello\n")]);
        let valid_archive = temp.path().join("valid.tar.zst");
        fs::write(&valid_archive, valid_bytes).unwrap();
        let bad_archive = temp.path().join("corrupt.tar.zst");
        fs::write(&bad_archive, b"not-valid-zstd").unwrap();
        let cfg = DynamicConfig::try_new(["rel"], "v1").unwrap();

        // 1. Regular file blocking `dst` fails closed (`AlreadyExists`).
        let f_base = temp.path().join("file_at_dst");
        let f_dst = f_base.join("rel/v1");
        fs::create_dir_all(f_dst.parent().unwrap()).unwrap();
        fs::write(&f_dst, b"blocker").unwrap();
        assert_eq!(
            cfg.resolve_installation_dir(Location::Custom(f_base.clone())).unwrap_err().kind(),
            ErrorKind::AlreadyExists
        );
        let err = cfg
            .resolve_installation_dir_or_install(
                Location::Custom(f_base),
                Source::Local(valid_archive.clone()),
            )
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::AlreadyExists, "{err}");

        // 2. Regular file blocking an ancestor (`base/rel`) fails closed.
        let anc_base = temp.path().join("file_ancestor");
        fs::create_dir_all(&anc_base).unwrap();
        fs::write(anc_base.join("rel"), b"file-not-dir").unwrap();
        let err = cfg
            .resolve_installation_dir_or_install(
                Location::Custom(anc_base),
                Source::Local(valid_archive.clone()),
            )
            .unwrap_err();
        assert!(matches!(err.kind(), ErrorKind::NotADirectory | ErrorKind::AlreadyExists), "{err}");

        // 3. Unix symlinks: dangling dst/ancestor, symlink-file, valid symlink.
        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;

            let d_base = temp.path().join("dangling_dst");
            let d_dst = d_base.join("rel/v1");
            fs::create_dir_all(d_dst.parent().unwrap()).unwrap();
            symlink(temp.path().join("missing_target"), &d_dst).unwrap();
            let err = cfg
                .resolve_installation_dir_or_install(
                    Location::Custom(d_base),
                    Source::Local(valid_archive.clone()),
                )
                .unwrap_err();
            assert_eq!(err.kind(), ErrorKind::AlreadyExists, "{err}");
            assert!(err.to_string().contains("dangling symlink"), "{err}");

            let da_base = temp.path().join("dangling_anc");
            fs::create_dir_all(&da_base).unwrap();
            symlink(temp.path().join("missing_anc"), da_base.join("rel")).unwrap();
            let err = cfg
                .resolve_installation_dir_or_install(
                    Location::Custom(da_base),
                    Source::Local(valid_archive.clone()),
                )
                .unwrap_err();
            assert_eq!(err.kind(), ErrorKind::AlreadyExists, "{err}");
            assert!(err.to_string().contains("dangling symlink"), "{err}");

            let sf_base = temp.path().join("sym_file_anc");
            fs::create_dir_all(&sf_base).unwrap();
            let reg_file = temp.path().join("regular_file");
            fs::write(&reg_file, b"f").unwrap();
            symlink(&reg_file, sf_base.join("rel")).unwrap();
            let err = cfg
                .resolve_installation_dir_or_install(
                    Location::Custom(sf_base),
                    Source::Local(valid_archive.clone()),
                )
                .unwrap_err();
            assert!(
                matches!(err.kind(), ErrorKind::NotADirectory | ErrorKind::AlreadyExists),
                "{err}"
            );

            let ok_sym_base = temp.path().join("valid_sym_dst");
            fs::create_dir_all(ok_sym_base.join("rel")).unwrap();
            let real_dir = temp.path().join("real_installed");
            fs::create_dir_all(&real_dir).unwrap();
            let link_dst = ok_sym_base.join("rel/v1");
            symlink(&real_dir, &link_dst).unwrap();
            let (resolved, state) = cfg
                .resolve_installation_dir_or_install(
                    Location::Custom(ok_sym_base),
                    Source::Local(valid_archive.clone()),
                )
                .unwrap();
            assert_eq!(resolved, link_dst);
            assert_eq!(state, ResolvedOrInstalled::ResolvedExisting);
        }

        // 4. Directory or symlink at lock path fails (`InvalidInput`).
        let lock_dir_base = temp.path().join("lock_is_dir");
        fs::create_dir_all(lock_dir_base.join("rel/v1.lock")).unwrap();
        let err = cfg
            .resolve_installation_dir_or_install(
                Location::Custom(lock_dir_base.clone()),
                Source::Local(valid_archive.clone()),
            )
            .unwrap_err();
        assert_eq!(err.kind(), ErrorKind::InvalidInput, "{err}");
        assert!(err.to_string().contains("not a regular file"), "{err}");
        assert!(!lock_dir_base.join("rel/v1").exists());

        #[cfg(unix)]
        {
            let lock_sym_base = temp.path().join("lock_is_sym");
            fs::create_dir_all(lock_sym_base.join("rel")).unwrap();
            let target_file = temp.path().join("lock_target");
            fs::write(&target_file, b"").unwrap();
            std::os::unix::fs::symlink(&target_file, lock_sym_base.join("rel/v1.lock")).unwrap();
            let err = cfg
                .resolve_installation_dir_or_install(
                    Location::Custom(lock_sym_base.clone()),
                    Source::Local(valid_archive.clone()),
                )
                .unwrap_err();
            assert_eq!(err.kind(), ErrorKind::InvalidInput, "{err}");
            assert!(err.to_string().contains("not a regular file"), "{err}");
            assert!(!lock_sym_base.join("rel/v1").exists());
        }

        // 5. Corrupt archive leaves no partial `dst` or staging residue;
        //    retry succeeds cleanly.
        let corr_base = temp.path().join("corrupt_case");
        let err = cfg
            .resolve_installation_dir_or_install(
                Location::Custom(corr_base.clone()),
                Source::Local(bad_archive),
            )
            .unwrap_err();
        assert_ne!(err.kind(), ErrorKind::AlreadyExists);
        let rel_dir = corr_base.join("rel");
        assert!(!rel_dir.join("v1").exists());
        let leftovers: Vec<_> = fs::read_dir(&rel_dir)
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .filter(|n| n != "v1.lock")
            .collect();
        assert!(leftovers.is_empty(), "leftovers={leftovers:?}");

        let (retry_dir, retry_state) = cfg
            .resolve_installation_dir_or_install(
                Location::Custom(corr_base),
                Source::Local(valid_archive),
            )
            .unwrap();
        assert_eq!(retry_state, ResolvedOrInstalled::NewlyInstalled);
        assert_eq!(fs::read_to_string(retry_dir.join("hello.txt")).unwrap(), "hello\n");
    }
}
