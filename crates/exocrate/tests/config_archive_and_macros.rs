// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! External integration tests for `exocrate`'s `config!` macro, cross-platform
//! path validation, `.tar.zst` verification, `macro_util`, and `host-fetch`
//! mirror/installation flows.

#![forbid(unsafe_code)]

use std::io::ErrorKind;

use exocrate::{
    Config, DynamicConfig, check_path_component, macro_util, verify_and_read_tar_zst_entries,
    verify_sha256_bytes,
};
use sha2::Digest as _;

const FIXTURE_TAR_ZST: &[u8] = include_bytes!("my-tool-deps.tar.zst");

exocrate::config! {
    const EXOCRATE_CFG_A: Config = Config {
        rel_dir_path: [".tool", "exocrate"],
        versioned_files: &["../Cargo.toml", "my-tool-deps.tar.zst"],
    };
}

exocrate::config! {
    const EXOCRATE_CFG_B: Config = Config {
        rel_dir_path: [".tool", "exocrate"],
        versioned_files: &["../Cargo.toml", "my-tool-deps.tar.zst"],
    };
}

exocrate::config! {
    const EXOCRATE_CFG_ALT: Config = Config {
        rel_dir_path: [".tool", "exocrate"],
        versioned_files: &["../Cargo.toml"],
    };
}

fn wrap_raw_zstd_frame(payload: &[u8], bogus_checksum: Option<[u8; 4]>) -> Vec<u8> {
    const MAX_RAW_BLOCK: usize = 128 * 1024;
    let mut out = Vec::new();
    // Zstandard magic + single-segment FHD + 4-byte FCS (bit 2: checksum).
    out.extend_from_slice(&0xFD2F_B528u32.to_le_bytes());
    out.push(if bogus_checksum.is_some() { 0xA4 } else { 0xA0 });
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
    if let Some(cksum) = bogus_checksum {
        out.extend_from_slice(&cksum);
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
            if entry_type == tar::EntryType::Symlink {
                header.set_link_name("target").unwrap();
            }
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
fn config_macro_and_macro_util_const_eval() {
    assert_eq!(EXOCRATE_CFG_A.rel_dir_path(), &[".tool", "exocrate"]);
    let slug = EXOCRATE_CFG_A.version_slug();
    assert_eq!(slug.len(), 64);
    assert!(slug.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
    assert_eq!(slug, EXOCRATE_CFG_B.version_slug());
    assert_ne!(slug, EXOCRATE_CFG_ALT.version_slug());

    const PACKED_A: u128 = macro_util::pack("linux-x86_64");
    const PACKED_B: u128 = macro_util::pack("linux-x86_64");
    const PACKED_C: u128 = macro_util::pack("macos-aarch64");
    assert_eq!(PACKED_A, PACKED_B);
    assert_ne!(PACKED_A, PACKED_C);
    assert_eq!(macro_util::pack(""), 0);

    const LOWER_HEX: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    const UPPER_HEX: &str = "0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF";
    const DECODED_A: Option<[u8; 32]> = macro_util::decode_hex(LOWER_HEX);
    const DECODED_B: Option<[u8; 32]> = macro_util::decode_hex(UPPER_HEX);
    assert!(DECODED_A.is_some());
    assert_eq!(DECODED_A, DECODED_B);
    assert!(macro_util::decode_hex(&LOWER_HEX[..63]).is_none());
    assert!(macro_util::decode_hex(&format!("g{}", &LOWER_HEX[1..])).is_none());

    const ENCODED: [u8; 64] = macro_util::encode_hex(&DECODED_A.unwrap());
    assert_eq!(&ENCODED, LOWER_HEX.as_bytes());
}

#[test]
fn path_component_and_dynamic_config_validation() {
    for valid in ["con2", "null", "v0.1.0-zerocopy_1", ".exocrate", "tool.bin"] {
        assert!(check_path_component(valid).is_ok(), "expected valid: {valid:?}");
    }
    let long = "a".repeat(256);
    for invalid in [
        "",
        ".",
        "..",
        "a/b",
        "a\\b",
        "a\0b",
        "a\x01b",
        "a\x7fb",
        "a<b",
        "a>b",
        "a:b",
        "a\"b",
        "a|b",
        "a?b",
        "a*b",
        "a.",
        "a ",
        "con",
        "PRN",
        "aux",
        "NUL",
        "COM1",
        "com9",
        "LPT1",
        "lpt9",
        "nul.tar.zst",
        "CON .tar.zst",
        "COM1 .tar.zst",
        "com\u{00B9}",
        "lpt\u{00B3}",
        long.as_str(),
    ] {
        assert!(check_path_component(invalid).is_err(), "expected invalid: {invalid:?}");
        let err = DynamicConfig::try_new([invalid], "ok").unwrap_err();
        assert_eq!(err.kind(), ErrorKind::InvalidInput);
        let slug_err = DynamicConfig::try_new(["ok"], invalid).unwrap_err();
        assert_eq!(slug_err.kind(), ErrorKind::InvalidInput);
    }

    let dyn_cfg = DynamicConfig::try_new([".tool", "v1"], "slug_0").unwrap();
    assert_eq!(dyn_cfg.rel_dir_path(), [".tool", "v1"]);
    assert_eq!(dyn_cfg.version_slug(), "slug_0");
    let static_cfg = Config::new(&[".tool", "v1"], "slug_0");
    assert_eq!(static_cfg.rel_dir_path(), [".tool", "v1"]);
    assert_eq!(static_cfg.version_slug(), "slug_0");
}

#[test]
fn verify_sha256_and_tar_zst_rejects_corruption_and_unsafe_entries() {
    let fixture_sha: [u8; 32] = sha2::Sha256::digest(FIXTURE_TAR_ZST).into();
    verify_sha256_bytes(FIXTURE_TAR_ZST, &fixture_sha).unwrap();
    let mut bad_sha = fixture_sha;
    bad_sha[0] ^= 0xff;
    assert_eq!(
        verify_sha256_bytes(FIXTURE_TAR_ZST, &bad_sha).unwrap_err().kind(),
        ErrorKind::InvalidData
    );
    assert_eq!(
        verify_and_read_tar_zst_entries(FIXTURE_TAR_ZST, Some(bad_sha)).unwrap_err().kind(),
        ErrorKind::InvalidData
    );

    let entries = verify_and_read_tar_zst_entries(FIXTURE_TAR_ZST, Some(fixture_sha)).unwrap();
    assert!(!entries.is_empty());

    // Empty stream and trailing garbage after first Zstd frame fail closed.
    assert_eq!(
        verify_and_read_tar_zst_entries(&[][..], None).unwrap_err().kind(),
        ErrorKind::InvalidData
    );
    let mut trailing = FIXTURE_TAR_ZST.to_vec();
    trailing.extend_from_slice(b"junk");
    assert_eq!(
        verify_and_read_tar_zst_entries(trailing.as_slice(), None).unwrap_err().kind(),
        ErrorKind::InvalidData
    );

    // Mismatched Zstd content checksum fails closed.
    let valid_tar = build_raw_tar(&[(b"bin/ok", tar::EntryType::Regular, b"hi")]);
    let bad_cksum = wrap_raw_zstd_frame(&valid_tar, Some([0xde, 0xad, 0xbe, 0xef]));
    assert_eq!(
        verify_and_read_tar_zst_entries(bad_cksum.as_slice(), None).unwrap_err().kind(),
        ErrorKind::InvalidData
    );

    // Reject traversal, symlinks, non-ASCII paths, and case collisions.
    let bad_archives: &[(&[TarEntry<'_>], &str)] = &[
        (&[(b"../escape", tar::EntryType::Regular, b"x")], "traversal"),
        (&[(b"bin/link", tar::EntryType::Symlink, b"")], "symlink"),
        (&[(b"bin/f\xC3\xA9", tar::EntryType::Regular, b"x")], "non-ascii"),
        (
            &[
                (b"bin/Tool", tar::EntryType::Regular, b"a"),
                (b"bin/tool", tar::EntryType::Regular, b"b"),
            ],
            "case-collision",
        ),
        (
            &[
                (b"bin/item", tar::EntryType::Regular, b"a"),
                (b"bin/Item", tar::EntryType::Directory, b""),
            ],
            "file-dir-collision",
        ),
    ];
    for (items, label) in bad_archives {
        let tar_zst = wrap_raw_zstd_frame(&build_raw_tar(items), None);
        let err = verify_and_read_tar_zst_entries(tar_zst.as_slice(), None).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::InvalidData, "{label}: {err}");
    }
}

#[cfg(feature = "host-fetch")]
#[test]
fn host_fetch_mirror_and_installation_lifecycle() {
    use std::fs;

    use exocrate::{Location, RemoteArchive, ResolvedOrInstalled, Source, VerifiedLocalArchive};

    let tmp = tempfile::tempdir().unwrap();
    let mirror = tmp.path().join("mirror");
    fs::create_dir_all(&mirror).unwrap();
    let archived = mirror.join("deps.tar.zst");
    fs::write(&archived, FIXTURE_TAR_ZST).unwrap();
    let fixture_sha: [u8; 32] = sha2::Sha256::digest(FIXTURE_TAR_ZST).into();

    let remote = RemoteArchive {
        sha256: fixture_sha,
        url: "https://example.invalid/releases/deps.tar.zst?dl=1#frag",
    };
    let mirrored = Source::from_remote_or_mirror(remote, Some(&mirror)).unwrap();
    assert!(matches!(
        mirrored,
        Source::VerifiedLocal(VerifiedLocalArchive { ref path, sha256 })
            if path == &archived && sha256 == fixture_sha
    ));

    let remote_no_mirror =
        RemoteArchive { sha256: fixture_sha, url: "https://example.invalid/deps.tar.zst" };
    assert!(matches!(
        Source::from_remote_or_mirror(remote_no_mirror, None).unwrap(),
        Source::Remote(_)
    ));
    let bad_url = RemoteArchive { sha256: fixture_sha, url: "https://example.invalid" };
    let Err(bad_url_err) = Source::from_remote_or_mirror(bad_url, Some(&mirror)) else {
        panic!("expected invalid mirror URL error");
    };
    assert_eq!(bad_url_err.kind(), ErrorKind::InvalidInput);

    // Wrong digest fails before creating the destination directory.
    let cache_root = tmp.path().join("cache");
    let cfg = Config::new(&[".tool"], "v1");
    let mut wrong_sha = fixture_sha;
    wrong_sha[0] ^= 0xff;
    let bad_src =
        Source::VerifiedLocal(VerifiedLocalArchive { path: archived.clone(), sha256: wrong_sha });
    let err_sha = cfg
        .resolve_installation_dir_or_install(Location::Custom(cache_root.clone()), bad_src)
        .unwrap_err();
    assert_eq!(err_sha.kind(), ErrorKind::InvalidData);
    assert!(!cache_root.join(".tool/v1").exists());

    // Directory and symlink-to-directory sources fail before creating dst.
    let err_dir = cfg
        .resolve_installation_dir_or_install(
            Location::Custom(cache_root.clone()),
            Source::Local(mirror.clone()),
        )
        .unwrap_err();
    assert_eq!(err_dir.kind(), ErrorKind::InvalidInput);
    assert!(!cache_root.join(".tool/v1").exists());
    #[cfg(unix)]
    {
        let link_dir = tmp.path().join("link_dir.tar.zst");
        std::os::unix::fs::symlink(&mirror, &link_dir).unwrap();
        let err_link = cfg
            .resolve_installation_dir_or_install(
                Location::Custom(cache_root.clone()),
                Source::Local(link_dir),
            )
            .unwrap_err();
        assert_eq!(err_link.kind(), ErrorKind::InvalidInput);
        assert!(!cache_root.join(".tool/v1").exists());
    }

    // DynamicConfig transitions NotFound -> NewlyInstalled -> ResolvedExisting.
    let dyn_cfg = DynamicConfig::try_new([".tool"], "v2").unwrap();
    assert_eq!(
        dyn_cfg.resolve_installation_dir(Location::Custom(cache_root.clone())).unwrap_err().kind(),
        ErrorKind::NotFound
    );
    let src = Source::VerifiedLocal(VerifiedLocalArchive { path: archived, sha256: fixture_sha });
    let (dir1, st1) = dyn_cfg
        .resolve_installation_dir_or_install(Location::Custom(cache_root.clone()), src)
        .unwrap();
    assert_eq!(st1, ResolvedOrInstalled::NewlyInstalled);
    assert_eq!(
        dyn_cfg.resolve_installation_dir(Location::Custom(cache_root.clone())).unwrap(),
        dir1
    );

    let missing_file = tmp.path().join("removed.tar.zst");
    let (dir2, st2) = dyn_cfg
        .resolve_installation_dir_or_install(
            Location::Custom(cache_root),
            Source::Local(missing_file),
        )
        .unwrap();
    assert_eq!((dir2, st2), (dir1, ResolvedOrInstalled::ResolvedExisting));
}
