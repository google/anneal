// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::io::ErrorKind;

use exocrate::{
    Config, DynamicConfig, VerifiedArchiveEntry, check_path_component, macro_util,
    verify_and_read_tar_zst_entries, verify_sha256_bytes,
};
#[cfg(feature = "host-fetch")]
use exocrate::{Location, RemoteArchive, ResolvedOrInstalled, Source, VerifiedLocalArchive};
use tar::{Builder, EntryType, Header};

// Known SHA-256 of the empty byte slice `b""`.
const EMPTY_SHA256: [u8; 32] = [
    0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
    0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55,
];

fn sha256_of(bytes: &[u8]) -> [u8; 32] {
    let mut h = macro_util::Sha256::new();
    h = h.update(bytes);
    h.finalize()
}

fn wrap_raw_zstd_frame(payload: &[u8]) -> Vec<u8> {
    const MAX_RAW_BLOCK: usize = 128 * 1024;
    let mut out = Vec::new();
    out.extend_from_slice(&0xFD2F_B528u32.to_le_bytes());
    out.push(0xA0);
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    if payload.is_empty() {
        out.extend_from_slice(&1u32.to_le_bytes()[..3]);
        return out;
    }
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

fn build_tar_zst(entries: &[(&str, EntryType, &[u8], Option<&str>)]) -> Vec<u8> {
    let mut tar_bytes = Vec::new();
    {
        let mut builder = Builder::new(&mut tar_bytes);
        for &(name, kind, data, link_target) in entries {
            let mut header = Header::new_gnu();
            header.set_entry_type(kind);
            header.set_mode(if kind.is_dir() { 0o755 } else { 0o644 });
            header.set_size(if kind.is_file() { data.len() as u64 } else { 0 });
            if let Some(target) = link_target {
                header.set_link_name(target).unwrap();
            }
            header.set_path(name).unwrap();
            header.set_cksum();
            builder.append(&header, data).unwrap();
        }
        builder.finish().unwrap();
    }
    wrap_raw_zstd_frame(&tar_bytes)
}

fn build_raw_ustar_zst(path_bytes: &[u8]) -> Vec<u8> {
    let mut raw = vec![0u8; 512];
    raw[..path_bytes.len()].copy_from_slice(path_bytes);
    raw[100..107].copy_from_slice(b"000644 ");
    raw[108..115].copy_from_slice(b"000000 ");
    raw[116..123].copy_from_slice(b"000000 ");
    raw[124..135].copy_from_slice(b"00000000000");
    raw[136..147].copy_from_slice(b"00000000000");
    raw[148..156].fill(b' ');
    raw[156] = b'0';
    raw[257..263].copy_from_slice(b"ustar ");
    let cksum: u32 = raw[..512].iter().map(|&b| u32::from(b)).sum();
    let cksum_str = format!("{cksum:06o}\0 ");
    raw[148..156].copy_from_slice(cksum_str.as_bytes());
    raw.extend_from_slice(&[0u8; 1024]);
    wrap_raw_zstd_frame(&raw)
}

#[test]
fn check_path_component_and_dynamic_config_boundaries() {
    let max_ok = "a".repeat(255);
    assert_eq!(check_path_component(&max_ok), Ok(()));
    assert_eq!(check_path_component("a .b"), Ok(()));
    assert_eq!(check_path_component("a b"), Ok(()));
    assert_eq!(check_path_component("CON1"), Ok(()));
    assert_eq!(check_path_component("NUL1.txt"), Ok(()));
    assert_eq!(check_path_component("console"), Ok(()));
    assert_eq!(check_path_component("COM\u{00b1}"), Ok(()));

    let too_long = "a".repeat(256);
    let cases: [(&str, &str); 28] = [
        (&too_long, "exceed 255 bytes"),
        ("", "must not be empty"),
        (".", "must not be '.'"),
        ("..", "must not be '..'"),
        ("...", "end with '.' or ' '"),
        ("a/b", "path separator"),
        ("a\\b", "path separator"),
        ("a\0b", "reserved on Windows"),
        ("a<b", "reserved on Windows"),
        ("a>b", "reserved on Windows"),
        ("a:b", "reserved on Windows"),
        ("a\"b", "reserved on Windows"),
        ("a|b", "reserved on Windows"),
        ("a?b", "reserved on Windows"),
        ("a*b", "reserved on Windows"),
        ("ctl\x01", "ASCII control character"),
        ("ctl\x1f", "ASCII control character"),
        ("ctl\x7f", "ASCII control character"),
        ("trail.", "end with '.' or ' '"),
        ("trail ", "end with '.' or ' '"),
        ("NUL .txt", "Windows-reserved device name"),
        ("PrN", "Windows-reserved device name"),
        ("aux.bin", "Windows-reserved device name"),
        ("COM\u{00b9}", "Windows-reserved device name"),
        ("COM\u{00b2}", "Windows-reserved device name"),
        ("COM\u{00b3}.tar", "Windows-reserved device name"),
        ("LPT\u{00b9}", "Windows-reserved device name"),
        ("lpt\u{00b2}.zst", "Windows-reserved device name"),
    ];
    for (input, needle) in cases {
        let msg = check_path_component(input).unwrap_err();
        assert!(msg.contains(needle), "{input:?} -> {msg:?}");
        let dir_err = DynamicConfig::try_new([input], "valid").unwrap_err();
        assert_eq!(dir_err.kind(), ErrorKind::InvalidInput);
        assert!(dir_err.to_string().contains(needle), "{input:?} -> {dir_err}");
        let slug_err = DynamicConfig::try_new(["valid"], input).unwrap_err();
        assert_eq!(slug_err.kind(), ErrorKind::InvalidInput);
        assert!(slug_err.to_string().contains(needle), "{input:?} -> {slug_err}");
    }

    for dev in "CON,PRN,AUX,NUL,COM0,COM1,COM2,COM3,COM4,COM5,COM6,COM7,COM8,COM9,\
                LPT0,LPT1,LPT2,LPT3,LPT4,LPT5,LPT6,LPT7,LPT8,LPT9,LPT\u{00b3}"
        .split(',')
    {
        let msg = check_path_component(dev).unwrap_err();
        assert!(msg.contains("Windows-reserved"), "{dev:?} -> {msg:?}");
    }

    let cfg = Config::new(&["exo", "tool"], "v1-slug");
    assert_eq!(cfg.rel_dir_path(), ["exo", "tool"]);
    assert_eq!(cfg.version_slug(), "v1-slug");

    let dyn_cfg = DynamicConfig::try_new([&max_ok], "slug-255").unwrap();
    assert_eq!(dyn_cfg.rel_dir_path(), [max_ok]);
    assert_eq!(dyn_cfg.version_slug(), "slug-255");
}

#[test]
fn verify_sha256_and_archive_entry_safety_edges() {
    verify_sha256_bytes(b"", &EMPTY_SHA256).unwrap();
    let mut bad_empty = EMPTY_SHA256;
    bad_empty[31] ^= 0x01;
    let err = verify_sha256_bytes(b"", &bad_empty).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
    assert_eq!(err.to_string(), "SHA-256 hash mismatch");

    let payload = b"exocrate-sha256-payload";
    let digest = sha256_of(payload);
    verify_sha256_bytes(payload, &digest).unwrap();
    let mut bad_digest = digest;
    bad_digest[0] ^= 0x80;
    let err = verify_sha256_bytes(payload, &bad_digest).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
    assert_eq!(err.to_string(), "SHA-256 hash mismatch");

    // Empty stream, invalid zstd header, and directory-only `./` archive.
    let err = verify_and_read_tar_zst_entries(&[][..], None).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
    assert_eq!(err.to_string(), "empty compressed archive");
    let err = verify_and_read_tar_zst_entries(&b"not-zstd"[..], None).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);

    let dir_only = build_tar_zst(&[("./", EntryType::Directory, b"", None)]);
    let entries = verify_and_read_tar_zst_entries(dir_only.as_slice(), None).unwrap();
    assert!(entries.is_empty());

    // Valid nested archive with matching and mismatched SHA-256 digests.
    let valid = build_tar_zst(&[
        ("./nested/bin/", EntryType::Directory, b"", None),
        ("./nested/bin/tool.bin", EntryType::Regular, b"a\0b\xff", None),
    ]);
    let valid_sha = sha256_of(&valid);
    let entries = verify_and_read_tar_zst_entries(valid.as_slice(), Some(valid_sha)).unwrap();
    assert_eq!(
        entries,
        vec![VerifiedArchiveEntry {
            path: "nested/bin/tool.bin".to_string(),
            bytes: b"a\0b\xff".to_vec(),
        }]
    );
    let mut flipped = valid_sha;
    flipped[0] ^= 1;
    let err = verify_and_read_tar_zst_entries(valid.as_slice(), Some(flipped)).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
    assert_eq!(err.to_string(), "SHA-256 hash mismatch");

    let mut with_tail = valid.clone();
    with_tail.extend_from_slice(b"tail");
    let err = verify_and_read_tar_zst_entries(with_tail.as_slice(), None).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
    assert_eq!(err.to_string(), "4 unexpected bytes after the Zstd frame");

    // Raw ustar headers bypass `tar::Builder` path checks to test the parser.
    let parent_escape = build_raw_ustar_zst(b"a/../escape.txt");
    let err = verify_and_read_tar_zst_entries(parent_escape.as_slice(), None).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
    assert!(err.to_string().contains("must not be '..'"), "{err}");

    let abs_path = build_raw_ustar_zst(b"/etc/passwd");
    let err = verify_and_read_tar_zst_entries(abs_path.as_slice(), None).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
    assert!(err.to_string().contains("absolute archive entry path rejected"), "{err}");

    // Symlink, hardlink, and FIFO entry rejections.
    for (name, kind, target) in [
        ("bin/sym", EntryType::Symlink, Some("target")),
        ("bin/hard", EntryType::Link, Some("other")),
        ("bin/fifo", EntryType::Fifo, None),
    ] {
        let bad = build_tar_zst(&[(name, kind, b"", target)]);
        let err = verify_and_read_tar_zst_entries(bad.as_slice(), None).unwrap_err();
        assert_eq!(err.kind(), ErrorKind::InvalidData, "{name}");
        assert!(err.to_string().contains("non-regular archive entry"), "{name}: {err}");
    }
}

#[cfg(feature = "host-fetch")]
#[test]
fn remote_mirror_and_dynamic_install_resolution_edges() {
    let temp = tempfile::tempdir().unwrap();
    let mirror = temp.path().join("mirror");
    std::fs::create_dir_all(&mirror).unwrap();

    let archive = build_tar_zst(&[("share/spec.txt", EntryType::Regular, b"verified-data", None)]);
    let digest = sha256_of(&archive);

    let remote_only = Source::from_remote_or_mirror(
        RemoteArchive { url: "https://example.com/a.tar.zst", sha256: digest },
        None,
    )
    .unwrap();
    match remote_only {
        Source::Remote(r) => {
            assert_eq!(r.url, "https://example.com/a.tar.zst");
            assert_eq!(r.sha256, digest);
        }
        _ => panic!("expected Source::Remote when mirror_dir is None"),
    }

    for url in [
        "https://example.com/releases/a.tar.zst#frag",
        "https://example.com/releases/a.tar.zst?dl=1",
        "https://example.com/releases/a.tar.zst?dl=1#frag",
        "example.com/releases/a.tar.zst",
    ] {
        let mirrored =
            Source::from_remote_or_mirror(RemoteArchive { url, sha256: digest }, Some(&mirror))
                .unwrap();
        match mirrored {
            Source::VerifiedLocal(v) => {
                assert_eq!(v.path, mirror.join("a.tar.zst"), "{url}");
                assert_eq!(v.sha256, digest, "{url}");
            }
            _ => panic!("expected Source::VerifiedLocal for {url}"),
        }
    }

    for (url, needle) in [
        ("https://example.com", "no path to name a mirrored file"),
        ("https://example.com?dl=1", "no path to name a mirrored file"),
        ("https://example.com/releases/", "must not be empty"),
        ("https://example.com/..", "must not be '..'"),
        ("https://example.com/CON.tar.zst", "Windows-reserved device name"),
    ] {
        let err =
            Source::from_remote_or_mirror(RemoteArchive { url, sha256: digest }, Some(&mirror))
                .err()
                .expect("expected mirror resolution error");
        assert_eq!(err.kind(), ErrorKind::InvalidInput, "{url}");
        assert!(err.to_string().contains(needle), "{url} -> {err}");
    }

    let dyn_cfg = DynamicConfig::try_new(["tool", "cache"], "v2-edge").unwrap();
    let cache_root = temp.path().join("cache");
    let err = dyn_cfg.resolve_installation_dir(Location::Custom(cache_root.clone())).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::NotFound);
    assert!(err.to_string().contains("Managed directory does not exist"), "{err}");

    // Install via `Source::Local`, resolve, then delete the source tarball and
    // verify `ResolvedExisting` without touching disk source.
    let local_tar = temp.path().join("local-deps.tar.zst");
    std::fs::write(&local_tar, &archive).unwrap();
    let (installed_dir, status1) = dyn_cfg
        .resolve_installation_dir_or_install(
            Location::Custom(cache_root.clone()),
            Source::Local(local_tar.clone()),
        )
        .unwrap();
    assert_eq!(status1, ResolvedOrInstalled::NewlyInstalled);
    assert_eq!(
        std::fs::read_to_string(installed_dir.join("share/spec.txt")).unwrap(),
        "verified-data"
    );
    assert_eq!(
        dyn_cfg.resolve_installation_dir(Location::Custom(cache_root.clone())).unwrap(),
        installed_dir
    );

    std::fs::remove_file(&local_tar).unwrap();
    let (reused_dir, status2) = dyn_cfg
        .resolve_installation_dir_or_install(
            Location::Custom(cache_root.clone()),
            Source::Local(local_tar),
        )
        .unwrap();
    assert_eq!(status2, ResolvedOrInstalled::ResolvedExisting);
    assert_eq!(reused_dir, installed_dir);

    // Regular file at target path must fail with `AlreadyExists`.
    let blocked_cfg = DynamicConfig::try_new(["blocked"], "file").unwrap();
    let blocked_dir = cache_root.join("blocked");
    std::fs::create_dir_all(&blocked_dir).unwrap();
    std::fs::write(blocked_dir.join("file"), b"not-a-dir").unwrap();
    let err =
        blocked_cfg.resolve_installation_dir(Location::Custom(cache_root.clone())).unwrap_err();
    assert_eq!(err.kind(), ErrorKind::AlreadyExists);
    assert!(err.to_string().contains("not a directory"), "{err}");

    // `Source::VerifiedLocal` through `DynamicConfig` rejects digest mismatch
    // before creating the target and succeeds on the authentic digest.
    let verified_path = temp.path().join("verified.tar.zst");
    std::fs::write(&verified_path, &archive).unwrap();
    let ver_cfg = DynamicConfig::try_new(["tool", "verified"], "v2-ver").unwrap();
    let mut wrong_sha = digest;
    wrong_sha[0] ^= 1;
    let err = ver_cfg
        .resolve_installation_dir_or_install(
            Location::Custom(cache_root.clone()),
            Source::VerifiedLocal(VerifiedLocalArchive {
                path: verified_path.clone(),
                sha256: wrong_sha,
            }),
        )
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidData);
    assert_eq!(err.to_string(), "SHA-256 hash mismatch");
    assert!(!cache_root.join("tool/verified/v2-ver").exists());

    let (ver_dir, ver_status) = ver_cfg
        .resolve_installation_dir_or_install(
            Location::Custom(cache_root),
            Source::VerifiedLocal(VerifiedLocalArchive { path: verified_path, sha256: digest }),
        )
        .unwrap();
    assert_eq!(ver_status, ResolvedOrInstalled::NewlyInstalled);
    assert_eq!(std::fs::read_to_string(ver_dir.join("share/spec.txt")).unwrap(), "verified-data");
}
