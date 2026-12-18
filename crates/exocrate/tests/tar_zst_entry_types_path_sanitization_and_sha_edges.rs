// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust `.tar.zst` verification and path-sanitization edge tests in
//! `exocrate`.

#![forbid(unsafe_code)]

use std::io::ErrorKind;

use exocrate::{
    VerifiedArchiveEntry, check_path_component, verify_and_read_tar_zst_entries,
    verify_sha256_bytes,
};
use sha2::Digest as _;

type RawTarEntry<'a> = (&'a [u8], tar::EntryType, &'a [u8]);

fn xxh64_seed0(input: &[u8]) -> u64 {
    const P1: u64 = 0x9E37_79B1_85EB_CA87;
    const P2: u64 = 0xC2B2_AE3D_27D4_EB4F;
    const P3: u64 = 0x1656_67B1_9E37_79F9;
    const P4: u64 = 0x85EB_CA77_C2B2_AE63;
    const P5: u64 = 0x27D4_EB2F_1656_67C5;
    let round = |acc: u64, lane: u64| {
        acc.wrapping_add(lane.wrapping_mul(P2)).rotate_left(31).wrapping_mul(P1)
    };
    let merge = |acc: u64, val: u64| (acc ^ round(0, val)).wrapping_mul(P1).wrapping_add(P4);
    let read_u64 = |b: &[u8]| u64::from_le_bytes(b[..8].try_into().unwrap());
    let read_u32 = |b: &[u8]| u32::from_le_bytes(b[..4].try_into().unwrap());

    let mut i = 0usize;
    let mut h = if input.len() >= 32 {
        let mut v1 = P1.wrapping_add(P2);
        let mut v2 = P2;
        let mut v3 = 0u64;
        let mut v4 = 0u64.wrapping_sub(P1);
        while i + 32 <= input.len() {
            v1 = round(v1, read_u64(&input[i..]));
            v2 = round(v2, read_u64(&input[i + 8..]));
            v3 = round(v3, read_u64(&input[i + 16..]));
            v4 = round(v4, read_u64(&input[i + 24..]));
            i += 32;
        }
        let mut acc = v1
            .rotate_left(1)
            .wrapping_add(v2.rotate_left(7))
            .wrapping_add(v3.rotate_left(12))
            .wrapping_add(v4.rotate_left(18));
        for v in [v1, v2, v3, v4] {
            acc = merge(acc, v);
        }
        acc
    } else {
        P5
    };
    h = h.wrapping_add(input.len() as u64);
    while i + 8 <= input.len() {
        h = (h ^ round(0, read_u64(&input[i..]))).rotate_left(27).wrapping_mul(P1).wrapping_add(P4);
        i += 8;
    }
    if i + 4 <= input.len() {
        h = (h ^ u64::from(read_u32(&input[i..])).wrapping_mul(P1))
            .rotate_left(23)
            .wrapping_mul(P2)
            .wrapping_add(P3);
        i += 4;
    }
    while i < input.len() {
        h = (h ^ u64::from(input[i]).wrapping_mul(P5)).rotate_left(11).wrapping_mul(P1);
        i += 1;
    }
    h ^= h >> 33;
    h = h.wrapping_mul(P2);
    h ^= h >> 29;
    h = h.wrapping_mul(P3);
    h ^ (h >> 32)
}

fn wrap_raw_zstd_frame(payload: &[u8], with_checksum: bool) -> Vec<u8> {
    const MAX_RAW_BLOCK: usize = 128 * 1024;
    let mut out = Vec::new();
    out.extend_from_slice(&0xFD2F_B528u32.to_le_bytes());
    out.push(if with_checksum { 0xA4 } else { 0xA0 });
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
    if with_checksum {
        out.extend_from_slice(&(xxh64_seed0(payload) as u32).to_le_bytes());
    }
    out
}

fn build_raw_tar(entries: &[RawTarEntry<'_>]) -> Vec<u8> {
    let mut tar_bytes = Vec::new();
    {
        let mut builder = tar::Builder::new(&mut tar_bytes);
        for &(raw_name, entry_type, content) in entries {
            let mut header = tar::Header::new_gnu();
            header.set_entry_type(entry_type);
            header.set_mode(if entry_type.is_dir() { 0o755 } else { 0o644 });
            header.set_size(if entry_type.is_file() { content.len() as u64 } else { 0 });
            if matches!(entry_type, tar::EntryType::Link | tar::EntryType::Symlink) {
                header.set_link_name("target").unwrap();
            }
            if raw_name.contains(&0) {
                let mut long_hdr = tar::Header::new_gnu();
                long_hdr.set_entry_type(tar::EntryType::GNULongName);
                long_hdr.set_mode(0o644);
                let payload = [raw_name, b"\0"].concat();
                long_hdr.set_size(payload.len() as u64);
                let name_field = &mut long_hdr.as_gnu_mut().unwrap().name;
                name_field[..13].copy_from_slice(b"././@LongLink");
                long_hdr.set_cksum();
                builder.append(&long_hdr, payload.as_slice()).unwrap();

                let name_field = &mut header.as_gnu_mut().unwrap().name;
                name_field[..11].copy_from_slice(b"placeholder");
                header.set_cksum();
                builder.append(&header, content).unwrap();
            } else if raw_name.len() > 100 {
                let path_str = std::str::from_utf8(raw_name).expect("long path must be UTF-8");
                header.set_cksum();
                builder.append_data(&mut header, path_str, content).unwrap();
            } else {
                let name_field = &mut header.as_gnu_mut().unwrap().name;
                name_field[..raw_name.len()].copy_from_slice(raw_name);
                header.set_cksum();
                builder.append(&header, content).unwrap();
            }
        }
        builder.finish().unwrap();
    }
    tar_bytes
}

#[test]
fn non_regular_entry_types_beyond_symlink_are_rejected() {
    for (entry_type, label) in [
        (tar::EntryType::Link, "hardlink"),
        (tar::EntryType::Fifo, "fifo"),
        (tar::EntryType::Char, "char_device"),
    ] {
        let tar_zst =
            wrap_raw_zstd_frame(&build_raw_tar(&[(b"bin/special", entry_type, b"")]), false);
        let err = verify_and_read_tar_zst_entries(tar_zst.as_slice(), None)
            .expect_err("non-regular entry must fail closed");
        assert_eq!(err.kind(), ErrorKind::InvalidData, "{label}: {err}");
        assert!(err.to_string().contains("non-regular archive entry"), "{label}: {err}");
    }
}

#[test]
fn archive_path_sanitization_rejects_separators_nul_non_utf8_reserved_and_long() {
    let long_name = format!("dir/{}", "x".repeat(256));
    let cases: &[(&[u8], &str, &str)] = &[
        (b"bin\\tool", "backslash", "invalid archive path character"),
        (b"bin\0tool", "nul_byte", "invalid archive path character"),
        (b"bin/\xff.txt", "non_utf8", "non-UTF-8 archive entry path"),
        (b"bin/CON.txt", "windows_reserved_ext", "unsafe archive path component"),
        (b"nul", "windows_reserved_bare", "unsafe archive path component"),
        (b"dir/com1 .bin", "windows_reserved_spaced", "unsafe archive path component"),
        (b"dir/a./f", "trailing_dot", "unsafe archive path component"),
        (b"dir/a /f", "trailing_space", "unsafe archive path component"),
        (long_name.as_bytes(), "over_255_bytes", "unsafe archive path component"),
    ];

    for &(raw_path, label, needle) in cases {
        let tar_zst = wrap_raw_zstd_frame(
            &build_raw_tar(&[(raw_path, tar::EntryType::Regular, b"v")]),
            false,
        );
        let err = verify_and_read_tar_zst_entries(tar_zst.as_slice(), None)
            .expect_err("unsafe archive entry path must fail closed");
        assert_eq!(err.kind(), ErrorKind::InvalidData, "{label}: {err}");
        assert!(err.to_string().contains(needle), "{label}: expected {needle:?}, got {err}");
    }

    assert!(check_path_component(&"z".repeat(255)).is_ok());
    assert!(check_path_component(&"z".repeat(256)).is_err());
}

#[test]
fn valid_zstd_checksum_repeated_dirs_collisions_and_empty_sha_edges() {
    const EMPTY_SHA: [u8; 32] = [
        0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9,
        0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52,
        0xb8, 0x55,
    ];
    verify_sha256_bytes(&[], &EMPTY_SHA).expect("empty slice matches SHA256(\"\")");
    let non_empty_err = verify_sha256_bytes(&[0x00], &EMPTY_SHA).expect_err("1 byte differs");
    assert_eq!(non_empty_err.kind(), ErrorKind::InvalidData);

    // Repeated identical directories and an empty regular file succeed with a
    // valid Zstd content checksum and pinned archive SHA-256.
    let ok_tar = build_raw_tar(&[
        (b"dir/", tar::EntryType::Directory, b""),
        (b"dir/", tar::EntryType::Directory, b""),
        (b"dir/empty.txt", tar::EntryType::Regular, b""),
        (b"dir/data.bin", tar::EntryType::Regular, b"\x01\x02\x03"),
    ]);
    let ok_zst = wrap_raw_zstd_frame(&ok_tar, true);
    let ok_sha: [u8; 32] = sha2::Sha256::digest(&ok_zst).into();
    let entries = verify_and_read_tar_zst_entries(ok_zst.as_slice(), Some(ok_sha))
        .expect("valid checksummed tar.zst with repeated dirs must succeed");
    assert_eq!(
        entries,
        vec![
            VerifiedArchiveEntry { path: "dir/empty.txt".into(), bytes: Vec::new() },
            VerifiedArchiveEntry { path: "dir/data.bin".into(), bytes: vec![1, 2, 3] },
        ]
    );

    let bad_collisions: &[(&[RawTarEntry<'_>], &str)] = &[
        (
            &[(b"dir/f", tar::EntryType::Regular, b"a"), (b"dir/f", tar::EntryType::Regular, b"b")],
            "exact_dup_file",
        ),
        (
            &[(b"dir", tar::EntryType::Directory, b""), (b"DIR", tar::EntryType::Regular, b"x")],
            "dir_then_case_file",
        ),
        (
            &[(b"file", tar::EntryType::Regular, b"x"), (b"FILE", tar::EntryType::Directory, b"")],
            "file_then_case_dir",
        ),
    ];
    for &(items, label) in bad_collisions {
        let tar_zst = wrap_raw_zstd_frame(&build_raw_tar(items), false);
        let err = verify_and_read_tar_zst_entries(tar_zst.as_slice(), None)
            .expect_err("colliding archive paths must fail closed");
        assert_eq!(err.kind(), ErrorKind::InvalidData, "{label}: {err}");
        assert!(err.to_string().contains("duplicate archive entry path"), "{label}: {err}");
    }
}
