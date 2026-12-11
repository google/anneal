// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration coverage for `cargo_anneal::core::elf` and
//! `cargo_anneal::sys_util` (`SafeFs`, `SysSanitizer`, `TempFileGuard`, and
//! `failure_from_io`).

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    fs, io,
    io::Write as _,
    path::{Path, PathBuf},
};

use cargo_anneal::{
    core::elf::{
        Elf64PhdrTable, FORBIDDEN_LOADER_ENV_PREFIXES, decode_pt_interp_cstr, find_elf64_pt_interp,
        parse_elf64_ehdr, reject_forbidden_loader_env,
    },
    sys_util::{SafeFs, SysSanitizer, TempFileGuard, failure_from_io},
};

const PT_LOAD: u32 = 1;
const PT_INTERP: u32 = 3;

fn build_ehdr(
    magic: &[u8; 4],
    class: u8,
    data: u8,
    e_phoff: u64,
    e_phentsize: u16,
    e_phnum: u16,
) -> [u8; 64] {
    let mut ehdr = [0u8; 64];
    ehdr[0..4].copy_from_slice(magic);
    ehdr[4] = class;
    ehdr[5] = data;
    ehdr[32..40].copy_from_slice(&e_phoff.to_le_bytes());
    ehdr[54..56].copy_from_slice(&e_phentsize.to_le_bytes());
    ehdr[56..58].copy_from_slice(&e_phnum.to_le_bytes());
    ehdr
}

fn build_phdr(p_type: u32, p_offset: u64, p_filesz: u64, stride: usize) -> Vec<u8> {
    let mut phdr = vec![0u8; stride];
    phdr[0..4].copy_from_slice(&p_type.to_le_bytes());
    phdr[8..16].copy_from_slice(&p_offset.to_le_bytes());
    phdr[32..40].copy_from_slice(&p_filesz.to_le_bytes());
    phdr
}

fn write_elf64(path: &Path, interp_payload: Option<&[u8]>, stride: usize) {
    let ehdr_len = 64usize;
    let phnum = if interp_payload.is_some() { 2 } else { 1 };
    let table_len = phnum * stride;
    let payload_offset = (ehdr_len + table_len) as u64;
    let mut buf = Vec::new();
    buf.extend_from_slice(&build_ehdr(
        b"\x7fELF",
        2,
        1,
        ehdr_len as u64,
        stride as u16,
        phnum as u16,
    ));
    buf.extend_from_slice(&build_phdr(PT_LOAD, 0, payload_offset, stride));
    if let Some(payload) = interp_payload {
        buf.extend_from_slice(&build_phdr(PT_INTERP, payload_offset, payload.len() as u64, stride));
        buf.extend_from_slice(payload);
    }
    fs::write(path, buf).unwrap();
}

#[test]
fn loader_env_sanitization_blocks_forbidden_prefixes_only() {
    assert_eq!(FORBIDDEN_LOADER_ENV_PREFIXES, &["LD_", "DYLD_"]);

    let allowed = BTreeMap::from([
        ("PATH".to_owned(), "/usr/bin".to_owned()),
        ("MY_LD_PRELOAD".to_owned(), "/tmp/benign.so".to_owned()),
        ("CUSTOM_DYLD_VAR".to_owned(), "1".to_owned()),
    ]);
    reject_forbidden_loader_env(&allowed).unwrap();
    SysSanitizer::reject_forbidden_loader_env(&allowed).unwrap();

    for key in ["LD_PRELOAD", "LD_LIBRARY_PATH", "LD_", "DYLD_INSERT_LIBRARIES", "DYLD_"] {
        let mut env = allowed.clone();
        env.insert(key.to_owned(), String::new());
        let err = reject_forbidden_loader_env(&env).unwrap_err();
        assert_eq!(err.code, 2, "{key}: {err}");
        assert_eq!(err.phase, "sandbox");
        assert!(err.message.contains(key), "{key}: {err}");
        assert_eq!(SysSanitizer::reject_forbidden_loader_env(&env).unwrap_err(), err);
    }
}

#[test]
fn parse_elf64_ehdr_rejects_bad_encodings_overflow_and_bounds() {
    let bad_magic = build_ehdr(b"NOPE", 2, 1, 64, 56, 1);
    assert!(parse_elf64_ehdr(&bad_magic, 4096, "bad.bin").unwrap_err().contains("not an ELF"));

    let elf32 = build_ehdr(b"\x7fELF", 1, 1, 64, 56, 1);
    assert!(parse_elf64_ehdr(&elf32, 4096, "32.bin").unwrap_err().contains("little-endian ELF64"));

    let big_endian = build_ehdr(b"\x7fELF", 2, 2, 64, 56, 1);
    assert!(
        parse_elf64_ehdr(&big_endian, 4096, "be.bin").unwrap_err().contains("little-endian ELF64")
    );

    let pn_xnum = build_ehdr(b"\x7fELF", 2, 1, 64, 56, 0xffff);
    assert!(parse_elf64_ehdr(&pn_xnum, 8 * 1024 * 1024, "x.bin").unwrap_err().contains("PN_XNUM"));

    let small_ent = build_ehdr(b"\x7fELF", 2, 1, 64, 55, 1);
    assert!(parse_elf64_ehdr(&small_ent, 4096, "ent.bin").unwrap_err().contains("e_phentsize"));

    let off_overflow = build_ehdr(b"\x7fELF", 2, 1, u64::MAX - 10, 56, 1);
    assert!(parse_elf64_ehdr(&off_overflow, u64::MAX, "ovf.bin").unwrap_err().contains("overflow"));

    let past_eof = build_ehdr(b"\x7fELF", 2, 1, 64, 56, 2);
    assert!(parse_elf64_ehdr(&past_eof, 100, "eof.bin").unwrap_err().contains("out of bounds"));

    // Program-header tables exceeding 4 MiB must fail even if file_len allows.
    let huge_table = build_ehdr(b"\x7fELF", 2, 1, 64, 128, 32769);
    assert!(
        parse_elf64_ehdr(&huge_table, 16 * 1024 * 1024, "huge.bin")
            .unwrap_err()
            .contains("out of bounds")
    );

    let static_ehdr = build_ehdr(b"\x7fELF", 2, 1, 64, 56, 0);
    assert_eq!(parse_elf64_ehdr(&static_ehdr, 64, "static.bin").unwrap(), None);

    let custom_stride = build_ehdr(b"\x7fELF", 2, 1, 64, 72, 2);
    assert_eq!(
        parse_elf64_ehdr(&custom_stride, 4096, "stride.bin").unwrap(),
        Some(Elf64PhdrTable { e_phoff: 64, e_phentsize: 72, e_phnum: 2, table_bytes: 144 })
    );
}

#[test]
fn find_and_decode_elf64_pt_interp_handles_strides_bounds_and_cstrs() {
    let mut no_interp_table = Vec::new();
    no_interp_table.extend_from_slice(&build_phdr(PT_LOAD, 0, 512, 72));
    no_interp_table.extend_from_slice(&build_phdr(PT_LOAD, 512, 512, 72));
    let info_72 = Elf64PhdrTable { e_phoff: 64, e_phentsize: 72, e_phnum: 2, table_bytes: 144 };
    assert_eq!(find_elf64_pt_interp(&no_interp_table, info_72, 4096).unwrap(), None);

    let mut strided_table = Vec::new();
    strided_table.extend_from_slice(&build_phdr(PT_LOAD, 0, 512, 72));
    strided_table.extend_from_slice(&build_phdr(PT_INTERP, 224, 19, 72));
    assert_eq!(find_elf64_pt_interp(&strided_table, info_72, 4096).unwrap(), Some((224, 19)));

    let short_buf = vec![0u8; 100];
    assert!(
        find_elf64_pt_interp(&short_buf, info_72, 4096)
            .unwrap_err()
            .contains("truncated ELF64 program header")
    );

    let single_56 = Elf64PhdrTable { e_phoff: 64, e_phentsize: 56, e_phnum: 1, table_bytes: 56 };
    for (p_off, p_sz, needle) in [
        (100, 0, "invalid PT_INTERP size"),
        (100, 4097, "invalid PT_INTERP size"),
        (u64::MAX - 4, 8, "PT_INTERP offset overflow"),
        (200, 32, "past EOF"),
    ] {
        let phdr = build_phdr(PT_INTERP, p_off, p_sz, 56);
        let err = find_elf64_pt_interp(&phdr, single_56, 220).unwrap_err();
        assert!(err.contains(needle), "{needle}: {err}");
    }

    assert_eq!(decode_pt_interp_cstr(b"/lib/ld.so\0ignored").unwrap(), "/lib/ld.so");
    assert_eq!(decode_pt_interp_cstr(b"/lib/ld.so").unwrap(), "/lib/ld.so");
    assert!(decode_pt_interp_cstr(b"").unwrap_err().contains("empty PT_INTERP"));
    assert!(decode_pt_interp_cstr(b"\0/lib/ld.so").unwrap_err().contains("empty PT_INTERP"));
    assert!(decode_pt_interp_cstr(b"/lib/\xff\0").unwrap_err().contains("non-UTF-8 PT_INTERP"));
}

#[test]
fn sys_sanitizer_parses_real_elf64_fixtures_and_rejects_bad_inputs() {
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();

    let static_bin = base.join("static.elf");
    write_elf64(&static_bin, None, 56);
    assert_eq!(SysSanitizer::parse_elf64_pt_interp(&static_bin).unwrap(), None);
    assert!(SysSanitizer::resolve_pt_interp_paths(&static_bin).unwrap().is_empty());

    let dynamic_bin = base.join("dynamic.elf");
    write_elf64(&dynamic_bin, Some(b"/custom/ld-linux.so\0"), 64);
    assert_eq!(
        SysSanitizer::parse_elf64_pt_interp(&dynamic_bin).unwrap(),
        Some(PathBuf::from("/custom/ld-linux.so"))
    );

    let short_bin = base.join("short.elf");
    fs::write(&short_bin, b"\x7fELFshort").unwrap();
    assert!(
        SysSanitizer::parse_elf64_pt_interp(&short_bin)
            .unwrap_err()
            .contains("smaller than an ELF64 header")
    );

    let missing_bin = base.join("missing.elf");
    assert!(SysSanitizer::parse_elf64_pt_interp(&missing_bin).unwrap_err().contains("open "));
}

#[test]
fn failure_from_io_and_temp_file_guard_preserve_metadata_and_cleanup() {
    let not_found = io::Error::new(io::ErrorKind::NotFound, "absent");
    let nf = failure_from_io("stage", "missing", &not_found);
    assert_eq!((nf.code, nf.phase.as_str(), nf.message.as_str()), (2, "stage", "missing"));
    assert!(!nf.is_unwritable_io_error());

    let denied = io::Error::new(io::ErrorKind::PermissionDenied, "eacces");
    let pd = failure_from_io("cache", "denied", &denied);
    assert_eq!((pd.code, pd.phase.as_str(), pd.message.as_str()), (2, "cache", "denied"));
    assert!(pd.is_unwritable_io_error());

    let rofs = io::Error::new(io::ErrorKind::ReadOnlyFilesystem, "erofs");
    assert!(failure_from_io("cache", "ro", &rofs).is_unwritable_io_error());

    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();

    // Armed guard deletes temporary file on drop.
    let (guard, mut f) = SafeFs::create_unique_temp(&base, "artifact.olean", "stage").unwrap();
    let guarded_path = guard.path().to_path_buf();
    assert!(guarded_path.exists());
    f.write_all(b"temp").unwrap();
    drop(f);
    drop(guard);
    assert!(!guarded_path.exists());

    // Disarmed guard keeps published file; long dst_name falls back cleanly.
    let long_name = "x".repeat(250);
    let (keep_guard, mut f2) = SafeFs::create_unique_temp(&base, &long_name, "stage").unwrap();
    let kept_path = keep_guard.path().to_path_buf();
    assert!(!kept_path.file_name().unwrap().to_str().unwrap().contains(&long_name));
    f2.write_all(b"keep").unwrap();
    drop(f2);
    keep_guard.disarm();
    assert!(kept_path.exists());

    // Dropping an armed guard for a deleted path must not panic.
    let missing_guard = TempFileGuard::new(base.join("already-gone.tmp"));
    drop(missing_guard);
}

#[test]
fn safe_fs_enforces_caps_utf8_staging_and_probe_semantics() {
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let reg = base.join("data.txt");
    fs::write(&reg, b"hello").unwrap();
    let subdir = base.join("subdir");
    fs::create_dir(&subdir).unwrap();

    // `probe_symlink_metadata` returns `Ok(None)` only for `NotFound`.
    assert!(SafeFs::probe_symlink_metadata(&base.join("missing"), "probe").unwrap().is_none());
    assert!(SafeFs::probe_symlink_metadata(&reg, "probe").unwrap().is_some());
    let enotdir = SafeFs::probe_symlink_metadata(&reg.join("child"), "probe").unwrap_err();
    assert_eq!(enotdir.code, 2);

    // Exact byte cap boundary: `len == cap` succeeds; `len == cap + 1` fails.
    assert_eq!(SafeFs::read_regular_string_capped(&reg, 5, "cap").unwrap(), "hello");
    let over_cap = SafeFs::read_regular_nofollow_capped(&reg, 4, "cap").unwrap_err();
    assert_eq!(over_cap.code, 2);
    assert!(over_cap.message.contains("exceeds 4-byte limit"), "{over_cap}");

    // Directories fail as non-regular across open, regular, and capped APIs.
    assert_eq!(SafeFs::regular(&subdir, "reg").unwrap_err().code, 1);
    assert_eq!(SafeFs::open_regular_nofollow_nonblock(&subdir, "open").unwrap_err().code, 1);
    assert_eq!(SafeFs::read_regular_nofollow_capped(&subdir, 16, "cap").unwrap_err().code, 2);

    // Invalid UTF-8 triggers an error in `read_regular_string_capped`.
    let raw_bin = base.join("raw.bin");
    fs::write(&raw_bin, [0xff, 0xfe]).unwrap();
    let bad_utf8 = SafeFs::read_regular_string_capped(&raw_bin, 8, "utf8").unwrap_err();
    assert_eq!(bad_utf8.code, 2);
    assert!(bad_utf8.message.contains("not valid UTF-8"), "{bad_utf8}");

    // Strict read, expected canonical path check, and staging into nested dirs.
    let (bytes, raw_hash) = SafeFs::read_regular_file_strict_raw(&reg, Some(&reg), "read").unwrap();
    let (bytes2, hex_hash) = SafeFs::read_regular_file_strict(&reg, Some(&reg), "read").unwrap();
    assert_eq!(bytes, b"hello");
    assert_eq!(bytes2, b"hello");
    assert_eq!(hex_hash.len(), 64);
    assert_eq!(SafeFs::sha256_file(&reg, "hash").unwrap(), hex_hash);
    assert_ne!(raw_hash, [0u8; 32]);

    let wrong_canon = base.join("other.txt");
    let canon_err = SafeFs::read_regular_file_strict(&reg, Some(&wrong_canon), "read").unwrap_err();
    assert_eq!(canon_err.code, 1);

    let staged = base.join("nested/dir/staged.txt");
    let staged_sha = SafeFs::stage_regular_file(&reg, &staged, "stage").unwrap();
    assert_eq!(staged_sha, hex_hash);
    assert_eq!(fs::read(&staged).unwrap(), b"hello");
}

#[cfg(unix)]
#[test]
fn safe_fs_unix_rejects_symlinks_strictly_and_restores_readonly_trees() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let target = base.join("target.txt");
    fs::write(&target, b"payload").unwrap();
    let link = base.join("link.txt");
    symlink(&target, &link).unwrap();

    // `deref` variants follow symlinks; `strict` / `nofollow` reject them.
    let (deref_bytes, deref_sha) = SafeFs::read_regular_file_deref(&link, "deref").unwrap();
    assert_eq!(deref_bytes, b"payload");
    assert_eq!(SafeFs::sha256_file_deref(&link, "deref").unwrap(), deref_sha);

    assert_eq!(SafeFs::regular(&link, "strict").unwrap_err().code, 1);
    assert_eq!(SafeFs::read_regular_file_strict(&link, None, "strict").unwrap_err().code, 1);
    assert_eq!(SafeFs::open_regular_nofollow_nonblock(&link, "open").unwrap_err().code, 2);
    assert_eq!(SafeFs::read_regular_nofollow_capped(&link, 64, "cap").unwrap_err().code, 2);
    assert!(
        SafeFs::probe_symlink_metadata(&link, "probe").unwrap().unwrap().file_type().is_symlink()
    );

    struct RestoreTree(PathBuf, PathBuf);
    impl Drop for RestoreTree {
        fn drop(&mut self) {
            let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
            let _ = fs::set_permissions(&self.1, fs::Permissions::from_mode(0o600));
        }
    }

    // `create_dir_mode`, `set_mode`, and `make_tree_writable` on locked tree
    // (restored before tempdir cleanup even on assertion failure).
    let ro_tree = base.join("ro_tree");
    let nested_dir = ro_tree.join("sub");
    SafeFs::create_dir_mode(&nested_dir, 0o700, "mode").unwrap();
    assert_eq!(fs::symlink_metadata(&nested_dir).unwrap().permissions().mode() & 0o777, 0o700);
    let ro_file = nested_dir.join("leaf.txt");
    fs::write(&ro_file, b"locked").unwrap();
    let _restore = RestoreTree(nested_dir.clone(), ro_file.clone());
    SafeFs::set_mode(&ro_file, 0o400, "mode").unwrap();
    SafeFs::set_mode(&nested_dir, 0o500, "mode").unwrap();

    SafeFs::make_tree_writable(&ro_tree);
    assert_eq!(fs::symlink_metadata(&nested_dir).unwrap().permissions().mode() & 0o777, 0o700);
    assert_eq!(fs::symlink_metadata(&ro_file).unwrap().permissions().mode() & 0o777, 0o600);
}
