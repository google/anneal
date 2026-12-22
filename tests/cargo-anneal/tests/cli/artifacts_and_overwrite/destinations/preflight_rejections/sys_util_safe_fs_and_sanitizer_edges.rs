// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeMap, fs, io, path::Path};

use cargo_anneal::sys_util::{SafeFs, SysSanitizer, TempFileGuard, failure_from_io};
use sha2::{Digest as _, Sha256};

fn sha_hex(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

#[cfg(unix)]
fn unix_mode(path: &Path) -> u32 {
    use std::os::unix::fs::PermissionsExt as _;
    fs::symlink_metadata(path).expect("metadata").permissions().mode() & 0o777
}

fn build_elf64(
    class: u8,
    data: u8,
    e_phoff: u64,
    e_phnum: u16,
    phdrs: &[(u32, u64, u64)],
    payload: &[u8],
) -> Vec<u8> {
    let ph_start = 64usize;
    let ph_end = ph_start + phdrs.len() * 56;
    let mut out = vec![0u8; ph_end + payload.len()];
    out[0..4].copy_from_slice(b"\x7fELF");
    out[4] = class;
    out[5] = data;
    out[32..40].copy_from_slice(&e_phoff.to_le_bytes());
    out[54..56].copy_from_slice(&56u16.to_le_bytes());
    out[56..58].copy_from_slice(&e_phnum.to_le_bytes());
    for (idx, &(ptype, poff, pfilesz)) in phdrs.iter().enumerate() {
        let base = ph_start + idx * 56;
        out[base..base + 4].copy_from_slice(&ptype.to_le_bytes());
        out[base + 8..base + 16].copy_from_slice(&poff.to_le_bytes());
        out[base + 32..base + 40].copy_from_slice(&pfilesz.to_le_bytes());
    }
    out[ph_end..].copy_from_slice(payload);
    out
}

#[test]
fn failure_from_io_and_temp_file_guard_edges() {
    let dir = tempfile::tempdir().expect("tempdir");

    let missing_err = io::Error::new(io::ErrorKind::NotFound, "no entry");
    let f_missing = failure_from_io("stage", "missing target", &missing_err);
    assert_eq!((f_missing.code, f_missing.phase.as_str()), (2, "stage"));
    assert_eq!(f_missing.message, "missing target");
    assert!(!f_missing.is_unwritable_io_error());

    let denied_err = io::Error::new(io::ErrorKind::PermissionDenied, "denied");
    let f_denied = failure_from_io("cache", "eacces", &denied_err);
    assert!(f_denied.is_unwritable_io_error());

    #[cfg(unix)]
    {
        let erofs = io::Error::from_raw_os_error(libc::EROFS);
        let f_erofs = failure_from_io("cache", "rofs", &erofs);
        assert!(f_erofs.is_unwritable_io_error());
    }

    // Armed TempFileGuard deletes on Drop and tolerates an already-missing
    // target.
    let armed_path = dir.path().join("armed.tmp");
    fs::write(&armed_path, b"temp").expect("write armed");
    let guard = TempFileGuard::new(armed_path.clone());
    assert_eq!(guard.path(), armed_path.as_path());
    drop(guard);
    assert!(!armed_path.exists());

    let gone_guard = TempFileGuard::new(dir.path().join("already-gone.tmp"));
    drop(gone_guard);

    // Disarmed guard keeps the published file intact after scope exit.
    let disarmed_path = dir.path().join("kept.tmp");
    fs::write(&disarmed_path, b"keep").expect("write kept");
    let disarmed = TempFileGuard::new(disarmed_path.clone());
    disarmed.disarm();
    assert_eq!(fs::read(&disarmed_path).expect("kept readable"), b"keep");
}

#[test]
fn safe_fs_open_probe_regular_read_and_digest_edges() {
    let dir = tempfile::tempdir().expect("tempdir");
    let p = dir.path();
    let reg = p.join("reg.txt");
    let data = b"hello-safe-fs";
    fs::write(&reg, data).expect("write reg");
    let sub = p.join("subdir");
    fs::create_dir(&sub).expect("mkdir sub");
    let missing = p.join("missing.txt");

    // `probe_symlink_metadata` distinguishes missing (`None`) vs file vs error.
    assert!(SafeFs::probe_symlink_metadata(&missing, "probe").expect("missing ok").is_none());
    assert!(
        SafeFs::probe_symlink_metadata(&reg, "probe").expect("reg ok").expect("some").is_file()
    );
    let err_parent = SafeFs::probe_symlink_metadata(&reg.join("child"), "probe").unwrap_err();
    assert_eq!((err_parent.code, err_parent.phase.as_str()), (2, "probe"));
    assert!(err_parent.message.contains("cannot inspect"), "{err_parent}");

    // `regular` and `open_regular_nofollow_nonblock` accept regular files and
    // reject directories and missing paths cleanly.
    SafeFs::regular(&reg, "reg").expect("regular accepts reg");
    assert!(SafeFs::open_regular_nofollow_nonblock(&reg, "open").is_ok());

    let err_dir_reg = SafeFs::regular(&sub, "reg").unwrap_err();
    assert_eq!((err_dir_reg.code, err_dir_reg.phase.as_str()), (1, "reg"));
    assert!(err_dir_reg.message.contains("expected a regular file"), "{err_dir_reg}");

    let err_dir_open = SafeFs::open_regular_nofollow_nonblock(&sub, "open").unwrap_err();
    assert_eq!((err_dir_open.code, err_dir_open.phase.as_str()), (1, "open"));
    assert!(err_dir_open.message.contains("expected a regular file"), "{err_dir_open}");

    let err_miss_reg = SafeFs::regular(&missing, "reg").unwrap_err();
    assert_eq!(err_miss_reg.code, 2);
    assert!(err_miss_reg.message.contains("cannot inspect"), "{err_miss_reg}");

    let err_miss_open = SafeFs::open_regular_nofollow_nonblock(&missing, "open").unwrap_err();
    assert_eq!(err_miss_open.code, 2);
    assert!(err_miss_open.message.contains("cannot read"), "{err_miss_open}");

    // Strict vs deref reads and digests, plus expected canonical path check.
    let expected_sha = sha_hex(data);
    let canon_reg = fs::canonicalize(&reg).expect("canon reg");
    let (raw_bytes, raw_digest) =
        SafeFs::read_regular_file_strict_raw(&reg, Some(&canon_reg), "strict").expect("strict ok");
    assert_eq!(raw_bytes, data);
    assert_eq!(raw_digest, <[u8; 32]>::from(Sha256::digest(data)));
    assert_eq!(SafeFs::sha256_file(&reg, "sha").expect("sha"), expected_sha);
    assert_eq!(SafeFs::sha256_file_deref(&reg, "sha").expect("sha deref"), expected_sha);

    let err_canon =
        SafeFs::read_regular_file_strict_raw(&reg, Some(&p.join("wrong")), "strict").unwrap_err();
    assert_eq!((err_canon.code, err_canon.phase.as_str()), (1, "strict"));
    assert!(err_canon.message.contains("expected a regular file"), "{err_canon}");

    // Capped raw and UTF-8 reads enforce exact boundary and valid UTF-8.
    let limit = data.len() as u64;
    assert_eq!(SafeFs::read_regular_nofollow_capped(&reg, limit, "cap").expect("exact"), data);
    assert_eq!(
        SafeFs::read_regular_string_capped(&reg, limit, "cap").expect("utf8 ok"),
        "hello-safe-fs"
    );
    let err_over = SafeFs::read_regular_nofollow_capped(&reg, limit - 1, "cap").unwrap_err();
    assert_eq!((err_over.code, err_over.phase.as_str()), (2, "cap"));
    assert!(err_over.message.contains(&format!("exceeds {}-byte limit", limit - 1)), "{err_over}");

    let err_dir_cap = SafeFs::read_regular_nofollow_capped(&sub, 64, "cap").unwrap_err();
    assert_eq!(err_dir_cap.code, 2);
    assert!(err_dir_cap.message.contains("expected a regular file"), "{err_dir_cap}");

    let bad_utf8 = p.join("bad_utf8.bin");
    fs::write(&bad_utf8, [0xffu8, 0xfe]).expect("write bad utf8");
    let err_utf8 = SafeFs::read_regular_string_capped(&bad_utf8, 16, "cap").unwrap_err();
    assert_eq!((err_utf8.code, err_utf8.phase.as_str()), (2, "cap"));
    assert!(err_utf8.message.contains("is not valid UTF-8"), "{err_utf8}");

    #[cfg(unix)]
    {
        use std::{os::unix::fs::symlink, process::Command};

        let link_reg = p.join("link-to-reg");
        symlink(&reg, &link_reg).expect("symlink reg");
        let link_dir = p.join("link-to-sub");
        symlink(&sub, &link_dir).expect("symlink sub");

        assert!(
            SafeFs::probe_symlink_metadata(&link_reg, "probe")
                .expect("probe link")
                .expect("some")
                .file_type()
                .is_symlink()
        );
        let err_sym_open = SafeFs::open_regular_nofollow_nonblock(&link_reg, "open").unwrap_err();
        assert_eq!(err_sym_open.code, 2);
        assert!(err_sym_open.message.contains("cannot read"), "{err_sym_open}");

        let err_sym_reg = SafeFs::regular(&link_reg, "reg").unwrap_err();
        assert_eq!(err_sym_reg.code, 1);
        assert!(err_sym_reg.message.contains("expected a regular file"), "{err_sym_reg}");

        let err_sym_sha = SafeFs::sha256_file(&link_reg, "sha").unwrap_err();
        assert_eq!(err_sym_sha.code, 1);
        assert!(err_sym_sha.message.contains("expected a regular file"), "{err_sym_sha}");

        // Deref follows symlink to regular file and rejects symlink to dir.
        let (deref_bytes, deref_sha) =
            SafeFs::read_regular_file_deref(&link_reg, "deref").expect("deref reg ok");
        assert_eq!(
            (deref_bytes.as_slice(), deref_sha.as_str()),
            (data.as_slice(), expected_sha.as_str())
        );
        assert_eq!(SafeFs::sha256_file_deref(&link_reg, "deref").expect("sha"), expected_sha);

        let err_deref_dir = SafeFs::read_regular_file_deref(&link_dir, "deref").unwrap_err();
        assert_eq!(err_deref_dir.code, 1);
        assert!(err_deref_dir.message.contains("expected a regular file"), "{err_deref_dir}");

        // Non-blocking open fails closed on FIFOs without hanging.
        let fifo = p.join("pipe");
        assert!(Command::new("mkfifo").arg(&fifo).status().expect("mkfifo").success());
        let err_fifo = SafeFs::open_regular_nofollow_nonblock(&fifo, "open").unwrap_err();
        assert_eq!(err_fifo.code, 1);
        assert!(err_fifo.message.contains("expected a regular file"), "{err_fifo}");
    }
}

#[test]
fn safe_fs_staging_modes_tree_permissions_and_unique_temp_edges() {
    let dir = tempfile::tempdir().expect("tempdir");
    let p = dir.path();
    let src = p.join("src.txt");
    fs::write(&src, b"payload").expect("write src");
    let staged = p.join("nested/dir/dst.txt");

    let sha = SafeFs::stage_regular_file(&src, &staged, "stage").expect("stage ok");
    assert_eq!(sha, sha_hex(b"payload"));
    assert_eq!(fs::read(&staged).expect("read staged"), b"payload");

    let err_dir_copy =
        SafeFs::copy_readonly_file(&p.join("nested"), &p.join("out"), "copy").unwrap_err();
    assert_eq!(err_dir_copy.code, 2);
    assert!(err_dir_copy.message.contains("expected a regular file"), "{err_dir_copy}");

    // `create_unique_temp` supports long destination names (>240) and cleans
    // up via guard, failing closed when parent is not a directory.
    let (guard_short, _f1) = SafeFs::create_unique_temp(p, "short.bin", "tmp").expect("short tmp");
    let short_name = guard_short.path().file_name().expect("fname").to_string_lossy();
    assert!(short_name.starts_with(".tmp-") && short_name.ends_with("short.bin"), "{short_name}");
    let short_path = guard_short.path().to_path_buf();
    drop(guard_short);
    assert!(!short_path.exists());

    let long_dst = "x".repeat(250);
    let (guard_long, _f2) = SafeFs::create_unique_temp(p, &long_dst, "tmp").expect("long tmp");
    let long_name = guard_long.path().file_name().expect("fname").to_string_lossy();
    assert!(long_name.starts_with(".tmp-") && !long_name.contains(&long_dst), "{long_name}");
    #[cfg(unix)]
    assert_eq!(unix_mode(guard_long.path()), 0o600);
    drop(guard_long);

    let Err(err_tmp) = SafeFs::create_unique_temp(&src, "x", "tmp") else {
        panic!("expected create_unique_temp failure");
    };
    assert_eq!((err_tmp.code, err_tmp.phase.as_str()), (2, "tmp"));
    assert!(err_tmp.message.contains("cannot create temporary cache entry"), "{err_tmp}");

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let link_src = p.join("link-src");
        symlink(&src, &link_src).expect("symlink src");
        let err_stage = SafeFs::stage_regular_file(&link_src, &p.join("out"), "stage").unwrap_err();
        assert_eq!(err_stage.code, 1);
        assert!(err_stage.message.contains("expected a regular file"), "{err_stage}");

        // Explicit dir/file mode, `copy_readonly_file`, and writable tree.
        let ro_tree = p.join("ro_tree");
        let ro_sub = ro_tree.join("sub");
        SafeFs::create_dir_mode(&ro_sub, 0o750, "stage").expect("create dir mode");
        assert_eq!(unix_mode(&ro_sub), 0o750);

        let ro_file = ro_sub.join("inner.txt");
        SafeFs::copy_readonly_file(&link_src, &ro_file, "copy").expect("deref copy");
        assert_eq!(unix_mode(&ro_file), 0o444);

        let ext_victim = p.join("ext-victim.txt");
        fs::write(&ext_victim, b"v").expect("write victim");
        SafeFs::set_mode(&ext_victim, 0o444, "stage").expect("set victim 444");
        symlink(&ext_victim, ro_sub.join("ext-link")).expect("symlink victim");
        SafeFs::set_mode(&ro_sub, 0o500, "stage").expect("lock ro_sub");

        SafeFs::make_tree_writable(&ro_tree);
        assert_eq!(unix_mode(&ro_sub), 0o700);
        assert_eq!(unix_mode(&ro_file), 0o600);
        assert_eq!(unix_mode(&ext_victim), 0o444, "must not chmod through symlinks");
    }
}

#[test]
fn sys_sanitizer_loader_env_and_elf64_pt_interp_edges() {
    let dir = tempfile::tempdir().expect("tempdir");
    let p = dir.path();

    // Forbidden loader prefixes (`LD_*`, `DYLD_*`) fail; benign vars pass.
    for key in ["LD_PRELOAD", "LD_LIBRARY_PATH", "DYLD_INSERT_LIBRARIES"] {
        let env = BTreeMap::from([(key.to_owned(), "/evil.so".to_owned())]);
        let err = SysSanitizer::reject_forbidden_loader_env(&env).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "sandbox"));
        assert!(err.message.contains("dynamic linker environment variable"), "{err}");
    }
    let ok_env = BTreeMap::from([
        ("PATH".to_owned(), "/usr/bin".to_owned()),
        ("APP_LD_FLAG".to_owned(), "1".to_owned()),
    ]);
    SysSanitizer::reject_forbidden_loader_env(&ok_env).expect("benign env passes");

    // Reject truncated, non-ELF, big-endian/ELF32, empty, and OOB `PT_INTERP`.
    let tiny = p.join("tiny");
    fs::write(&tiny, b"\x7fELF").expect("write tiny");
    let err_tiny = SysSanitizer::parse_elf64_pt_interp(&tiny).unwrap_err();
    assert!(err_tiny.contains("smaller than an ELF64 header"), "{err_tiny}");

    let non_elf = p.join("non_elf");
    fs::write(&non_elf, vec![0u8; 64]).expect("write non-elf");
    let err_non_elf = SysSanitizer::parse_elf64_pt_interp(&non_elf).unwrap_err();
    assert!(err_non_elf.contains("is not an ELF binary"), "{err_non_elf}");

    let elf32 = p.join("elf32");
    fs::write(&elf32, build_elf64(1, 1, 0, 0, &[], &[])).expect("write elf32");
    let err_elf32 = SysSanitizer::parse_elf64_pt_interp(&elf32).unwrap_err();
    assert!(err_elf32.contains("is not little-endian ELF64"), "{err_elf32}");

    let elf_be = p.join("elf_be");
    fs::write(&elf_be, build_elf64(2, 2, 0, 0, &[], &[])).expect("write elf_be");
    let err_be = SysSanitizer::parse_elf64_pt_interp(&elf_be).unwrap_err();
    assert!(err_be.contains("is not little-endian ELF64"), "{err_be}");

    let empty_interp = p.join("empty_interp");
    fs::write(&empty_interp, build_elf64(2, 1, 64, 1, &[(3, 120, 1)], b"\0"))
        .expect("write empty interp");
    let err_empty = SysSanitizer::parse_elf64_pt_interp(&empty_interp).unwrap_err();
    assert!(err_empty.contains("empty PT_INTERP"), "{err_empty}");

    let oob_interp = p.join("oob_interp");
    fs::write(&oob_interp, build_elf64(2, 1, 64, 1, &[(3, 120, 99)], b"/ld\0"))
        .expect("write oob interp");
    let err_oob = SysSanitizer::parse_elf64_pt_interp(&oob_interp).unwrap_err();
    assert!(err_oob.contains("extends past EOF"), "{err_oob}");

    // Static ELF64 (`e_phnum == 0` or `PT_LOAD`-only) resolves to `Ok(None)`.
    let static_elf = p.join("static_elf");
    fs::write(&static_elf, build_elf64(2, 1, 64, 1, &[(1, 120, 4)], b"data"))
        .expect("write static elf");
    assert_eq!(SysSanitizer::parse_elf64_pt_interp(&static_elf).expect("static ok"), None);
    assert!(SysSanitizer::resolve_pt_interp_paths(&static_elf).expect("static empty").is_empty());

    let zero_ph = p.join("zero_ph");
    fs::write(&zero_ph, build_elf64(2, 1, 0, 0, &[], &[])).expect("write zero_ph");
    assert_eq!(SysSanitizer::parse_elf64_pt_interp(&zero_ph).expect("zero phdr ok"), None);

    // Dynamic ELF64 with canonical vs symlinked `PT_INTERP` path.
    let target_ld = p.join("real-ld.so");
    fs::write(&target_ld, b"").expect("write real ld");
    let canon_ld = fs::canonicalize(&target_ld).expect("canon ld");
    let mut payload_canon = canon_ld.to_string_lossy().as_bytes().to_vec();
    payload_canon.push(0);
    let elf_canon = p.join("elf_canon");
    fs::write(
        &elf_canon,
        build_elf64(2, 1, 64, 1, &[(3, 120, payload_canon.len() as u64)], &payload_canon),
    )
    .expect("write elf canon");
    assert_eq!(
        SysSanitizer::resolve_pt_interp_paths(&elf_canon).expect("resolve canon"),
        vec![canon_ld.clone()]
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym_ld = p.join("sym-ld.so");
        symlink(&canon_ld, &sym_ld).expect("symlink ld");
        let mut payload_sym = sym_ld.to_string_lossy().as_bytes().to_vec();
        payload_sym.push(0);
        let elf_sym = p.join("elf_sym");
        fs::write(
            &elf_sym,
            build_elf64(2, 1, 64, 1, &[(3, 120, payload_sym.len() as u64)], &payload_sym),
        )
        .expect("write elf sym");
        assert_eq!(
            SysSanitizer::resolve_pt_interp_paths(&elf_sym).expect("resolve sym"),
            vec![sym_ld, canon_ld]
        );
    }
}
