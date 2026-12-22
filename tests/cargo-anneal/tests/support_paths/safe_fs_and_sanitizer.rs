// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeMap, fs, path::PathBuf};

use cargo_anneal::sys_util::{SafeFs, SysSanitizer, TempFileGuard};

fn build_elf64_le(
    class: u8,
    data: u8,
    phoff: u64,
    phentsize: u16,
    phdrs: &[(u32, u64, u64)],
    payload_offset: usize,
    payload: &[u8],
) -> Vec<u8> {
    let table_end = (phoff as usize).saturating_add(phdrs.len() * usize::from(phentsize));
    let total_len = table_end.max(payload_offset + payload.len());
    let mut buf = vec![0u8; total_len];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = class;
    buf[5] = data;
    buf[32..40].copy_from_slice(&phoff.to_le_bytes());
    buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
    buf[56..58].copy_from_slice(&(phdrs.len() as u16).to_le_bytes());
    for (idx, &(p_type, p_offset, p_filesz)) in phdrs.iter().enumerate() {
        let base = phoff as usize + idx * usize::from(phentsize);
        buf[base..base + 4].copy_from_slice(&p_type.to_le_bytes());
        buf[base + 8..base + 16].copy_from_slice(&p_offset.to_le_bytes());
        buf[base + 32..base + 40].copy_from_slice(&p_filesz.to_le_bytes());
    }
    buf[payload_offset..payload_offset + payload.len()].copy_from_slice(payload);
    buf
}

#[test]
fn temp_file_guard_and_create_unique_temp_enforce_lifecycle_and_mode() {
    let dir = tempfile::tempdir().unwrap();
    let armed_path = dir.path().join("armed.tmp");
    fs::write(&armed_path, b"a").unwrap();
    let guard = TempFileGuard::new(armed_path.clone());
    assert_eq!(guard.path(), armed_path.as_path());
    drop(guard);
    assert!(!armed_path.exists(), "armed TempFileGuard must delete file on drop");

    let disarmed_path = dir.path().join("disarmed.tmp");
    fs::write(&disarmed_path, b"b").unwrap();
    TempFileGuard::new(disarmed_path.clone()).disarm();
    assert!(disarmed_path.exists(), "disarm() must preserve file on drop");

    let (g1, f1) = SafeFs::create_unique_temp(dir.path(), "item.json", "cache").unwrap();
    let (g2, f2) = SafeFs::create_unique_temp(dir.path(), "item.json", "cache").unwrap();
    drop((f1, f2));
    assert_ne!(g1.path(), g2.path());
    let name1 = g1.path().file_name().unwrap().to_str().unwrap();
    assert!(name1.starts_with(".tmp-") && name1.ends_with("-item.json"), "{name1}");

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let mode = fs::symlink_metadata(g1.path()).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "temp file must default to 0o600, got {mode:#o}");
    }

    // Destination names exceeding the 240-byte budget omit the suffix.
    let long_dst = "x".repeat(235);
    let (g_long, f_long) = SafeFs::create_unique_temp(dir.path(), &long_dst, "cache").unwrap();
    drop(f_long);
    let long_name = g_long.path().file_name().unwrap().to_str().unwrap();
    assert!(long_name.starts_with(".tmp-") && !long_name.ends_with('x'), "{long_name}");
    drop((g1, g2, g_long));

    let err = SafeFs::create_unique_temp(&dir.path().join("missing"), "a", "cache")
        .err()
        .expect("missing parent dir must fail");
    assert_eq!(err.code, 2, "{err}");
}

#[test]
fn safe_fs_regular_probe_metadata_and_open_nofollow_nonblock() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("data.txt");
    let sub = dir.path().join("sub");
    let missing = dir.path().join("missing.txt");
    fs::write(&file, b"hello").unwrap();
    fs::create_dir(&sub).unwrap();

    SafeFs::regular(&file, "inputs").unwrap();
    let dir_err = SafeFs::regular(&sub, "inputs").unwrap_err();
    assert_eq!((dir_err.code, dir_err.phase.as_str()), (1, "inputs"));
    assert!(dir_err.message.contains("expected a regular file"), "{dir_err}");
    assert_eq!(SafeFs::regular(&missing, "inputs").unwrap_err().code, 2);

    assert!(SafeFs::probe_symlink_metadata(&missing, "inputs").unwrap().is_none());
    let f_meta = SafeFs::probe_symlink_metadata(&file, "inputs").unwrap().unwrap();
    assert!(f_meta.file_type().is_file());
    let notdir_err = SafeFs::probe_symlink_metadata(&file.join("child"), "inputs").unwrap_err();
    assert_eq!(notdir_err.code, 2, "{notdir_err}");

    assert!(SafeFs::open_regular_nofollow_nonblock(&file, "inputs").is_ok());
    let open_dir_err = SafeFs::open_regular_nofollow_nonblock(&sub, "inputs").unwrap_err();
    assert_eq!(open_dir_err.code, 1, "{open_dir_err}");

    #[cfg(unix)]
    {
        use std::{os::unix::fs::symlink, process::Command};

        let link = dir.path().join("link.txt");
        symlink(&file, &link).unwrap();
        let sym_err = SafeFs::regular(&link, "inputs").unwrap_err();
        assert_eq!(sym_err.code, 1, "{sym_err}");
        assert!(sym_err.message.contains("expected a regular file"), "{sym_err}");

        let dangling = dir.path().join("dangling.txt");
        symlink(dir.path().join("nope"), &dangling).unwrap();
        for p in [&link, &dangling] {
            let m = SafeFs::probe_symlink_metadata(p, "inputs").unwrap().unwrap();
            assert!(m.file_type().is_symlink(), "probe must not follow {}", p.display());
        }

        let open_sym_err = SafeFs::open_regular_nofollow_nonblock(&link, "inputs").unwrap_err();
        assert_eq!(open_sym_err.code, 2, "{open_sym_err}");

        let fifo = dir.path().join("pipe");
        assert!(Command::new("mkfifo").arg(&fifo).status().unwrap().success());
        let fifo_err = SafeFs::open_regular_nofollow_nonblock(&fifo, "inputs").unwrap_err();
        assert_eq!(fifo_err.code, 1, "{fifo_err}");
    }
}

#[test]
fn safe_fs_strict_deref_capped_and_staging_invariants() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("src.rs");
    let other = dir.path().join("other.rs");
    let sub = dir.path().join("sub");
    fs::write(&file, b"pub fn f() {}\n").unwrap();
    fs::write(&other, b"pub fn g() {}\n").unwrap();
    fs::create_dir(&sub).unwrap();

    let canon_file = fs::canonicalize(&file).unwrap();
    let canon_other = fs::canonicalize(&other).unwrap();
    let (bytes, sha) =
        SafeFs::read_regular_file_strict(&file, Some(&canon_file), "inputs").unwrap();
    assert_eq!(bytes, b"pub fn f() {}\n");
    assert_eq!(sha.len(), 64);
    assert_eq!(SafeFs::sha256_file(&file, "inputs").unwrap(), sha);

    let mismatch =
        SafeFs::read_regular_file_strict(&file, Some(&canon_other), "inputs").unwrap_err();
    assert_eq!(mismatch.code, 1, "{mismatch}");
    assert!(mismatch.message.contains("expected a regular file"), "{mismatch}");

    let (deref_bytes, deref_sha) = SafeFs::read_regular_file_deref(&file, "inputs").unwrap();
    assert_eq!((deref_bytes, deref_sha.clone()), (bytes, sha.clone()));
    assert_eq!(SafeFs::sha256_file_deref(&file, "inputs").unwrap(), sha);
    assert_eq!(SafeFs::read_regular_file_deref(&sub, "inputs").unwrap_err().code, 1);

    let staged = dir.path().join("stage/nested/src.rs");
    let staged_sha = SafeFs::stage_regular_file(&file, &staged, "staging").unwrap();
    assert_eq!(staged_sha, sha);
    assert_eq!(fs::read(&staged).unwrap(), b"pub fn f() {}\n");

    let exact_len = b"pub fn f() {}\n".len() as u64;
    assert_eq!(
        SafeFs::read_regular_string_capped(&file, exact_len, "audit").unwrap(),
        "pub fn f() {}\n"
    );
    let over_err = SafeFs::read_regular_nofollow_capped(&file, exact_len - 1, "audit").unwrap_err();
    assert_eq!(over_err.code, 2, "{over_err}");
    assert!(over_err.message.contains("byte limit"), "{over_err}");

    let bad_utf8 = dir.path().join("bad.bin");
    fs::write(&bad_utf8, b"\xff\xfe").unwrap();
    let utf8_err = SafeFs::read_regular_string_capped(&bad_utf8, 16, "audit").unwrap_err();
    assert_eq!(utf8_err.code, 2, "{utf8_err}");
    assert!(utf8_err.message.contains("not valid UTF-8"), "{utf8_err}");
    assert_eq!(SafeFs::read_regular_nofollow_capped(&sub, 16, "audit").unwrap_err().code, 2);

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let link = dir.path().join("link.rs");
        symlink(&file, &link).unwrap();
        let (l_bytes, l_sha) = SafeFs::read_regular_file_deref(&link, "inputs").unwrap();
        assert_eq!((l_bytes, l_sha), (b"pub fn f() {}\n".to_vec(), sha.clone()));
        assert_eq!(SafeFs::sha256_file_deref(&link, "inputs").unwrap(), sha);

        let link_dir = dir.path().join("link_sub");
        symlink(&sub, &link_dir).unwrap();
        assert_eq!(SafeFs::read_regular_file_deref(&link_dir, "inputs").unwrap_err().code, 1);
        assert_eq!(SafeFs::read_regular_file_strict(&link, None, "inputs").unwrap_err().code, 1);
        assert_eq!(
            SafeFs::stage_regular_file(&link, &dir.path().join("stage/x.rs"), "staging")
                .unwrap_err()
                .code,
            1
        );
        assert_eq!(SafeFs::read_regular_nofollow_capped(&link, 100, "audit").unwrap_err().code, 2);
    }
}

#[test]
fn safe_fs_permissions_copy_readonly_and_make_tree_writable() {
    let dir = tempfile::tempdir().unwrap();
    let nested = dir.path().join("tree/sub");
    SafeFs::create_dir_mode(&nested, 0o700, "staging").unwrap();
    assert!(nested.is_dir());

    let src = dir.path().join("src.txt");
    fs::write(&src, b"readonly-body").unwrap();
    let dst = dir.path().join("ro/nested/out.txt");
    SafeFs::copy_readonly_file(&src, &dst, "staging").unwrap();
    assert_eq!(fs::read(&dst).unwrap(), b"readonly-body");

    #[cfg(unix)]
    {
        use std::os::unix::fs::{PermissionsExt as _, symlink};

        assert_eq!(fs::symlink_metadata(&nested).unwrap().permissions().mode() & 0o777, 0o700);
        assert_eq!(fs::symlink_metadata(&dst).unwrap().permissions().mode() & 0o777, 0o444);

        let link_src = dir.path().join("link_src.txt");
        symlink(&src, &link_src).unwrap();
        let dst2 = dir.path().join("ro/nested/out2.txt");
        SafeFs::copy_readonly_file(&link_src, &dst2, "staging").unwrap();
        assert_eq!(fs::read(&dst2).unwrap(), b"readonly-body");
        assert_eq!(fs::symlink_metadata(&dst2).unwrap().permissions().mode() & 0o777, 0o444);

        let outside = dir.path().join("outside_ro.txt");
        fs::write(&outside, b"keep").unwrap();
        SafeFs::set_mode(&outside, 0o444, "staging").unwrap();

        let locked_tree = dir.path().join("locked");
        let inner_dir = locked_tree.join("dir");
        fs::create_dir_all(&inner_dir).unwrap();
        let inner_file = inner_dir.join("file.txt");
        fs::write(&inner_file, b"f").unwrap();
        symlink(&outside, inner_dir.join("ext_link")).unwrap();
        SafeFs::set_mode(&inner_file, 0o444, "staging").unwrap();
        SafeFs::set_mode(&inner_dir, 0o500, "staging").unwrap();

        SafeFs::make_tree_writable(&locked_tree);
        assert_eq!(fs::symlink_metadata(&inner_dir).unwrap().permissions().mode() & 0o777, 0o700);
        assert_eq!(fs::symlink_metadata(&inner_file).unwrap().permissions().mode() & 0o777, 0o600);
        assert_eq!(fs::symlink_metadata(&outside).unwrap().permissions().mode() & 0o777, 0o444);
        SafeFs::set_mode(&outside, 0o644, "cleanup").unwrap();
    }
}

#[test]
fn sys_sanitizer_loader_env_and_elf64_pt_interp_edges() {
    for bad_key in ["LD_PRELOAD", "LD_LIBRARY_PATH", "LD_AUDIT", "DYLD_INSERT_LIBRARIES"] {
        let env = BTreeMap::from([(bad_key.to_owned(), "/tmp/evil.so".to_owned())]);
        let err = SysSanitizer::reject_forbidden_loader_env(&env).unwrap_err();
        assert_eq!(err.code, 2, "{bad_key}: {err}");
        assert!(err.message.contains("dynamic linker"), "{err}");
    }
    let clean_env = BTreeMap::from([
        ("PATH".into(), "/usr/bin".into()),
        ("RUST_LOG".into(), "info".into()),
        ("HOLD_VAR".into(), "1".into()),
        ("ld_audit".into(), "ignored".into()),
    ]);
    SysSanitizer::reject_forbidden_loader_env(&clean_env).unwrap();

    let dir = tempfile::tempdir().unwrap();
    let write_bin = |name: &str, bytes: &[u8]| -> PathBuf {
        let p = dir.path().join(name);
        fs::write(&p, bytes).unwrap();
        p
    };

    let small = write_bin("small", b"\x7fELF");
    assert!(SysSanitizer::parse_elf64_pt_interp(&small).unwrap_err().contains("smaller"));
    let non_elf = write_bin("non_elf", &[0u8; 64]);
    assert!(SysSanitizer::parse_elf64_pt_interp(&non_elf).unwrap_err().contains("not an ELF"));
    let elf32 = write_bin("elf32", &build_elf64_le(1, 1, 64, 56, &[], 64, &[]));
    assert!(
        SysSanitizer::parse_elf64_pt_interp(&elf32).unwrap_err().contains("little-endian ELF64")
    );
    let elf_be = write_bin("elf_be", &build_elf64_le(2, 2, 64, 56, &[], 64, &[]));
    assert!(
        SysSanitizer::parse_elf64_pt_interp(&elf_be).unwrap_err().contains("little-endian ELF64")
    );

    // Static ELF64 binaries (`e_phnum == 0` and PT_LOAD-only) yield Ok(None).
    let no_phdr = write_bin("no_phdr", &build_elf64_le(2, 1, 0, 56, &[], 64, &[]));
    assert_eq!(SysSanitizer::parse_elf64_pt_interp(&no_phdr).unwrap(), None);
    assert_eq!(SysSanitizer::resolve_pt_interp_paths(&no_phdr).unwrap(), Vec::<PathBuf>::new());
    let pt_load = write_bin("pt_load", &build_elf64_le(2, 1, 64, 56, &[(1, 128, 8)], 128, &[0; 8]));
    assert_eq!(SysSanitizer::parse_elf64_pt_interp(&pt_load).unwrap(), None);

    // Reject corrupt header/phdr/PT_INTERP shapes with specific diagnostics.
    let bad_phent =
        write_bin("bad_phent", &build_elf64_le(2, 1, 64, 32, &[(3, 128, 4)], 128, b"/a\0"));
    let phent_err = SysSanitizer::parse_elf64_pt_interp(&bad_phent).unwrap_err();
    assert!(phent_err.contains("invalid ELF64 e_phentsize 32"), "{phent_err}");
    let mut oob_bytes = build_elf64_le(2, 1, 64, 56, &[(3, 0, 1)], 64, &[]);
    oob_bytes[32..40].copy_from_slice(&4096u64.to_le_bytes());
    let oob_phdr = write_bin("oob_phdr", &oob_bytes);
    assert!(SysSanitizer::parse_elf64_pt_interp(&oob_phdr).unwrap_err().contains("out of bounds"));
    let zero_sz = write_bin("zero_sz", &build_elf64_le(2, 1, 64, 56, &[(3, 120, 0)], 120, b"\0"));
    assert!(SysSanitizer::parse_elf64_pt_interp(&zero_sz).unwrap_err().contains("PT_INTERP size"));
    let huge_sz =
        write_bin("huge_sz", &build_elf64_le(2, 1, 64, 56, &[(3, 120, 4097)], 120, &[b'a'; 4097]));
    assert!(SysSanitizer::parse_elf64_pt_interp(&huge_sz).unwrap_err().contains("PT_INTERP size"));
    let oob_interp =
        write_bin("oob_interp", &build_elf64_le(2, 1, 64, 56, &[(3, 120, 99)], 120, b"a"));
    assert!(SysSanitizer::parse_elf64_pt_interp(&oob_interp).unwrap_err().contains("past EOF"));
    let empty_interp =
        write_bin("empty_interp", &build_elf64_le(2, 1, 64, 56, &[(3, 120, 1)], 120, b"\0"));
    assert!(SysSanitizer::parse_elf64_pt_interp(&empty_interp).unwrap_err().contains("empty"));
    let bad_utf8 =
        write_bin("bad_utf8", &build_elf64_le(2, 1, 64, 56, &[(3, 120, 2)], 120, b"\xff\0"));
    assert!(SysSanitizer::parse_elf64_pt_interp(&bad_utf8).unwrap_err().contains("non-UTF-8"));

    let real_ld = fs::canonicalize(write_bin("ld-real.so", b"")).unwrap();
    let mut payload = real_ld.to_string_lossy().as_bytes().to_vec();
    payload.push(0);
    let elf_real = write_bin(
        "elf_real",
        &build_elf64_le(2, 1, 64, 56, &[(3, 128, payload.len() as u64)], 128, &payload),
    );
    assert_eq!(SysSanitizer::parse_elf64_pt_interp(&elf_real).unwrap(), Some(real_ld.clone()));
    assert_eq!(SysSanitizer::resolve_pt_interp_paths(&elf_real).unwrap(), vec![real_ld.clone()]);

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let link_ld = dir.path().join("ld-link.so");
        symlink(&real_ld, &link_ld).unwrap();
        let mut sym_pay = link_ld.to_string_lossy().as_bytes().to_vec();
        sym_pay.push(0);
        let elf_sym = write_bin(
            "elf_sym",
            &build_elf64_le(2, 1, 64, 56, &[(3, 128, sym_pay.len() as u64)], 128, &sym_pay),
        );
        assert_eq!(SysSanitizer::parse_elf64_pt_interp(&elf_sym).unwrap(), Some(link_ld.clone()));
        let sym_resolved = SysSanitizer::resolve_pt_interp_paths(&elf_sym).unwrap();
        assert_eq!(sym_resolved, vec![link_ld, fs::canonicalize(&real_ld).unwrap()]);
    }
}
