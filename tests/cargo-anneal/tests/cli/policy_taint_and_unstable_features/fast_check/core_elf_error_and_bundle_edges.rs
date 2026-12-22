// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeMap, io::ErrorKind, path::Path};

use cargo_anneal::{
    EMBEDDED_THEORY_BUNDLE_JSON, Failure,
    bundle::{
        BUNDLE_HEADER, CORRESPONDENCE_ADAPTER_PATHS, CORRESPONDENCE_PROOF_PATHS,
        MINIRUST_UPSTREAM_PIN_PATH, PROVENANCE_SOURCES, THEORY_BUNDLE_MANIFEST, UPSTREAM_PIN_PATH,
        embedded_theory_bundle, load_theory_bundle_manifest, parse_bundled_theory,
        render_bundled_theory,
    },
    core::{
        digest::{digest_to_hex, is_sha256_hex, sha256_bytes},
        elf::{
            Elf64PhdrTable, FORBIDDEN_LOADER_ENV_PREFIXES, decode_pt_interp_cstr,
            find_elf64_pt_interp, parse_elf64_ehdr, reject_forbidden_loader_env,
        },
    },
    is_clean_relative_path, is_lean_ident,
};

fn build_ehdr(phoff: u64, phentsize: u16, phnum: u16) -> [u8; 64] {
    let mut ehdr = [0u8; 64];
    ehdr[0..4].copy_from_slice(b"\x7fELF");
    ehdr[4] = 2;
    ehdr[5] = 1;
    ehdr[32..40].copy_from_slice(&phoff.to_le_bytes());
    ehdr[54..56].copy_from_slice(&phentsize.to_le_bytes());
    ehdr[56..58].copy_from_slice(&phnum.to_le_bytes());
    ehdr
}

fn write_phdr(buf: &mut [u8], idx: usize, entsize: usize, p_type: u32, p_off: u64, p_filesz: u64) {
    let base = idx * entsize;
    buf[base..base + 4].copy_from_slice(&p_type.to_le_bytes());
    buf[base + 8..base + 16].copy_from_slice(&p_off.to_le_bytes());
    buf[base + 32..base + 40].copy_from_slice(&p_filesz.to_le_bytes());
}

#[test]
fn loader_env_guards_and_elf64_ehdr_edges() {
    assert_eq!(FORBIDDEN_LOADER_ENV_PREFIXES, ["LD_", "DYLD_"]);

    for key in ["LD_PRELOAD", "LD_", "DYLD_LIBRARY_PATH", "DYLD_"] {
        let env = BTreeMap::from([(key.to_owned(), String::new())]);
        let err = reject_forbidden_loader_env(&env).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "sandbox"));
        assert!(
            err.message.contains(&format!("refusing dynamic linker environment variable {key}")),
            "{err}"
        );
    }

    let ok_env = BTreeMap::from([
        ("OLD_PRELOAD".to_owned(), "1".to_owned()),
        ("MY_LD_PATH".to_owned(), "2".to_owned()),
        ("DYLD".to_owned(), "3".to_owned()),
        ("ld_preload".to_owned(), "4".to_owned()),
        ("dyld_library_path".to_owned(), "5".to_owned()),
    ]);
    reject_forbidden_loader_env(&ok_env).unwrap();
    reject_forbidden_loader_env(&BTreeMap::new()).unwrap();

    let mut bad_magic = build_ehdr(64, 56, 1);
    bad_magic[0] = b'X';
    assert!(
        parse_elf64_ehdr(&bad_magic, 4096, "bin").unwrap_err().contains("is not an ELF binary")
    );

    let mut bad_class = build_ehdr(64, 56, 1);
    bad_class[4] = 1;
    let err_class = parse_elf64_ehdr(&bad_class, 4096, "bin").unwrap_err();
    assert!(err_class.contains("not little-endian ELF64 (class=1, data=1)"), "{err_class}");

    let mut bad_data = build_ehdr(64, 56, 1);
    bad_data[5] = 2;
    let err_data = parse_elf64_ehdr(&bad_data, 4096, "bin").unwrap_err();
    assert!(err_data.contains("not little-endian ELF64 (class=2, data=2)"), "{err_data}");

    // Zero `e_phnum` returns Ok(None) before checking `e_phentsize`.
    assert_eq!(parse_elf64_ehdr(&build_ehdr(64, 0, 0), 64, "bin").unwrap(), None);

    let small_ent = parse_elf64_ehdr(&build_ehdr(64, 55, 1), 4096, "bin").unwrap_err();
    assert!(small_ent.contains("invalid ELF64 e_phentsize 55 in bin"), "{small_ent}");

    let end_ovf = parse_elf64_ehdr(&build_ehdr(u64::MAX - 10, 56, 1), u64::MAX, "bin").unwrap_err();
    assert!(end_ovf.contains("program header table end overflow"), "{end_ovf}");

    let past_eof = parse_elf64_ehdr(&build_ehdr(64, 56, 1), 119, "bin").unwrap_err();
    assert!(past_eof.contains("program header table out of bounds in bin"), "{past_eof}");

    // Header tables larger than 4 MiB are rejected even inside huge files.
    let huge_tbl = parse_elf64_ehdr(&build_ehdr(64, 100, 50_000), u64::MAX, "bin").unwrap_err();
    assert!(huge_tbl.contains("program header table out of bounds in bin"), "{huge_tbl}");

    let valid = parse_elf64_ehdr(&build_ehdr(64, 56, 2), 176, "bin").unwrap().unwrap();
    assert_eq!(
        valid,
        Elf64PhdrTable { e_phoff: 64, e_phentsize: 56, e_phnum: 2, table_bytes: 112 }
    );
}

#[test]
fn elf64_pt_interp_search_and_cstr_edges() {
    let info2 = Elf64PhdrTable { e_phoff: 64, e_phentsize: 56, e_phnum: 2, table_bytes: 112 };

    // Overflowing `e_phnum * e_phentsize` and truncated buffers fail cleanly.
    let mut ovf = info2;
    ovf.e_phnum = usize::MAX;
    assert!(find_elf64_pt_interp(&[], ovf, 4096).unwrap_err().contains("table size overflow"));
    assert!(find_elf64_pt_interp(&[0u8; 111], info2, 4096).unwrap_err().contains("truncated"));

    let mut no_interp = vec![0u8; 112];
    write_phdr(&mut no_interp, 0, 56, 1, 0, 100);
    write_phdr(&mut no_interp, 1, 56, 6, 64, 112);
    assert_eq!(find_elf64_pt_interp(&no_interp, info2, 4096).unwrap(), None);

    // First PT_INTERP wins when multiple PT_INTERP entries are present.
    let mut two_interp = vec![0u8; 168];
    let info3 = Elf64PhdrTable { e_phoff: 64, e_phentsize: 56, e_phnum: 3, table_bytes: 168 };
    write_phdr(&mut two_interp, 0, 56, 1, 0, 100);
    write_phdr(&mut two_interp, 1, 56, 3, 256, 28);
    write_phdr(&mut two_interp, 2, 56, 3, 512, 16);
    assert_eq!(find_elf64_pt_interp(&two_interp, info3, 4096).unwrap(), Some((256, 28)));

    // Exact upper bound (`4096`) passes; `0` and `4097` fail closed.
    let info1 = Elf64PhdrTable { e_phoff: 64, e_phentsize: 56, e_phnum: 1, table_bytes: 56 };
    let mut one = vec![0u8; 56];
    write_phdr(&mut one, 0, 56, 3, 128, 4096);
    assert_eq!(find_elf64_pt_interp(&one, info1, 128 + 4096).unwrap(), Some((128, 4096)));

    for bad_sz in [0u64, 4097u64] {
        write_phdr(&mut one, 0, 56, 3, 128, bad_sz);
        let msg = find_elf64_pt_interp(&one, info1, 10_000).unwrap_err();
        assert!(msg.contains(&format!("invalid PT_INTERP size {bad_sz}")), "{msg}");
    }

    write_phdr(&mut one, 0, 56, 3, u64::MAX - 4, 8);
    assert!(find_elf64_pt_interp(&one, info1, u64::MAX).unwrap_err().contains("offset overflow"));

    write_phdr(&mut one, 0, 56, 3, 100, 20);
    assert!(find_elf64_pt_interp(&one, info1, 119).unwrap_err().contains("extends past EOF"));

    // Stops at first NUL, allows missing NUL, and rejects empty or non-UTF-8.
    assert_eq!(decode_pt_interp_cstr(b"/lib64/ld.so\0\xff").unwrap(), "/lib64/ld.so");
    assert_eq!(decode_pt_interp_cstr(b"/lib/ld-musl.so").unwrap(), "/lib/ld-musl.so");
    for empty in [b"".as_slice(), b"\0/tail".as_slice()] {
        assert_eq!(decode_pt_interp_cstr(empty).unwrap_err(), "empty PT_INTERP");
    }
    assert!(decode_pt_interp_cstr(b"\xff\xfe\0").unwrap_err().contains("non-UTF-8 PT_INTERP"));
}

#[test]
fn failure_envelope_equality_and_unwritable_io_matrix() {
    let base = Failure::new(1, "audit", "mismatch");
    assert_eq!(
        (base.code, base.phase.as_str(), base.to_string().as_str()),
        (1, "audit", "mismatch")
    );
    assert_eq!(base.reason, None);
    assert!(!base.is_unwritable_io_error());

    let pol = Failure::policy("audit", "mismatch");
    assert_eq!(pol, base);
    let with_r = pol.clone().with_reason("heartbeat_limit_exceeded");
    assert_eq!(with_r.reason.as_deref(), Some("heartbeat_limit_exceeded"));
    assert_ne!(with_r, pol);

    let op = Failure::operational("io", "failed");
    assert_eq!(op.code, 2);
    assert_ne!(op, Failure::policy("io", "failed"));
    assert_ne!(op, Failure::operational("other", "failed"));
    assert_ne!(op, Failure::operational("io", "other"));

    for (kind, rofs, expected) in [
        (ErrorKind::PermissionDenied, false, true),
        (ErrorKind::ReadOnlyFilesystem, false, true),
        (ErrorKind::NotFound, true, true),
        (ErrorKind::NotFound, false, false),
        (ErrorKind::AlreadyExists, false, false),
        (ErrorKind::Other, false, false),
    ] {
        let io_err = Failure::operational_io_kind("cache", "msg", kind, rofs);
        assert_eq!(io_err.code, 2);
        assert_eq!(io_err.is_unwritable_io_error(), expected, "{kind:?} rofs={rofs}");
        // `PartialEq` ignores private I/O classification metadata.
        assert_eq!(io_err, Failure::operational("cache", "msg"));
    }
}

#[test]
fn digest_hex_formatting_sha256_vectors_and_validation() {
    assert_eq!(digest_to_hex(&[]), "");
    assert_eq!(digest_to_hex(&[0x00, 0x0f, 0xa5, 0xff]), "000fa5ff");

    let empty = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    let abc = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";
    assert_eq!(sha256_bytes(b""), empty);
    assert_eq!(sha256_bytes(b"abc"), abc);
    assert!(is_sha256_hex(abc));
    assert!(is_sha256_hex(&abc.to_ascii_uppercase()));

    for bad in [
        abc[..63].to_owned(),
        format!("{abc}0"),
        format!("g{}", &abc[1..]),
        format!("/{}", &abc[1..]),
        format!(" {}", &abc[1..]),
        format!("\0{}", &abc[1..]),
        format!("é{}", &abc[2..]),
    ] {
        assert!(!is_sha256_hex(&bad), "accepted invalid digest {bad:?}");
    }
}

#[test]
fn embedded_theory_bundle_consistency_and_manifest_hygiene() {
    assert!(BUNDLE_HEADER.contains("@generated by build.rs"));
    let expected_sources: Vec<&str> = [UPSTREAM_PIN_PATH, MINIRUST_UPSTREAM_PIN_PATH]
        .into_iter()
        .chain(CORRESPONDENCE_ADAPTER_PATHS.iter().copied())
        .chain(CORRESPONDENCE_PROOF_PATHS.iter().copied())
        .collect();
    assert_eq!(PROVENANCE_SOURCES, expected_sources.as_slice());

    let bundled = embedded_theory_bundle().unwrap();
    let parsed_raw = parse_bundled_theory(EMBEDDED_THEORY_BUNDLE_JSON).unwrap();
    assert_eq!(bundled, parsed_raw);
    assert_eq!(bundled.schema_version, 1);
    assert!(!bundled.modules.is_empty());

    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap();
    if repo_root.join(THEORY_BUNDLE_MANIFEST).exists() {
        let (_, manifest) = load_theory_bundle_manifest(repo_root).unwrap();
        assert_eq!(manifest.modules.len(), bundled.modules.len());
        let rerendered = render_bundled_theory(repo_root).unwrap();
        assert_eq!(rerendered, EMBEDDED_THEORY_BUNDLE_JSON);
    }

    let mut tampered = bundled.clone();
    tampered.modules[0].content.push_str("\n-- tampered\n");
    let err = parse_bundled_theory(&serde_json::to_string(&tampered).unwrap()).unwrap_err();
    assert!(err.to_string().contains("SHA-256 mismatch"), "{err}");

    let mut prev_path: Option<&str> = None;
    for module in &bundled.modules {
        assert!(is_clean_relative_path(&module.path), "{}", module.path);
        assert!(module.path.starts_with("theory/Anneal/"), "{}", module.path);
        let mod_stem = module.path.strip_prefix("theory/").unwrap().strip_suffix(".lean").unwrap();
        assert!(mod_stem.split('/').all(is_lean_ident), "bad lean path {}", module.path);
        assert!(is_sha256_hex(&module.sha256));
        assert_eq!(module.sha256, sha256_bytes(module.content.as_bytes()), "{}", module.path);
        if let Some(prev) = prev_path {
            assert!(prev < module.path.as_str(), "unsorted/dup {prev} vs {}", module.path);
        }
        prev_path = Some(&module.path);
    }
}
