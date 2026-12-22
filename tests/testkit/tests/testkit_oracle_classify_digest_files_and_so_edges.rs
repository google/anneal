// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration edge tests for `anneal_testkit` covering `oracle_core`
//! isolated UB phrase classification and compatibility, `digest` multi-block
//! SHA-256 `compress` majority gates, `write_regular_file` non-directory
//! parent checks, and `ElfStoreBuilder` shared-object (`ET_DYN`) headers.

#![forbid(unsafe_code)]

use std::{fs, io::ErrorKind, time::Duration};

use anneal_testkit::{
    ElfStoreBuilder, UbFaultClass, WorkspaceBuilder, classify_ub_fault_detail, inspect_elf64,
    sha256_hex, ub_fault_causes_compatible, write_json, write_regular_file,
};
use serde_json::json;

#[test]
fn oracle_classify_isolated_phrases_and_compat() {
    let cases = [
        ("scheduled returnbytes", UbFaultClass::ScheduledReturnDecode),
        ("unreachable", UbFaultClass::UnreachableOrNoUnwind),
        ("does not allow unwinding", UbFaultClass::UnreachableOrNoUnwind),
        ("from diverging call", UbFaultClass::UnreachableOrNoUnwind),
        ("overflowing shift", UbFaultClass::UncheckedShiftOverflow),
        ("unchecked_shl in u32", UbFaultClass::UncheckedShiftOverflow),
        ("unchecked_shr in u32", UbFaultClass::UncheckedShiftOverflow),
        ("unchecked shift", UbFaultClass::UncheckedShiftOverflow),
        ("shift overflow", UbFaultClass::UncheckedShiftOverflow),
        ("unchecked_add", UbFaultClass::UncheckedArithOrDivOverflow),
        ("unchecked_sub", UbFaultClass::UncheckedArithOrDivOverflow),
        ("unchecked_mul", UbFaultClass::UncheckedArithOrDivOverflow),
        ("unchecked arithmetic", UbFaultClass::UncheckedArithOrDivOverflow),
        ("unchecked signed arithmetic", UbFaultClass::UncheckedArithOrDivOverflow),
        ("unchecked unsigned arithmetic", UbFaultClass::UncheckedArithOrDivOverflow),
        ("overflowing arithmetic", UbFaultClass::UncheckedArithOrDivOverflow),
        ("division by zero", UbFaultClass::UncheckedArithOrDivOverflow),
        ("dividing by zero", UbFaultClass::UncheckedArithOrDivOverflow),
        ("remainder by zero", UbFaultClass::UncheckedArithOrDivOverflow),
        ("divisor of zero", UbFaultClass::UncheckedArithOrDivOverflow),
        ("division or remainder", UbFaultClass::UncheckedArithOrDivOverflow),
        ("min / -1", UbFaultClass::UncheckedArithOrDivOverflow),
        ("overflow in signed", UbFaultClass::UncheckedArithOrDivOverflow),
        ("dereferencing pointer", UbFaultClass::PointerOrMemoryAccess),
        ("pointer dereference", UbFaultClass::PointerOrMemoryAccess),
        ("pointer arithmetic", UbFaultClass::PointerOrMemoryAccess),
        ("pointer or memory access", UbFaultClass::PointerOrMemoryAccess),
        ("memory access", UbFaultClass::PointerOrMemoryAccess),
        ("memory read", UbFaultClass::PointerOrMemoryAccess),
        ("memory write", UbFaultClass::PointerOrMemoryAccess),
        ("misaligned access", UbFaultClass::PointerOrMemoryAccess),
        ("with alignment 8", UbFaultClass::PointerOrMemoryAccess),
        ("null pointer", UbFaultClass::PointerOrMemoryAccess),
        ("dangling", UbFaultClass::PointerOrMemoryAccess),
        ("use-after-free", UbFaultClass::PointerOrMemoryAccess),
        ("deallocating", UbFaultClass::PointerOrMemoryAccess),
        ("immutable allocation", UbFaultClass::PointerOrMemoryAccess),
        ("out-of-bounds", UbFaultClass::PointerOrMemoryAccess),
        ("borrow stack", UbFaultClass::PointerOrMemoryAccess),
        ("tree borrows", UbFaultClass::PointerOrMemoryAccess),
        ("is forbidden", UbFaultClass::PointerOrMemoryAccess),
        ("copy_nonoverlapping", UbFaultClass::PointerOrMemoryAccess),
        ("overlapping memory copy", UbFaultClass::PointerOrMemoryAccess),
        ("constructing invalid value", UbFaultClass::InvalidValueOrUninit),
        ("using uninitialized", UbFaultClass::InvalidValueOrUninit),
        ("uninitialized local", UbFaultClass::InvalidValueOrUninit),
        ("dead local", UbFaultClass::InvalidValueOrUninit),
        ("dead _0", UbFaultClass::InvalidValueOrUninit),
        ("dead destination", UbFaultClass::InvalidValueOrUninit),
        ("entry argument bit-validity", UbFaultClass::InvalidValueOrUninit),
        ("invalid boolean", UbFaultClass::InvalidValueOrUninit),
        ("invalid char", UbFaultClass::InvalidValueOrUninit),
        ("surrogate", UbFaultClass::InvalidValueOrUninit),
        ("invalid ordering", UbFaultClass::InvalidValueOrUninit),
        ("invalid fieldless enum", UbFaultClass::InvalidValueOrUninit),
        ("invalid tag", UbFaultClass::InvalidValueOrUninit),
        ("invalid discriminant", UbFaultClass::InvalidValueOrUninit),
        ("invalid value", UbFaultClass::InvalidValueOrUninit),
        ("validation failure", UbFaultClass::InvalidValueOrUninit),
        ("writeplace undefined", UbFaultClass::InvalidValueOrUninit),
        ("call argument eval undefined", UbFaultClass::InvalidValueOrUninit),
        ("assert condition undefined", UbFaultClass::InvalidValueOrUninit),
        ("unrelated custom fault", UbFaultClass::Unclassified),
        ("", UbFaultClass::Unclassified),
    ];

    for (detail, expected) in cases {
        assert_eq!(classify_ub_fault_detail(detail), expected, "detail: {detail}");
        assert_eq!(
            classify_ub_fault_detail(&detail.to_ascii_uppercase()),
            expected,
            "upper: {detail}"
        );
    }

    assert!(ub_fault_causes_compatible("unchecked_shl", "unchecked_shr"));
    assert!(!ub_fault_causes_compatible("unchecked_shl", "division by zero"));
    assert!(!ub_fault_causes_compatible("   ", "   "));
    assert!(ub_fault_causes_compatible("synthetic token", " synthetic token "));
    assert!(!ub_fault_causes_compatible("scheduled returnbytes", "unrelated custom fault"));
}

#[test]
fn digest_sha256_single_and_multi_block_vectors() {
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    let a128 = [b'a'; 128];
    assert_eq!(
        sha256_hex(&a128),
        "6836cf13bac400e9105071cd6af47084dfacad4e5e302c94bfed24e013afb73e"
    );
    let seq128: Vec<u8> = (0u8..128).collect();
    assert_eq!(
        sha256_hex(&seq128),
        "471fb943aa23c511f6f72f8d1652d9c880cfa392ad80503120547703e56a2be5"
    );
}

#[test]
fn process_files_non_dir_parent_metadata_and_atomic_write_edges() {
    let tmp = tempfile::Builder::new().prefix("tk-files-edges-").tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();

    // A regular-file parent makes `metadata(path)` fail with `NotADirectory`
    // (`!= NotFound`), surfacing `"inspect "` before temp staging.
    let not_a_dir = base.join("not_a_dir");
    fs::write(&not_a_dir, b"file").unwrap();
    let err = write_regular_file(&not_a_dir.join("child"), b"x").unwrap_err();
    assert!(err.starts_with("inspect "), "expected metadata inspect error, got: {err}");

    // Negative control: genuinely missing file under existing dir succeeds.
    let target = base.join("ok.json");
    assert_eq!(fs::metadata(&target).unwrap_err().kind(), ErrorKind::NotFound);
    write_json(&target, &json!({"ok": true})).unwrap();
    assert!(fs::read_to_string(&target).unwrap().contains("\"ok\": true"));

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&target, fs::Permissions::from_mode(0o640)).unwrap();
        write_regular_file(&target, b"updated").unwrap();
        assert_eq!(fs::read(&target).unwrap(), b"updated");
        assert_eq!(fs::metadata(&target).unwrap().permissions().mode() & 0o777, 0o640);
    }
}

#[test]
fn store_sim_five_cell_shared_objects_have_et_dyn_type() {
    let mut ws = WorkspaceBuilder::new("tk-so-edges-", Duration::from_secs(5)).unwrap();
    let layout = ElfStoreBuilder::new(&mut ws, false).build_five_cell_layout().unwrap();
    let store = ws.store_dir().to_path_buf();

    let shared_objects = [
        "0001-glibc/lib/ld-linux-x86-64.so.2",
        "0003-gcc-libgcc/lib/libgcc_s.so.1",
        "0004-zlib/lib/libz.so.1",
        "0005-rust-sysroot/lib/librustc_driver-test.so",
        "0005-rust-sysroot/lib/libLLVM-21.so",
        "0006-elf-cells/lib/libz.so.1",
        "0006-elf-cells/mid/libmid_runpath.so",
        "0006-elf-cells/mid/libmid_with_runpath.so",
    ];
    for rel in shared_objects {
        let path = store.join(rel);
        let bytes = fs::read(&path).unwrap_or_else(|e| panic!("read {rel}: {e}"));
        assert_eq!(&bytes[16..18], &3u16.to_le_bytes(), "{rel}: expected ET_DYN (3)");
        assert!(inspect_elf64(&path).unwrap().is_executable_or_dyn, "{rel}");
    }

    // Negative control: `rustc` and cell consumer binaries emit `ET_EXEC`.
    let rustc = layout.sysroot_dir.join("bin/rustc");
    assert_eq!(&fs::read(&rustc).unwrap()[16..18], &2u16.to_le_bytes(), "rustc ET_EXEC");
    for (_, bin_path) in &layout.cell_consumers {
        let bytes = fs::read(bin_path).unwrap();
        assert_eq!(&bytes[16..18], &2u16.to_le_bytes(), "{} ET_EXEC", bin_path.display());
    }
    let _staged = ws.stage().unwrap();
}
