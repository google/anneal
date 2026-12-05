// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-ffi-check`: CLI argument validation
//! and `--help` exit status, `cross_check_print_type_sizes_with_bundle` align
//! and field-count diagnostics, `emit_lean_parity` type rendering, string
//! escaping, and `U+2060` rejection, and `check_ffi` `c_long_bits` and
//! `FieldCountMismatch` guards.

#![forbid(unsafe_code)]

use std::process::Command;

use anneal_ffi_check::{
    check_ffi,
    cpp_bundle::{CppBundle, CppField, CppLangPolicy, CppRecord, CppType},
    cross_check_print_type_sizes_with_bundle, emit_lean_parity,
    print_type_sizes::{TypeSizeField, TypeSizeKind, TypeSizeRecord},
    report::{DiagnosticCode, ParseError},
    rust_desc::{RustFfiDescriptor, RustField, RustRecord, RustType},
    MatchedRecord,
};

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-ffi-check")
}

fn c_int(bits: u64, signed: bool) -> CppType {
    CppType::Int {
        bits,
        signed,
        is_char_like: false,
        enum_id: None,
        enum_name: None,
        c_spelling: None,
    }
}

fn cpp_field(name: &str, offset_bits: u64, ty: CppType) -> CppField {
    CppField { name: name.to_owned(), offset_bits, bit_width: None, ty, is_const: Some(false) }
}

fn rust_val_field(name: &str, offset_bits: u64, size_bytes: u64, ty: RustType) -> RustField {
    RustField {
        name: name.to_owned(),
        offset_bits,
        size_bytes: Some(size_bytes),
        ty: Some(ty),
        is_padding: false,
    }
}

fn base_cpp_record(
    id: &str,
    size_bytes: u64,
    align_bytes: u64,
    fields: Vec<CppField>,
) -> CppRecord {
    CppRecord {
        id: id.to_owned(),
        name: id.to_owned(),
        qualified_name: None,
        is_anonymous_typedef: false,
        is_union: false,
        size_bytes,
        align_bytes,
        is_packed: false,
        fields,
        is_cxx_record: false,
        is_polymorphic: false,
        is_trivially_copyable: true,
        has_non_trivial_dtor: false,
        dtor_symbol: None,
        has_mutable: None,
        bases: Vec::new(),
    }
}

fn base_rust_record(
    rust_name: &str,
    cpp_record: &str,
    size_bytes: u64,
    align_bytes: u64,
    fields: Vec<RustField>,
) -> RustRecord {
    RustRecord {
        rust_name: rust_name.to_owned(),
        cpp_record: cpp_record.to_owned(),
        repr: "C".to_owned(),
        is_packed: Some(false),
        is_union: Some(false),
        size_bytes,
        align_bytes,
        fields,
        unread_padding_ranges: Vec::new(),
    }
}

fn base_bundle(c_long_bits: Option<u64>, records: Vec<CppRecord>) -> CppBundle {
    CppBundle {
        tu_main_file: "unit.h".to_owned(),
        target_triple: "x86_64-unknown-linux-gnu".to_owned(),
        lang_policy: CppLangPolicy {
            is_cplusplus: false,
            lang_standard: "c11".to_owned(),
            pointer_width_bits: 64,
            c_long_bits,
            char_is_signed: true,
            strict_aliasing: true,
            signed_overflow: "ub".to_owned(),
            exceptions_enabled: false,
            fast_math: false,
            little_endian: Some(true),
        },
        records,
        enums: Vec::new(),
        functions: Vec::new(),
    }
}

fn base_desc(records: Vec<RustRecord>) -> RustFfiDescriptor {
    RustFfiDescriptor {
        target_triple: Some("x86_64-unknown-linux-gnu".to_owned()),
        pointer_width_bits: Some(64),
        c_char_is_signed: Some(true),
        c_long_bits: Some(64),
        records,
        enums: Vec::new(),
        functions: Vec::new(),
    }
}

#[test]
fn cli_duplicate_map_unknown_format_and_help_exit_codes() {
    // `run_cli` rejects duplicate `--map` entries for the same Rust record.
    let dup = Command::new(bin_path()).args(["--map", "A=B", "--map", "A=C"]).output().unwrap();
    assert_eq!(dup.status.code(), Some(1));
    let dup_err = String::from_utf8_lossy(&dup.stderr);
    assert!(dup_err.contains("duplicate --map entry for `A`"), "{dup_err}");

    // `run_cli` rejects unrecognized `--format` values with exit code 1.
    let fmt = Command::new(bin_path()).args(["--format", "xml"]).output().unwrap();
    assert_eq!(fmt.status.code(), Some(1));
    let fmt_err = String::from_utf8_lossy(&fmt.stderr);
    assert!(fmt_err.contains("unknown --format `xml`"), "{fmt_err}");

    // `run_cli` prints `USAGE` and exits `0` for `-h` and `--help`.
    for flag in ["-h", "--help"] {
        let help = Command::new(bin_path()).arg(flag).output().unwrap();
        assert_eq!(help.status.code(), Some(0));
        let out = String::from_utf8_lossy(&help.stdout);
        assert!(out.contains("usage: anneal-ffi-check"), "{out}");
    }
}

#[test]
fn print_type_sizes_align_and_field_count_cross_check_edges() {
    let rec = base_rust_record(
        "crate::Pair",
        "Pair",
        8,
        8,
        vec![rust_val_field("a", 0, 4, RustType::Int { bits: 32, signed: false })],
    );
    let desc = base_desc(vec![rec]);

    // `cross_check_print_type_sizes_with_bundle` flags `align_bytes` mismatch
    // and `ts.fields.len() != rec.fields.len()` field-count mismatch.
    let ts_bad = TypeSizeRecord {
        name: "crate::Pair".to_owned(),
        kind: TypeSizeKind::Struct,
        size_bytes: 8,
        align_bytes: 4,
        discriminant_bytes: None,
        fields: vec![
            TypeSizeField {
                name: "a".to_owned(),
                offset_bytes: 0,
                size_bytes: 4,
                align_bytes: None,
                explicit_offset: None,
            },
            TypeSizeField {
                name: "b".to_owned(),
                offset_bytes: 4,
                size_bytes: 4,
                align_bytes: None,
                explicit_offset: None,
            },
        ],
        padding: Vec::new(),
    };
    let diags = cross_check_print_type_sizes_with_bundle(&desc, &[ts_bad], None);
    let has_align = diags.iter().any(|d| {
        d.code == DiagnosticCode::PrintTypeSizesMismatch
            && d.message.contains("descriptor align_bytes (8) disagrees with rustc")
    });
    let has_count = diags.iter().any(|d| {
        d.code == DiagnosticCode::PrintTypeSizesMismatch
            && d.message.contains("descriptor field count (1) disagrees with rustc")
    });
    assert!(has_align, "{diags:?}");
    assert!(has_count, "{diags:?}");
}

#[test]
fn emit_lean_parity_types_escaping_and_invisible_char_edges() {
    let cpp = base_cpp_record(
        r#"ns\rec"id"#,
        32,
        8,
        vec![
            cpp_field(
                r#"p\v"#,
                0,
                CppType::Ptr {
                    pointee: Box::new(CppType::Void),
                    is_const: true,
                    is_restrict: false,
                    may_alias: false,
                },
            ),
            cpp_field(
                r#"r"8"#,
                64,
                CppType::Ref {
                    pointee: Box::new(c_int(8, false)),
                    is_const: true,
                    is_rvalue: false,
                    may_alias: false,
                },
            ),
            cpp_field("i64_f", 128, c_int(64, true)),
            cpp_field("nest", 192, CppType::Record { id: r#"sub\x"y"#.to_owned() }),
        ],
    );
    let rust = base_rust_record(
        "crate::Mixed",
        r#"ns\rec"id"#,
        32,
        8,
        vec![
            rust_val_field("p_v", 0, 8, RustType::Bool),
            rust_val_field("r_8", 64, 8, RustType::Bool),
            rust_val_field("i64_f", 128, 8, RustType::Int { bits: 64, signed: true }),
            rust_val_field("nest", 192, 8, RustType::Record { name: "Sub".to_owned() }),
        ],
    );
    let lean = emit_lean_parity(
        "Anneal.FfiParity",
        "x86_64-unknown-linux-gnu",
        &[MatchedRecord { rust: rust.clone(), cpp: cpp.clone() }],
    )
    .expect("emit Lean parity");

    // `lean_str` escapes `\` and `"` inside record and field names.
    assert!(lean.contains(r#"recordId := "ns\\rec\"id""#), "{lean}");
    assert!(lean.contains(r#"name := "p\\v""#), "{lean}");
    assert!(lean.contains(r#"name := "r\"8""#), "{lean}");

    // `render_cpp_ty` preserves `Void`, `w8`, `w64`, `Ptr`/`Ref` `is_const`,
    // and nested `CppTy.record` spelling.
    assert!(lean.contains("(CppTy.ptr CppTy.void true false false)"), "{lean}");
    assert!(
        lean.contains(
            "(CppTy.ptr (CppTy.int CppIntWidth.w8 Signedness.unsigned false) true false false)"
        ),
        "{lean}"
    );
    assert!(lean.contains("(CppTy.int CppIntWidth.w64 Signedness.signed false)"), "{lean}");
    assert!(lean.contains(r#"(CppTy.record "sub\\x\"y")"#), "{lean}");

    // `is_bidi_or_invisible` rejects `U+2060` in `emit_lean_parity`.
    let bad_cpp = base_cpp_record("bad\u{2060}id", 32, 8, cpp.fields);
    let err = emit_lean_parity(
        "Anneal.FfiParity",
        "x86_64-unknown-linux-gnu",
        &[MatchedRecord { rust, cpp: bad_cpp }],
    )
    .unwrap_err();
    match err {
        ParseError::Schema(msg) => assert!(msg.contains("U+2060"), "{msg}"),
        other => panic!("expected Schema error for U+2060, got {other:?}"),
    }
}

#[test]
fn check_ffi_c_long_bits_invalid_and_field_count_mismatch_edges() {
    let cpp = base_cpp_record(
        "TwoFields",
        8,
        4,
        vec![cpp_field("a", 0, c_int(32, false)), cpp_field("b", 32, c_int(32, false))],
    );
    let rust = base_rust_record(
        "crate::OneField",
        "TwoFields",
        8,
        4,
        vec![rust_val_field("a", 0, 4, RustType::Int { bits: 32, signed: false })],
    );
    let bundle = base_bundle(Some(16), vec![cpp]);
    let desc = base_desc(vec![rust]);
    let outcome = check_ffi(&bundle, &desc);

    // `check_target_policy` flags unsupported `c_long_bits` (not 32 or 64).
    let has_long = outcome.report.diagnostics.iter().any(|d| {
        d.code == DiagnosticCode::CLongWidthMismatch
            && d.message.contains("lang_policy.c_long_bits (16) is unsupported")
    });
    assert!(has_long, "{:?}", outcome.report.diagnostics);

    // `check_single_record` flags non-padding Rust vs C++ field-count mismatch.
    let has_fc = outcome.report.diagnostics.iter().any(|d| {
        d.code == DiagnosticCode::FieldCountMismatch
            && d.message.contains("Rust has 1 non-padding fields vs C/C++ 2")
    });
    assert!(has_fc, "{:?}", outcome.report.diagnostics);
}
