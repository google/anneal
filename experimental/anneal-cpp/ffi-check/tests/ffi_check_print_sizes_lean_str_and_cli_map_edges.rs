// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering signed C integer assertions, Lean C++ type and
//! string-literal emission, Rust descriptor offset/alignment checks, CLI
//! `--map` and `--format` error handling, ambiguous C++ record resolution, and
//! `print-type-sizes` cross-check edges.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::PathBuf,
    process::{self, Command},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_ffi_check::{
    check_ffi, cross_check_print_type_sizes, emit_c_asserts, emit_lean_parity, parse_cpp_bundle,
    parse_print_type_sizes, parse_rust_descriptor_json,
    report::{DiagnosticCode, ParseError},
    MatchedRecord,
};
use serde_json::{json, Value};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Self {
        let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("{prefix}_{}_{seq}", process::id()));
        fs::create_dir_all(&dir).expect("create temp test directory");
        Self { path: dir }
    }

    fn write_file(&self, name: &str, contents: &str) -> PathBuf {
        let p = self.path.join(name);
        fs::write(&p, contents).expect("write temp fixture file");
        p
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn minimal_cpp_json(records: Value, functions: Value) -> String {
    json!({
        "schema_version": 1, "tu_main_file": "ffi.h",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": false, "lang_standard": "c11", "pointer_width_bits": 64,
            "c_long_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "ub", "exceptions_enabled": false, "fast_math": false,
            "little_endian": true
        },
        "records": records, "enums": [], "functions": functions
    })
    .to_string()
}

fn minimal_rust_json(records: Value, functions: Value) -> String {
    json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "pointer_width_bits": 64, "c_char_is_signed": true, "c_long_bits": 64,
        "records": records, "enums": [], "functions": functions
    })
    .to_string()
}

fn matched_pair(cpp_rec: Value, rust_rec: Value) -> MatchedRecord {
    let bundle =
        parse_cpp_bundle(&minimal_cpp_json(json!([cpp_rec]), json!([]))).expect("valid C++ bundle");
    let rust = parse_rust_descriptor_json(&minimal_rust_json(json!([rust_rec]), json!([])))
        .expect("valid Rust descriptor");
    MatchedRecord {
        cpp: bundle.records.into_iter().next().expect("single cpp record"),
        rust: rust.records.into_iter().next().expect("single rust record"),
    }
}

#[test]
fn c_asserts_signed_int8_and_int64_default_spellings() {
    let cpp_json = minimal_cpp_json(
        json!([]),
        json!([{
            "symbol": "scale_signed", "unmangled_name": "scale_signed",
            "is_extern_c": true, "is_definition": false,
            "is_variadic": false, "has_prototype": true,
            "return_ty": {"kind": "int", "bits": 64, "signed": true, "is_char_like": false},
            "params": [{
                "name": "byte_val",
                "ty": {"kind": "int", "bits": 8, "signed": true, "is_char_like": false}
            }],
            "abi_witness": {
                "cc": "c",
                "return_passing": {"kind": "direct_int", "bits": 64},
                "param_passing": [{"kind": "extend_int", "bits": 8, "sign_ext": true}]
            }
        }]),
    );
    let rust_json = minimal_rust_json(
        json!([]),
        json!([{
            "rust_name": "scale_signed", "cpp_symbol": "scale_signed",
            "direction": "export", "abi": "C",
            "return_ty": {"kind": "int", "bits": 64, "signed": true},
            "params": [{"name": "byte_val", "ty": {"kind": "int", "bits": 8, "signed": true}}],
            "abi_witness": {
                "return_passing": {"kind": "direct_int", "bits": 64},
                "param_passing": [{"kind": "extend_int", "bits": 8, "sign_ext": true}]
            }
        }]),
    );

    let bundle = parse_cpp_bundle(&cpp_json).expect("valid C++ bundle");
    let rust = parse_rust_descriptor_json(&rust_json).expect("valid Rust descriptor");
    let outcome = check_ffi(&bundle, &rust);
    assert!(outcome.report.ok, "unexpected diagnostics: {:?}", outcome.report.diagnostics);

    let header = emit_c_asserts(&outcome).expect("emit C asserts");
    assert!(
        header.contains("int64_t (*const ANNEAL_MAYBE_UNUSED anneal_proto_scale_signed)(int8_t)"),
        "expected signed int64_t/int8_t in:\n{header}"
    );
    assert!(!header.contains("uint8_t") && !header.contains("uint64_t"), "got unsigned:\n{header}");
}

#[test]
fn lean_parity_cpp_types_ptr_constness_and_string_escaping() {
    let ptr = |pointee: Value, is_const: bool| {
        json!({
            "kind": "ptr", "pointee": pointee, "is_const": is_const,
            "is_restrict": false, "may_alias": false
        })
    };
    let cpp_rec = json!({
        "id": r#"struct.ns\sub"tag"#, "name": "Escaped",
        "is_union": false, "size_bytes": 32, "align_bytes": 8,
        "fields": [
            {
                "name": "const_void_ptr", "offset_bits": 0, "is_const": false,
                "ty": ptr(json!({"kind": "void"}), true)
            },
            {
                "name": "mut_i32_ptr", "offset_bits": 64, "is_const": false,
                "ty": ptr(json!({"kind": "int", "bits": 32, "signed": true}), false)
            },
            {
                "name": "wide_i64", "offset_bits": 128, "is_const": false,
                "ty": {"kind": "int", "bits": 64, "signed": true}
            },
            {
                "name": "null_tok", "offset_bits": 192, "is_const": false,
                "ty": {"kind": "nullptr_t"}
            }
        ]
    });
    let rust_rec = json!({
        "rust_name": "Escaped", "cpp_record": r#"struct.ns\sub"tag"#,
        "repr": "C", "size_bytes": 32, "align_bytes": 8,
        "fields": [
            {"name": "const_void_ptr", "offset_bytes": 0, "size_bytes": 8},
            {"name": "mut_i32_ptr", "offset_bytes": 8, "size_bytes": 8},
            {"name": "wide_i64", "offset_bytes": 16, "size_bytes": 8},
            {"name": "null_tok", "offset_bytes": 24, "size_bytes": 8}
        ]
    });

    let matched = [matched_pair(cpp_rec, rust_rec)];
    let lean =
        emit_lean_parity("Demo.Parity", "x86_64-unknown-linux-gnu", &matched).expect("emit Lean");
    for needle in [
        r#"recordId := "struct.ns\\sub\"tag""#,
        "ty := (CppTy.ptr CppTy.void true false false)",
        "ty := (CppTy.ptr (CppTy.int CppIntWidth.w32 Signedness.signed false) \
         false false false)",
        "ty := (CppTy.int CppIntWidth.w64 Signedness.signed false)",
        "name := \"null_tok\", offsetBits := 192, bitWidth := none, \
         ty := (CppTy.ptr CppTy.void false false false)",
    ] {
        assert!(lean.contains(needle), "missing `{needle}` in:\n{lean}");
    }
}

#[test]
fn rust_descriptor_offset_conflict_and_unaligned_padding_errors() {
    let conflicting = minimal_rust_json(
        json!([{
            "rust_name": "BadOff", "cpp_record": "struct.BadOff",
            "repr": "C", "size_bytes": 4, "align_bytes": 4,
            "fields": [{
                "name": "f", "offset_bytes": 1, "offset_bits": 16,
                "size_bytes": 2, "ty": {"kind": "int", "bits": 16, "signed": false}
            }]
        }]),
        json!([]),
    );
    match parse_rust_descriptor_json(&conflicting) {
        Err(ParseError::Schema(msg)) => {
            assert!(msg.contains("conflicting offset_bytes"), "unexpected error: {msg}");
        }
        other => panic!("expected Schema error for offset conflict, got {other:?}"),
    }

    let unaligned_pad = minimal_rust_json(
        json!([{
            "rust_name": "BadPad", "cpp_record": "struct.BadPad",
            "repr": "C", "size_bytes": 4, "align_bytes": 4,
            "fields": [{
                "name": "pad", "offset_bits": 4, "size_bytes": 1,
                "ty": {"kind": "maybe_uninit_bytes", "len": 1}
            }]
        }]),
        json!([]),
    );
    match parse_rust_descriptor_json(&unaligned_pad) {
        Err(ParseError::Schema(msg)) => {
            assert!(msg.contains("must be byte-aligned"), "unexpected error: {msg}");
        }
        other => panic!("expected Schema error for unaligned padding, got {other:?}"),
    }
}

#[test]
fn cli_map_and_format_error_edges() {
    let dir = TempDirGuard::new("ffi_check_cli_edges");
    let rec = |id: &str, name: &str| {
        json!({
            "id": id, "name": name, "is_union": false, "size_bytes": 4, "align_bytes": 4,
            "fields": [{"name": "v", "offset_bits": 0, "is_const": false,
                        "ty": {"kind": "int", "bits": 32, "signed": false}}]
        })
    };
    let bundle_path = dir.write_file(
        "bundle.json",
        &minimal_cpp_json(
            json!([rec("struct.Alpha", "Alpha"), rec("struct.Beta", "Beta")]),
            json!([]),
        ),
    );
    let sizes_path = dir.write_file(
        "sizes.txt",
        "print-type-size type: `Item`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.v`: 4 bytes\n",
    );
    let rust_path = dir.write_file(
        "rust.json",
        &minimal_rust_json(
            json!([{
                "rust_name": "Alpha", "cpp_record": "struct.Alpha",
                "repr": "C", "size_bytes": 4, "align_bytes": 4,
                "fields": [{"name": "v", "offset_bytes": 0, "size_bytes": 4,
                            "ty": {"kind": "int", "bits": 32, "signed": false}}]
            }]),
            json!([]),
        ),
    );

    let bin = env!("CARGO_BIN_EXE_anneal-ffi-check");
    let run = |extra: &[&str]| {
        Command::new(bin)
            .arg("--cpp-bundle")
            .arg(&bundle_path)
            .args(extra)
            .output()
            .expect("spawn anneal-ffi-check")
    };

    let missing_eq =
        run(&["--rust-type-sizes", sizes_path.to_str().expect("utf8 path"), "--map", "NoEquals"]);
    assert_eq!(missing_eq.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&missing_eq.stderr);
    assert!(stderr.contains("invalid --map"), "stderr missing invalid --map:\n{stderr}");

    let dup_map = run(&[
        "--rust-type-sizes",
        sizes_path.to_str().expect("utf8 path"),
        "--map",
        "Item=struct.Alpha",
        "--map",
        "Item=struct.Beta",
    ]);
    assert_eq!(dup_map.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&dup_map.stderr);
    assert!(stderr.contains("duplicate --map"), "stderr missing duplicate --map:\n{stderr}");

    let bad_fmt = run(&["--rust-ffi", rust_path.to_str().expect("utf8 path"), "--format", "xml"]);
    assert_eq!(bad_fmt.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&bad_fmt.stderr);
    assert!(stderr.contains("unknown --format"), "stderr missing unknown --format:\n{stderr}");
}

#[test]
fn check_ffi_reports_ambiguous_unqualified_cpp_record() {
    let rec = |id: &str| {
        json!({"id": id, "name": "Dup", "is_union": false, "size_bytes": 4,
               "align_bytes": 4, "fields": []})
    };
    let cpp_json =
        minimal_cpp_json(json!([rec("struct.ns1::Dup"), rec("struct.ns2::Dup")]), json!([]));
    let rust_json = minimal_rust_json(
        json!([{
            "rust_name": "RustDup", "cpp_record": "Dup",
            "repr": "C", "size_bytes": 4, "align_bytes": 4, "fields": []
        }]),
        json!([]),
    );
    let bundle = parse_cpp_bundle(&cpp_json).expect("valid C++ bundle");
    let rust = parse_rust_descriptor_json(&rust_json).expect("valid Rust descriptor");
    let outcome = check_ffi(&bundle, &rust);
    assert!(!outcome.report.ok);
    assert!(
        outcome.report.diagnostics.iter().any(|d| {
            d.code == DiagnosticCode::AmbiguousCppRecord
                && d.message.contains("matches multiple records")
        }),
        "expected AmbiguousCppRecord diagnostic, got {:?}",
        outcome.report.diagnostics
    );
}

#[test]
fn print_type_sizes_duplicate_field_and_explicit_size_mismatch() {
    let dup_ts = parse_print_type_sizes(
        "print-type-size type: `DupField`: 8 bytes, alignment: 4 bytes\n\
         print-type-size     field `.dup`: 4 bytes\n\
         print-type-size     field `.dup`: 4 bytes\n",
    )
    .expect("parse duplicate print-type-size fields");
    let dup_desc = parse_rust_descriptor_json(&minimal_rust_json(
        json!([{
            "rust_name": "DupField", "cpp_record": "struct.DupField",
            "repr": "C", "size_bytes": 8, "align_bytes": 4,
            "fields": [{"name": "dup", "offset_bytes": 0, "size_bytes": 4,
                        "ty": {"kind": "int", "bits": 32, "signed": false}}]
        }]),
        json!([]),
    ))
    .expect("valid Rust descriptor");
    let dup_diags = cross_check_print_type_sizes(&dup_desc, &dup_ts);
    assert!(
        dup_diags.iter().any(|d| {
            d.code == DiagnosticCode::PrintTypeSizesMismatch
                && d.message.contains("multiple fields")
        }),
        "expected multiple fields diagnostic, got {dup_diags:?}"
    );

    let mismatch_ts = parse_print_type_sizes(
        "print-type-size type: `SizeDrift`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.val`: 4 bytes\n",
    )
    .expect("parse print-type-size record");
    let mismatch_desc = parse_rust_descriptor_json(&minimal_rust_json(
        json!([{
            "rust_name": "SizeDrift", "cpp_record": "struct.SizeDrift",
            "repr": "C", "size_bytes": 4, "align_bytes": 4,
            "fields": [{"name": "val", "offset_bytes": 0, "size_bytes": 4,
                        "ty": {"kind": "int", "bits": 64, "signed": false}}]
        }]),
        json!([]),
    ))
    .expect("valid Rust descriptor");
    let mismatch_diags = cross_check_print_type_sizes(&mismatch_desc, &mismatch_ts);
    assert!(
        mismatch_diags.iter().any(|d| {
            d.code == DiagnosticCode::PrintTypeSizesMismatch
                && d.message.contains("disagrees with declared field type size")
        }),
        "expected explicit size vs field type size mismatch, got {mismatch_diags:?}"
    );
}
