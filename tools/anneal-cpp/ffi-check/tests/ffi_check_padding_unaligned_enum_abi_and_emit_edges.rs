// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering nested `const` + `restrict` C assertions,
//! unsigned 32-bit default C spelling, Lean bit-field `bitWidth`,
//! `print-type-sizes` offset/pointer/padding size checks, unattested
//! `is_union`, nested missing/ambiguous C++ records, padding bounds,
//! unsupported enum widths, and SysV unaligned-subobject ABI parity.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi, cross_check_print_type_sizes, emit_c_asserts, emit_lean_parity, parse_cpp_bundle,
    parse_print_type_sizes, parse_rust_descriptor_json,
    report::{Diagnostic, DiagnosticCode},
    rust_desc::{RustField, RustType},
    CppBundle, MatchedRecord, RustFfiDescriptor,
};
use serde_json::{json, Value};

fn build_bundle(records: Vec<Value>, enums: Vec<Value>, functions: Vec<Value>) -> CppBundle {
    let raw = json!({
        "schema_version": 1, "tu_main_file": "ffi.h",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": false, "lang_standard": "c11", "pointer_width_bits": 64,
            "c_long_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "ub", "exceptions_enabled": false,
            "fast_math": false, "little_endian": true
        },
        "records": records, "enums": enums, "functions": functions
    });
    parse_cpp_bundle(&raw.to_string()).expect("valid CppBundle JSON")
}

fn build_rust(records: Vec<Value>, enums: Vec<Value>, functions: Vec<Value>) -> RustFfiDescriptor {
    let raw = json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "pointer_width_bits": 64, "c_char_is_signed": true, "c_long_bits": 64,
        "records": records, "enums": enums, "functions": functions
    });
    parse_rust_descriptor_json(&raw.to_string()).expect("valid RustFfiDescriptor JSON")
}

fn cpp_rec(id: &str, size: u64, align: u64, fields: Vec<Value>) -> Value {
    json!({"id": id, "is_union": false, "size_bytes": size, "align_bytes": align, "fields": fields})
}

fn rust_rec(name: &str, cpp: &str, size: u64, align: u64, fields: Vec<Value>) -> Value {
    json!({
        "rust_name": name, "cpp_record": cpp, "repr": "C",
        "size_bytes": size, "align_bytes": align, "fields": fields
    })
}

fn int_j(bits: u64, signed: bool) -> Value {
    json!({"kind": "int", "bits": bits, "signed": signed})
}
fn ptr_c(pointee: Value, is_restrict: bool) -> Value {
    json!({"kind": "ptr", "is_const": true, "is_restrict": is_restrict,
           "may_alias": false, "pointee": pointee})
}
fn ptr_r(pointee: Value) -> Value {
    json!({"kind": "ptr", "is_const": true, "non_null": false, "pointee": pointee})
}
fn assert_diag(diags: &[Diagnostic], code: DiagnosticCode, needle: &str) {
    assert!(
        diags.iter().any(|d| d.code == code && d.message.contains(needle)),
        "expected {code:?} containing {needle:?}; got {diags:#?}"
    );
}

#[test]
fn c_asserts_nested_const_restrict_and_u32_default_spelling() {
    let bundle = build_bundle(
        vec![],
        vec![],
        vec![json!({
            "symbol": "take_ptr_u32", "unmangled_name": "take_ptr_u32",
            "is_extern_c": true, "is_definition": false, "is_variadic": false,
            "has_prototype": true, "return_ty": int_j(32, false),
            "params": [{"name": "p", "ty": ptr_c(ptr_c(int_j(8, false), true), false)}],
            "abi_witness": {"cc": "c", "return_passing": {"kind": "direct_int", "bits": 32},
                            "param_passing": [{"kind": "direct_ptr"}]}
        })],
    );
    let rust = build_rust(
        vec![],
        vec![],
        vec![json!({
            "rust_name": "take_ptr_u32", "cpp_symbol": "take_ptr_u32",
            "direction": "export", "abi": "C", "return_ty": int_j(32, false),
            "params": [{"name": "p", "ty": ptr_r(ptr_r(int_j(8, false)))}],
            "abi_witness": {"return_passing": {"kind": "direct_int", "bits": 32},
                            "param_passing": [{"kind": "direct_ptr"}]}
        })],
    );

    let outcome = check_ffi(&bundle, &rust);
    assert!(outcome.report.ok, "unexpected diagnostics: {:?}", outcome.report.diagnostics);
    let hdr = emit_c_asserts(&outcome).expect("emit C asserts");
    assert!(hdr.contains("const ANNEAL_RESTRICT"), "missing space before ANNEAL_RESTRICT:\n{hdr}");
    assert!(!hdr.contains("constANNEAL_RESTRICT"), "missing space after const:\n{hdr}");
    assert!(
        hdr.contains("static uint32_t (*const ANNEAL_MAYBE_UNUSED anneal_proto_take_ptr_u32)"),
        "expected uint32_t return type:\n{hdr}"
    );
    assert!(!hdr.contains(" int32_t (*const"), "unexpected signed int32_t:\n{hdr}");
}

#[test]
fn lean_emit_preserves_bitfield_width() {
    let bundle = build_bundle(
        vec![cpp_rec(
            "struct.Bits",
            4,
            4,
            vec![json!({
                "name": "flag", "offset_bits": 0, "bit_width": 3, "is_const": false,
                "ty": int_j(32, false)
            })],
        )],
        vec![],
        vec![],
    );
    let rust = build_rust(vec![rust_rec("Bits", "struct.Bits", 4, 4, vec![])], vec![], vec![]);
    let matched = [MatchedRecord {
        cpp: bundle.records.into_iter().next().expect("cpp rec"),
        rust: rust.records.into_iter().next().expect("rust rec"),
    }];
    let lean = emit_lean_parity("Demo.Bits", "x86_64-unknown-linux-gnu", &matched)
        .expect("emit Lean parity");
    assert!(lean.contains("bitWidth := some 3"), "expected `bitWidth := some 3` in:\n{lean}");
}

#[test]
fn print_type_sizes_offset_ptr_and_maybe_uninit_size_mismatches() {
    let ts_off = parse_print_type_sizes(
        "print-type-size type: `OffRec`: 8 bytes, alignment: 4 bytes\n\
         print-type-size     field `.a`: 4 bytes\n\
         print-type-size     field `.b`: 4 bytes\n",
    )
    .expect("parse OffRec");
    let desc_off = build_rust(
        vec![rust_rec(
            "OffRec",
            "struct.OffRec",
            8,
            4,
            vec![
                json!({"name": "a", "offset_bytes": 0, "size_bytes": 4,
                       "ty": {"kind": "int", "bits": 32, "signed": false}}),
                json!({"name": "b", "offset_bytes": 0, "size_bytes": 4,
                       "ty": {"kind": "int", "bits": 32, "signed": false}}),
            ],
        )],
        vec![],
        vec![],
    );
    assert_diag(
        &cross_check_print_type_sizes(&desc_off, &ts_off),
        DiagnosticCode::PrintTypeSizesMismatch,
        "descriptor offset_bits (0) disagrees with rustc print-type-sizes (32)",
    );

    let ts_ptr_pad = parse_print_type_sizes(
        "print-type-size type: `PtrPad`: 16 bytes, alignment: 8 bytes\n\
         print-type-size     field `.p`: 4 bytes\n\
         print-type-size     field `._pad`: 5 bytes\n\
         print-type-size     end padding: 7 bytes\n",
    )
    .expect("parse PtrPad");
    let mut desc_ptr_pad =
        build_rust(vec![rust_rec("PtrPad", "struct.PtrPad", 16, 8, vec![])], vec![], vec![]);
    desc_ptr_pad.records[0].fields = vec![
        RustField {
            name: "p".to_owned(),
            offset_bits: 0,
            size_bytes: Some(4),
            ty: Some(RustType::Ptr {
                pointee: Box::new(RustType::Void),
                is_const: true,
                non_null: false,
            }),
            is_padding: false,
        },
        RustField {
            name: "_pad".to_owned(),
            offset_bits: 32,
            size_bytes: Some(5),
            ty: Some(RustType::MaybeUninitBytes { len: 3 }),
            is_padding: true,
        },
    ];
    let diags = cross_check_print_type_sizes(&desc_ptr_pad, &ts_ptr_pad);
    assert_diag(
        &diags,
        DiagnosticCode::PrintTypeSizesMismatch,
        "descriptor size_bytes (4) disagrees with declared field type size (8)",
    );
    assert_diag(
        &diags,
        DiagnosticCode::PrintTypeSizesMismatch,
        "descriptor size_bytes (5) disagrees with declared field type size (3)",
    );
}

#[test]
fn record_kind_nested_cpp_records_padding_and_enum_width_edges() {
    // 1. Unattested `is_union: None`.
    let b_unattested = build_bundle(vec![cpp_rec("struct.U", 4, 4, vec![])], vec![], vec![]);
    let mut r_unattested =
        build_rust(vec![rust_rec("U", "struct.U", 4, 4, vec![])], vec![], vec![]);
    r_unattested.records[0].is_union = None;
    assert_diag(
        &check_ffi(&b_unattested, &r_unattested).report.diagnostics,
        DiagnosticCode::MissingAbiField,
        "unattested or ambiguous",
    );

    // 2. Nested missing and duplicate C++ record definitions.
    let rec_field = |name: &str, id: &str| {
        json!({"name": name, "offset_bits": 0, "is_const": false,
               "ty": {"kind": "record", "id": id}})
    };
    let b_nested = build_bundle(
        vec![
            cpp_rec(
                "struct.Outer",
                4,
                4,
                vec![rec_field("m", "struct.Missing"), rec_field("d", "struct.Dup")],
            ),
            cpp_rec("struct.Dup", 4, 4, vec![]),
            cpp_rec("struct.Dup", 4, 4, vec![]),
        ],
        vec![],
        vec![],
    );
    let r_nested =
        build_rust(vec![rust_rec("Outer", "struct.Outer", 4, 4, vec![])], vec![], vec![]);
    let nested_diags = check_ffi(&b_nested, &r_nested).report.diagnostics;
    assert_diag(&nested_diags, DiagnosticCode::MissingCppRecord, "nested C/C++ record");
    assert_diag(&nested_diags, DiagnosticCode::AmbiguousCppRecord, "nested C/C++ record");

    // 3. Padding size_bytes != len and padding extending past C++ size_bytes.
    let b_pad = build_bundle(
        vec![cpp_rec(
            "struct.Pad",
            4,
            2,
            vec![json!({"name": "x", "offset_bits": 0, "is_const": false, "ty": int_j(16, false)})],
        )],
        vec![],
        vec![],
    );
    let mut r_pad = build_rust(
        vec![rust_rec(
            "Pad",
            "struct.Pad",
            4,
            2,
            vec![json!({"name": "x", "offset_bytes": 0, "size_bytes": 2, "ty": int_j(16, false)})],
        )],
        vec![],
        vec![],
    );
    let pad_f = |name: &str, size_bytes: u64, len: u64| RustField {
        name: name.to_owned(),
        offset_bits: 16,
        size_bytes: Some(size_bytes),
        ty: Some(RustType::MaybeUninitBytes { len }),
        is_padding: true,
    };
    r_pad.records[0].fields.extend([pad_f("_pad_bad_len", 4, 2), pad_f("_pad_oob", 4, 4)]);
    let pad_diags = check_ffi(&b_pad, &r_pad).report.diagnostics;
    assert_diag(&pad_diags, DiagnosticCode::FieldSizeMismatch, "!= maybe_uninit_bytes len");
    assert_diag(&pad_diags, DiagnosticCode::PaddingOverlapsValue, "exceeds C/C++ record size");

    // 4. Unsupported 24-bit C++ enum width.
    let b_enum = build_bundle(
        vec![],
        vec![json!({"id": "enum.Odd", "name": "Odd", "bits": 24, "signed": false})],
        vec![],
    );
    let r_enum = build_rust(
        vec![],
        vec![json!({"rust_name": "Odd", "cpp_name": "enum.Odd", "repr_bits": 32,
                    "repr_signed": false, "is_transparent_wrapper": true})],
        vec![],
    );
    assert_diag(
        &check_ffi(&b_enum, &r_enum).report.diagnostics,
        DiagnosticCode::UnsupportedType,
        "underlying width (24) is unsupported",
    );
}

#[test]
fn abi_witness_count_bool_passing_and_unaligned_subobject_edges() {
    let odd3b = cpp_rec(
        "struct.Odd3B",
        3,
        1,
        vec![json!({"name": "v", "offset_bits": 0, "is_const": false, "ty": int_j(16, false)})],
    );
    let arr_odd = cpp_rec(
        "struct.ArrOdd",
        6,
        1,
        vec![json!({
            "name": "items", "offset_bits": 0, "is_const": false,
            "ty": {"kind": "array", "len": 2, "elem": {"kind": "record", "id": "struct.Odd3B"}}
        })],
    );
    let packed_rec = json!({
        "id": "struct.PackedUnalign", "is_union": false, "is_packed": true,
        "size_bytes": 5, "align_bytes": 1,
        "fields": [
            {"name": "tag", "offset_bits": 0, "is_const": false, "ty": int_j(8, false)},
            {"name": "val", "offset_bits": 8, "is_const": false, "ty": int_j(32, false)}
        ]
    });

    let c_fn = |sym: &str, pty: Value, pass: Value| {
        json!({
            "symbol": sym, "unmangled_name": sym, "is_extern_c": true,
            "is_definition": false, "is_variadic": false, "has_prototype": true,
            "return_ty": {"kind": "void"}, "params": [{"name": "p", "ty": pty}],
            "abi_witness": {"cc": "c", "return_passing": {"kind": "ignore"},
                            "param_passing": [pass]}
        })
    };
    let r_fn = |sym: &str, pty: Value, wit: Value| {
        let mut f = json!({
            "rust_name": sym, "cpp_symbol": sym, "direction": "import", "abi": "C",
            "return_ty": {"kind": "void"}, "params": [{"name": "p", "ty": pty}]
        });
        if !wit.is_null() {
            f["abi_witness"] = wit;
        }
        f
    };

    let rec_ty = |id: &str| json!({"kind": "record", "id": id});
    let r_rec_ty = |name: &str| json!({"kind": "record", "name": name});
    let pass_int = |bits: u64| json!({"kind": "direct_int", "bits": bits});
    let bundle = build_bundle(
        vec![odd3b, arr_odd, packed_rec],
        vec![],
        vec![
            c_fn("f_wit", int_j(32, false), pass_int(32)),
            c_fn("f_bool", json!({"kind": "bool"}), pass_int(8)),
            c_fn("f_packed", rec_ty("struct.PackedUnalign"), pass_int(64)),
            c_fn("f_arr", rec_ty("struct.ArrOdd"), pass_int(48)),
        ],
    );
    let rust = build_rust(
        vec![
            json!({
                "rust_name": "PackedUnalign", "cpp_record": "struct.PackedUnalign",
                "repr": "C", "is_packed": true, "size_bytes": 5, "align_bytes": 1,
                "fields": []
            }),
            rust_rec("ArrOdd", "struct.ArrOdd", 6, 1, vec![]),
        ],
        vec![],
        vec![
            r_fn(
                "f_wit",
                int_j(32, false),
                json!({"return_passing": {"kind": "ignore"}, "param_passing": []}),
            ),
            r_fn("f_bool", json!({"kind": "bool"}), Value::Null),
            r_fn("f_packed", r_rec_ty("PackedUnalign"), Value::Null),
            r_fn("f_arr", r_rec_ty("ArrOdd"), Value::Null),
        ],
    );

    let diags = check_ffi(&bundle, &rust).report.diagnostics;
    assert_diag(&diags, DiagnosticCode::ParamCountMismatch, "abi_witness.param_passing count");
    assert_diag(&diags, DiagnosticCode::AbiPassingMismatch, "requires zero-extended");
    assert_diag(
        &diags,
        DiagnosticCode::AbiPassingMismatch,
        "PackedUnalign` (5 B with unaligned subobject)",
    );
    assert_diag(&diags, DiagnosticCode::AbiPassingMismatch, "ArrOdd` (6 B with unaligned");
}
