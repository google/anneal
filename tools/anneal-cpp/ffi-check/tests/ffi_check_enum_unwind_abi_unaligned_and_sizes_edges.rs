// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_ffi_check` covering enum descriptor bounds,
//! closed-enum parity gaps, `const T&` missing-record mutability attestation,
//! function lookup/arity/unwind closure edges, inferred ABI passing and
//! unaligned pointer subobjects, and disjoint `unread_padding_ranges`.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi, cross_check_print_type_sizes_with_bundle, parse_cpp_bundle,
    parse_rust_descriptor_json,
    print_type_sizes::{TypeSizeField, TypeSizeKind, TypeSizePadding, TypeSizeRecord},
    report::{Diagnostic, DiagnosticCode, PaddingKind},
    CppBundle, RustFfiDescriptor,
};
use serde_json::{json, Value};

fn bundle_with_lang(
    is_cplusplus: bool,
    records: Vec<Value>,
    enums: Vec<Value>,
    functions: Vec<Value>,
) -> CppBundle {
    let raw = json!({
        "schema_version": 1, "tu_main_file": "ffi.hpp",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": is_cplusplus,
            "lang_standard": if is_cplusplus { "c++20" } else { "c11" },
            "pointer_width_bits": 64, "c_long_bits": 64, "char_is_signed": true,
            "strict_aliasing": true, "signed_overflow": "ub",
            "exceptions_enabled": false, "fast_math": false
        },
        "records": records, "enums": enums, "functions": functions
    });
    parse_cpp_bundle(&raw.to_string()).expect("valid CppBundle JSON")
}

fn rust_desc(records: Vec<Value>, enums: Vec<Value>, functions: Vec<Value>) -> RustFfiDescriptor {
    let raw = json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "pointer_width_bits": 64, "c_char_is_signed": true, "c_long_bits": 64,
        "records": records, "enums": enums, "functions": functions
    });
    parse_rust_descriptor_json(&raw.to_string()).expect("valid RustFfiDescriptor JSON")
}

fn cpp_fn(symbol: &str, params: Vec<Value>, param_passing: Vec<Value>) -> Value {
    let abi =
        json!({"cc": "c", "return_passing": {"kind": "ignore"}, "param_passing": param_passing});
    json!({
        "symbol": symbol, "unmangled_name": symbol, "is_extern_c": true,
        "is_definition": true, "is_variadic": false, "has_prototype": true,
        "return_ty": {"kind": "void"}, "params": params, "body_stmt": {}, "abi_witness": abi
    })
}

fn cpp_1(symbol: &str, ty: Value, pass: Value) -> Value {
    cpp_fn(symbol, vec![json!({"name": "p", "ty": ty})], vec![pass])
}

fn rust_fn(rust_name: &str, cpp_symbol: &str, params: Vec<Value>) -> Value {
    json!({
        "rust_name": rust_name, "cpp_symbol": cpp_symbol, "abi": "C",
        "return_ty": {"kind": "void"}, "params": params
    })
}

fn rust_1(name: &str, ty: Value) -> Value {
    rust_fn(name, name, vec![json!({"name": "p", "ty": ty})])
}

fn u_int(bits: u64) -> Value {
    json!({"kind": "int", "bits": bits, "signed": false})
}

fn c_field(name: &str, offset_bits: u64, ty: Value) -> Value {
    json!({"name": name, "offset_bits": offset_bits, "ty": ty})
}

fn r_field(name: &str, offset_bytes: u64, size_bytes: u64, ty: Value) -> Value {
    json!({"name": name, "offset_bytes": offset_bytes, "size_bytes": size_bytes, "ty": ty})
}

fn ts_field(name: &str, offset_bytes: u64, size_bytes: u64, align: u64) -> TypeSizeField {
    TypeSizeField {
        name: name.to_owned(),
        offset_bytes,
        size_bytes,
        align_bytes: Some(align),
        explicit_offset: None,
    }
}

fn assert_diags(diags: &[Diagnostic], expected: &[(DiagnosticCode, &str)]) {
    for &(code, needle) in expected {
        assert!(
            diags.iter().any(|d| d.code == code && d.message.contains(needle)),
            "expected {code:?} containing `{needle}` in {diags:#?}"
        );
    }
}

#[test]
fn enum_claimed_bounds_unsupported_width_and_omitted_enumerators_edges() {
    let cpp_enums = vec![
        json!({"id": "EClaimed", "name": "Claimed", "bits": 32, "signed": true}),
        json!({
            "id": "ENoDisc", "name": "Mode", "bits": 32, "signed": true,
            "is_fixed": true, "is_scoped": true
        }),
    ];
    let mode_ty = json!({
        "kind": "int", "bits": 32, "signed": true, "enum_id": "ENoDisc", "enum_name": "Mode"
    });
    let cpp_fns = vec![
        cpp_1("take_u24", u_int(24), json!({"kind": "direct_int", "bits": 24})),
        cpp_1("take_mode", mode_ty, json!({"kind": "direct_int", "bits": 32})),
    ];
    let r_enums = vec![
        json!({
            "rust_name": "Claimed", "cpp_name": "EClaimed",
            "repr_bits": 32, "repr_signed": true, "cpp_bits": 16, "cpp_signed": false
        }),
        json!({
            "rust_name": "Mode", "cpp_name": "ENoDisc",
            "repr_bits": 32, "repr_signed": true, "is_transparent_wrapper": false,
            "discriminants": [0]
        }),
    ];
    let r_fns = vec![
        rust_1("take_u24", json!({"kind": "enum", "name": "E24", "bits": 24, "signed": false})),
        rust_1("take_mode", json!({"kind": "enum", "name": "Mode", "bits": 32, "signed": true})),
    ];

    let out = check_ffi(
        &bundle_with_lang(true, vec![], cpp_enums, cpp_fns),
        &rust_desc(vec![], r_enums, r_fns),
    );
    assert_diags(
        &out.report.diagnostics,
        &[
            (DiagnosticCode::EnumWidthMismatch, "descriptor claimed cpp_bits (16)"),
            (DiagnosticCode::EnumSignednessMismatch, "descriptor claimed cpp_signed (false)"),
            (DiagnosticCode::UnsupportedType, "Rust enum `E24` width 24 is unsupported"),
            (
                DiagnosticCode::MissingAbiField,
                "RawCppBundle` omits `enumerators`; cannot verify closed Rust enum `Mode`",
            ),
        ],
    );
}

#[test]
fn const_ref_missing_rec_fn_lookup_count_and_unwind_edges() {
    let ref_ty_cpp = json!({
        "kind": "ref", "pointee": {"kind": "record", "id": "MissingRefRec"},
        "is_const": true, "is_rvalue": false
    });
    let ref_ty_rust = json!({
        "kind": "ptr", "pointee": {"kind": "opaque", "name": "OpaqueMissing"},
        "is_const": true, "non_null": true
    });

    // Missing `CppRecord` behind `&T` fails in C++ and stays clean in C.
    let ref_cpp_fn = cpp_1("take_ref", ref_ty_cpp, json!({"kind": "direct_ptr"}));
    let ref_rust_fn = rust_1("take_ref", ref_ty_rust);
    let cxx_out = check_ffi(
        &bundle_with_lang(true, vec![], vec![], vec![ref_cpp_fn.clone()]),
        &rust_desc(vec![], vec![], vec![ref_rust_fn.clone()]),
    );
    assert_diags(
        &cxx_out.report.diagnostics,
        &[(
            DiagnosticCode::MissingAbiField,
            "C++ `const` reference to record `MissingRefRec` lacks `has_mutable` attestation",
        )],
    );
    let c_out = check_ffi(
        &bundle_with_lang(false, vec![], vec![], vec![ref_cpp_fn]),
        &rust_desc(vec![], vec![], vec![ref_rust_fn]),
    );
    assert!(c_out.report.ok, "C mode must skip missing-record const-ref check: {c_out:?}");

    let dup_rec =
        json!({"id": "DupRec", "is_union": false, "size_bytes": 4, "align_bytes": 4, "fields": []});
    let mut unwind_caller = cpp_fn("caller_fn", vec![], vec![]);
    unwind_caller["body_stmt"] = json!({"kind": "call", "callee_symbol": "unknown_callee"});
    let cpp_fns = vec![
        cpp_fn("arity_fn", vec![], vec![]),
        unwind_caller,
        cpp_1(
            "byval_dup",
            json!({"kind": "record", "id": "DupRec"}),
            json!({"kind": "direct_int", "bits": 32}),
        ),
        cpp_1(
            "byval_abs",
            json!({"kind": "record", "id": "AbsentRec"}),
            json!({"kind": "direct_int", "bits": 32}),
        ),
    ];
    let r_fns = vec![
        rust_fn("missing_fn", "missing_sym", vec![]),
        rust_1("arity_fn", json!({"kind": "int", "bits": 32, "signed": true})),
        rust_fn("caller_fn", "caller_fn", vec![]),
        rust_1("byval_dup", json!({"kind": "record", "name": "RDup"})),
        rust_1("byval_abs", json!({"kind": "record", "name": "RAbs"})),
    ];

    let out = check_ffi(
        &bundle_with_lang(true, vec![dup_rec.clone(), dup_rec], vec![], cpp_fns),
        &rust_desc(vec![], vec![], r_fns),
    );
    assert_diags(
        &out.report.diagnostics,
        &[
            (
                DiagnosticCode::MissingCppFunction,
                "C/C++ symbol `missing_sym` not found in RawCppBundle",
            ),
            (DiagnosticCode::ParamCountMismatch, "Rust has 1 vs C/C++ 0"),
            (DiagnosticCode::UnwindAbiMismatch, "unresolved or ambiguous callee `unknown_callee`"),
            (
                DiagnosticCode::AmbiguousCppRecord,
                "by-value C/C++ record `DupRec` appears multiple times",
            ),
            (
                DiagnosticCode::MissingCppRecord,
                "by-value C/C++ record `AbsentRec` is missing from RawCppBundle.records",
            ),
        ],
    );
}

#[test]
fn inferred_abi_passing_bool_maybe_uninit_and_record_unaligned_ptr_edges() {
    let void_ptr = json!({
        "kind": "ptr", "pointee": {"kind": "void"},
        "is_const": true, "is_restrict": false, "may_alias": false
    });
    let r_void_ptr = json!({
        "kind": "ptr", "pointee": {"kind": "void"}, "is_const": true, "non_null": false
    });
    let cpp_recs = vec![
        json!({
            "id": "Aligned8", "is_union": false, "size_bytes": 8, "align_bytes": 8,
            "fields": [c_field("v", 0, u_int(64))]
        }),
        json!({
            "id": "PackedPtr9", "is_union": false, "size_bytes": 9, "align_bytes": 1,
            "is_packed": true,
            "fields": [c_field("tag", 0, u_int(8)), c_field("p", 8, void_ptr)]
        }),
    ];
    let r_recs = vec![
        json!({
            "rust_name": "Aligned8", "cpp_record": "Aligned8", "repr": "C",
            "size_bytes": 8, "align_bytes": 8, "fields": [r_field("v", 0, 8, u_int(64))]
        }),
        json!({
            "rust_name": "PackedPtr9", "cpp_record": "PackedPtr9", "repr": "C",
            "is_packed": true, "size_bytes": 9, "align_bytes": 1,
            "fields": [r_field("tag", 0, 1, u_int(8)), r_field("p", 1, 8, r_void_ptr)]
        }),
    ];

    // Packed `<= 16 B` struct with unaligned pointer expects Indirect/byval.
    let unaligned_ok = check_ffi(
        &bundle_with_lang(
            true,
            cpp_recs.clone(),
            vec![],
            vec![cpp_1(
                "take_packed",
                json!({"kind": "record", "id": "PackedPtr9"}),
                json!({"kind": "indirect", "byval": true}),
            )],
        ),
        &rust_desc(
            r_recs.clone(),
            vec![],
            vec![rust_1("take_packed", json!({"kind": "record", "name": "PackedPtr9"}))],
        ),
    );
    assert!(unaligned_ok.report.ok, "unaligned ptr struct must pass: {unaligned_ok:?}");

    let arr4 = json!({"kind": "array", "elem": u_int(8), "len": 4});
    let aligned_c = json!({"kind": "record", "id": "Aligned8"});
    let aligned_r = json!({"kind": "record", "name": "Aligned8"});
    let cpp_fns = vec![
        cpp_1(
            "bad_bool",
            json!({"kind": "bool"}),
            json!({"kind": "extend_int", "bits": 1, "sign_ext": true}),
        ),
        cpp_1("bad_uninit", arr4, json!({"kind": "direct_int", "bits": 32})),
        cpp_1(
            "rec_other",
            aligned_c.clone(),
            json!({"kind": "direct_other", "desc": "{ i32, float }"}),
        ),
        cpp_1("rec_indirect", aligned_c, json!({"kind": "indirect", "byval": true})),
    ];
    let r_fns = vec![
        rust_1("bad_bool", json!({"kind": "bool"})),
        rust_1("bad_uninit", json!({"kind": "maybe_uninit_bytes", "len": 4})),
        rust_1("rec_other", aligned_r.clone()),
        rust_1("rec_indirect", aligned_r),
    ];

    let out = check_ffi(
        &bundle_with_lang(true, cpp_recs, vec![], cpp_fns),
        &rust_desc(r_recs, vec![], r_fns),
    );
    assert_diags(
        &out.report.diagnostics,
        &[
            (DiagnosticCode::ExtendSignMismatch, "Rust `bool` requires zero-extended `extend_int`"),
            (DiagnosticCode::MissingAbiField, "cannot infer ABI passing for"),
            (
                DiagnosticCode::MissingAbiField,
                "passes `<= 16 B` record `Aligned8` via `direct_other({ i32, float })`",
            ),
            (
                DiagnosticCode::AbiPassingMismatch,
                "aligned `<= 16 B` record `Aligned8` (8 B) expects register passing",
            ),
        ],
    );
}

#[test]
fn print_type_sizes_disjoint_unread_padding_gap_fails_coverage() {
    let desc = rust_desc(
        vec![json!({
            "rust_name": "PadGap", "cpp_record": "PadGap", "repr": "C",
            "size_bytes": 8, "align_bytes": 4,
            "fields": [r_field("a", 0, 1, u_int(8)), r_field("b", 4, 4, u_int(32))],
            "unread_padding_ranges": [
                {"start_byte": 1, "end_byte": 2},
                {"start_byte": 3, "end_byte": 4}
            ]
        })],
        vec![],
        vec![],
    );
    let ts = vec![TypeSizeRecord {
        name: "PadGap".to_owned(),
        kind: TypeSizeKind::Struct,
        size_bytes: 8,
        align_bytes: 4,
        discriminant_bytes: None,
        fields: vec![ts_field("a", 0, 1, 1), ts_field("b", 4, 4, 4)],
        padding: vec![TypeSizePadding { kind: PaddingKind::Interior, start_byte: 1, end_byte: 4 }],
    }];

    let diags = cross_check_print_type_sizes_with_bundle(&desc, &ts, None);
    assert_diags(
        &diags,
        &[(
            DiagnosticCode::InteriorPaddingExposed,
            "not covered by MaybeUninit<u8> or unread_padding_ranges",
        )],
    );
}
