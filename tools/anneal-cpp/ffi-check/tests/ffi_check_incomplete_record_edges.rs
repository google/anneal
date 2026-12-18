// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `CppType::IncompleteRecord` handling across
//! `anneal_ffi_check::c_asserts`, `check`, and `lean_emit`.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi,
    cpp_bundle::{CppParam, CppType},
    emit_c_asserts, emit_lean_parity, parse_cpp_bundle, parse_rust_descriptor_json,
    report::{Diagnostic, DiagnosticCode, ParseError},
    rust_desc::{RustParam, RustType},
    CheckOutcome, CppBundle, RustFfiDescriptor,
};
use serde_json::{json, Value};

fn build_bundle(is_cplusplus: bool, records: Vec<Value>, functions: Vec<Value>) -> CppBundle {
    let lang_standard = if is_cplusplus { "c++20" } else { "c11" };
    let signed_overflow = if is_cplusplus { "ub" } else { "iso_ub" };
    let raw = json!({
        "schema_version": 1, "tu_main_file": "opaque_edge.h",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": is_cplusplus, "lang_standard": lang_standard,
            "pointer_width_bits": 64, "c_long_bits": 64, "char_is_signed": true,
            "strict_aliasing": true, "signed_overflow": signed_overflow,
            "exceptions_enabled": false, "fast_math": false, "little_endian": true
        },
        "records": records, "enums": [], "functions": functions
    });
    parse_cpp_bundle(&raw.to_string()).expect("valid CppBundle JSON")
}

fn build_rust(records: Vec<Value>, functions: Vec<Value>) -> RustFfiDescriptor {
    let raw = json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "pointer_width_bits": 64, "c_char_is_signed": true, "c_long_bits": 64,
        "records": records, "enums": [], "functions": functions
    });
    parse_rust_descriptor_json(&raw.to_string()).expect("valid RustFfiDescriptor JSON")
}

fn incomplete_rec_ty(id: &str) -> Value {
    json!({"kind": "record", "id": id, "is_incomplete": true})
}

fn ptr_ty(pointee: Value, is_const: bool) -> Value {
    json!({
        "kind": "ptr", "pointee": pointee, "is_const": is_const,
        "is_restrict": false, "may_alias": false
    })
}

fn rust_opaque_ptr(name: &str, is_const: bool, non_null: bool) -> Value {
    json!({
        "kind": "ptr", "pointee": {"kind": "opaque", "name": name},
        "is_const": is_const, "non_null": non_null
    })
}

fn cpp_fn(symbol: &str, params: Vec<Value>, return_ty: Value, param_passing: Vec<Value>) -> Value {
    json!({
        "symbol": symbol, "unmangled_name": symbol, "is_extern_c": true,
        "is_definition": false, "is_variadic": false, "has_prototype": true,
        "return_ty": return_ty, "params": params,
        "abi_witness": {
            "cc": "c", "return_passing": {"kind": "ignore"}, "param_passing": param_passing
        },
        "body_stmt": null
    })
}

fn rust_fn(rust_name: &str, params: Vec<Value>, return_ty: Value) -> Value {
    json!({
        "rust_name": rust_name, "cpp_symbol": rust_name, "direction": "export", "abi": "C",
        "params": params, "return_ty": return_ty,
        "abi_witness": {
            "return_passing": {"kind": "ignore"},
            "param_passing": vec![json!({"kind": "direct_ptr"}); params.len()]
        }
    })
}

fn assert_has_diag(diags: &[Diagnostic], code: DiagnosticCode, needle: &str) {
    assert!(
        diags.iter().any(|d| d.code == code && d.message.contains(needle)),
        "expected {code:?} containing {needle:?}; got {diags:#?}"
    );
}

fn base_opaque_outcome(is_cplusplus: bool) -> CheckOutcome {
    let cpp = build_bundle(
        is_cplusplus,
        vec![],
        vec![cpp_fn(
            "take_opaque",
            vec![json!({"name": "p", "ty": ptr_ty(incomplete_rec_ty("struct.Opaque"), false)})],
            json!({"kind": "void"}),
            vec![json!({"kind": "direct_ptr"})],
        )],
    );
    let rust = build_rust(
        vec![],
        vec![rust_fn(
            "take_opaque",
            vec![json!({"name": "p", "ty": rust_opaque_ptr("Opaque", false, false)})],
            json!({"kind": "void"}),
        )],
    );
    let out = check_ffi(&cpp, &rust);
    assert!(out.report.ok, "unexpected diagnostics: {:?}", out.report.diagnostics);
    out
}

fn with_incomplete_pointee(base: &CheckOutcome, id: &str) -> CheckOutcome {
    let mut out = base.clone();
    let exp = &mut out.matched_exports[0];
    exp.rust.params = vec![RustParam {
        name: "p".to_owned(),
        ty: RustType::Ptr {
            pointee: Box::new(RustType::Opaque { name: "Opaque".to_owned() }),
            is_const: false,
            non_null: false,
        },
        safety_pre_requires_write: false,
    }];
    exp.cpp.params = vec![CppParam {
        name: "p".to_owned(),
        ty: CppType::Ptr {
            pointee: Box::new(CppType::IncompleteRecord { id: id.to_owned() }),
            is_const: false,
            is_restrict: false,
            may_alias: false,
        },
        is_this: false,
        dtor_symbol: None,
    }];
    out
}

#[test]
fn c_asserts_incomplete_record_pointee_spellings_and_errors() {
    let c_base = base_opaque_outcome(false);
    let cxx_base = base_opaque_outcome(true);

    let c_union = with_incomplete_pointee(&c_base, "union.Opaque");
    let c_union_hdr = emit_c_asserts(&c_union).expect("C union incomplete pointee succeeds");
    assert!(c_union_hdr.contains("union Opaque *"), "missing union spelling:\n{c_union_hdr}");

    let cxx_class = with_incomplete_pointee(&cxx_base, "class.Opaque");
    let cxx_class_hdr = emit_c_asserts(&cxx_class).expect("C++ class incomplete pointee succeeds");
    assert!(cxx_class_hdr.contains("Opaque *"), "missing C++ class spelling:\n{cxx_class_hdr}");
    assert!(
        !cxx_class_hdr.contains("struct Opaque *"),
        "C++ assertion should omit `struct`:\n{cxx_class_hdr}"
    );

    for (label, id, needle) in [
        (
            "C mode class.Opaque",
            "class.Opaque",
            "cannot emit C opaque pointee type for C++ class `class.Opaque`",
        ),
        (
            "unrecognized bare id",
            "OpaqueBare",
            "cannot emit C opaque pointee type: unrecognized incomplete record id `OpaqueBare`",
        ),
    ] {
        let bad = with_incomplete_pointee(&c_base, id);
        let Err(ParseError::Schema(msg)) = emit_c_asserts(&bad) else {
            panic!("{label}: expected Schema error");
        };
        assert!(msg.contains(needle), "{label}: expected `{needle}`, got `{msg}`");
    }
}

#[test]
fn check_incomplete_record_field_and_array_rejected() {
    let inc = incomplete_rec_ty("struct.Opaque");
    let arr_inc = json!({"kind": "array", "elem": inc.clone(), "len": 2});
    let cpp_holder = json!({
        "id": "struct.Holder", "is_union": false, "size_bytes": 8, "align_bytes": 8,
        "fields": [
            {"name": "inc", "offset_bits": 0, "is_const": false, "ty": inc},
            {"name": "arr", "offset_bits": 0, "is_const": false, "ty": arr_inc}
        ]
    });
    let rust_u8 = json!({"kind": "int", "bits": 8, "signed": false});
    let rust_holder = json!({
        "rust_name": "Holder", "cpp_record": "struct.Holder", "repr": "C",
        "size_bytes": 8, "align_bytes": 8,
        "fields": [
            {"name": "inc", "offset_bytes": 0, "size_bytes": 1, "ty": rust_u8.clone()},
            {"name": "arr", "offset_bytes": 0, "size_bytes": 2,
             "ty": {"kind": "array", "elem": rust_u8, "len": 2}}
        ]
    });
    let out = check_ffi(
        &build_bundle(false, vec![cpp_holder], vec![]),
        &build_rust(vec![rust_holder], vec![]),
    );
    assert!(!out.report.ok);
    let field_errs: Vec<_> = out
        .report
        .diagnostics
        .iter()
        .filter(|d| {
            d.code == DiagnosticCode::UnsupportedType
                && d.message.contains("cannot appear by value or as a record field")
        })
        .collect();
    assert_eq!(field_errs.len(), 2, "expected 2 field errors, got {:#?}", out.report.diagnostics);
}

#[test]
fn check_incomplete_record_by_value_param_return_and_array_rejected() {
    let inc = incomplete_rec_ty("struct.Opaque");
    let arr_inc = json!({"kind": "array", "elem": inc.clone(), "len": 2});
    let rust_u8 = json!({"kind": "int", "bits": 8, "signed": false});
    let cpp = build_bundle(
        false,
        vec![],
        vec![
            cpp_fn(
                "by_val_param",
                vec![json!({"name": "x", "ty": inc.clone()})],
                json!({"kind": "void"}),
                vec![json!({"kind": "direct_int", "bits": 8})],
            ),
            cpp_fn("by_val_ret", vec![], inc, vec![]),
            cpp_fn(
                "by_val_arr",
                vec![json!({"name": "a", "ty": arr_inc})],
                json!({"kind": "void"}),
                vec![json!({"kind": "indirect", "byval": false})],
            ),
        ],
    );
    let rust = build_rust(
        vec![],
        vec![
            rust_fn(
                "by_val_param",
                vec![json!({"name": "x", "ty": rust_u8})],
                json!({"kind": "void"}),
            ),
            rust_fn("by_val_ret", vec![], rust_u8.clone()),
            rust_fn(
                "by_val_arr",
                vec![json!({"name": "a", "ty": {"kind": "array", "elem": rust_u8, "len": 2}})],
                json!({"kind": "void"}),
            ),
        ],
    );
    let out = check_ffi(&cpp, &rust);
    assert!(!out.report.ok);
    for subj in [
        "fn:by_val_param<->by_val_param",
        "fn:by_val_ret<->by_val_ret",
        "fn:by_val_arr<->by_val_arr",
    ] {
        assert!(
            out.report.diagnostics.iter().any(|d| {
                d.code == DiagnosticCode::UnsupportedType
                    && d.subject.starts_with(subj)
                    && d.message.contains("is incomplete and has no layout in RawCppBundle.records")
            }),
            "missing by-value incomplete error for {subj}: {:#?}",
            out.report.diagnostics
        );
    }
}

#[test]
fn check_incomplete_record_non_opaque_binding_and_const_ref_mutability() {
    let rust_u8_ptr = json!({
        "kind": "ptr", "pointee": {"kind": "int", "bits": 8, "signed": false},
        "is_const": false, "non_null": false
    });
    let cpp_ptr_bundle = build_bundle(
        false,
        vec![],
        vec![cpp_fn(
            "bad_ptr",
            vec![json!({"name": "p", "ty": ptr_ty(incomplete_rec_ty("struct.Opaque"), false)})],
            json!({"kind": "void"}),
            vec![json!({"kind": "direct_ptr"})],
        )],
    );
    let rust_ptr_desc = build_rust(
        vec![],
        vec![rust_fn(
            "bad_ptr",
            vec![json!({"name": "p", "ty": rust_u8_ptr})],
            json!({"kind": "void"}),
        )],
    );
    let bad_ptr_out = check_ffi(&cpp_ptr_bundle, &rust_ptr_desc);
    assert_has_diag(
        &bad_ptr_out.report.diagnostics,
        DiagnosticCode::UnsupportedType,
        "cannot be bound as a complete FFI type",
    );

    // Compare C++ vs C `const` reference mutability status on IncompleteRecord
    // behind a `const` reference to an array.
    let ref_arr_ty = json!({
        "kind": "ref",
        "pointee": {"kind": "array", "elem": incomplete_rec_ty("struct.Opaque"), "len": 2},
        "is_const": true, "is_rvalue": false
    });
    let rust_ref_arr = json!({
        "kind": "ptr",
        "pointee": {"kind": "array", "elem": {"kind": "int", "bits": 8, "signed": false}, "len": 2},
        "is_const": true, "non_null": true
    });
    let rust_ref_desc = build_rust(
        vec![],
        vec![rust_fn(
            "take_ref",
            vec![json!({"name": "r", "ty": rust_ref_arr})],
            json!({"kind": "void"}),
        )],
    );

    let cxx_ref = build_bundle(
        true,
        vec![],
        vec![cpp_fn(
            "take_ref",
            vec![json!({"name": "r", "ty": ref_arr_ty.clone()})],
            json!({"kind": "void"}),
            vec![json!({"kind": "direct_ptr"})],
        )],
    );
    let cxx_out = check_ffi(&cxx_ref, &rust_ref_desc);
    assert_has_diag(
        &cxx_out.report.diagnostics,
        DiagnosticCode::MissingAbiField,
        "lacks `has_mutable` attestation",
    );

    let c_ref = build_bundle(
        false,
        vec![],
        vec![cpp_fn(
            "take_ref",
            vec![json!({"name": "r", "ty": ref_arr_ty})],
            json!({"kind": "void"}),
            vec![json!({"kind": "direct_ptr"})],
        )],
    );
    let c_out = check_ffi(&c_ref, &rust_ref_desc);
    assert!(
        !c_out.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::MissingAbiField),
        "C mode IncompleteRecord should be MutableStatus::Clean: {:#?}",
        c_out.report.diagnostics
    );
}

#[test]
fn lean_emit_renders_incomplete_record_pointee() {
    let cpp_holder = json!({
        "id": "struct.Holder", "is_union": false, "size_bytes": 8, "align_bytes": 8,
        "fields": [{
            "name": "handle", "offset_bits": 0, "is_const": false,
            "ty": ptr_ty(incomplete_rec_ty("struct.Opaque"), false)
        }]
    });
    let rust_holder = json!({
        "rust_name": "Holder", "cpp_record": "struct.Holder", "repr": "C",
        "size_bytes": 8, "align_bytes": 8,
        "fields": [{
            "name": "handle", "offset_bytes": 0, "size_bytes": 8,
            "ty": rust_opaque_ptr("Opaque", false, false)
        }]
    });
    let out = check_ffi(
        &build_bundle(false, vec![cpp_holder], vec![]),
        &build_rust(vec![rust_holder], vec![]),
    );
    assert!(out.report.ok, "Holder with *mut Opaque must pass: {:?}", out.report.diagnostics);
    let lean = emit_lean_parity("Demo.Ffi", "x86_64", &out.matched_records)
        .expect("emit_lean_parity handles IncompleteRecord pointee");
    assert!(
        lean.contains("(CppTy.ptr (CppTy.record \"struct.Opaque\") false false false)"),
        "missing IncompleteRecord Lean type in:\n{lean}"
    );
}
