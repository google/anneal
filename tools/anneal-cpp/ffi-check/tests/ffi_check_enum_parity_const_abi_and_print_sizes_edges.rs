// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `c_asserts` bidi filtering, enum parity edges,
//! pointer/ABI/const-consistency checks, cyclic record alignment, Lean
//! namespace validation, and `print-type-sizes` enum cross-checks.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi,
    cpp_bundle::{AbiPassing, CppBundle, CppParam, CppType},
    cross_check_print_type_sizes_with_bundle, emit_c_asserts, emit_lean_parity,
    lean_emit::is_valid_lean_namespace,
    parse_cpp_bundle, parse_rust_descriptor_json,
    report::{Diagnostic, DiagnosticCode, ParseError},
    rust_desc::{RustAbi, RustFfiDescriptor, RustParam, RustType},
};
use serde_json::{json, Value};

fn build_bundle(records: Vec<Value>, enums: Vec<Value>, functions: Vec<Value>) -> CppBundle {
    let raw = json!({
        "schema_version": 1, "tu_main_file": "ffi.hpp",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": true, "lang_standard": "c++20", "pointer_width_bits": 64,
            "c_long_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "ub", "exceptions_enabled": false, "fast_math": false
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

fn cpp_fn(symbol: &str, is_definition: bool, param_passing: Vec<Value>) -> Value {
    let abi =
        json!({"cc": "c", "return_passing": {"kind": "ignore"}, "param_passing": param_passing});
    json!({
        "symbol": symbol, "unmangled_name": symbol, "is_extern_c": true,
        "is_definition": is_definition, "is_variadic": false, "has_prototype": true,
        "return_ty": {"kind": "void"}, "params": [], "abi_witness": abi
    })
}

fn rust_fn(rust_name: &str, cpp_symbol: &str, direction: &str) -> Value {
    json!({
        "rust_name": rust_name, "cpp_symbol": cpp_symbol, "direction": direction, "abi": "C",
        "return_ty": {"kind": "void"}, "params": []
    })
}

fn assert_diag(diags: &[Diagnostic], code: DiagnosticCode, subject: &str, needle: &str) {
    assert!(
        diags
            .iter()
            .any(|d| d.code == code && d.subject.contains(subject) && d.message.contains(needle)),
        "expected {code:?} on {subject:?} containing {needle:?}; got {diags:#?}"
    );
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

fn c_enum_int(
    bits: u64,
    signed: bool,
    is_char_like: bool,
    enum_id: &str,
    enum_name: &str,
) -> CppType {
    CppType::Int {
        bits,
        signed,
        is_char_like,
        enum_id: Some(enum_id.to_owned()),
        enum_name: Some(enum_name.to_owned()),
        c_spelling: None,
    }
}

fn c_param(name: &str, ty: CppType) -> CppParam {
    CppParam { name: name.into(), ty, is_this: false, dtor_symbol: None }
}

fn r_param(name: &str, ty: RustType, write: bool) -> RustParam {
    RustParam { name: name.into(), ty, safety_pre_requires_write: write }
}

fn r_int(bits: u64, signed: bool) -> RustType {
    RustType::Int { bits, signed }
}

#[test]
fn c_asserts_rejects_word_joiner_and_lean_emit_rejects_empty_namespace() {
    let bundle = build_bundle(vec![], vec![], vec![]);
    let rust = build_rust(vec![], vec![], vec![]);
    let mut outcome = check_ffi(&bundle, &rust);
    assert!(outcome.report.ok);
    outcome.target_policy.target_triple = "x86_64-\u{2060}linux-gnu".to_owned();

    let err = emit_c_asserts(&outcome).expect_err("word joiner must be rejected");
    let ParseError::Schema(msg) = err else {
        panic!("expected Schema error, got {err:?}");
    };
    assert!(msg.contains("U+2060"), "{msg}");

    assert!(!is_valid_lean_namespace(""));
    let ns_err = emit_lean_parity("", "x86_64-unknown-linux-gnu", &[])
        .expect_err("empty namespace must be rejected");
    let ParseError::Schema(ns_msg) = ns_err else {
        panic!("expected Schema error, got {ns_err:?}");
    };
    assert!(ns_msg.contains("not an allowed Pass-1 Lean namespace"), "{ns_msg}");
}

#[test]
fn enum_type_mismatch_and_signedness_edges() {
    let enums = vec![json!({"id": "enum.Mode", "name": "Mode", "bits": 32, "signed": false})];
    let rust_enums = vec![json!({
        "rust_name": "Mode", "cpp_name": "enum.Mode",
        "repr_bits": 32, "repr_signed": false, "is_transparent_wrapper": true
    })];
    let mut bundle = build_bundle(
        vec![],
        enums,
        vec![
            cpp_fn(
                "f_cchar",
                true,
                vec![json!({"kind": "extend_int", "bits": 8, "sign_ext": true})],
            ),
            cpp_fn("f_clong", true, vec![json!({"kind": "direct_int", "bits": 64})]),
            cpp_fn("f_cenum_plain", true, vec![json!({"kind": "direct_int", "bits": 32})]),
            cpp_fn("f_cenum_sign", true, vec![json!({"kind": "direct_int", "bits": 32})]),
        ],
    );
    bundle.functions[0].params.push(c_param("x", c_enum_int(8, true, true, "enum.Mode", "Mode")));
    bundle.functions[1].params.push(c_param("x", c_enum_int(64, true, false, "enum.Mode", "Mode")));
    bundle.functions[2].params.push(c_param("x", c_int(32, false)));
    bundle.functions[3].params.push(c_param("x", c_enum_int(32, true, false, "enum.Mode", "Mode")));

    let mut rust = build_rust(
        vec![],
        rust_enums,
        vec![
            rust_fn("f_cchar", "f_cchar", "import"),
            rust_fn("f_clong", "f_clong", "import"),
            rust_fn("f_cenum_plain", "f_cenum_plain", "import"),
            rust_fn("f_cenum_sign", "f_cenum_sign", "import"),
        ],
    );
    rust.functions[0].params.push(r_param("x", RustType::CChar, false));
    rust.functions[1].params.push(r_param("x", RustType::CLong, false));
    let cenum = RustType::CEnum { name: "Mode".into(), bits: 32, signed: false };
    rust.functions[2].params.push(r_param("x", cenum.clone(), false));
    rust.functions[3].params.push(r_param("x", cenum, false));

    let diags = &check_ffi(&bundle, &rust).report.diagnostics;
    assert_diag(
        diags,
        DiagnosticCode::EnumTypeMismatch,
        "f_cchar.param[0:x]",
        "Rust `c_char` bound to C/C++ enum `Mode`",
    );
    assert_diag(
        diags,
        DiagnosticCode::EnumTypeMismatch,
        "f_clong.param[0:x]",
        "Rust `c_long`/`c_ulong` bound to C/C++ enum `Mode`",
    );
    assert_diag(
        diags,
        DiagnosticCode::EnumTypeMismatch,
        "f_cenum_plain.param[0:x]",
        "Rust `c_enum` `Mode` bound to plain C/C++ integer",
    );
    assert_diag(
        diags,
        DiagnosticCode::EnumSignednessMismatch,
        "f_cenum_sign.param[0:x]",
        "C/C++ signature signedness (true) != `RawCppBundle.enums` signedness (false)",
    );
}

#[test]
fn pointer_nullability_unsupported_abi_and_const_consistency_edges() {
    let mut bundle = build_bundle(
        vec![],
        vec![],
        vec![
            cpp_fn("f_ref", true, vec![json!({"kind": "direct_ptr"})]),
            cpp_fn("f_unsup", true, vec![json!({"kind": "direct_int", "bits": 32})]),
            cpp_fn("f_imp_abi", true, vec![]),
            cpp_fn("f_exp_abi", false, vec![]),
            cpp_fn("f_const_ptr", true, vec![json!({"kind": "direct_ptr"})]),
            cpp_fn("f_nonptr", true, vec![json!({"kind": "direct_int", "bits": 32})]),
        ],
    );
    bundle.functions[0].params.push(c_param(
        "p",
        CppType::Ref {
            pointee: Box::new(c_int(32, false)),
            is_const: true,
            is_rvalue: false,
            may_alias: false,
        },
    ));
    bundle.functions[1]
        .params
        .push(c_param("u", CppType::Unsupported { desc: "volatile int".into() }));
    bundle.functions[4].params.push(c_param(
        "p",
        CppType::Ptr {
            pointee: Box::new(c_int(32, false)),
            is_const: false,
            is_restrict: false,
            may_alias: false,
        },
    ));
    bundle.functions[5].params.push(c_param("n", c_int(32, false)));

    let mut rust = build_rust(
        vec![],
        vec![],
        vec![
            rust_fn("f_ref", "f_ref", "import"),
            rust_fn("f_unsup", "f_unsup", "import"),
            rust_fn("f_imp_abi", "f_imp_abi", "import"),
            rust_fn("f_exp_abi", "f_exp_abi", "export"),
            rust_fn("f_const_ptr", "f_const_ptr", "import"),
            rust_fn("f_nonptr", "f_nonptr", "import"),
        ],
    );
    let const_u32_ptr =
        RustType::Ptr { pointee: Box::new(r_int(32, false)), is_const: true, non_null: false };
    rust.functions[0].params.push(r_param("p", const_u32_ptr.clone(), false));
    rust.functions[1].params.push(r_param("u", r_int(32, false), false));
    rust.functions[2].abi = RustAbi::Other("system".into());
    rust.functions[3].abi = RustAbi::Other("system".into());
    rust.functions[4].params.push(r_param("p", const_u32_ptr, true));
    rust.functions[5].params.push(r_param("n", r_int(32, false), true));

    let diags = &check_ffi(&bundle, &rust).report.diagnostics;
    assert_diag(
        diags,
        DiagnosticCode::PointerMutOrNullMismatch,
        "f_ref.param[0:p]",
        "nullable Rust raw pointer bound to C++ reference",
    );
    assert_diag(
        diags,
        DiagnosticCode::UnsupportedType,
        "f_unsup.param[0:u]",
        "C/C++ type `volatile int` is unsupported",
    );
    assert_diag(
        diags,
        DiagnosticCode::CallingConvMismatch,
        "f_imp_abi",
        "unsupported Rust FFI ABI `extern \"system\"`",
    );
    assert_diag(
        diags,
        DiagnosticCode::CallingConvMismatch,
        "f_exp_abi",
        "unsupported Rust export ABI `extern \"system\"`",
    );
    assert_diag(
        diags,
        DiagnosticCode::ConstConsistencyViolation,
        "f_const_ptr.param[0:p]",
        "immutable Rust type `*const`/`&T`",
    );
    assert_diag(
        diags,
        DiagnosticCode::ConstConsistencyViolation,
        "f_nonptr.param[0:n]",
        "`safety_pre_requires_write` is set on non-pointer parameter `n`",
    );
}

#[test]
fn void_abi_passing_and_cyclic_record_unaligned_subobject_edges() {
    let mut bundle = build_bundle(
        vec![json!({
            "id": "struct.Cyc", "name": "Cyc", "is_union": false,
            "size_bytes": 8, "align_bytes": 4,
            "fields": [{
                "name": "self_ref", "offset_bits": 0, "bit_width": null, "is_const": false,
                "ty": {"kind": "record", "id": "struct.Cyc"}
            }]
        })],
        vec![],
        vec![
            cpp_fn("f_void_ret", true, vec![]),
            cpp_fn("f_cyc", true, vec![json!({"kind": "direct_int", "bits": 64})]),
        ],
    );
    bundle.functions[0].abi_witness.return_passing = Some(AbiPassing::DirectInt { bits: 32 });
    bundle.functions[1].params.push(c_param("c", CppType::Record { id: "struct.Cyc".into() }));

    let mut rust = build_rust(
        vec![json!({
            "rust_name": "Cyc", "cpp_record": "struct.Cyc", "repr": "C",
            "size_bytes": 8, "align_bytes": 4,
            "fields": [{
                "name": "self_ref", "offset_bytes": 0, "size_bytes": 8,
                "ty": {"kind": "record", "name": "Cyc"}
            }]
        })],
        vec![],
        vec![rust_fn("f_void_ret", "f_void_ret", "import"), rust_fn("f_cyc", "f_cyc", "import")],
    );
    rust.functions[1].params.push(r_param("c", RustType::Record { name: "Cyc".into() }, false));

    let diags = &check_ffi(&bundle, &rust).report.diagnostics;
    assert_diag(
        diags,
        DiagnosticCode::AbiPassingMismatch,
        "f_void_ret.return",
        "Rust `()` expects `ignore`, but C/C++ uses",
    );
    assert_diag(
        diags,
        DiagnosticCode::MissingAbiField,
        "f_cyc<->f_cyc.param_passing[0]",
        "cannot determine natural subobject alignment for record `Cyc`",
    );
}

#[test]
fn print_type_sizes_missing_descriptor_and_referenced_c_enum_edges() {
    let desc_enums = build_rust(
        vec![],
        vec![json!({
            "rust_name": "MissingEnum", "cpp_name": "enum.MissingEnum",
            "repr_bits": 32, "repr_signed": false, "is_transparent_wrapper": false
        })],
        vec![],
    );
    let diags_desc = cross_check_print_type_sizes_with_bundle(&desc_enums, &[], None);
    assert_diag(
        &diags_desc,
        DiagnosticCode::PrintTypeSizesMismatch,
        "enum:MissingEnum",
        "descriptor enum `MissingEnum` is missing from rustc print-type-sizes output",
    );

    let mut desc_ref =
        build_rust(vec![], vec![], vec![rust_fn("f_ref_cenum", "f_ref_cenum", "import")]);
    desc_ref.functions[0].params.push(r_param(
        "e",
        RustType::CEnum { name: "RefMissingCEnum".into(), bits: 32, signed: false },
        false,
    ));
    let diags_ref = cross_check_print_type_sizes_with_bundle(&desc_ref, &[], None);
    assert_diag(
        &diags_ref,
        DiagnosticCode::PrintTypeSizesMismatch,
        "c_enum:RefMissingCEnum",
        "referenced `c_enum` `RefMissingCEnum` is missing from rustc print-type-sizes output",
    );
}
