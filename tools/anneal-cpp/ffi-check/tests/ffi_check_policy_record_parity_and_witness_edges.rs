// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_ffi_check::check_ffi`: target pointer widths,
//! record/union field offsets and overflow, scalar/enum/pointer/array/record
//! parity, and ABI witness and inferred passing checks.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi,
    cpp_bundle::{AbiPassing, CppBundle, CppField, CppFunction, CppParam, CppRecord, CppType},
    parse_cpp_bundle, parse_rust_descriptor_json,
    rust_desc::{RustFfiDescriptor, RustField, RustFunction, RustParam, RustRecord, RustType},
    Diagnostic, DiagnosticCategory as Cat, DiagnosticCode as Code,
};

const BASE_BUNDLE_JSON: &str = r#"{
  "schema_version": 1, "tu_main_file": "edge.c", "target_triple": "x86_64-unknown-linux-gnu",
  "lang_policy": { "char_is_signed": true, "exceptions_enabled": false, "fast_math": false,
    "is_cplusplus": false, "lang_standard": "c11", "pointer_width_bits": 64,
    "signed_overflow": "iso_ub", "strict_aliasing": true },
  "records": [{ "align_bytes": 4, "fields": [], "id": "struct.Tmpl",
    "is_union": false, "name": "Tmpl", "size_bytes": 8 }],
  "functions": [{ "abi_witness": { "cc": "c", "param_passing": [],
      "return_passing": { "kind": "ignore" } },
    "is_definition": true, "is_extern_c": true, "is_variadic": false, "has_prototype": true,
    "params": [], "return_ty": { "kind": "void" }, "symbol": "f", "unmangled_name": "f" }]
}"#;

const BASE_DESC_JSON: &str = r#"{
  "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
  "pointer_width_bits": 64, "c_char_is_signed": true, "c_long_bits": 64,
  "records": [{ "rust_name": "Tmpl", "cpp_record": "struct.Tmpl", "repr": "C",
    "is_packed": false, "is_union": false, "size_bytes": 8, "align_bytes": 4, "fields": [] }],
  "enums": [],
  "functions": [{ "rust_name": "f", "cpp_symbol": "f", "direction": "import", "abi": "C",
    "is_variadic": false, "return_ty": { "kind": "void" }, "params": [] }]
}"#;

fn templates() -> (CppBundle, RustFfiDescriptor, CppRecord, RustRecord, CppFunction, RustFunction) {
    let mut b = parse_cpp_bundle(BASE_BUNDLE_JSON).expect("valid bundle");
    let mut d = parse_rust_descriptor_json(BASE_DESC_JSON).expect("valid rust desc");
    let tc = b.records.pop().unwrap();
    let tr = d.records.pop().unwrap();
    let cf = b.functions.pop().unwrap();
    let rf = d.functions.pop().unwrap();
    (b, d, tc, tr, cf, rf)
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

fn r_int(bits: u64, signed: bool) -> RustType {
    RustType::Int { bits, signed }
}

fn c_ptr(pointee: CppType, is_const: bool) -> CppType {
    CppType::Ptr { pointee: Box::new(pointee), is_const, is_restrict: false, may_alias: false }
}

fn r_ptr(pointee: RustType, is_const: bool, non_null: bool) -> RustType {
    RustType::Ptr { pointee: Box::new(pointee), is_const, non_null }
}

fn c_param(name: &str, ty: CppType, dtor: Option<&str>) -> CppParam {
    CppParam { name: name.into(), ty, is_this: false, dtor_symbol: dtor.map(str::to_owned) }
}

fn r_param(name: &str, ty: RustType, write: bool) -> RustParam {
    RustParam { name: name.into(), ty, safety_pre_requires_write: write }
}

fn mk_cpp_rec(tc: &CppRecord, name: &str, is_union: bool, fields: Vec<CppField>) -> CppRecord {
    CppRecord { id: format!("struct.{name}"), name: name.into(), is_union, fields, ..tc.clone() }
}

fn mk_rust_rec(tr: &RustRecord, name: &str, is_union: bool, fields: Vec<RustField>) -> RustRecord {
    RustRecord {
        rust_name: name.into(),
        cpp_record: format!("struct.{name}"),
        is_union: Some(is_union),
        fields,
        ..tr.clone()
    }
}

fn assert_diag(diags: &[Diagnostic], code: Code, cat: Cat, sub: &str, msg: &str, rem: &str) {
    let ok = diags.iter().any(|d| {
        d.code == code
            && d.category == cat
            && d.subject == sub
            && d.message.contains(msg)
            && d.remediation.contains(rem)
    });
    assert!(ok, "missing {code:?} ({cat:?}) at `{sub}`: `{msg}` / `{rem}` in:\n{diags:#?}");
}

#[test]
fn target_policy_pointer_width_and_record_field_edges() {
    let (b_ok, d_ok, tc, tr, _, _) = templates();
    let mut b_bad = b_ok.clone();
    b_bad.lang_policy.pointer_width_bits = 48;
    let mut b_32 = b_ok.clone();
    b_32.lang_policy.pointer_width_bits = 32;
    let mut d_bad = d_ok.clone();
    d_bad.pointer_width_bits = Some(48);
    let mut d_32 = d_ok.clone();
    d_32.target_triple = None;
    d_32.pointer_width_bits = Some(32);
    let mut d_i686 = d_ok.clone();
    d_i686.target_triple = Some("i686-unknown-linux-gnu".into());

    for (b, d, msg, rem) in [
        (&b_bad, &d_ok, "C/C++ pointer_width_bits (48)", "16-, 32-, or 64-bit"),
        (&b_32, &d_ok, "C/C++ pointer_width_bits (32) disagrees", "target architecture"),
        (&b_ok, &d_bad, "Rust pointer_width_bits (48)", "16-, 32-, or 64-bit"),
        (&b_ok, &d_32, "C/C++ pointer_width_bits (64) != Rust", "match pointer widths"),
        (&b_ok, &d_i686, "Rust pointer_width_bits (64) disagrees", "Rust target"),
    ] {
        let diags = check_ffi(b, d).report.diagnostics;
        assert_diag(
            &diags,
            Code::PointerWidthMismatch,
            Cat::TargetPolicy,
            "target.pointer_width",
            msg,
            rem,
        );
    }

    // Sub-byte field offsets, unsupported bit width, and u64 overflows.
    let cf = |n: &str, ob: u64, ty| CppField {
        name: n.into(),
        offset_bits: ob,
        bit_width: None,
        ty,
        is_const: Some(false),
    };
    let rf = |n: &str, ob: u64, sz, ty| RustField {
        name: n.into(),
        offset_bits: ob,
        size_bytes: Some(sz),
        ty: Some(ty),
        is_padding: false,
    };
    let pad = RustField {
        name: "pad".into(),
        offset_bits: 8,
        size_bytes: None,
        ty: Some(RustType::MaybeUninitBytes { len: u64::MAX }),
        is_padding: true,
    };
    let u8_arr = CppType::Array { elem: Box::new(c_int(8, false)), len: u64::MAX };

    let (mut b, mut d) = (b_ok, d_ok);
    b.records.extend([
        mk_cpp_rec(&tc, "Pair", false, vec![cf("lo", 4, c_int(24, false))]),
        mk_cpp_rec(&tc, "Ov", false, vec![cf("a", 8, u8_arr.clone())]),
        mk_cpp_rec(&tc, "PadOv", false, vec![cf("lo", 0, c_int(32, false))]),
        mk_cpp_rec(&tc, "U", true, vec![cf("a", 8, u8_arr)]),
    ]);
    d.records.extend([
        mk_rust_rec(&tr, "Pair", false, vec![rf("lo", 4, 2, r_int(24, false))]),
        mk_rust_rec(&tr, "Ov", false, vec![rf("a", 8, 2, r_int(32, false))]),
        mk_rust_rec(&tr, "PadOv", false, vec![rf("lo", 0, 4, r_int(32, false)), pad]),
        mk_rust_rec(&tr, "U", true, vec![rf("a", 8, 1, r_int(8, false))]),
    ]);
    let diags = check_ffi(&b, &d).report.diagnostics;
    let check_geom = |sub: &str, code, msg, rem| {
        assert_diag(&diags, code, Cat::AggregateGeometry, &format!("record:{sub}"), msg, rem);
    };
    let check_pad = |sub: &str, msg, rem| {
        assert_diag(
            &diags,
            Code::FieldSizeMismatch,
            Cat::Padding,
            &format!("record:{sub}"),
            msg,
            rem,
        );
    };
    check_geom(
        "Pair<->struct.Pair.lo",
        Code::FieldOffsetMismatch,
        "non-byte-aligned C/C++",
        "sub-byte",
    );
    check_geom(
        "Pair<->struct.Pair.lo",
        Code::FieldOffsetMismatch,
        "non-byte-aligned Rust",
        "byte boundary",
    );
    assert_diag(
        &diags,
        Code::UnsupportedType,
        Cat::ScalarAndEnum,
        "record:Pair<->struct.Pair.lo",
        "width 24",
        "fixed-width integer",
    );
    check_geom("Ov<->struct.Ov.a<->a", Code::FieldSizeMismatch, "Rust=2 vs", "field storage");
    check_pad("Ov<->struct.Ov.a", "C/C++ field end offset overflows u64", "array length");
    check_pad(
        "PadOv<->struct.PadOv.pad",
        "padding field end offset overflows u64",
        "padding offset",
    );
    check_pad("U<->struct.U.a", "C/C++ union field end offset overflows u64", "array length");
}

#[test]
fn scalar_enum_pointer_array_and_record_parity_edges() {
    let (mut b, mut d, tc, tr, cfn, rfn) = templates();
    b.records.extend([
        mk_cpp_rec(&tc, "Pair", false, Vec::new()),
        mk_cpp_rec(&tc, "Other", false, Vec::new()),
    ]);
    d.records.push(mk_rust_rec(&tr, "Pair", false, Vec::new()));

    let ref_u8 = CppType::Ref {
        pointee: Box::new(c_int(8, false)),
        is_const: true,
        is_rvalue: false,
        may_alias: false,
    };
    let c = CppFunction {
        params: vec![
            c_param("p0", c_int(32, false), None),
            c_param("p1", c_int(32, false), None),
            c_param("p2", c_int(32, true), None),
            c_param("p3", c_int(32, false), None),
            c_param("p4", c_ptr(c_int(8, false), true), None),
            c_param("p5", ref_u8, None),
            c_param("p6", CppType::Array { elem: Box::new(c_int(8, false)), len: 8 }, None),
            c_param("p7", CppType::Record { id: "struct.Other".into() }, None),
            c_param("p8", CppType::Record { id: "struct.Other".into() }, None),
        ],
        ..cfn
    };
    let r = RustFunction {
        params: vec![
            r_param("p0", r_int(24, false), false),
            r_param("p1", r_int(16, false), false),
            r_param("p2", r_int(32, false), false),
            r_param("p3", RustType::Enum { name: "Mode".into(), bits: 16, signed: true }, false),
            r_param("p4", r_ptr(r_int(8, false), false, false), false),
            r_param("p5", r_ptr(r_int(8, false), false, true), false),
            r_param("p6", RustType::Array { elem: Box::new(r_int(8, false)), len: 4 }, false),
            r_param("p7", RustType::Record { name: "Pair".into() }, false),
            r_param("p8", RustType::Opaque { name: "Handle".into() }, false),
        ],
        ..rfn
    };
    b.functions.push(c);
    d.functions.push(r);
    let diags = check_ffi(&b, &d).report.diagnostics;
    let check_sc = |i, code, msg, rem| {
        let sub = format!("fn:f<->f.param[{i}:p{i}]");
        assert_diag(&diags, code, Cat::ScalarAndEnum, &sub, msg, rem);
    };
    let check_ag = |i, code, msg, rem| {
        let sub = format!("fn:f<->f.param[{i}:p{i}]");
        assert_diag(&diags, code, Cat::AggregateGeometry, &sub, msg, rem);
    };
    check_sc(0, Code::UnsupportedType, "Rust integer width 24", "fixed-width Rust");
    check_sc(1, Code::IntWidthMismatch, "Rust 16-bit vs C/C++ 32-bit", "matching fixed-width");
    check_sc(
        2,
        Code::IntSignednessMismatch,
        "signed=false vs C/C++ signed=true",
        "match signedness",
    );
    check_sc(3, Code::EnumWidthMismatch, "enum `Mode` width mismatch", "set `#[repr(...)]`");
    check_sc(
        3,
        Code::EnumSignednessMismatch,
        "enum `Mode` signedness mismatch",
        "match signedness",
    );
    check_sc(
        4,
        Code::PointerMutOrNullMismatch,
        "`*mut` pointer bound to C/C++ `const`",
        "`*const T`",
    );
    check_sc(5, Code::PointerMutOrNullMismatch, "bound to C++ `const&`", "as `is_const: true`");
    check_ag(6, Code::ArrayLenMismatch, "Rust [4] vs C/C++ [8]", "array element counts");
    check_ag(7, Code::FieldTypeMismatch, "maps to `struct.Pair` rather than", "align the record");
    check_ag(8, Code::UnsupportedType, "opaque Rust type `Handle`", "behind pointers");
}

#[test]
fn function_signature_abi_witness_and_inferred_passing_edges() {
    let (mut b, mut d, tc, tr, cfn, rfn) = templates();
    let c = CppFunction {
        params: vec![c_param("x", c_ptr(c_int(8, false), true), Some("_ZN3FooD1Ev"))],
        ..cfn.clone()
    };
    let r = RustFunction {
        params: vec![r_param("x", r_ptr(r_int(8, false), false, false), true)],
        is_variadic: true,
        ..rfn.clone()
    };
    b.functions.push(c);
    d.functions.push(r);
    let diags = check_ffi(&b, &d).report.diagnostics;
    let check_cc = |sub, code, msg, rem| {
        assert_diag(&diags, code, Cat::CallingConvention, sub, msg, rem);
    };
    let check_uw = |code, msg, rem| {
        assert_diag(&diags, code, Cat::UnwindAndObjectModel, "fn:f<->f.param[0:x]", msg, rem);
    };
    check_cc("fn:f<->f", Code::VariadicMismatch, "is_variadic=true", "match `...`");
    check_uw(Code::ConstConsistencyViolation, "declared `const` in the C/C++", "remove `const`");
    check_uw(Code::NonTrivialDtorByValue, "`_ZN3FooD1Ev`", "non-trivial destructors");
    check_cc(
        "fn:f<->f.abi_witness",
        Code::MissingAbiField,
        "length (0) != params length (1)",
        "ABI witness",
    );

    let (mut b, mut d, _, _, _, _) = templates();
    b.records.push(CppRecord { size_bytes: 0, ..mk_cpp_rec(&tc, "Empty", false, Vec::new()) });
    d.records.push(RustRecord { size_bytes: 0, ..mk_rust_rec(&tr, "Empty", false, Vec::new()) });
    let mut c = CppFunction {
        params: vec![
            c_param("p", c_ptr(c_int(8, false), true), None),
            c_param("z", CppType::Record { id: "struct.Empty".into() }, None),
            c_param("w", c_int(32, false), None),
            c_param("b", c_int(8, false), None),
            c_param("o", c_int(32, false), None),
        ],
        ..cfn
    };
    c.abi_witness.param_passing = vec![
        AbiPassing::DirectInt { bits: 64 },
        AbiPassing::DirectInt { bits: 8 },
        AbiPassing::DirectInt { bits: 64 },
        AbiPassing::ExtendInt { bits: 1, sign_ext: false },
        AbiPassing::Ignore,
    ];
    let r = RustFunction {
        params: vec![
            r_param("p", r_ptr(r_int(8, false), true, false), false),
            r_param("z", RustType::Record { name: "Empty".into() }, false),
            r_param("w", r_int(32, false), false),
            r_param("b", r_int(8, false), false),
            r_param("o", r_int(32, false), false),
        ],
        ..rfn
    };
    b.functions.push(c);
    d.functions.push(r);
    let diags = check_ffi(&b, &d).report.diagnostics;
    let check_pass = |idx, code, msg, rem| {
        let sub = format!("fn:f<->f.param_passing[{idx}]");
        assert_diag(&diags, code, Cat::CallingConvention, &sub, msg, rem);
    };
    check_pass(0, Code::AbiPassingMismatch, "expects `direct_ptr`", "pointer vs by-value");
    check_pass(1, Code::AbiPassingMismatch, "expects `ignore`", "zero-sized structs");
    check_pass(
        2,
        Code::AbiPassingMismatch,
        "Rust 32-bit vs C/C++ direct_int(64)",
        "integer widths",
    );
    check_pass(3, Code::BoolU8Conflation, "extend_int(bits=1, sign_ext=false)", "integer / bool");
    check_pass(4, Code::AbiPassingMismatch, "cannot match C/C++ passing `Ignore`", "ABI passing");
}
