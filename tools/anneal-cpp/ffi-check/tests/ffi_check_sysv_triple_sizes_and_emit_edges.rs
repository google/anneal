// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_ffi_check` covering the `is_sysv_x86_64`
//! target-triple matrix, inferred `DirectPtr` and `ExtendInt` ABI checks,
//! `resolve_rust_record` ambiguity and prefix lookup, ZST field padding spans,
//! `matched_enums` collection, full-size padding intervals, `print-type-sizes`
//! line/discriminant/padding/lookup edges, and `emit_lean_parity` multi-field
//! list formatting.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi, cross_check_print_type_sizes_with_bundle, emit_lean_parity, parse_cpp_bundle,
    parse_print_type_sizes, parse_rust_descriptor_json,
    print_type_sizes::TypeSizeKind,
    report::{DiagnosticCode, ParseError},
};
use serde_json::json;

type Cb = anneal_ffi_check::CppBundle;
type Json = serde_json::Value;
type Rf = anneal_ffi_check::RustFfiDescriptor;

fn int_t(bits: u64, signed: bool) -> Json {
    json!({"kind": "int", "bits": bits, "signed": signed})
}

fn cpp_rec(id: &str, name: &str, is_union: bool, sz: u64, al: u64, fields: Vec<Json>) -> Json {
    json!({
        "id": id, "name": name, "is_union": is_union,
        "size_bytes": sz, "align_bytes": al, "fields": fields
    })
}

fn rust_rec(rname: &str, cpp: &str, is_union: bool, sz: u64, al: u64, fields: Vec<Json>) -> Json {
    json!({
        "rust_name": rname, "cpp_record": cpp, "repr": "C", "is_union": is_union,
        "size_bytes": sz, "align_bytes": al, "fields": fields
    })
}

fn cpp_fld(name: &str, off_bits: u64, ty: Json) -> Json {
    json!({"name": name, "offset_bits": off_bits, "ty": ty, "is_const": false})
}

fn rust_fld(name: &str, off_bits: u64, sz: u64, ty: Json) -> Json {
    json!({"name": name, "offset_bits": off_bits, "size_bytes": sz, "ty": ty})
}

fn cpp_fn(sym: &str, params: Vec<Json>, passing: Vec<Json>) -> Json {
    let abi = json!({"cc": "c", "return_passing": {"kind": "ignore"}, "param_passing": passing});
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true,
        "is_definition": true, "is_variadic": false, "has_prototype": true,
        "return_ty": {"kind": "void"}, "params": params, "body_stmt": {}, "abi_witness": abi
    })
}

fn rust_fn(sym: &str, params: Vec<Json>) -> Json {
    json!({
        "rust_name": sym, "cpp_symbol": sym, "abi": "C",
        "return_ty": {"kind": "void"}, "params": params
    })
}

fn bundle_for(
    triple: &str,
    pw: u64,
    c_long: u64,
    recs: Vec<Json>,
    enums: Vec<Json>,
    fns: Vec<Json>,
) -> Cb {
    let raw = json!({
        "schema_version": 1, "tu_main_file": "ffi.hpp", "target_triple": triple,
        "lang_policy": {
            "is_cplusplus": false, "lang_standard": "c11", "pointer_width_bits": pw,
            "c_long_bits": c_long, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "ub", "exceptions_enabled": false, "fast_math": false
        },
        "records": recs, "enums": enums, "functions": fns
    });
    parse_cpp_bundle(&raw.to_string()).expect("valid CppBundle")
}

fn rust_for(
    triple: &str,
    pw: u64,
    c_long: u64,
    recs: Vec<Json>,
    enums: Vec<Json>,
    fns: Vec<Json>,
) -> Rf {
    let raw = json!({
        "schema_version": 1, "target_triple": triple, "pointer_width_bits": pw,
        "c_char_is_signed": true, "c_long_bits": c_long,
        "records": recs, "enums": enums, "functions": fns
    });
    parse_rust_descriptor_json(&raw.to_string()).expect("valid RustFfiDescriptor")
}

fn linux_bundle(recs: Vec<Json>, enums: Vec<Json>, fns: Vec<Json>) -> Cb {
    bundle_for("x86_64-unknown-linux-gnu", 64, 64, recs, enums, fns)
}

fn linux_rust(recs: Vec<Json>, enums: Vec<Json>, fns: Vec<Json>) -> Rf {
    rust_for("x86_64-unknown-linux-gnu", 64, 64, recs, enums, fns)
}

#[test]
fn sysv_x86_64_triple_matrix_and_abi_passing_edges() {
    let sysv_triples = [
        "x86_64-unknown-linux-gnu",
        "x86_64-apple-macos",
        "x86_64-unknown-freebsd",
        "x86_64-unknown-netbsd",
        "x86_64-unknown-openbsd",
        "x86_64-unknown-dragonfly",
        "x86_64-unknown-fuchsia",
        "x86_64-linux-android",
        "x86_64-pc-solaris",
        "x86_64-unknown-illumos",
        "x86_64-unknown-none",
    ];
    let c_rec8 = cpp_rec("struct.S8", "S8", false, 8, 8, vec![cpp_fld("v", 0, int_t(64, false))]);
    let r_rec8 = rust_rec("S8", "S8", false, 8, 8, vec![rust_fld("v", 0, 8, int_t(64, false))]);
    let c_p8 = json!({"name": "s", "ty": {"kind": "record", "id": "struct.S8"}});
    let r_p8 = json!({"name": "s", "ty": {"kind": "record", "name": "S8"}});
    let cf8 = cpp_fn("take8", vec![c_p8.clone()], vec![json!({"kind": "direct_int", "bits": 64})]);
    let rf8 = rust_fn("take8", vec![r_p8.clone()]);

    for triple in sysv_triples {
        let cb = bundle_for(triple, 64, 64, vec![c_rec8.clone()], vec![], vec![cf8.clone()]);
        let rb = rust_for(triple, 64, 64, vec![r_rec8.clone()], vec![], vec![rf8.clone()]);
        let out = check_ffi(&cb, &rb);
        assert!(out.report.ok, "SysV triple `{triple}` failed: {:?}", out.report.diagnostics);
        assert!(out.report.padding_regions.is_empty(), "full struct has no tail gap");
    }

    // Contrast `x86_64-unknown-linux-gnu` (`ok == true`) against excluded
    // triples with `pw = 64` so only `is_sysv_x86_64` rejects inferred passing.
    for triple in
        ["x86_64-unknown-uefi", "x86_64-unknown-linux-gnux32", "x86_64-unknown-none-ilp32"]
    {
        let cb = bundle_for(triple, 64, 32, vec![c_rec8.clone()], vec![], vec![cf8.clone()]);
        let rb = rust_for(triple, 64, 32, vec![r_rec8.clone()], vec![], vec![rf8.clone()]);
        let out = check_ffi(&cb, &rb);
        assert!(
            out.report.diagnostics.iter().any(|d| {
                d.code == DiagnosticCode::MissingAbiField
                    && d.message.contains("only implemented for 64-bit System V")
            }),
            "non-SysV triple `{triple}` must fail System V gate: {:?}",
            out.report.diagnostics
        );
    }

    // 4-byte record passed via `direct_ptr` must fail with AbiPassingMismatch.
    let c_rec4 = cpp_rec("struct.S4", "S4", false, 4, 4, vec![cpp_fld("v", 0, int_t(32, false))]);
    let r_rec4 = rust_rec("S4", "S4", false, 4, 4, vec![rust_fld("v", 0, 4, int_t(32, false))]);
    let cf4 = cpp_fn(
        "take4",
        vec![json!({"name": "s", "ty": {"kind": "record", "id": "struct.S4"}})],
        vec![json!({"kind": "direct_ptr"})],
    );
    let rf4 = rust_fn("take4", vec![json!({"name": "s", "ty": {"kind": "record", "name": "S4"}})]);
    let out4 = check_ffi(
        &linux_bundle(vec![c_rec4], vec![], vec![cf4]),
        &linux_rust(vec![r_rec4], vec![], vec![rf4]),
    );
    assert!(
        out4.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::AbiPassingMismatch),
        "4B DirectPtr must emit AbiPassingMismatch: {:?}",
        out4.report.diagnostics
    );

    // `ExtendInt { bits: 1 }` vs `u16` must emit `AbiPassingMismatch` (not
    // `BoolU8Conflation`).
    let c_ext = cpp_fn(
        "ext1",
        vec![json!({"name": "b", "ty": {"kind": "bool"}})],
        vec![json!({"kind": "extend_int", "bits": 1, "sign_ext": false})],
    );
    let r_ext = rust_fn("ext1", vec![json!({"name": "b", "ty": int_t(16, false)})]);
    let out_b = check_ffi(
        &linux_bundle(vec![], vec![], vec![c_ext]),
        &linux_rust(vec![], vec![], vec![r_ext]),
    );
    assert!(
        out_b.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::AbiPassingMismatch),
        "expected AbiPassingMismatch: {:?}",
        out_b.report.diagnostics
    );
    assert!(
        !out_b.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::BoolU8Conflation),
        "u16 must not trigger BoolU8Conflation"
    );
}

#[test]
fn record_lookup_zst_padding_enums_and_complement_edges() {
    // 1. Duplicate `rust_name` must stay unresolved (never fall through to
    // `by_cpp`), while exact `struct.` / `union.` prefixes resolve cleanly.
    let c_dup = cpp_rec("struct.Dup", "Dup", false, 4, 4, vec![cpp_fld("x", 0, int_t(32, true))]);
    let r_dup1 = rust_rec("Dup", "Dup", false, 4, 4, vec![rust_fld("x", 0, 4, int_t(32, true))]);
    let r_dup2 = rust_rec("Dup", "Other", false, 4, 4, vec![rust_fld("x", 0, 4, int_t(32, true))]);
    let cf_dup = cpp_fn(
        "f",
        vec![json!({"name": "d", "ty": {"kind": "record", "id": "struct.Dup"}})],
        vec![json!({"kind": "direct_int", "bits": 32})],
    );
    let rf_dup = rust_fn("f", vec![json!({"name": "d", "ty": {"kind": "record", "name": "Dup"}})]);
    let out_dup = check_ffi(
        &linux_bundle(vec![c_dup], vec![], vec![cf_dup]),
        &linux_rust(vec![r_dup1, r_dup2], vec![], vec![rf_dup]),
    );
    assert!(
        out_dup.report.diagnostics.iter().any(|d| {
            d.code == DiagnosticCode::MissingAbiField && d.message.contains("has no layout entry")
        }),
        "duplicate rust_name must remain unresolved: {:?}",
        out_dup.report.diagnostics
    );

    // Same-kind `struct.` prefix lookup (`target_cpp_id == None`) + same-kind
    // `union.U` match (`is_union == true` on both C and Rust).
    let r_s = rust_rec("RS", "S", false, 4, 4, vec![rust_fld("x", 0, 4, int_t(32, true))]);
    let cf_s = cpp_fn(
        "fs",
        vec![json!({"name": "s", "ty": {"kind": "record", "id": "struct.S"}})],
        vec![json!({"kind": "direct_int", "bits": 32})],
    );
    let rf_s =
        rust_fn("fs", vec![json!({"name": "s", "ty": {"kind": "record", "name": "struct.S"}})]);
    let out_s = check_ffi(
        &linux_bundle(vec![], vec![], vec![cf_s]),
        &linux_rust(vec![r_s], vec![], vec![rf_s]),
    );
    assert!(
        out_s.report.diagnostics.iter().any(|d| {
            d.code == DiagnosticCode::FieldTypeMismatch && d.message.contains("maps to")
        }),
        "struct. prefix fallback must resolve RS: {:?}",
        out_s.report.diagnostics
    );

    let cu = cpp_rec("union.U", "Other", true, 4, 4, vec![cpp_fld("x", 0, int_t(32, true))]);
    let ru = rust_rec("RU", "U", true, 4, 4, vec![rust_fld("x", 0, 4, int_t(32, true))]);
    let cfu = cpp_fn(
        "fu",
        vec![json!({"name": "u", "ty": {"kind": "record", "id": "union.U"}})],
        vec![json!({"kind": "direct_int", "bits": 32})],
    );
    let rfu =
        rust_fn("fu", vec![json!({"name": "u", "ty": {"kind": "record", "name": "union.U"}})]);
    let out_u = check_ffi(
        &linux_bundle(vec![cu], vec![], vec![cfu]),
        &linux_rust(vec![ru], vec![], vec![rfu]),
    );
    assert!(out_u.report.ok, "same-kind union.U must pass: {:?}", out_u.report.diagnostics);

    // 2. Interior ZST (`offset_bits: 32` inside `[0..8)`) does not overlap.
    let cz = cpp_rec("struct.Z", "Z", false, 0, 1, vec![]);
    let rz = rust_rec("Z", "Z", false, 0, 1, vec![]);
    let c_host = cpp_rec(
        "struct.H",
        "H",
        false,
        8,
        8,
        vec![
            cpp_fld("a", 0, int_t(64, false)),
            cpp_fld("z", 32, json!({"kind": "record", "id": "struct.Z"})),
        ],
    );
    let r_host = rust_rec(
        "H",
        "H",
        false,
        8,
        8,
        vec![
            rust_fld("a", 0, 8, int_t(64, false)),
            rust_fld("z", 32, 0, json!({"kind": "record", "name": "Z"})),
        ],
    );
    let out_z = check_ffi(
        &linux_bundle(vec![cz, c_host], vec![], vec![]),
        &linux_rust(vec![rz, r_host], vec![], vec![]),
    );
    assert!(out_z.report.ok, "interior ZST must not overlap: {:?}", out_z.report.diagnostics);

    // 3. Matched C enums are collected into `CheckOutcome::matched_enums`.
    let c_en = json!({"id": "enum.Color", "name": "Color", "bits": 32, "signed": true});
    let c_ety = json!({
        "kind": "int", "bits": 32, "signed": true, "enum_id": "enum.Color", "enum_name": "Color"
    });
    let cf_en = cpp_fn(
        "fe",
        vec![json!({"name": "c", "ty": c_ety})],
        vec![json!({"kind": "direct_int", "bits": 32})],
    );
    let r_ety = json!({"kind": "c_enum", "name": "Color", "bits": 32, "signed": true});
    let r_en = json!({
        "rust_name": "Color", "cpp_name": "enum.Color", "repr_bits": 32,
        "repr_signed": true, "is_transparent_wrapper": true
    });
    let rf_en = rust_fn("fe", vec![json!({"name": "c", "ty": r_ety})]);
    let out_en = check_ffi(
        &linux_bundle(vec![], vec![c_en], vec![cf_en]),
        &linux_rust(vec![], vec![r_en], vec![rf_en]),
    );
    assert!(out_en.report.ok, "enum match failed: {:?}", out_en.report.diagnostics);
    assert_eq!(out_en.matched_enums.len(), 1);
    assert_eq!(out_en.matched_enums[0].cpp.name, "Color");
}

#[test]
fn print_type_sizes_line_no_enum_padding_and_exact_lookup_edges() {
    let err = parse_print_type_sizes(
        "print-type-size type: `A`: 4 bytes, alignment: 4 bytes\nprint-type-size bogus",
    )
    .unwrap_err();
    assert!(matches!(&err, ParseError::TypeSizes(msg) if msg.contains("line 2:")), "got {err:?}");

    // Realistic `rustc` order (`discriminant:`, `variant`, nonzero
    // `padding:`, `field`), plus same-name single-variant Enum via padding.
    let pts = "\
print-type-size type: `E`: 8 bytes, alignment: 4 bytes
print-type-size     discriminant: 1 bytes
print-type-size     variant `V`: 7 bytes
print-type-size         padding: 3 bytes
print-type-size         field `.x`: 4 bytes, offset: 4 bytes
print-type-size type: `SV`: 4 bytes, alignment: 4 bytes
print-type-size     variant `SV`: 4 bytes
print-type-size         field `.z0`: 0 bytes
print-type-size         field `.z1`: 0 bytes
print-type-size         padding: 4 bytes
";
    let recs = parse_print_type_sizes(pts).unwrap();
    assert_eq!(recs.len(), 2);
    assert_eq!(recs[0].kind, TypeSizeKind::Enum);
    assert_eq!(recs[0].discriminant_bytes, Some(1));
    assert_eq!(recs[1].kind, TypeSizeKind::Enum);
    assert_eq!(recs[1].padding.len(), 1);

    let dup_pts = "\
print-type-size type: `a::Dup`: 4 bytes, alignment: 4 bytes
print-type-size     field `.x`: 4 bytes, offset: 0 bytes
print-type-size type: `a::Dup`: 4 bytes, alignment: 4 bytes
print-type-size     field `.x`: 4 bytes, offset: 0 bytes
";
    let dup_ts = parse_print_type_sizes(dup_pts).unwrap();
    let cr = cpp_rec("struct.Dup", "Dup", false, 4, 4, vec![cpp_fld("x", 0, int_t(32, true))]);
    let rr = rust_rec("a::Dup", "Dup", false, 4, 4, vec![rust_fld("x", 0, 4, int_t(32, true))]);
    let (cb, rb) = (linux_bundle(vec![cr], vec![], vec![]), linux_rust(vec![rr], vec![], vec![]));
    let diags = cross_check_print_type_sizes_with_bundle(&rb, &dup_ts, Some(&cb));
    assert!(
        diags.iter().any(|d| {
            d.code == DiagnosticCode::PrintTypeSizesMismatch
                && d.message.contains("ambiguously matches")
        }),
        "duplicate exact print-type-sizes entry must fail as ambiguous: {diags:?}"
    );
}

#[test]
fn lean_emit_multi_field_separator_edges() {
    let u32_t = int_t(32, false);
    let (cf, rf) = (
        vec![cpp_fld("a", 0, u32_t.clone()), cpp_fld("b", 32, u32_t.clone())],
        vec![rust_fld("a", 0, 4, u32_t.clone()), rust_fld("b", 32, 4, u32_t)],
    );
    let cr = cpp_rec("struct.Pair", "Pair", false, 8, 4, cf);
    let rr = rust_rec("Pair", "Pair", false, 8, 4, rf);
    let (cb, rb) = (linux_bundle(vec![cr], vec![], vec![]), linux_rust(vec![rr], vec![], vec![]));
    let out = check_ffi(&cb, &rb);
    assert!(out.report.ok, "pair check failed: {:?}", out.report.diagnostics);
    let lean = emit_lean_parity("Test.Ffi", &out.target_policy.target_triple, &out.matched_records)
        .unwrap();
    assert!(lean.contains("isConst := false },\n      { name := \"b\""), "missing comma:\n{lean}");
    assert!(lean.contains("isConst := false }\n    ] }"), "unexpected trailing comma:\n{lean}");
}
