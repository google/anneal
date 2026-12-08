// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for record alignment/size checks, enum parity and
//! type-tag resolution, cyclic `const T&` mutability guards, padding interval
//! merging, print-type-sizes cross-checks, and Lean emission edges.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi, cross_check_print_type_sizes_with_bundle, emit_lean_parity, parse_cpp_bundle,
    parse_rust_descriptor_json,
    print_type_sizes::{TypeSizeKind, TypeSizeRecord},
    report::{Diagnostic, DiagnosticCode, PaddingKind, PaddingResolution, ParseError},
    CppBundle, MatchedRecord, RustFfiDescriptor,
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

fn cpp_rec(id: &str, size: u64, align: u64, fields: Vec<Value>) -> Value {
    json!({"id": id, "is_union": false, "size_bytes": size, "align_bytes": align, "fields": fields})
}

fn rust_rec(name: &str, cpp: &str, size: u64, align: u64, fields: Vec<Value>) -> Value {
    json!({
        "rust_name": name, "cpp_record": cpp, "repr": "C",
        "size_bytes": size, "align_bytes": align, "fields": fields
    })
}

fn rust_enum(rust_name: &str, cpp_name: &str, bits: u64, signed: bool) -> Value {
    json!({"rust_name": rust_name, "cpp_name": cpp_name, "repr_bits": bits, "repr_signed": signed})
}

fn cpp_enum(id: Option<&str>, name: &str, bits: u64, signed: bool) -> Value {
    let mut val = json!({"name": name, "bits": bits, "signed": signed});
    if let Some(enum_id) = id {
        val["id"] = json!(enum_id);
    }
    val
}

fn cpp_int_field(name: &str, offset_bits: u64, bits: u64) -> Value {
    let ty = json!({"kind": "int", "bits": bits, "signed": false});
    json!({"name": name, "offset_bits": offset_bits, "ty": ty})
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

fn rust_fn(rust_name: &str, cpp_symbol: &str, params: Vec<Value>) -> Value {
    json!({
        "rust_name": rust_name, "cpp_symbol": cpp_symbol, "abi": "C",
        "return_ty": {"kind": "void"}, "params": params
    })
}

fn build_matched_pair(name: &str, align: u64, cpp_fields: Vec<Value>) -> MatchedRecord {
    let bundle = build_bundle(vec![cpp_rec(name, 16, align, cpp_fields)], vec![], vec![]);
    let rust = build_rust(vec![rust_rec(name, name, 16, align, vec![])], vec![], vec![]);
    MatchedRecord {
        cpp: bundle.records.into_iter().next().expect("single cpp record"),
        rust: rust.records.into_iter().next().expect("single rust record"),
    }
}

fn assert_diags(diags: &[Diagnostic], expected: &[(DiagnosticCode, &str)]) {
    for &(code, needle) in expected {
        assert!(
            diags.iter().any(|diag| diag.code == code && diag.message.contains(needle)),
            "expected {code:?} containing {needle:?}; got {diags:#?}"
        );
    }
}

#[test]
fn record_alignment_and_size_multiple_checks() {
    let cpp_specs = [("cpp_align", 5, 3), ("cpp_mult", 5, 4), ("rust_tgt", 8, 4)];
    let bundle = build_bundle(
        cpp_specs.map(|(id, size, align)| cpp_rec(id, size, align, vec![])).to_vec(),
        vec![],
        vec![],
    );
    let rust_specs = [
        ("CppAlign", "cpp_align", 5, 4),
        ("CppMult", "cpp_mult", 8, 4),
        ("RustAlign", "rust_tgt", 8, 3),
        ("RustMult", "rust_tgt", 6, 4),
    ];
    let rust = build_rust(
        rust_specs.map(|(rn, cn, size, align)| rust_rec(rn, cn, size, align, vec![])).to_vec(),
        vec![],
        vec![],
    );
    let outcome = check_ffi(&bundle, &rust);
    assert!(!outcome.report.ok, "expected geometry failures: {:#?}", outcome.report);
    assert_diags(
        &outcome.report.diagnostics,
        &[
            (DiagnosticCode::AlignMismatch, "C/C++ record `cpp_align` align_bytes (3)"),
            (DiagnosticCode::SizeMismatch, "C/C++ record `cpp_mult` size_bytes (5)"),
            (DiagnosticCode::AlignMismatch, "Rust record `RustAlign` align_bytes (3)"),
            (DiagnosticCode::SizeMismatch, "Rust record `RustMult` size_bytes (6)"),
        ],
    );
}

#[test]
fn enum_parity_and_type_tag_resolution_edges() {
    let mut enum_bool = cpp_enum(Some("eb"), "BoolE", 8, false);
    enum_bool["underlying_is_bool"] = json!(true);
    let mut enum_ok = cpp_enum(Some("eo"), "OkE", 32, true);
    let enum_items = [("N", "-1"), ("Z", "0"), ("O", "1")];
    enum_ok["enumerators"] = json!(enum_items.map(|(k, v)| json!({"name": k, "value_str": v})));
    let cpp_tag = |name: &str, enum_id: Option<&str>, enum_name: Option<&str>| {
        let ty = json!({
            "kind": "int", "bits": 32, "signed": false, "enum_id": enum_id, "enum_name": enum_name
        });
        json!({"name": name, "ty": ty})
    };
    let bundle = build_bundle(
        vec![],
        vec![
            enum_bool,
            enum_ok,
            cpp_enum(Some("en"), "NoMemE", 32, false),
            cpp_enum(Some("dup_id"), "First", 32, false),
            cpp_enum(Some("dup_id"), "Second", 32, false),
            cpp_enum(None, "SharedName", 32, false),
            cpp_enum(None, "SharedName", 32, false),
        ],
        vec![cpp_fn(
            "probe",
            vec![
                cpp_tag("p1", Some("dup_id"), None),
                cpp_tag("p2", None, Some("MissingName")),
                cpp_tag("p3", None, Some("SharedName")),
            ],
            vec![json!({"kind": "direct_int", "bits": 32}); 3],
        )],
    );
    let rust_tag = |(name, rname): (&str, &str)| {
        let ty = json!({"kind": "enum", "name": rname, "bits": 32, "signed": false});
        json!({"name": name, "ty": ty})
    };
    let mut no_mem = rust_enum("NoMem", "NoMemE", 32, false);
    no_mem["discriminants"] = json!(["0"]);
    let mut rust_enums: Vec<Value> = [
        ("DupE", "OkE", 32, true),
        ("DupE", "OkE", 32, true),
        ("BadBits", "OkE", 24, true),
        ("AsBool", "BoolE", 8, false),
        ("WidthDrift", "OkE", 16, true),
        ("SignDrift", "OkE", 32, false),
    ]
    .map(|(rname, cname, bits, signed)| rust_enum(rname, cname, bits, signed))
    .to_vec();
    rust_enums.push(no_mem);
    let rust = build_rust(
        vec![],
        rust_enums,
        vec![rust_fn(
            "probe",
            "probe",
            [("p1", "E1"), ("p2", "E2"), ("p3", "E3")].map(rust_tag).to_vec(),
        )],
    );
    let outcome = check_ffi(&bundle, &rust);
    assert!(!outcome.report.ok, "expected enum parity failures: {:#?}", outcome.report);
    assert_diags(
        &outcome.report.diagnostics,
        &[
            (DiagnosticCode::EnumTypeMismatch, "duplicate `rust_ffi.enums`"),
            (DiagnosticCode::EnumWidthMismatch, "is unsupported"),
            (DiagnosticCode::BoolU8Conflation, "`bool` underlying type"),
            (
                DiagnosticCode::EnumWidthMismatch,
                "Rust #[repr] is 16-bit vs C/C++ bundle underlying 32-bit",
            ),
            (DiagnosticCode::EnumSignednessMismatch, "signedness mismatch"),
            (DiagnosticCode::MissingAbiField, "omits `enumerators`"),
            (DiagnosticCode::AmbiguousCppRecord, "enum id `dup_id`"),
            (DiagnosticCode::MissingAbiField, "enum `MissingName`"),
            (DiagnosticCode::AmbiguousCppRecord, "enum `SharedName`"),
        ],
    );
    let mut norm_enum = rust_enum("OkN", "OkE", 32, true);
    norm_enum["discriminants"] = json!(["-1", "+1", "00"]);
    let norm_out = check_ffi(&bundle, &build_rust(vec![], vec![norm_enum], vec![]));
    assert!(norm_out.report.ok, "decimal normalization failed: {:#?}", norm_out.report);
}

#[test]
fn const_ref_cycle_guard_and_padding_interval_merge() {
    let pt = json!({"kind": "record", "id": "A"});
    let ref_ty = json!({"kind": "ref", "pointee": pt, "is_const": true, "is_rvalue": false});
    let cxx_rec = |id: &str, fields: Vec<Value>, base: Option<&str>| {
        let mut val = cpp_rec(id, 4, 4, fields);
        val["has_mutable"] = json!(false);
        if let Some(base_id) = base {
            val["bases"] = json!([{"record_id": base_id, "is_virtual": false, "offset_bytes": 0}]);
        }
        val
    };
    let (u8_cpp, u32_cpp) = (cpp_int_field("a", 0, 8), cpp_int_field("b", 32, 32));
    let b_field = json!({"name": "b", "offset_bits": 0, "ty": {"kind": "record", "id": "B"}});
    let bundle = build_bundle(
        vec![
            cxx_rec("A", vec![b_field], None),
            cxx_rec("B", vec![cpp_int_field("x", 0, 32)], Some("A")),
            cpp_rec("PadOk", 8, 4, vec![u8_cpp.clone(), u32_cpp.clone()]),
            cpp_rec("PadIn", 8, 4, vec![u8_cpp, u32_cpp]),
        ],
        vec![],
        vec![cpp_fn(
            "ok_cyc",
            vec![json!({"name": "a", "ty": ref_ty})],
            vec![json!({"kind": "direct_ptr"})],
        )],
    );
    let opq = json!({"kind": "opaque", "name": "A"});
    let rref_ty = json!({"kind": "ptr", "pointee": opq, "is_const": true, "non_null": true});
    let rust_int = |name: &str, offset_bytes: u64, bits: u64| {
        let ty = json!({"kind": "int", "bits": bits, "signed": false});
        json!({"name": name, "offset_bytes": offset_bytes, "ty": ty})
    };
    let (u8_rust, u32_rust) = (rust_int("a", 0, 8), rust_int("b", 4, 32));
    let pad = |name: &str, offset_bytes: u64, len: u64| {
        let ty = json!({"kind": "maybe_uninit_bytes", "len": len});
        json!({"name": name, "offset_bytes": offset_bytes, "ty": ty})
    };
    let pad_ok = rust_rec(
        "PadOk",
        "PadOk",
        8,
        4,
        vec![u8_rust.clone(), pad("_p0", 1, 3), pad("_p1", 2, 1), u32_rust.clone()],
    );
    let mut pad_in = rust_rec("PadIn", "PadIn", 8, 4, vec![u8_rust, pad("_p", 2, 1), u32_rust]);
    pad_in["unread_padding_ranges"] = json!([{"start_byte": 1, "end_byte": 2}]);
    let rust = build_rust(
        vec![pad_ok, pad_in],
        vec![],
        vec![rust_fn("ok_cyc", "ok_cyc", vec![json!({"name": "p", "ty": rref_ty})])],
    );
    let out = check_ffi(&bundle, &rust);
    assert!(!out.report.ok, "expected interior padding failure: {:#?}", out.report);
    let has_cyc_diag =
        out.report.diagnostics.iter().any(|d| d.subject.starts_with("fn:ok_cyc<->ok_cyc"));
    assert!(!has_cyc_diag, "clean cyclic const& emitted diagnostic: {:#?}", out.report);
    assert_diags(&out.report.diagnostics, &[(DiagnosticCode::InteriorPaddingExposed, "[1..4)")]);
    let merged_ok = out.report.padding_regions.iter().any(|reg| {
        reg.record == "record:PadOk<->PadOk"
            && reg.kind == PaddingKind::Interior
            && reg.start_byte == 1
            && reg.end_byte == 4
            && reg.resolution == PaddingResolution::CoveredByMaybeUninit
    });
    assert!(
        merged_ok,
        "expected merged [1..4) interior padding: {:#?}",
        out.report.padding_regions
    );
}

#[test]
fn print_type_sizes_crosscheck_ambiguity_and_kind_errors() {
    use DiagnosticCode::PrintTypeSizesMismatch as PtsMismatch;
    use TypeSizeKind::{Enum, Struct, Union};
    let ts_records: Vec<TypeSizeRecord> = [
        ("a::Dup", Struct, 4),
        ("b::Dup", Struct, 4),
        ("KindBad", Union, 4),
        ("a::DupE", Enum, 4),
        ("b::DupE", Enum, 4),
        ("EnumKindBad", Struct, 4),
        ("a::DupC", Struct, 4),
        ("b::DupC", Struct, 4),
        ("CEnumKindBad", Enum, 4),
        ("CEnumSizeBad", Struct, 2),
    ]
    .into_iter()
    .map(|(name, kind, size_bytes)| TypeSizeRecord {
        name: name.into(),
        kind,
        size_bytes,
        align_bytes: size_bytes.max(1),
        discriminant_bytes: None,
        fields: vec![],
        padding: vec![],
    })
    .collect();
    let ce_param = |cname: &str| {
        let ty = json!({"kind": "c_enum", "name": cname, "bits": 32, "signed": false});
        json!({"name": cname, "ty": ty})
    };
    let rust = build_rust(
        vec![rust_rec("Dup", "Dup", 4, 4, vec![]), rust_rec("KindBad", "KindBad", 4, 4, vec![])],
        vec![
            rust_enum("DupE", "DupE", 32, false),
            rust_enum("EnumKindBad", "EnumKindBad", 32, false),
        ],
        vec![rust_fn(
            "probe",
            "probe",
            ["DupC", "CEnumKindBad", "CEnumSizeBad"].map(ce_param).to_vec(),
        )],
    );
    let diags = cross_check_print_type_sizes_with_bundle(&rust, &ts_records, None);
    let expected = [
        "ambiguously matches multiple",
        "disagrees with rustc print-type-sizes (Union)",
        "descriptor enum `DupE` ambiguously",
        "enum `EnumKindBad` has rustc",
        "referenced `c_enum` `DupC` ambiguously matches",
        "referenced `c_enum` `CEnumKindBad` has",
        "referenced `c_enum` `CEnumSizeBad` width",
    ]
    .map(|needle| (PtsMismatch, needle));
    assert_diags(&diags, &expected);
}

#[test]
fn lean_emit_validation_types_idents_and_comments() {
    let mut i24 = cpp_int_field("w", 0, 24);
    i24["is_const"] = json!(false);
    let unsup_ty = json!({"kind": "unsupported", "desc": "float"});
    let unsup_field = json!({"name": "u", "offset_bits": 0, "is_const": false, "ty": unsup_ty});
    for (rec, needle) in [
        (build_matched_pair("BadAlign", 3, vec![]), "power of two"),
        (build_matched_pair("Int24", 4, vec![i24]), "24-bit int"),
        (build_matched_pair("Unsup", 4, vec![unsup_field]), "unsupported type"),
    ] {
        let Err(ParseError::Schema(msg)) = emit_lean_parity("Demo.Ffi", "t", &[rec]) else {
            panic!("expected schema error containing {needle:?}");
        };
        assert!(msg.contains(needle), "expected {needle:?} in {msg:?}");
    }
    let ref_ty = json!({
        "kind": "ref", "pointee": {"kind": "int", "bits": 128, "signed": true},
        "is_const": false, "is_rvalue": false
    });
    let arr_ty = json!({"kind": "array", "elem": {"kind": "bool"}, "len": 2});
    let rich_fields = vec![
        json!({"name": "r", "offset_bits": 0, "is_const": false, "ty": ref_ty}),
        json!({"name": "arr", "offset_bits": 64, "is_const": false, "ty": arr_ty}),
    ];
    let pairs =
        ["where", "1bad", "a/b", "a b"].map(|n| build_matched_pair(n, 16, rich_fields.clone()));
    let lean = emit_lean_parity("Demo.Ffi", "x86/64`bad", &pairs).expect("valid lean emission");
    for expected_text in [
        "target `x86_64_bad`",
        "CppTy.ptr (CppTy.int CppIntWidth.w128 Signedness.signed false) false false false",
        "CppTy.array CppTy.bool 2",
        "def cppRecord_rec_where",
        "def cppRecord_rec_1bad",
        "def cppRecord_a_b :",
        "def cppRecord_a_b_2 :",
    ] {
        assert!(lean.contains(expected_text), "missing {expected_text:?} in:\n{lean}");
    }
}
