// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_ffi_check::print_type_sizes` cross-checking,
//! descriptor construction, and `lean_emit` Pass-1 parity generation.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use anneal_ffi_check::{
    cpp_bundle::{CppBundle, CppField, CppLangPolicy, CppRecord, CppType},
    cross_check_print_type_sizes, cross_check_print_type_sizes_with_bundle,
    descriptor_from_print_type_sizes, emit_lean_parity,
    lean_emit::is_valid_lean_namespace,
    print_type_sizes::{TypeSizeField, TypeSizeKind, TypeSizePadding, TypeSizeRecord},
    report::{DiagnosticCode as D, PaddingKind, ParseError},
    rust_desc::{ByteRange, RustEnum, RustFfiDescriptor, RustField, RustRecord, RustType},
    MatchedRecord,
};

fn base_bundle() -> CppBundle {
    CppBundle {
        tu_main_file: "ffi.cc".into(),
        target_triple: "x86_64-unknown-linux-gnu".into(),
        lang_policy: CppLangPolicy {
            is_cplusplus: false,
            lang_standard: "c11".into(),
            pointer_width_bits: 64,
            char_is_signed: true,
            strict_aliasing: true,
            signed_overflow: "iso_ub".into(),
            exceptions_enabled: false,
            fast_math: false,
            little_endian: Some(true),
        },
        records: Vec::new(),
        enums: Vec::new(),
        functions: Vec::new(),
    }
}

fn empty_desc() -> RustFfiDescriptor {
    RustFfiDescriptor {
        target_triple: Some("x86_64-unknown-linux-gnu".into()),
        pointer_width_bits: Some(64),
        c_char_is_signed: Some(true),
        c_long_bits: Some(64),
        records: Vec::new(),
        enums: Vec::new(),
        functions: Vec::new(),
    }
}

fn tsf(name: &str, off: u64, sz: u64) -> TypeSizeField {
    TypeSizeField {
        name: name.into(),
        offset_bytes: off,
        size_bytes: sz,
        align_bytes: Some(1),
        explicit_offset: Some(off),
    }
}

fn tsr(n: &str, k: TypeSizeKind, sz: u64, al: u64, f: Vec<TypeSizeField>) -> TypeSizeRecord {
    TypeSizeRecord {
        name: n.into(),
        kind: k,
        size_bytes: sz,
        align_bytes: al,
        discriminant_bytes: None,
        fields: f,
        padding: Vec::new(),
    }
}

fn rr(n: &str, u: Option<bool>, sz: u64, al: u64, f: Vec<RustField>) -> RustRecord {
    RustRecord {
        rust_name: n.into(),
        cpp_record: n.into(),
        repr: "C".into(),
        is_packed: Some(false),
        is_union: u,
        size_bytes: sz,
        align_bytes: al,
        fields: f,
        unread_padding_ranges: Vec::new(),
    }
}

fn rf(n: &str, off_bits: u64, sz: Option<u64>, ty: Option<RustType>, is_pad: bool) -> RustField {
    RustField { name: n.into(), offset_bits: off_bits, size_bytes: sz, ty, is_padding: is_pad }
}

fn crec(id: &str, is_union: bool, sz: u64, al: u64, fields: Vec<CppField>) -> CppRecord {
    CppRecord {
        id: id.into(),
        name: id.into(),
        is_union,
        size_bytes: sz,
        align_bytes: al,
        is_packed: false,
        fields,
        is_cxx_record: false,
        is_polymorphic: false,
        is_trivially_copyable: true,
        has_non_trivial_dtor: false,
        dtor_symbol: None,
        has_mutable: Some(false),
        bases: Vec::new(),
    }
}

fn cf(n: &str, off_bits: u64, ty: CppType, is_const: Option<bool>) -> CppField {
    CppField { name: n.into(), offset_bits: off_bits, bit_width: None, ty, is_const }
}

fn chk(desc: &RustFfiDescriptor, ts: &[TypeSizeRecord], b: Option<&CppBundle>, exp: &[(D, &str)]) {
    let diags = cross_check_print_type_sizes_with_bundle(desc, ts, b);
    for (code, needle) in exp {
        assert!(
            diags.iter().any(|d| d.code == *code && d.message.contains(needle)),
            "missing {code:?} {needle:?} in {diags:#?}"
        );
    }
}

#[test]
fn cross_check_record_matching_sizes_kinds_padding_and_unread_ranges() {
    let mut b = base_bundle();
    b.records = vec![crec("struct.Inner", false, 8, 4, vec![])];
    let mut d = empty_desc();
    d.c_long_bits = None; // Exercise target triple fallback for `c_long`.
    let pad = |k, s, e| TypeSizePadding { kind: k, start_byte: s, end_byte: e };
    let rich_ts_f = vec![
        tsf("tag", 0, 1),
        tsf("c_l", 8, 8),
        tsf("ptr", 16, 8),
        tsf("arr", 24, 16),
        tsf("pad_f", 40, 2),
        tsf("void_f", 42, 0),
        tsf("enum_f", 42, 2),
    ];
    let mut rich_ts = tsr("demo::Rich", TypeSizeKind::Struct, 48, 8, rich_ts_f);
    rich_ts.padding = vec![pad(PaddingKind::Interior, 1, 8), pad(PaddingKind::Tail, 44, 48)];
    let mut ts = vec![
        tsr("demo::Inner", TypeSizeKind::Struct, 8, 4, vec![tsf("x", 0, 8)]),
        tsr("demo::UBox", TypeSizeKind::Union, 4, 4, vec![tsf("u", 0, 4)]),
        tsr("demo::OneV", TypeSizeKind::SingleVariantOrUnion, 4, 4, vec![tsf("v", 0, 4)]),
        rich_ts,
    ];
    let u32_r = RustType::Int { bits: 32, signed: false };
    let pt_cc =
        RustType::Ptr { pointee: Box::new(RustType::CChar), is_const: true, non_null: false };
    let inner_r = Box::new(RustType::Record { name: "struct.Inner".into() });
    let en_r = RustType::Enum { name: "E".into(), bits: 16, signed: false };
    let rich_f = vec![
        rf("tag", 0, None, Some(RustType::Bool), false),
        rf("c_l", 64, None, Some(RustType::CLong), false),
        rf("ptr", 128, None, Some(pt_cc), false),
        rf("arr", 192, None, Some(RustType::Array { elem: inner_r, len: 2 }), false),
        rf("pad_f", 320, Some(2), Some(RustType::MaybeUninitBytes { len: 2 }), true),
        rf("void_f", 336, Some(0), Some(RustType::Void), false),
        rf("enum_f", 336, None, Some(en_r), false),
    ];
    let br = |s, e| ByteRange { start_byte: s, end_byte: e };
    let mut rich_rr = rr("demo::Rich", Some(false), 48, 8, rich_f);
    rich_rr.unread_padding_ranges = vec![br(1, 4), br(4, 8), br(44, 48)];
    d.records = vec![
        rr("demo::Inner", Some(false), 8, 4, vec![rf("x", 0, Some(8), None, false)]),
        rr("demo::UBox", Some(true), 4, 4, vec![rf("u", 0, Some(4), Some(u32_r), false)]),
        rr("demo::OneV", Some(true), 4, 4, vec![rf("v", 0, Some(4), None, false)]),
        rich_rr,
    ];
    d.records[0].cpp_record = "Inner".into();
    let ok = cross_check_print_type_sizes_with_bundle(&d, &ts, Some(&b));
    assert!(ok.is_empty(), "{ok:#?}");

    ts.push(tsr("dup::Dup", TypeSizeKind::Struct, 4, 4, vec![]));
    ts.push(tsr("other::Dup", TypeSizeKind::Struct, 4, 4, vec![]));
    let mut bad = empty_desc();
    let mut rich_gap = rr("demo::Rich", None, 48, 8, vec![]);
    rich_gap.unread_padding_ranges = vec![br(1, 3), br(5, 8)];
    bad.records = vec![
        rr("MissingR", Some(false), 4, 4, vec![]),
        rr("Dup", Some(false), 4, 4, vec![]),
        rr("demo::UBox", Some(false), 8, 8, vec![]),
        rr("demo::Inner", Some(true), 8, 4, vec![]),
        rich_gap,
    ];
    let exp = &[
        (D::PrintTypeSizesMismatch, "record `MissingR` is missing from rustc"),
        (D::PrintTypeSizesMismatch, "record `Dup` ambiguously matches multiple"),
        (D::PrintTypeSizesMismatch, "size_bytes (8) disagrees with rustc print-type-sizes (4)"),
        (D::PrintTypeSizesMismatch, "align_bytes (8) disagrees with rustc print-type-sizes (4)"),
        (D::PrintTypeSizesMismatch, "is_union (Some(false)) disagrees"),
        (D::PrintTypeSizesMismatch, "is_union (Some(true)) disagrees"),
        (D::PrintTypeSizesMismatch, "is_union (None) disagrees"),
        (D::InteriorPaddingExposed, "reports Interior padding [1..8) not covered"),
        (D::TailPaddingExposed, "reports Tail padding [44..48) not covered"),
    ];
    chk(&bad, &ts, None, exp);
}

#[test]
fn cross_check_field_parity_enum_discriminants_and_type_sizes() {
    let ts_en = |n: &str, sz, disc| TypeSizeRecord {
        name: n.into(),
        kind: TypeSizeKind::Enum,
        size_bytes: sz,
        align_bytes: sz,
        discriminant_bytes: disc,
        fields: vec![],
        padding: vec![],
    };
    let rec_f = vec![tsf("a", 0, 4), tsf("dup", 4, 4), tsf("dup", 8, 4), tsf("extra", 12, 4)];
    let ts = vec![
        tsr("demo::Rec", TypeSizeKind::Struct, 16, 4, rec_f),
        tsr("demo::OpaqueWrap", TypeSizeKind::Struct, 4, 4, vec![tsf("me", 0, 4)]),
        tsr("demo::BadSz", TypeSizeKind::Struct, 4, 4, vec![tsf("s", 0, 8)]),
        ts_en("enums::Good", 2, Some(2)),
        ts_en("enums::DupE", 4, Some(4)),
        ts_en("dup2::DupE", 4, Some(4)),
        ts_en("enums::BadDiscr", 4, Some(2)),
    ];
    let mut d = empty_desc();
    let u32_r = RustType::Int { bits: 32, signed: false };
    let u16_r = RustType::Int { bits: 16, signed: false };
    let rec_rf = vec![
        rf("a", 8, Some(4), Some(u16_r), false),
        rf("a", 0, Some(4), Some(u32_r), false),
        rf("dup", 32, Some(4), None, false),
        rf("ghost", 0, None, Some(RustType::Opaque { name: "O".into() }), false),
        rf("f5", 0, Some(4), None, false),
    ];
    let wrap_ty = Some(RustType::Opaque { name: "O".into() });
    d.records = vec![
        rr("demo::Rec", Some(false), 16, 4, rec_rf),
        rr("demo::OpaqueWrap", Some(false), 4, 4, vec![rf("me", 0, None, wrap_ty, false)]),
        rr("demo::BadSz", Some(false), 4, 4, vec![rf("s", 0, Some(4), None, false)]),
    ];
    let re = |n: &str, rb| RustEnum {
        rust_name: n.into(),
        cpp_name: n.into(),
        repr_bits: rb,
        repr_signed: false,
        cpp_bits: None,
        cpp_signed: None,
    };
    d.enums = vec![
        re("enums::Good", 16),
        re("enums::MissE", 32),
        re("DupE", 32),
        re("demo::Rec", 32),
        re("enums::Good", 24),
        re("enums::BadDiscr", 32),
    ];
    let exp = &[
        (D::PrintTypeSizesMismatch, "descriptor field count (5) disagrees"),
        (D::PrintTypeSizesMismatch, "duplicate descriptor field `a`"),
        (D::PrintTypeSizesMismatch, "offset_bits (8) disagrees"),
        (D::PrintTypeSizesMismatch, "size_bytes (4) disagrees with declared field type size (2)"),
        (D::PrintTypeSizesMismatch, "field size (4) disagrees with rustc print-type-sizes (8)"),
        (D::PrintTypeSizesMismatch, "lists multiple fields named `dup`"),
        (D::PrintTypeSizesMismatch, "descriptor field `ghost` is absent from rustc"),
        (D::PrintTypeSizesMismatch, "field `extra` is missing from the Rust"),
        (D::PrintTypeSizesMismatch, "without `size_bytes` or a sized `ty`"),
        (D::PrintTypeSizesMismatch, "enum `enums::MissE` is missing from rustc"),
        (D::PrintTypeSizesMismatch, "enum `DupE` ambiguously matches:"),
        (D::PrintTypeSizesMismatch, "kind Struct (expected Enum)"),
        (D::PrintTypeSizesMismatch, "enum `enums::Good` repr_bits (24) is unsupported"),
        (D::PrintTypeSizesMismatch, "(size=4, discriminant=Some(2))"),
    ];
    chk(&d, &ts, None, exp);
    let mut clean_en = empty_desc();
    clean_en.enums.push(re("enums::Good", 16));
    assert!(cross_check_print_type_sizes(&clean_en, &ts).is_empty());
}

#[test]
fn descriptor_from_print_type_sizes_maps_matching_and_fail_closed() {
    let mut b = base_bundle();
    b.records = vec![
        crec("struct.AutoS", false, 4, 4, vec![]),
        crec("union.MappedU", true, 4, 4, vec![]),
        crec("DupC", false, 4, 4, vec![]),
        crec("DupC", false, 4, 4, vec![]),
    ];
    let ts = vec![
        tsr("m::AutoS<u8>", TypeSizeKind::Struct, 4, 4, vec![tsf("x", 1, 2)]),
        tsr("m::MappedRec", TypeSizeKind::SingleVariantOrUnion, 4, 4, vec![]),
        tsr("m::U", TypeSizeKind::Union, 4, 4, vec![]),
        tsr("m::DupC", TypeSizeKind::Struct, 4, 4, vec![]),
        tsr("m::SkippedE", TypeSizeKind::Enum, 4, 4, vec![]),
    ];
    let mut maps = BTreeMap::from([
        ("m::MappedRec".into(), "union.MappedU".into()),
        ("U".into(), "union.MappedU".into()),
    ]);
    let built = descriptor_from_print_type_sizes(&b, &ts, &maps).expect("maps match");
    assert_eq!(built.records.len(), 3);
    assert_eq!(built.records[0].is_union, Some(false));
    assert_eq!(built.records[0].fields[0].offset_bits, 8);
    assert_eq!(built.records[0].repr, "unattested(print-type-sizes)");
    assert_eq!(built.records[1].is_union, None);
    assert_eq!(built.records[2].is_union, Some(true));

    maps.insert("NoSuch".into(), "struct.AutoS".into());
    let e_map = descriptor_from_print_type_sizes(&b, &ts, &maps).unwrap_err();
    assert!(matches!(e_map, ParseError::TypeSizes(ref m) if m.contains("`NoSuch` did not match")));

    let only_enum = vec![tsr("m::SkippedE", TypeSizeKind::Enum, 4, 4, vec![])];
    let e_zero = descriptor_from_print_type_sizes(&b, &only_enum, &BTreeMap::new()).unwrap_err();
    assert!(matches!(e_zero, ParseError::TypeSizes(ref m) if m.contains("matched zero records")));
}

#[test]
fn emit_lean_parity_sanitization_widths_constness_and_rfl_theorems() {
    for ns in ["", "_r", "Trusted", "IncorrectnessCheck", "IncorrectnessExpected"]
        .into_iter()
        .chain(["SpecPreflight", "TrustedBoundary", "theorem", "Ok.by"])
    {
        assert!(!is_valid_lean_namespace(ns), "accepted `{ns}`");
    }
    assert!(is_valid_lean_namespace("FfiAudit.Sub_1"));

    let i = |bits, signed| CppType::Int { bits, signed, is_char_like: bits == 8 };
    let r_f = |n, ob| rf(n, ob, Some(1), None, false);
    let m_pair = |rn: &str, ci: &str, sz, al: u64, cflds, rflds| MatchedRecord {
        cpp: crec(ci, false, sz, al, cflds),
        rust: rr(rn, Some(false), sz, al, rflds),
    };
    let p_u8 = CppType::Ptr {
        pointee: Box::new(i(8, false)),
        is_const: true,
        is_restrict: false,
        may_alias: true,
    };
    let r_i16 = CppType::Ref {
        pointee: Box::new(i(16, true)),
        is_const: false,
        is_rvalue: false,
        may_alias: false,
    };
    let c_fields = vec![
        cf("v", 0, CppType::Void, Some(true)),
        cf("b", 0, CppType::Bool, Some(false)),
        cf("n", 64, CppType::NullPtrT, Some(true)),
        cf("p", 128, p_u8, Some(false)),
        cf("r", 192, r_i16, Some(true)),
        cf("a", 256, CppType::Array { elem: Box::new(i(32, false)), len: 2 }, Some(false)),
        cf("q", 320, CppType::Record { id: "struct.\"q\\id\"".into() }, Some(true)),
        cf("w64", 384, i(64, true), Some(false)),
        cf("w128", 448, i(128, false), Some(true)),
    ];
    let mut r_fields: Vec<_> =
        c_fields.iter().map(|c| rf(&c.name, c.offset_bits, Some(1), None, false)).collect();
    r_fields.insert(2, rf("pad", 8, Some(7), None, true));
    let matched = vec![
        m_pair("match", "struct.match`/", 80, 16, c_fields, r_fields),
        m_pair("0num", "c`1", 16, 4, vec![cf("x", 0, i(8, true), Some(true))], vec![r_f("x", 0)]),
        m_pair("0num", "c2", 16, 4, vec![], vec![]),
    ];
    let lean = emit_lean_parity("FfiAudit.Sub_1", "x86`/-64", &matched).expect("valid lean parity");
    let rfl20 = format!("exact \u{27E8}{}\u{27E9}", ["rfl"; 20].join(", "));
    for needle in [
        "def cppRecord_rec_match",
        "def cppRecord_rec_0num_2",
        "theorem rec_match_layout_parity :",
        rfl20.as_str(),
        "fieldOffsetBits? cppRecord_rec_match.fields 8 = some 448",
        "CppIntWidth.w8 Signedness.unsigned",
        "CppIntWidth.w16 Signedness.signed",
        "CppIntWidth.w32 Signedness.unsigned",
        "CppIntWidth.w64 Signedness.signed",
        "CppIntWidth.w128 Signedness.unsigned",
        "CppTy.record \"struct.\\\"q\\\\id\\\"\"",
        "x86__-64",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }

    let chk_err = |rn, al, cflds, rflds, needle: &str| {
        let e =
            emit_lean_parity("Ffi", "x86", &[m_pair(rn, "c", 16, al, cflds, rflds)]).unwrap_err();
        assert!(matches!(e, ParseError::Schema(ref s) if s.contains(needle)), "{needle}: {e}");
    };
    let unsup = CppType::Unsupported { desc: "float".into() };
    chk_err("R", 4, vec![cf("x", 0, i(8, true), None)], vec![], "is_const` is absent");
    chk_err("R", 3, vec![], vec![], "alignment 3 is not a positive power");
    chk_err("R", 4, vec![], vec![r_f("f", 3)], "offset_bits (3) is not a multiple of 8");
    chk_err("R", 4, vec![cf("x", 0, i(24, false), Some(true))], vec![], "24-bit int");
    chk_err("R", 4, vec![cf("x", 0, unsup, Some(true))], vec![], "unsupported type `float`");
    chk_err("R\u{202E}", 4, vec![], vec![], "bidi character U+202E");
}
