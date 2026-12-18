// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_ffi_check::check` covering record resolution,
//! struct layout and padding, primitive/pointer parity, and `abi_witness`.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi,
    cpp_bundle::{
        AbiPassing, CppAbiWitness, CppBase, CppBundle, CppField, CppFunction, CppLangPolicy,
        CppMethodKind, CppParam, CppRecord, CppType,
    },
    report::{Diagnostic, DiagnosticCode as D, PaddingKind, PaddingResolution},
    rust_desc::{
        ByteRange, RustAbi, RustAbiWitness, RustFfiDescriptor, RustField, RustFunction, RustParam,
        RustRecord, RustType,
    },
};

fn c_int(bits: u64, signed: bool) -> CppType {
    CppType::Int { bits, signed, is_char_like: false }
}

fn r_int(bits: u64, signed: bool) -> RustType {
    RustType::Int { bits, signed }
}

fn base_pair(is_cplusplus: bool) -> (CppBundle, RustFfiDescriptor) {
    let b = CppBundle {
        tu_main_file: "ffi.cc".into(),
        target_triple: "x86_64-unknown-linux-gnu".into(),
        lang_policy: CppLangPolicy {
            is_cplusplus,
            lang_standard: if is_cplusplus { "c++20" } else { "c11" }.into(),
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
    };
    let r = RustFfiDescriptor {
        target_triple: Some("x86_64-unknown-linux-gnu".into()),
        pointer_width_bits: Some(64),
        c_char_is_signed: Some(true),
        c_long_bits: Some(64),
        records: Vec::new(),
        enums: Vec::new(),
        functions: Vec::new(),
    };
    (b, r)
}

fn cpp_rec(id: &str, sz: u64, al: u64, fields: Vec<CppField>) -> CppRecord {
    CppRecord {
        id: id.into(),
        name: id.strip_prefix("struct.").or_else(|| id.strip_prefix("union.")).unwrap_or(id).into(),
        is_union: false,
        size_bytes: sz,
        align_bytes: al,
        is_packed: false,
        fields,
        is_cxx_record: true,
        is_polymorphic: false,
        is_trivially_copyable: true,
        has_non_trivial_dtor: false,
        dtor_symbol: None,
        has_mutable: Some(false),
        bases: Vec::new(),
    }
}

fn c_fld(name: &str, offset_bits: u64, ty: CppType) -> CppField {
    CppField { name: name.into(), offset_bits, bit_width: None, ty, is_const: Some(false) }
}

fn rust_rec(n: &str, cpp: &str, sz: u64, al: u64, fields: Vec<RustField>) -> RustRecord {
    RustRecord {
        rust_name: n.into(),
        cpp_record: cpp.into(),
        repr: "C".into(),
        is_packed: Some(false),
        is_union: Some(false),
        size_bytes: sz,
        align_bytes: al,
        fields,
        unread_padding_ranges: Vec::new(),
    }
}

fn r_fld(n: &str, off: u64, sz: Option<u64>, ty: Option<RustType>, pad: bool) -> RustField {
    RustField { name: n.into(), offset_bits: off, size_bytes: sz, ty, is_padding: pad }
}

fn push_fn<'a>(
    b: &'a mut CppBundle,
    r: &'a mut RustFfiDescriptor,
    sym: &str,
    params: Vec<(&str, CppType, RustType)>,
) -> (&'a mut CppFunction, &'a mut RustFunction) {
    let pass = AbiPassing::DirectInt { bits: 32 };
    let n = params.len();
    let (mut cp, mut rp) = (Vec::new(), Vec::new());
    for (nm, ct, rt) in params {
        cp.push(CppParam { name: nm.into(), ty: ct, is_this: false, dtor_symbol: None });
        rp.push(RustParam { name: nm.into(), ty: rt });
    }
    b.functions.push(CppFunction {
        symbol: sym.into(),
        unmangled_name: sym.into(),
        is_extern_c: true,
        is_definition: true,
        is_variadic: false,
        return_ty: CppType::Void,
        params: cp,
        abi_witness: CppAbiWitness {
            cc: "c".into(),
            return_passing: Some(AbiPassing::Ignore),
            param_passing: vec![pass.clone(); n],
        },
        method_kind: CppMethodKind::Free,
        is_virtual: false,
        has_body_stmt: true,
        direct_callees: Vec::new(),
        has_opaque_call: false,
    });
    r.functions.push(RustFunction {
        rust_name: sym.into(),
        cpp_symbol: sym.into(),
        abi: RustAbi::C,
        is_variadic: false,
        return_ty: RustType::Void,
        params: rp,
        abi_witness: Some(RustAbiWitness {
            return_passing: AbiPassing::Ignore,
            param_passing: vec![pass; n],
        }),
    });
    (b.functions.last_mut().unwrap(), r.functions.last_mut().unwrap())
}

fn assert_diags(b: &CppBundle, r: &RustFfiDescriptor, expected: &[(D, &str)]) -> Vec<Diagnostic> {
    let ds = check_ffi(b, r).report.diagnostics;
    for (c, m) in expected {
        assert!(ds.iter().any(|d| d.code == *c && d.message.contains(m)), "{c:?} {m:?} in {ds:#?}");
    }
    ds
}

#[test]
fn resolve_record_attrs_field_support_and_by_value_safety_edges() {
    let c_rec = |s: &str| CppType::Record { id: s.into() };
    let c_arr = |e, len| CppType::Array { elem: Box::new(e), len };
    let r_uint = |n, off, bits| r_fld(n, off, Some(bits / 8), Some(r_int(bits, false)), false);
    let (mut b, mut r) = base_pair(true);
    let pt_fields = vec![c_fld("x", 0, c_int(32, false)), c_fld("y", 32, c_int(32, false))];
    b.records = vec![CppRecord { name: "".into(), ..cpp_rec("struct.Pt", 8, 4, pt_fields) }];
    r.records = vec![rust_rec("m::Pt", "Pt", 8, 4, vec![r_uint("x", 0, 32), r_uint("y", 32, 32)])];
    let ok = check_ffi(&b, &r);
    assert!(ok.report.ok && ok.matched_records.len() == 1, "{:#?}", ok.report.diagnostics);

    let c_unit = |id| cpp_rec(id, 4, 4, vec![]);
    let r_unit = |n, c| rust_rec(n, c, 4, 4, vec![]);
    let bad_cf = vec![
        CppField { bit_width: Some(3), ..c_fld("bf", 0, c_int(32, false)) },
        c_fld("sb", 3, CppType::Unsupported { desc: "float".into() }),
        c_fld("iw", 32, c_int(24, true)),
        c_fld("nm", 32, c_arr(c_rec("NoSub"), 1)),
        c_fld("nd", 32, c_rec("DupId")),
        c_fld("nc", 32, c_rec("Cyc")),
    ];
    let mut ba = cpp_rec("BadAttr", 6, 4, vec![c_fld("f", 0, c_int(32, false))]);
    ba.is_polymorphic = true;
    ba.has_non_trivial_dtor = true;
    ba.is_trivially_copyable = false;
    ba.bases = vec![CppBase { record_id: "Cyc".into(), is_virtual: false, offset_bytes: None }];
    let mut bad_r = rust_rec("BadC", "BadC", 7, 6, vec![r_fld("a", 3, Some(2), None, false)]);
    bad_r.repr = "Rust".into();
    bad_r.is_union = None;
    bad_r.is_packed = None;
    let mut attr_r = rust_rec("BadAttr", "BadAttr", 7, 4, vec![r_uint("f", 8, 16)]);
    attr_r.is_union = Some(true);
    attr_r.is_packed = Some(true);
    let cyc = cpp_rec("Cyc", 4, 4, vec![c_fld("self_a", 0, c_arr(c_rec("Cyc"), 1))]);
    b.records = vec![c_unit("DupId"), c_unit("DupId"), c_unit("struct.Amb"), c_unit("union.Amb")];
    b.records.extend([cpp_rec("BadC", 5, 3, bad_cf), ba, cyc]);
    r.records = vec![r_unit("D", "DupId"), r_unit("M", "Ghost"), r_unit("A", "Amb"), bad_r, attr_r];
    let rr_ba = RustType::Record { name: "BadAttr".into() };
    let (fn_c, fn_r) = push_fn(&mut b, &mut r, "by_val", vec![("p", c_rec("BadAttr"), rr_ba)]);
    fn_c.abi_witness.param_passing = vec![AbiPassing::DirectPtr];
    fn_r.abi_witness.as_mut().unwrap().param_passing = vec![AbiPassing::DirectPtr];
    let expected = &[
        (D::AmbiguousCppRecord, "record id `DupId` appears multiple times"),
        (D::MissingCppRecord, "not found in RawCppBundle"),
        (D::AmbiguousCppRecord, "name `Amb` matches multiple records"),
        (D::ReprNotC, "has repr `Rust`; C/C++ aggregate FFI requires `#[repr(C)]`"),
        (D::MissingAbiField, "Rust struct/union kind is unattested"),
        (D::MissingAbiField, "Rust `is_packed` attribute is unattested"),
        (D::SizeMismatch, "size_bytes mismatch: Rust=7 vs C/C++=5"),
        (D::AlignMismatch, "align_bytes mismatch: Rust=6 vs C/C++=3"),
        (D::AlignMismatch, "C/C++ record `BadC` align_bytes (3)"),
        (D::SizeMismatch, "C/C++ record `BadAttr` size_bytes (6)"),
        (D::AlignMismatch, "Rust record `BadC` align_bytes (6)"),
        (D::SizeMismatch, "Rust record `BadAttr` size_bytes (7) is not a multiple"),
        (D::UnionMismatch, "Rust is_union=true vs C/C++ is_union=false"),
        (D::PackedMismatch, "Rust is_packed=true vs C/C++ is_packed=false"),
        (D::BitfieldUnsupported, "bitfield `bf` (3 bits"),
        (D::FieldOffsetMismatch, "non-byte-aligned C/C++ field `sb`"),
        (D::FieldOffsetMismatch, "non-byte-aligned Rust field `a`"),
        (D::UnsupportedType, "field type `float` is unsupported"),
        (D::UnsupportedType, "integer width 24 is unsupported"),
        (D::MissingCppRecord, "nested C/C++ record `NoSub` is missing"),
        (D::AmbiguousCppRecord, "nested C/C++ record `DupId` appears multiple"),
        (D::FieldCountMismatch, "Rust has 1 non-padding fields vs C/C++ 6"),
        (D::FieldOffsetMismatch, "offset_bits mismatch: Rust=8 vs C/C++=0"),
        (D::FieldSizeMismatch, "field size_bytes mismatch: Rust=2 vs C/C++=4"),
        (D::MissingAbiField, "lacks `ty` metadata"),
    ];
    let ds = assert_diags(&b, &r, expected);
    for (c, m) in [
        (D::PolymorphicRecordByValue, "is polymorphic"),
        (D::NonTrivialDtorByValue, "non-trivial destructor"),
        (D::NonTriviallyCopyableByValue, "is not trivially copyable"),
        (D::CxxBasesUnsupported, "has 1 base class(es)"),
    ] {
        let h =
            |s| ds.iter().any(|d| d.code == c && d.message.contains(m) && d.subject.contains(s));
        assert!(h("record:BadAttr<->BadAttr") && h("by_val.param[0:p]"), "{c:?}");
    }
}

#[test]
fn struct_padding_maybe_uninit_validation_and_field_bounds_edges() {
    let c_arr = |e, len| CppType::Array { elem: Box::new(e), len };
    let r_uint = |n, off, bits| r_fld(n, off, Some(bits / 8), Some(r_int(bits, false)), false);
    let pad = |n, o, l| r_fld(n, o, Some(l), Some(RustType::MaybeUninitBytes { len: l }), true);
    let span = |start_byte, end_byte| ByteRange { start_byte, end_byte };
    let (mut b, mut r) = base_pair(false);
    let pair_cf = vec![c_fld("a", 0, c_int(8, false)), c_fld("b", 32, c_int(32, false))];
    b.records = vec![cpp_rec("Cov", 12, 4, pair_cf.clone()), cpp_rec("Decl", 12, 4, pair_cf)];
    let mut decl_r = rust_rec("Decl", "Decl", 12, 4, vec![r_uint("a", 0, 8), r_uint("b", 32, 32)]);
    decl_r.unread_padding_ranges = vec![span(1, 4), span(8, 12)];
    let cov_rf = vec![r_uint("a", 0, 8), pad("p1", 8, 3), r_uint("b", 32, 32), pad("p2", 64, 4)];
    r.records = vec![rust_rec("Cov", "Cov", 12, 4, cov_rf), decl_r];
    let out = check_ffi(&b, &r);
    assert!(out.report.ok, "{:#?}", out.report.diagnostics);
    let p = &out.report.padding_regions;
    assert_eq!((p.len(), p[0].kind, p[1].kind), (4, PaddingKind::Interior, PaddingKind::Tail));
    assert_eq!(p[0].resolution, PaddingResolution::CoveredByMaybeUninit);
    assert_eq!(p[2].resolution, PaddingResolution::DeclaredUnread);

    r.records[1].unread_padding_ranges = vec![span(2, 3), span(4, 6), span(10, 13)];
    r.records[0].fields.extend([
        pad("unaligned_p", 1, 1),
        r_fld("init_p", 8, Some(1), Some(r_int(8, false)), true),
        r_fld("sz_mis_p", 8, Some(2), Some(RustType::MaybeUninitBytes { len: 3 }), true),
        r_fld("ovf_p", 16, None, Some(RustType::MaybeUninitBytes { len: u64::MAX }), true),
        pad("oob_p", 80, 4),
        pad("val_p", 0, 1),
    ]);
    let bad_cf = vec![
        c_fld("unk", 0, CppType::Unsupported { desc: "double".into() }),
        c_fld("ovf", 16, c_arr(c_int(8, false), u64::MAX)),
        c_fld("big", 0, c_arr(c_int(8, false), 12)),
        c_fld("ol0", 0, c_int(32, false)),
        c_fld("ol1", 16, c_int(32, false)),
    ];
    b.records.push(cpp_rec("BadPadC", 8, 4, bad_cf));
    r.records.push(rust_rec("BadPadC", "BadPadC", 8, 4, vec![]));
    let expected = &[
        (D::InteriorPaddingExposed, "interior padding bytes [1..4)"),
        (D::TailPaddingExposed, "tail padding bytes [8..12)"),
        (D::PaddingOverlapsValue, "unread_padding_ranges [4..6) overlaps"),
        (D::PaddingOverlapsValue, "[10..13) is out of bounds"),
        (D::FieldOffsetMismatch, "padding field `unaligned_p` offset_bits (1) is not byte"),
        (D::FieldTypeMismatch, "must have type `maybe_uninit_bytes`"),
        (D::FieldSizeMismatch, "size_bytes (2) != maybe_uninit_bytes len (3)"),
        (D::FieldSizeMismatch, "padding field end offset overflows u64"),
        (D::PaddingOverlapsValue, "`oob_p` [10..14) exceeds C/C++ record size (12)"),
        (D::PaddingOverlapsValue, "padding field `val_p` overlaps C/C++ value byte 0"),
        (D::UnsupportedType, "byte size of C/C++ field `unk` for padding"),
        (D::FieldSizeMismatch, "C/C++ field end offset overflows u64"),
        (D::FieldSizeMismatch, "byte range [0..12) exceeds record size_bytes (8)"),
        (D::FieldOffsetMismatch, "`ol0` [0..4) and `ol1` [2..6) overlap"),
    ];
    assert_diags(&b, &r, expected);
}

#[test]
fn type_parity_bool_char_clong_ints_ptrs_arrays_and_record_maps_to() {
    let c_rec = |s: &str| CppType::Record { id: s.into() };
    let (mut b, mut r) = base_pair(false);
    b.target_triple = "xtensa-unknown-none".into();
    r.target_triple = Some("xtensa-unknown-none".into());
    b.lang_policy.pointer_width_bits = 32;
    r.pointer_width_bits = Some(32);
    r.c_long_bits = None;
    let v = || Box::new(CppType::Void);
    let cp = |c| CppType::Ptr { pointee: v(), is_const: c, is_restrict: false, may_alias: false };
    let rp = |c, nn| RustType::Ptr { pointee: Box::new(RustType::Void), is_const: c, non_null: nn };
    let r_unit = |n, c| rust_rec(n, c, 4, 4, vec![]);
    b.records = vec![cpp_rec("struct.A", 4, 4, vec![]), cpp_rec("struct.B", 4, 4, vec![])];
    r.records = vec![r_unit("RA", "struct.A"), r_unit("RB", "struct.B")];
    let ac = CppType::Array { elem: Box::new(c_int(32, false)), len: 3 };
    let ar = RustType::Array { elem: Box::new(r_int(32, false)), len: 2 };
    let params = vec![
        ("b_i", c_int(8, false), RustType::Bool),
        ("i_b", CppType::Bool, r_int(8, false)),
        ("cc_nc", c_int(8, true), RustType::CChar),
        ("cc_sg", CppType::Int { bits: 8, signed: false, is_char_like: true }, RustType::CChar),
        ("cl_un", c_int(24, true), RustType::CLong),
        ("iw", c_int(48, false), r_int(24, true)),
        ("ew", c_int(24, false), RustType::Enum { name: "E".into(), bits: 24, signed: true }),
        ("pn", cp(false), rp(false, true)),
        ("pm", cp(true), rp(false, false)),
        ("pc", cp(false), rp(true, false)),
        ("ar", ac, ar),
        ("rm", c_rec("struct.A"), RustType::Record { name: "RB".into() }),
    ];
    let (fn_c, fn_r) = push_fn(&mut b, &mut r, "p_fn", params);
    fn_c.abi_witness.param_passing[7..11].fill(AbiPassing::DirectPtr);
    fn_r.abi_witness.as_mut().unwrap().param_passing[7..11].fill(AbiPassing::DirectPtr);
    let expected = &[
        (D::BoolU8Conflation, "Rust `bool` bound to C/C++ 8-bit integer"),
        (D::BoolU8Conflation, "Rust 8-bit integer bound to C/C++ `bool`"),
        (D::FieldTypeMismatch, "Rust `c_char` bound to non-char"),
        (D::CCharSignednessMismatch, "signedness (true) != C/C++ char signedness (false)"),
        (D::MissingAbiField, "cannot determine `c_long` width for target triple"),
        (D::UnsupportedType, "Rust integer width 24 is unsupported"),
        (D::UnsupportedType, "C/C++ integer width 48 is unsupported"),
        (D::IntWidthMismatch, "Rust 24-bit vs C/C++ 48-bit"),
        (D::IntSignednessMismatch, "Rust signed=true vs C/C++ signed=false"),
        (D::UnsupportedType, "Rust enum `E` width 24 is unsupported"),
        (D::PointerMutOrNullMismatch, "Rust non-null pointer (`&T`/`NonNull<T>`"),
        (D::PointerMutOrNullMismatch, "Rust `*mut` pointer bound to C/C++ `const` pointer"),
        (D::PointerMutOrNullMismatch, "Rust `*const` pointer bound to mutable C/C++"),
        (D::ArrayLenMismatch, "Rust [2] vs C/C++ [3]"),
        (D::FieldTypeMismatch, "maps to `struct.B` rather than C/C++ `struct.A`"),
    ];
    assert_diags(&b, &r, expected);
}

#[test]
fn explicit_abi_witness_sret_byval_lossy_and_param_count_edges() {
    let c_rec = |s: &str| CppType::Record { id: s.into() };
    let r_rec = |s: &str| RustType::Record { name: s.into() };
    let (mut b, mut r) = base_pair(false);
    b.records = vec![cpp_rec("struct.Big", 24, 8, vec![])];
    let mut big_r = rust_rec("Big", "struct.Big", 24, 8, vec![]);
    big_r.unread_padding_ranges = vec![ByteRange { start_byte: 0, end_byte: 24 }];
    r.records = vec![big_r];
    let (sret_c, sret_r) = push_fn(&mut b, &mut r, "sret_ok", vec![]);
    sret_c.return_ty = c_rec("struct.Big");
    sret_r.return_ty = r_rec("Big");
    sret_c.abi_witness.return_passing = Some(AbiPassing::Indirect { byval: true });
    sret_r.abi_witness.as_mut().unwrap().return_passing = AbiPassing::Indirect { byval: false };
    let ok = check_ffi(&b, &r);
    assert!(ok.report.ok, "{:#?}", ok.report.diagnostics);

    let ext = |bits, sign_ext| AbiPassing::ExtendInt { bits, sign_ext };
    let u8_arg = |n| (n, c_int(8, false), r_int(8, false));
    let args = vec![u8_arg("x"), u8_arg("y"), ("z", c_rec("struct.Big"), r_rec("Big"))];
    let (f1c, f1r) = push_fn(&mut b, &mut r, "bad_wit", args);
    f1c.abi_witness.return_passing = Some(AbiPassing::Indirect { byval: false });
    f1r.abi_witness.as_mut().unwrap().return_passing = AbiPassing::DirectInt { bits: 8 };
    f1c.abi_witness.param_passing = vec![AbiPassing::DirectOther { desc: "".into() }, ext(8, true)];
    let direct_u8 = AbiPassing::DirectInt { bits: 8 };
    f1r.abi_witness.as_mut().unwrap().param_passing =
        vec![direct_u8, ext(8, false), AbiPassing::Indirect { byval: false }];
    let (unk_c, _) = push_fn(&mut b, &mut r, "unk_ret", vec![]);
    unk_c.abi_witness.return_passing = None;
    let (_, loss_r) = push_fn(&mut b, &mut r, "loss_ret", vec![]);
    loss_r.abi_witness.as_mut().unwrap().return_passing = AbiPassing::Other { desc: "o".into() };
    let expected = &[
        (D::MissingAbiField, "abi_witness.param_passing length (2) != params length (3)"),
        (D::ParamCountMismatch, "Rust abi_witness.param_passing count (3) != C/C++ (2)"),
        (D::AbiPassingMismatch, "return (sret/direct) ABI passing mismatch"),
        (D::AbiPassingMismatch, "param ABI passing uses an unmodeled or lossy class"),
        (D::ExtendSignMismatch, "extend_int sign_ext mismatch on 8-bit"),
        (D::MissingAbiField, "missing `return_passing` (cc=unknown)"),
        (D::AbiPassingMismatch, "return ABI passing uses an unmodeled or lossy class"),
    ];
    assert_diags(&b, &r, expected);
    b.functions[1].abi_witness.param_passing.push(AbiPassing::Indirect { byval: true });
    assert_diags(&b, &r, &[(D::AbiPassingMismatch, "param ABI passing mismatch")]);
}
