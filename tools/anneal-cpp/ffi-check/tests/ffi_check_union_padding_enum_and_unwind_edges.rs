// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_ffi_check` covering union padding validation,
//! `extern "C"` unwind closure, target policy, enums, `mutable`, and opaques.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi,
    cpp_bundle::{
        AbiPassing, CppAbiWitness, CppBase, CppBundle, CppEnum, CppField, CppFunction,
        CppLangPolicy, CppMethodKind, CppParam, CppRecord, CppType,
    },
    report::{Diagnostic, DiagnosticCode as D, PaddingKind, PaddingResolution},
    rust_desc::{
        ByteRange, RustAbi, RustAbiWitness, RustEnum, RustFfiDescriptor, RustField, RustFunction,
        RustParam, RustRecord, RustType,
    },
};

fn base_pair(is_cplusplus: bool) -> (CppBundle, RustFfiDescriptor) {
    let b = CppBundle {
        tu_main_file: "ffi.cc".to_owned(),
        target_triple: "x86_64-unknown-linux-gnu".to_owned(),
        lang_policy: CppLangPolicy {
            is_cplusplus,
            lang_standard: if is_cplusplus { "c++20" } else { "c11" }.to_owned(),
            pointer_width_bits: 64,
            char_is_signed: true,
            strict_aliasing: true,
            signed_overflow: "iso_ub".to_owned(),
            exceptions_enabled: false,
            fast_math: false,
            little_endian: Some(true),
        },
        records: Vec::new(),
        enums: Vec::new(),
        functions: Vec::new(),
    };
    let r = RustFfiDescriptor {
        target_triple: Some("x86_64-unknown-linux-gnu".to_owned()),
        pointer_width_bits: Some(64),
        c_char_is_signed: Some(true),
        c_long_bits: Some(64),
        records: Vec::new(),
        enums: Vec::new(),
        functions: Vec::new(),
    };
    (b, r)
}

fn cpp_rec(id: &str, is_union: bool, sz: u64, hm: Option<bool>, f: Vec<CppField>) -> CppRecord {
    CppRecord {
        id: id.into(),
        name: id.into(),
        is_union,
        size_bytes: sz,
        align_bytes: 4,
        is_packed: false,
        fields: f,
        is_cxx_record: true,
        is_polymorphic: false,
        is_trivially_copyable: true,
        has_non_trivial_dtor: false,
        dtor_symbol: None,
        has_mutable: hm,
        bases: Vec::new(),
    }
}

fn cfld(name: &str, offset_bits: u64, ty: CppType) -> CppField {
    CppField { name: name.into(), offset_bits, bit_width: None, ty, is_const: Some(false) }
}

fn rust_union(name: &str, size: u64, fields: Vec<RustField>, unread: Vec<ByteRange>) -> RustRecord {
    RustRecord {
        rust_name: name.into(),
        cpp_record: name.into(),
        repr: "C".into(),
        is_packed: Some(false),
        is_union: Some(true),
        size_bytes: size,
        align_bytes: 4,
        fields,
        unread_padding_ranges: unread,
    }
}

fn rfld(name: &str, ty: RustType, is_padding: bool) -> RustField {
    let sz = if let RustType::Array { len, .. } = &ty { *len } else { 4 };
    RustField { name: name.into(), offset_bits: 0, size_bytes: Some(sz), ty: Some(ty), is_padding }
}

fn cpp_fn(sym: &str, is_def: bool, has_body: bool, opaque: bool, callees: &[&str]) -> CppFunction {
    CppFunction {
        symbol: sym.to_owned(),
        unmangled_name: sym.to_owned(),
        is_extern_c: true,
        is_definition: is_def,
        is_variadic: false,
        return_ty: CppType::Void,
        params: Vec::new(),
        abi_witness: CppAbiWitness {
            cc: "c".to_owned(),
            return_passing: Some(AbiPassing::Ignore),
            param_passing: Vec::new(),
        },
        method_kind: CppMethodKind::Free,
        is_virtual: false,
        has_body_stmt: has_body,
        direct_callees: callees.iter().map(|s| (*s).to_owned()).collect(),
        has_opaque_call: opaque,
    }
}

fn rust_fn(sym: &str, abi: RustAbi) -> RustFunction {
    RustFunction {
        rust_name: sym.to_owned(),
        cpp_symbol: sym.to_owned(),
        abi,
        is_variadic: false,
        return_ty: RustType::Void,
        params: Vec::new(),
        abi_witness: Some(RustAbiWitness {
            return_passing: AbiPassing::Ignore,
            param_passing: Vec::new(),
        }),
    }
}

fn chk(b: &CppBundle, r: &RustFfiDescriptor, expected: &[(D, &str)]) -> Vec<Diagnostic> {
    let diags = check_ffi(b, r).report.diagnostics;
    for (code, needle) in expected {
        assert!(
            diags.iter().any(|d| d.code == *code && d.message.contains(needle)),
            "expected {code:?} with {needle:?}, got: {diags:#?}"
        );
    }
    diags
}

#[test]
fn union_padding_rejects_invalid_fields_ranges_and_exposed_tail_bytes() {
    let i32_c = CppType::Int { bits: 32, signed: true, is_char_like: false };
    let u8_c = CppType::Int { bits: 8, signed: false, is_char_like: true };
    let u8x2_c = CppType::Array { elem: Box::new(u8_c.clone()), len: 2 };
    let u8x2_r =
        RustType::Array { elem: Box::new(RustType::Int { bits: 8, signed: false }), len: 2 };
    let i32_r = RustType::Int { bits: 32, signed: true };
    let u32_r = RustType::Int { bits: 32, signed: false };

    // Union with `[0..4)` active bytes and `[4..8)` declared unread tail
    // padding passes and records `DeclaredUnread`.
    let (mut b, mut r) = base_pair(false);
    let u_flds = vec![cfld("a", 0, i32_c), cfld("b", 0, u8x2_c)];
    b.records = vec![cpp_rec("CleanU", true, 8, Some(false), u_flds)];
    let rf = vec![rfld("a", i32_r.clone(), false), rfld("b", u8x2_r, false)];
    r.records = vec![rust_union("CleanU", 8, rf, vec![ByteRange { start_byte: 4, end_byte: 8 }])];
    let clean = check_ffi(&b, &r);
    assert!(clean.report.ok, "{:#?}", clean.report.diagnostics);
    assert_eq!(clean.report.padding_regions.len(), 1);
    assert_eq!(clean.report.padding_regions[0].kind, PaddingKind::Tail);
    assert_eq!(clean.report.padding_regions[0].resolution, PaddingResolution::DeclaredUnread);

    // Omitting `unread_padding_ranges` exposes union tail padding `[4..8)`.
    r.records[0].unread_padding_ranges.clear();
    let exposed = check_ffi(&b, &r);
    assert!(!exposed.report.ok);
    assert_eq!(exposed.report.padding_regions[0].resolution, PaddingResolution::Exposed);
    chk(&b, &r, &[(D::TailPaddingExposed, "tail padding bytes [4..8) (4 bytes)")]);

    // Reject `is_padding: true`, OOB `unread_padding_ranges`, and overlap.
    let pad = rfld("pad", RustType::MaybeUninitBytes { len: 4 }, true);
    let bad_rng =
        vec![ByteRange { start_byte: 4, end_byte: 4 }, ByteRange { start_byte: 2, end_byte: 8 }];
    r.records = vec![rust_union("CleanU", 8, vec![rfld("a", i32_r, false), pad], bad_rng)];
    let e = &[
        (D::PaddingOverlapsValue, "cannot declare `is_padding: true` field `pad`"),
        (D::PaddingOverlapsValue, "[4..4) is out of bounds for union size 8"),
        (D::PaddingOverlapsValue, "[2..8) overlaps C/C++ union value byte 2"),
    ];
    chk(&b, &r, e);

    // Reject unsupported union field type, field overflow, and size overrun.
    let unsup = CppType::Unsupported { desc: "_Atomic(int)".to_owned() };
    let u64_c = CppType::Int { bits: 64, signed: false, is_char_like: false };
    let ovf_arr = CppType::Array { elem: Box::new(u8_c), len: u64::MAX };
    b.records = vec![
        cpp_rec("BadTyU", true, 4, Some(false), vec![cfld("u", 0, unsup)]),
        cpp_rec("OobU", true, 4, Some(false), vec![cfld("wide", 0, u64_c)]),
        cpp_rec("OvfU", true, 4, Some(false), vec![cfld("huge", 16, ovf_arr)]),
    ];
    r.records = vec![
        rust_union("BadTyU", 4, vec![rfld("u", u32_r.clone(), false)], vec![]),
        rust_union("OobU", 4, vec![rfld("wide", u32_r.clone(), false)], vec![]),
        rust_union("OvfU", 4, vec![rfld("huge", u32_r, false)], vec![]),
    ];
    let e2 = &[
        (D::UnsupportedType, "byte size of C/C++ union field `u`"),
        (D::FieldSizeMismatch, "byte range [0..8) exceeds union size_bytes (4)"),
        (D::FieldSizeMismatch, "C/C++ union field end offset overflows u64"),
    ];
    chk(&b, &r, e2);
}

#[test]
fn extern_c_unwind_closure_audits_bodies_opaques_callees_and_cycles() {
    // Clean cyclic recursion terminates and passes `extern "C"`.
    let (mut b, mut r) = base_pair(true);
    b.functions = vec![
        cpp_fn("cyc_a", true, true, false, &["cyc_b"]),
        cpp_fn("cyc_b", true, true, false, &["cyc_a"]),
    ];
    r.functions = vec![rust_fn("cyc_a", RustAbi::C)];
    let cyc = check_ffi(&b, &r);
    assert!(cyc.report.ok, "{:#?}", cyc.report.diagnostics);

    // Transitive `body_stmt`, opaque call, decl-only, missing, ambiguous.
    b.functions = vec![
        cpp_fn("e_no_body", true, false, false, &[]),
        cpp_fn("e_opaque", true, true, false, &["h_opaque"]),
        cpp_fn("h_opaque", true, true, true, &[]),
        cpp_fn("e_decl", true, true, false, &["h_decl_only"]),
        cpp_fn("h_decl_only", false, false, false, &[]),
        cpp_fn("e_missing", true, true, false, &["no_such_fn"]),
        cpp_fn("e_ambig", true, true, false, &["dup_fn"]),
        cpp_fn("dup_fn", true, true, false, &[]),
        cpp_fn("dup_fn", true, true, false, &[]),
    ];
    r.functions = ["e_no_body", "e_opaque", "e_decl", "e_missing", "e_ambig"]
        .map(|s| rust_fn(s, RustAbi::C))
        .into();
    let e = &[
        (D::UnwindAbiMismatch, "omits `body_stmt`"),
        (D::UnwindAbiMismatch, "indirect, virtual, or unmodeled call/statement"),
        (D::UnwindAbiMismatch, "declaration-only callee `h_decl_only`"),
        (D::UnwindAbiMismatch, "unresolved or ambiguous callee `no_such_fn`"),
        (D::UnwindAbiMismatch, "unresolved or ambiguous callee `dup_fn`"),
    ];
    chk(&b, &r, e);

    // `extern "C-unwind"` bypasses the transitive closure restriction.
    r.functions =
        ["e_no_body", "e_opaque", "e_missing"].map(|s| rust_fn(s, RustAbi::CUnwind)).into();
    let uw = check_ffi(&b, &r);
    assert!(uw.report.ok, "{:#?}", uw.report.diagnostics);
}

#[test]
fn target_policy_rejects_unattested_unsupported_and_mismatched_widths() {
    let (mut b_bad, mut r_bad) = base_pair(false);
    let mut r_un = r_bad.clone();
    r_un.target_triple = None;
    r_un.pointer_width_bits = None;
    r_un.c_char_is_signed = None;
    r_un.c_long_bits = None;
    let e = &[
        (D::MissingAbiField, "Rust target_triple is unattested"),
        (D::MissingAbiField, "Rust pointer_width_bits is unattested"),
        (D::MissingAbiField, "Rust c_char_is_signed is unattested"),
    ];
    chk(&b_bad, &r_un, e);

    b_bad.lang_policy.pointer_width_bits = 24;
    r_bad.pointer_width_bits = Some(24);
    r_bad.c_char_is_signed = Some(false);
    r_bad.c_long_bits = Some(16);
    let e = &[
        (D::PointerWidthMismatch, "C/C++ pointer_width_bits (24) is unsupported"),
        (D::PointerWidthMismatch, "Rust pointer_width_bits (24) is unsupported"),
        (D::CCharSignednessMismatch, "char_is_signed (true) != Rust c_char_is_signed (false)"),
        (D::CLongWidthMismatch, "Rust c_long_bits (16) is unsupported"),
    ];
    chk(&b_bad, &r_bad, e);

    b_bad.lang_policy.pointer_width_bits = 32;
    r_bad.pointer_width_bits = Some(64);
    r_bad.c_long_bits = Some(32);
    let e = &[
        (D::PointerWidthMismatch, "C/C++ pointer_width_bits (32) disagrees with target triple"),
        (D::PointerWidthMismatch, "C/C++ pointer_width_bits (32) != Rust"),
        (D::CLongWidthMismatch, "c_long_bits (32) != C/C++ target data-model"),
    ];
    chk(&b_bad, &r_bad, e);

    b_bad.target_triple = "i686-unknown-linux-gnu".into();
    r_bad.pointer_width_bits = Some(32);
    let e = &[
        (D::TargetTripleMismatch, "`i686-unknown-linux-gnu` != Rust target_triple"),
        (D::PointerWidthMismatch, "Rust pointer_width_bits (32) disagrees with target triple"),
    ];
    chk(&b_bad, &r_bad, e);
}

#[test]
fn enum_parity_const_ref_mutable_opaque_handle_and_by_value_recursion() {
    let (mut b, mut r) = base_pair(true);
    let ce = |n: &str, bits, signed| CppEnum { name: n.into(), bits, signed };
    let re = |rn: &str, cn: &str, bits, s, cb, cs| RustEnum {
        rust_name: rn.into(),
        cpp_name: cn.into(),
        repr_bits: bits,
        repr_signed: s,
        cpp_bits: cb,
        cpp_signed: cs,
    };
    b.enums =
        vec![ce("E24", 24, true), ce("DupE", 32, true), ce("DupE", 32, true), ce("OkE", 32, true)];
    r.enums = vec![
        re("Miss", "NoE", 32, true, Some(32), Some(true)),
        re("Dup", "DupE", 32, true, None, None),
        re("BadRepr", "E24", 24, true, None, None),
        re("BadClaim", "enum OkE", 32, false, Some(16), Some(false)),
    ];

    let mut outer_mut = cpp_rec("OuterMut", false, 4, Some(false), vec![]);
    outer_mut.bases =
        vec![CppBase { record_id: "MutBase".into(), is_virtual: false, offset_bytes: None }];
    let c_rec = |id: &str| CppType::Record { id: id.into() };
    let carr = |id: &str, len| CppType::Array { elem: Box::new(c_rec(id)), len };
    let cyc =
        cpp_rec("CycRec", false, 8, Some(false), vec![cfld("self_arr", 0, carr("CycRec", 1))]);
    let dup_r = cpp_rec("DupRec", false, 4, Some(false), vec![]);
    b.records = vec![
        cpp_rec("MutBase", false, 4, Some(true), vec![]),
        outer_mut,
        cpp_rec("UnattRec", false, 4, None, vec![]),
        cyc,
        dup_r.clone(),
        dup_r,
    ];

    let cptr_or_ref = |pt: CppType, is_ref: bool, is_const: bool| {
        let pointee = Box::new(pt);
        if is_ref {
            CppType::Ref { pointee, is_const, is_rvalue: false, may_alias: false }
        } else {
            CppType::Ptr { pointee, is_const, is_restrict: false, may_alias: false }
        }
    };
    let rptr = |pt, c, nn| RustType::Ptr { pointee: Box::new(pt), is_const: c, non_null: nn };
    let r_rec = |n: &str| RustType::Record { name: n.into() };
    let rarr = |n: &str| RustType::Array { elem: Box::new(r_rec(n)), len: 2 };
    let opq = RustType::Opaque { name: "Opq".into() };
    let i32_c = CppType::Int { bits: 32, signed: true, is_char_like: false };
    let unsup_v = CppType::Unsupported { desc: "volatile int".into() };

    let specs = vec![
        ("o", cptr_or_ref(c_rec("OuterMut"), true, true), rptr(r_rec("OuterMut"), true, true)),
        ("u", cptr_or_ref(c_rec("UnattRec"), true, true), rptr(r_rec("UnattRec"), true, true)),
        ("c", cptr_or_ref(c_rec("CycRec"), true, true), rptr(opq.clone(), true, true)),
        ("pv", cptr_or_ref(CppType::Void, false, false), rptr(opq.clone(), false, false)),
        ("pu", cptr_or_ref(unsup_v, false, false), rptr(opq.clone(), false, false)),
        ("pi", cptr_or_ref(i32_c.clone(), false, false), rptr(opq.clone(), false, false)),
        ("ri", cptr_or_ref(i32_c, true, false), rptr(opq, false, true)),
        ("ad", carr("DupRec", 2), rarr("DupRec")),
        ("am", carr("NoRec", 2), rarr("NoRec")),
    ];
    let mut f_mut = cpp_fn("f_mut", true, true, false, &[]);
    let mut rf_mut = rust_fn("f_mut", RustAbi::C);
    for (n, ct, rt) in specs {
        f_mut.params.push(CppParam { name: n.into(), ty: ct, is_this: false, dtor_symbol: None });
        rf_mut.params.push(RustParam { name: n.into(), ty: rt });
    }
    f_mut.abi_witness.param_passing = vec![AbiPassing::DirectPtr; 9];
    rf_mut.abi_witness.as_mut().unwrap().param_passing = vec![AbiPassing::DirectPtr; 9];
    b.functions = vec![f_mut];
    r.functions = vec![rf_mut];

    let exp = &[
        (D::MissingAbiField, "is not attested in `RawCppBundle.enums`"),
        (D::AmbiguousCppRecord, "matches multiple entries in `RawCppBundle.enums`"),
        (D::EnumWidthMismatch, "repr_bits (24) is unsupported"),
        (D::UnsupportedType, "underlying width (24) is unsupported"),
        (D::EnumWidthMismatch, "descriptor claimed cpp_bits (16)"),
        (D::EnumSignednessMismatch, "descriptor claimed cpp_signed (false)"),
        (D::EnumSignednessMismatch, "Rust signed=false vs C/C++ bundle signed=true"),
        (D::PointerMutOrNullMismatch, "record `MutBase` with `mutable` subobject(s)"),
        (D::MissingAbiField, "record `UnattRec` lacks `has_mutable` attestation"),
        (D::UnsupportedType, "cannot bind unsupported C/C++ pointee `volatile int`"),
        (D::FieldTypeMismatch, "(expected a C/C++ record or `void`)"),
        (D::FieldTypeMismatch, "(expected a C/C++ record)"),
        (D::AmbiguousCppRecord, "by-value C/C++ record `DupRec` appears multiple times"),
        (D::MissingCppRecord, "by-value C/C++ record `NoRec` is missing"),
    ];
    let ds = chk(&b, &r, exp);
    assert!(!ds.iter().any(|d| ["[2:c]", "[3:pv]"].iter().any(|s| d.subject.contains(s))));
}
