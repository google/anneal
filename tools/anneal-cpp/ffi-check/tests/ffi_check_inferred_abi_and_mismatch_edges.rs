// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal-ffi-check` inferred target/ABI passing and
//! diagnostic mismatch paths.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use anneal_ffi_check::{
    check::{check_ffi, inferred_target_c_long_bits, inferred_target_pointer_width_bits},
    cpp_bundle::{
        AbiPassing::{self, DirectInt, DirectOther, DirectPtr, ExtendInt, Ignore, Indirect},
        CppAbiWitness, CppBundle, CppField, CppFunction, CppLangPolicy, CppMethodKind, CppParam,
        CppRecord, CppType,
    },
    report::{DiagnosticCode as DC, ParseError},
    rust_desc::{
        RustAbi, RustAbiWitness, RustFfiDescriptor, RustField, RustFunction, RustParam, RustRecord,
        RustType,
    },
    verify_ffi_inputs,
};

const X64: &str = "x86_64-unknown-linux-gnu";

fn ci(bits: u64, signed: bool) -> CppType {
    CppType::Int { bits, signed, is_char_like: false }
}
fn ri(bits: u64, signed: bool) -> RustType {
    RustType::Int { bits, signed }
}
fn cr(id: &str) -> CppType {
    CppType::Record { id: id.to_owned() }
}
fn rr(name: &str) -> RustType {
    RustType::Record { name: name.to_owned() }
}
fn ca(elem: CppType, len: u64) -> CppType {
    CppType::Array { elem: Box::new(elem), len }
}
fn ra(elem: RustType, len: u64) -> RustType {
    RustType::Array { elem: Box::new(elem), len }
}
fn cf(name: &str, offset_bits: u64, bit_width: Option<u64>, ty: CppType) -> CppField {
    CppField { name: name.to_owned(), offset_bits, bit_width, ty, is_const: Some(false) }
}
fn rf(name: &str, offset_bits: u64, size: u64, ty: RustType) -> RustField {
    let s = Some(size);
    RustField { name: name.to_owned(), offset_bits, size_bytes: s, is_padding: false, ty: Some(ty) }
}
fn rpad(name: &str, offset_bits: u64, len: u64) -> RustField {
    let ty = Some(RustType::MaybeUninitBytes { len });
    RustField { name: name.to_owned(), offset_bits, size_bytes: Some(len), is_padding: true, ty }
}

fn pair(triple: &str, pw: u64, char_signed: bool) -> (CppBundle, RustFfiDescriptor) {
    let b = CppBundle {
        tu_main_file: "ffi.cc".to_owned(),
        target_triple: triple.to_owned(),
        lang_policy: CppLangPolicy {
            is_cplusplus: true,
            lang_standard: "c++20".to_owned(),
            pointer_width_bits: pw,
            char_is_signed: char_signed,
            strict_aliasing: true,
            signed_overflow: "ub".to_owned(),
            exceptions_enabled: false,
            fast_math: false,
            little_endian: Some(true),
        },
        records: vec![],
        enums: vec![],
        functions: vec![],
    };
    let r = RustFfiDescriptor {
        target_triple: Some(triple.to_owned()),
        pointer_width_bits: Some(pw),
        c_char_is_signed: Some(char_signed),
        c_long_bits: None,
        records: vec![],
        enums: vec![],
        functions: vec![],
    };
    (b, r)
}

fn add_rec(
    p: &mut (CppBundle, RustFfiDescriptor),
    name: &str,
    (size, align, packed): (u64, u64, bool),
    cfs: Vec<CppField>,
    rfs: Vec<RustField>,
) {
    p.0.records.push(CppRecord {
        id: format!("struct.{name}"),
        name: name.to_owned(),
        is_union: false,
        size_bytes: size,
        align_bytes: align,
        is_packed: packed,
        fields: cfs,
        is_cxx_record: true,
        is_polymorphic: false,
        is_trivially_copyable: true,
        has_non_trivial_dtor: false,
        dtor_symbol: None,
        has_mutable: Some(false),
        bases: vec![],
    });
    p.1.records.push(RustRecord {
        rust_name: name.to_owned(),
        cpp_record: format!("struct.{name}"),
        repr: "C".to_owned(),
        is_packed: Some(packed),
        is_union: Some(false),
        size_bytes: size,
        align_bytes: align,
        fields: rfs,
        unread_padding_ranges: vec![],
    });
}

fn push_fn(
    p: &mut (CppBundle, RustFfiDescriptor),
    sym: &str,
    ret: (CppType, AbiPassing, RustType),
    ps: Vec<(CppType, AbiPassing, RustType)>,
) {
    let (mut cp, mut rp, mut ap) = (vec![], vec![], vec![]);
    for (i, (ct, pass, rt)) in ps.into_iter().enumerate() {
        let name = format!("p{i}");
        cp.push(CppParam { name: name.clone(), ty: ct, is_this: false, dtor_symbol: None });
        rp.push(RustParam { name, ty: rt });
        ap.push(pass);
    }
    let abi_witness =
        CppAbiWitness { cc: "c".to_owned(), return_passing: Some(ret.1), param_passing: ap };
    p.0.functions.push(CppFunction {
        symbol: sym.to_owned(),
        unmangled_name: sym.to_owned(),
        is_extern_c: true,
        is_definition: true,
        is_variadic: false,
        return_ty: ret.0,
        params: cp,
        abi_witness,
        method_kind: CppMethodKind::Free,
        is_virtual: false,
        has_body_stmt: true,
        direct_callees: vec![],
        has_opaque_call: false,
    });
    p.1.functions.push(RustFunction {
        rust_name: sym.to_owned(),
        cpp_symbol: sym.to_owned(),
        abi: RustAbi::C,
        is_variadic: false,
        return_ty: ret.2,
        params: rp,
        abi_witness: None,
    });
}

fn rec1(p: &mut (CppBundle, RustFfiDescriptor), name: &str, sz: u64, al: u64, pk: bool, bits: u64) {
    let (c, r) = (vec![cf("v", 0, None, ci(bits, false))], vec![rf("v", 0, sz, ri(bits, false))]);
    add_rec(p, name, (sz, al, pk), c, r);
}

fn vret() -> (CppType, AbiPassing, RustType) {
    (CppType::Void, Ignore, RustType::Void)
}

fn chk(p: &(CppBundle, RustFfiDescriptor), expected: &[(DC, &str)]) {
    let out = check_ffi(&p.0, &p.1);
    if expected.is_empty() {
        assert!(out.report.ok, "unexpected diagnostics: {:?}", out.report.diagnostics);
        return;
    }
    assert!(!out.report.ok, "expected failure diagnostics, got ok");
    for &(code, needle) in expected {
        assert!(
            out.report.diagnostics.iter().any(|d| d.code == code && d.message.contains(needle)),
            "expected {code:?} containing `{needle}`, got {:?}",
            out.report.diagnostics
        );
    }
}

#[test]
fn inferred_target_pointer_and_c_long_widths() {
    let (pw, lb) = (inferred_target_pointer_width_bits, inferred_target_c_long_bits);
    for (t, exp_pw, exp_lb) in [
        ("x86_64-unknown-linux-gnux32", Some(32), Some(32)),
        ("aarch64-unknown-linux-gnu_ilp32", Some(32), Some(32)),
        ("x86_64-unknown-none-x32", Some(32), Some(32)),
        ("i386-unknown-freebsd", Some(32), Some(32)),
        ("i586-unknown-linux-gnu", Some(32), Some(32)),
        ("i686-pc-windows-msvc", Some(32), Some(32)),
        ("arm-unknown-linux-gnueabi", Some(32), Some(32)),
        ("armv7-unknown-linux-gnueabihf", Some(32), Some(32)),
        ("wasm32-unknown-unknown", Some(32), Some(32)),
        ("riscv32gc-unknown-linux-gnu", Some(32), Some(32)),
        (X64, Some(64), Some(64)),
        ("aarch64-apple-darwin", Some(64), Some(64)),
        ("riscv64gc-unknown-freebsd", Some(64), Some(64)),
        ("s390x-unknown-linux-gnu", Some(64), Some(64)),
        ("x86_64-pc-windows-msvc", Some(64), Some(32)),
        ("aarch64-pc-windows-gnullvm", Some(64), Some(32)),
        ("x86_64-unknown-uefi", Some(64), Some(32)),
        ("x86_64-unknown-none-elf", Some(64), Some(64)),
        ("x86_64-elf", Some(64), Some(64)),
        ("x86_64-pc-cygwin", Some(64), None),
        ("custom-unknown-elf", None, None),
        ("mips64-unknown-linux-gnuabin32", None, None),
    ] {
        assert_eq!(pw(t), exp_pw, "ptr width for {t}");
        assert_eq!(lb(t), exp_lb, "c_long width for {t}");
    }
}

#[test]
fn inferred_scalar_and_opaque_passing_edges() {
    let vc = Box::new(CppType::Void);
    let pc = CppType::Ptr { pointee: vc, is_const: true, is_restrict: false, may_alias: false };
    let pr = RustType::Ptr { pointee: Box::new(RustType::Void), is_const: true, non_null: false };
    let cc_i8 = CppType::Int { bits: 8, signed: true, is_char_like: true };
    let cc_u8 = CppType::Int { bits: 8, signed: false, is_char_like: true };
    let mut p = pair(X64, 64, true);
    let ok_ps = vec![
        (CppType::Bool, ExtendInt { bits: 1, sign_ext: false }, RustType::Bool),
        (CppType::Bool, ExtendInt { bits: 8, sign_ext: false }, RustType::Bool),
        (pc.clone(), DirectPtr, pr.clone()),
        (cc_i8, ExtendInt { bits: 8, sign_ext: true }, RustType::CChar),
        (ci(64, true), DirectInt { bits: 64 }, RustType::CLong),
        (ci(32, false), DirectInt { bits: 32 }, ri(32, false)),
    ];
    push_fn(&mut p, "ok_scalars", vret(), ok_ps);
    chk(&p, &[]);

    // 32-bit ILP32 c_long / c_ulong sign extension parity.
    let mut p32 = pair("i686-unknown-linux-gnu", 32, true);
    let l32_ps = vec![
        (ci(32, true), ExtendInt { bits: 32, sign_ext: true }, RustType::CLong),
        (ci(32, false), ExtendInt { bits: 32, sign_ext: false }, RustType::CULong),
    ];
    push_fn(&mut p32, "l32", vret(), l32_ps);
    chk(&p32, &[]);

    // Unknown triple mismatches: void, bool, ptr, u8<-i1, c_char, c_long, arr.
    let mut mp = pair("custom-unknown-elf", 64, false);
    let bad_ps = vec![
        (CppType::Bool, ExtendInt { bits: 1, sign_ext: true }, RustType::Bool),
        (CppType::Bool, DirectInt { bits: 8 }, RustType::Bool),
        (pc.clone(), DirectInt { bits: 64 }, pr),
        (ci(8, false), ExtendInt { bits: 1, sign_ext: false }, ri(8, false)),
        (cc_u8, ExtendInt { bits: 8, sign_ext: true }, RustType::CChar),
        (ci(64, false), DirectInt { bits: 64 }, RustType::CULong),
        (ca(ci(32, false), 2), DirectInt { bits: 64 }, ra(ri(32, false), 2)),
        (pc, DirectPtr, RustType::Opaque { name: "H".to_owned() }),
    ];
    let bad_ret = (CppType::Void, DirectInt { bits: 8 }, RustType::Void);
    push_fn(&mut mp, "bad_inferred", bad_ret, bad_ps);
    let exp_bad = &[
        (DC::AbiPassingMismatch, "expects `ignore`"),
        (DC::ExtendSignMismatch, "zero-extended `extend_int`"),
        (DC::AbiPassingMismatch, "Rust `bool` requires"),
        (DC::AbiPassingMismatch, "expects `direct_ptr`"),
        (DC::BoolU8Conflation, "extended integer ABI width mismatch"),
        (DC::ExtendSignMismatch, "Rust signed=false vs C/C++ sign_ext=true"),
        (DC::MissingAbiField, "cannot determine `c_long` width"),
        (DC::MissingAbiField, "cannot infer ABI passing for `Array"),
        (DC::MissingAbiField, "cannot infer ABI passing for `Opaque"),
    ];
    chk(&mp, exp_bad);
}

#[test]
fn inferred_sysv_record_passing_and_unaligned_subobjects() {
    let mut p = pair(X64, 64, true);
    add_rec(&mut p, "Zst", (0, 1, false), vec![], vec![]);
    rec1(&mut p, "Eight", 8, 8, false, 64);
    let (bc, br) = (
        vec![cf("a", 0, None, ci(64, false))],
        vec![rf("a", 0, 8, ri(64, false)), rpad("pad", 64, 16)],
    );
    add_rec(&mut p, "Big", (24, 8, false), bc, br);
    rec1(&mut p, "InnerU", 4, 1, true, 32);
    let (oc, or) = (
        vec![cf("arr", 8, None, ca(cr("struct.InnerU"), 1))],
        vec![rpad("p0", 0, 1), rf("arr", 8, 4, ra(rr("InnerU"), 1)), rpad("p1", 40, 3)],
    );
    add_rec(&mut p, "OuterU", (8, 4, false), oc, or);
    let ok_ps = vec![
        (cr("struct.Zst"), Ignore, rr("Zst")),
        (cr("struct.Eight"), DirectPtr, rr("Eight")),
        (cr("struct.Big"), Indirect { byval: true }, rr("Big")),
        (cr("struct.OuterU"), Indirect { byval: true }, rr("OuterU")),
    ];
    let ok_ret = (cr("struct.Big"), Indirect { byval: false }, rr("Big"));
    push_fn(&mut p, "pass_records_ok", ok_ret, ok_ps);
    chk(&p, &[]);

    // Darwin x86_64 also uses SysV record ABI, while Windows/aarch64 reject it.
    for (t, expect_ok) in [
        ("x86_64-apple-darwin", true),
        ("x86_64-pc-windows-msvc", false),
        ("aarch64-unknown-linux-gnu", false),
    ] {
        let mut tp = pair(t, 64, true);
        rec1(&mut tp, "Eight", 8, 8, false, 64);
        let eps = vec![(cr("struct.Eight"), DirectInt { bits: 64 }, rr("Eight"))];
        push_fn(&mut tp, "t", vret(), eps);
        let exp: &[(DC, &str)] = if expect_ok {
            &[]
        } else {
            &[(DC::MissingAbiField, "only implemented for 64-bit System V")]
        };
        chk(&tp, exp);
    }

    // Unaligned arrays/subobjects and 4B/8B/ZST/Big ABI mismatches.
    rec1(&mut p, "Four", 4, 4, false, 32);
    let p5c = vec![cf("a", 0, None, ci(32, false)), cf("b", 32, None, ci(8, false))];
    let p5r = vec![rf("a", 0, 4, ri(32, false)), rf("b", 32, 1, ri(8, false))];
    add_rec(&mut p, "P5", (5, 1, true), p5c, p5r);
    let (ac, ar) =
        (vec![cf("v", 0, None, ca(cr("struct.P5"), 2))], vec![rf("v", 0, 10, ra(rr("P5"), 2))]);
    add_rec(&mut p, "P5Arr", (10, 1, true), ac, ar);
    let bad_ps = vec![
        (cr("struct.Four"), DirectPtr, rr("Four")),
        (cr("struct.Four"), DirectOther { desc: "x".to_owned() }, rr("Four")),
        (cr("struct.Eight"), DirectInt { bits: 32 }, rr("Eight")),
        (cr("struct.Zst"), DirectInt { bits: 8 }, rr("Zst")),
        (cr("struct.Big"), Indirect { byval: false }, rr("Big")),
        (cr("struct.OuterU"), DirectInt { bits: 64 }, rr("OuterU")),
        (cr("struct.P5Arr"), DirectOther { desc: "x".to_owned() }, rr("P5Arr")),
    ];
    push_fn(&mut p, "rec_bad_abi", vret(), bad_ps);
    let exp_rec = &[
        (DC::AbiPassingMismatch, "`Four` (4 B) expects register passing"),
        (DC::MissingAbiField, "direct_other"),
        (DC::AbiPassingMismatch, "does not match 8-byte (64-bit)"),
        (DC::AbiPassingMismatch, "zero-sized record"),
        (DC::AbiPassingMismatch, "Big` (24 B (> 16 B)) as `Indirect { byval: true }`"),
        (DC::AbiPassingMismatch, "OuterU` (8 B with unaligned subobject)"),
        (DC::AbiPassingMismatch, "P5Arr` (10 B with unaligned subobject)"),
    ];
    chk(&p, exp_rec);
}

#[test]
fn uncovered_mismatch_diagnostic_codes_and_json_errors() {
    let mut p = pair(X64, 64, true);
    let mf = vec![cf("a", 0, None, ci(32, true)), cf("b", 32, None, ci(32, false))];
    add_rec(&mut p, "Mismatch", (8, 4, false), mf, vec![rf("a", 0, 4, ri(32, false))]);
    add_rec(&mut p, "Ghost", (4, 4, false), vec![], vec![]);
    p.0.records.pop();
    let di = |bits| DirectInt { bits };
    let ps = vec![
        (ci(32, true), di(32), ri(32, false)),
        (ci(64, true), di(64), ri(32, true)),
        (ca(ci(32, false), 2), di(64), ra(ri(32, false), 3)),
    ];
    push_fn(&mut p, "f_mismatch", vret(), ps);
    p.1.functions[0].params.push(RustParam { name: "p3".to_owned(), ty: ri(32, true) });
    let witness_ps = vec![di(32), di(64), di(64), di(32)];
    p.1.functions[0].abi_witness =
        Some(RustAbiWitness { return_passing: Ignore, param_passing: witness_ps });
    let exp_mm = &[
        (DC::MissingCppRecord, "struct.Ghost"),
        (DC::FieldCountMismatch, "Rust has 1 non-padding fields vs C/C++ 2"),
        (DC::IntSignednessMismatch, "integer signedness mismatch"),
        (DC::IntWidthMismatch, "integer width mismatch"),
        (DC::ArrayLenMismatch, "Rust [3] vs C/C++ [2]"),
        (DC::ParamCountMismatch, "parameter count mismatch: Rust has 4 vs C/C++ 3"),
        (DC::ParamCountMismatch, "abi_witness.param_passing count (4) != C/C++ (3)"),
    ];
    chk(&p, exp_mm);
    let err = verify_ffi_inputs("{}", None, None, &BTreeMap::new()).unwrap_err();
    assert!(matches!(err, ParseError::Schema(ref m) if m.contains("schema_version")), "{err:?}");
}
