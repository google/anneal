// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Integration tests for `anneal-ffi-check` target policy, union/padding
//! diagnostics, inferred ABI passing, C/Lean emission, and CLI defaults.

use std::{
    collections::BTreeMap,
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_ffi_check::{
    check::{check_ffi, inferred_target_c_long_bits, inferred_target_pointer_width_bits},
    emit_c_asserts, emit_lean_parity, parse_cpp_bundle, parse_rust_descriptor_json,
    rust_desc::{ByteRange, RustField, RustType},
    verify_ffi_inputs, CheckOutcome, DiagnosticCode, ParseError,
};

static NEXT_TMP: AtomicU64 = AtomicU64::new(0);
const X64: &str = "x86_64-unknown-linux-gnu";
const FUCHSIA: &str = "x86_64-unknown-fuchsia";
const I686: &str = "i686-unknown-linux-gnu";
const ARMV7: &str = "armv7-unknown-linux-gnueabihf";
const DI32: &str = "{\"kind\":\"direct_int\",\"bits\":32}";
const DI64: &str = "{\"kind\":\"direct_int\",\"bits\":64}";

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_TMP.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir()
            .join(format!("anneal_ffi_check_edges_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn write(&self, name: &str, body: &str) -> PathBuf {
        let p = self.0.join(name);
        fs::write(&p, body).expect("write temp fixture");
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn cb(tr: &str, pw: u64, cl: &str, cxx: bool, recs: &str, en: &str, fns: &str) -> String {
    let std = if cxx { "c++17" } else { "c11" };
    format!(
        "{{\"schema_version\":1,\"tu_main_file\":\"t.c\",\"target_triple\":\"{tr}\",\
         \"lang_policy\":{{\"is_cplusplus\":{cxx},\"lang_standard\":\"{std}\",\
         \"pointer_width_bits\":{pw},\"c_long_bits\":{cl},\"char_is_signed\":true,\
         \"strict_aliasing\":true,\"signed_overflow\":\"iso_ub\",\
         \"exceptions_enabled\":false,\"fast_math\":false}},\
         \"records\":[{recs}],\"enums\":[{en}],\"functions\":[{fns}]}}"
    )
}

fn rb(tr: &str, pw: u64, cl: &str, recs: &str, en: &str, fns: &str) -> String {
    format!(
        "{{\"schema_version\":1,\"target_triple\":\"{tr}\",\"pointer_width_bits\":{pw},\
         \"c_char_is_signed\":true,\"c_long_bits\":{cl},\
         \"records\":[{recs}],\"enums\":[{en}],\"functions\":[{fns}]}}"
    )
}

fn c64(recs: &str, en: &str, fns: &str) -> String {
    cb(X64, 64, "null", false, recs, en, fns)
}

fn r64(recs: &str, en: &str, fns: &str) -> String {
    rb(X64, 64, "null", recs, en, fns)
}

fn int_t(b: u64, s: bool, ex: &str) -> String {
    format!("{{\"kind\":\"int\",\"bits\":{b},\"signed\":{s}{ex}}}")
}

fn c_rec_align(id: &str, name: &str, u: bool, sz: u64, al: u64, flds: &str) -> String {
    format!(
        "{{\"id\":\"{id}\",\"name\":\"{name}\",\"is_union\":{u},\
         \"size_bytes\":{sz},\"align_bytes\":{al},\"fields\":[{flds}]}}"
    )
}

fn c_rec(id: &str, name: &str, u: bool, sz: u64, flds: &str) -> String {
    c_rec_align(id, name, u, sz, 4, flds)
}

fn r_rec_align(rn: &str, cr: &str, u: bool, sz: u64, al: u64, flds: &str, up: &str) -> String {
    format!(
        "{{\"rust_name\":\"{rn}\",\"cpp_record\":\"{cr}\",\"repr\":\"C\",\"is_union\":{u},\
         \"size_bytes\":{sz},\"align_bytes\":{al},\"fields\":[{flds}],\
         \"unread_padding_ranges\":[{up}]}}"
    )
}

fn r_rec(rn: &str, cr: &str, u: bool, sz: u64, flds: &str, up: &str) -> String {
    r_rec_align(rn, cr, u, sz, 4, flds, up)
}

fn c_fn(sym: &str, pty: &str, pass: &str, def: bool) -> String {
    let body = if def { ",\"body_stmt\":{}" } else { "" };
    format!(
        "{{\"symbol\":\"{sym}\",\"unmangled_name\":\"{sym}\",\"qualified_name\":\"{sym}\",\
         \"is_extern_c\":true,\"is_definition\":{def},\"is_variadic\":false,\
         \"has_prototype\":true{body},\"return_ty\":{{\"kind\":\"void\"}},\
         \"params\":[{{\"name\":\"a\",\"ty\":{pty}}}],\
         \"abi_witness\":{{\"cc\":\"c\",\"return_passing\":{{\"kind\":\"ignore\"}},\
         \"param_passing\":[{pass}]}}}}"
    )
}

fn r_fn(name: &str, dir: &str, pty: &str) -> String {
    format!(
        "{{\"rust_name\":\"{name}\",\"direction\":\"{dir}\",\"abi\":\"C\",\
         \"return_ty\":{{\"kind\":\"void\"}},\"params\":[{{\"name\":\"a\",\"ty\":{pty}}}]}}"
    )
}

fn chk(cpp: &str, rust: &str) -> CheckOutcome {
    verify_ffi_inputs(cpp, Some(rust), None, &BTreeMap::new()).expect("valid inputs")
}

fn diag(out: &CheckOutcome, code: DiagnosticCode, subj: &str, msg: &str) {
    assert!(!out.report.ok, "expected failure diagnostics, got PASS");
    let hit = out
        .report
        .diagnostics
        .iter()
        .any(|d| d.code == code && d.subject.contains(subj) && d.message.contains(msg));
    assert!(hit, "missing {code:?} ({subj:?} / {msg:?}) in:\n{:#?}", out.report);
}

#[test]
fn cli_default_lean_namespace_and_target_c_long_inference_edges() {
    let dir = TempDir::new("cli_ns");
    let i32_t = int_t(32, true, "");
    let cf = format!("{{\"name\":\"x\",\"offset_bits\":0,\"is_const\":false,\"ty\":{i32_t}}}");
    let rf = format!("{{\"name\":\"x\",\"offset_bits\":0,\"size_bytes\":4,\"ty\":{i32_t}}}");
    let cp = dir.write("c.json", &c64(&c_rec("struct.Pt", "Pt", false, 4, &cf), "", ""));
    let rp = dir.write("r.json", &r64(&r_rec("Pt", "struct.Pt", false, 4, &rf, ""), "", ""));
    let out = Command::new(env!("CARGO_BIN_EXE_anneal-ffi-check"))
        .args(["--cpp-bundle", cp.to_str().unwrap(), "--rust-ffi", rp.to_str().unwrap()])
        .args(["--emit-lean", "-"])
        .output()
        .expect("run anneal-ffi-check");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("namespace Anneal.FfiParity\n"), "{stdout}");
    assert!(stdout.contains("end Anneal.FfiParity\n"), "{stdout}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("anneal-ffi-check: PASS"));

    let bad_l = chk(&cb(X64, 64, "32", false, "", "", ""), &r64("", "", ""));
    let msg_l = "C/C++ lang_policy.c_long_bits (32) disagrees with target triple";
    diag(&bad_l, DiagnosticCode::CLongWidthMismatch, "target.c_long", msg_l);

    let custom = chk(
        &cb("mips64-unknown-custom", 64, "null", false, "", "", ""),
        &rb("mips64-unknown-custom", 64, "64", "", "", ""),
    );
    assert!(custom.report.ok, "{:#?}", custom.report);
    assert_eq!(custom.target_policy.c_long_bits, Some(64));
    assert!(emit_c_asserts(&custom).unwrap().contains("sizeof(long) * CHAR_BIT == 64"));

    assert_eq!(inferred_target_pointer_width_bits(ARMV7), Some(32));
    let pw = |cw, rw, msgs: &[&str]| {
        let res =
            chk(&cb(ARMV7, cw, "null", false, "", "", ""), &rb(ARMV7, rw, "null", "", "", ""));
        for m in msgs {
            diag(&res, DiagnosticCode::PointerWidthMismatch, "target.pointer_width", m);
        }
    };
    pw(64, 32, &["C/C++ pointer_width_bits (64) disagrees", "pointer_width_bits (64) != Rust"]);
    pw(32, 64, &["C/C++ pointer_width_bits (32) != Rust pointer_width_bits (64)"]);
    pw(
        64,
        64,
        &["C/C++ pointer_width_bits (64) disagrees", "Rust pointer_width_bits (64) disagrees"],
    );

    assert_eq!(inferred_target_c_long_bits(FUCHSIA), Some(64));
    let fc_l = c_fn("tl", &int_t(64, true, ""), DI64, true);
    let fr_l = r_fn("tl", "import", "{\"kind\":\"c_long\"}");
    let f_ok = chk(
        &cb(FUCHSIA, 64, "null", false, "", "", &fc_l),
        &rb(FUCHSIA, 64, "null", "", "", &fr_l),
    );
    assert!(f_ok.report.ok, "{:#?}", f_ok.report);

    let u64_t = int_t(64, false, "");
    let fc_b = format!("{{\"name\":\"v\",\"offset_bits\":0,\"ty\":{u64_t}}}");
    let fr_b = format!("{{\"name\":\"v\",\"offset_bits\":0,\"size_bytes\":8,\"ty\":{u64_t}}}");
    let f_bv = c_fn("bv", "{\"kind\":\"record\",\"id\":\"struct.B\"}", DI64, true);
    let r_bv = r_fn("bv", "import", "{\"kind\":\"record\",\"name\":\"B\"}");
    let f_sysv = chk(
        &cb(
            FUCHSIA,
            64,
            "null",
            false,
            &c_rec_align("struct.B", "B", false, 8, 8, &fc_b),
            "",
            &f_bv,
        ),
        &rb(FUCHSIA, 64, "null", &r_rec_align("B", "struct.B", false, 8, 8, &fr_b, ""), "", &r_bv),
    );
    assert!(f_sysv.report.ok, "{:#?}", f_sysv.report);
}

#[test]
fn record_union_padding_and_type_sizes_cross_check_edges() {
    let u32_t = int_t(32, false, "");
    let cf_u = format!("{{\"name\":\"a\",\"offset_bits\":0,\"ty\":{u32_t}}}");
    let pt_cpp = c64(&c_rec("struct.Pt", "Pt", false, 4, &cf_u), "", "");
    let ts_pt = "print-type-size type: `Pt`: 4 bytes, alignment: 4 bytes\n\
                 print-type-size     field `.a`: 4 bytes\n";
    let sa = verify_ffi_inputs(&pt_cpp, None, Some(ts_pt), &BTreeMap::new()).unwrap();
    diag(&sa, DiagnosticCode::MissingAbiField, "record:Pt<->struct.Pt", "is_packed");

    let uc = c_rec("union.U", "", true, 4, &cf_u);
    let rf_a = format!("{{\"name\":\"a\",\"offset_bits\":0,\"size_bytes\":4,\"ty\":{u32_t}}}");
    let pad_f = "{\"name\":\"pad\",\"offset_bits\":0,\"size_bytes\":4,\
                 \"ty\":{\"kind\":\"maybe_uninit_bytes\",\"len\":4},\"is_padding\":true}";
    let u_bad = chk(
        &c64(&uc, "", ""),
        &r64(&r_rec("U", "U", true, 4, &format!("{rf_a},{pad_f}"), ""), "", ""),
    );
    diag(&u_bad, DiagnosticCode::PaddingOverlapsValue, "record:U<->U.pad", "is_padding: true");

    let u_ok = chk(&c64(&uc, "", ""), &r64(&r_rec("U", "U", true, 4, &rf_a, ""), "", ""));
    assert!(u_ok.report.ok, "{:#?}", u_ok.report);

    let d_cfn = c_fn("fd", "{\"kind\":\"record\",\"id\":\"union.D\"}", DI32, true);
    let d_rfn = r_fn("fd", "import", "{\"kind\":\"record\",\"name\":\"union.D\"}");
    let dual = chk(
        &c64(&c_rec("union.D", "Other", true, 4, &cf_u), "", &d_cfn),
        &r64(&r_rec("RD", "D", true, 4, &rf_a, ""), "", &d_rfn),
    );
    assert!(dual.report.ok, "{:#?}", dual.report);
    let d_miss = chk(&c64("", "", &d_cfn), &r64(&r_rec("RD", "D", true, 4, &rf_a, ""), "", &d_rfn));
    diag(&d_miss, DiagnosticCode::FieldTypeMismatch, "fn:fd<->fd.param[0:a]", "maps to");

    let uf =
        "{\"name\":\"f\",\"offset_bits\":0,\"ty\":{\"kind\":\"unsupported\",\"desc\":\"float\"}}";
    let rf_f = format!("{{\"name\":\"f\",\"offset_bits\":0,\"size_bytes\":4,\"ty\":{u32_t}}}");
    let unsup = chk(
        &c64(&c_rec("union.BadF", "BadF", true, 4, uf), "", ""),
        &r64(&r_rec("BadF", "union.BadF", true, 4, &rf_f, ""), "", ""),
    );
    let u_msg = "cannot determine byte size of C/C++ union field";
    diag(&unsup, DiagnosticCode::UnsupportedType, "record:BadF<->union.BadF.f", u_msg);

    let u8_t = int_t(8, false, "");
    let cf_p = format!(
        "{{\"name\":\"a\",\"offset_bits\":0,\"ty\":{u8_t}}},\
         {{\"name\":\"b\",\"offset_bits\":32,\"ty\":{u32_t}}}"
    );
    let rf_p = format!(
        "{{\"name\":\"a\",\"offset_bits\":0,\"size_bytes\":1,\"ty\":{u8_t}}},\
         {{\"name\":\"b\",\"offset_bits\":32,\"size_bytes\":4,\"ty\":{u32_t}}}"
    );
    let up = "{\"start_byte\":2,\"end_byte\":4},{\"start_byte\":1,\"end_byte\":2}";
    let ts_pad = "print-type-size type: `Pad2`: 8 bytes, alignment: 4 bytes\n\
                  print-type-size     field `.a`: 1 bytes\n\
                  print-type-size     padding: 3 bytes\n\
                  print-type-size     field `.b`: 4 bytes, alignment: 4 bytes\n";
    let pad_out = verify_ffi_inputs(
        &c64(&c_rec("struct.Pad2", "Pad2", false, 8, &cf_p), "", ""),
        Some(&r64(&r_rec("Pad2", "struct.Pad2", false, 8, &rf_p, up), "", "")),
        Some(ts_pad),
        &BTreeMap::new(),
    )
    .unwrap();
    assert!(pad_out.report.ok, "{:#?}", pad_out.report);

    let bundle = parse_cpp_bundle(&c64(&c_rec("struct.S", "S", false, 4, &cf_u), "", "")).unwrap();
    let mut rdesc =
        parse_rust_descriptor_json(&r64(&r_rec("S", "struct.S", false, 4, &rf_a, ""), "", ""))
            .unwrap();
    rdesc.records[0].unread_padding_ranges.push(ByteRange { start_byte: 4, end_byte: 2 });
    rdesc.records[0].fields.push(RustField {
        name: "p".into(),
        offset_bits: 0,
        size_bytes: Some(1),
        ty: Some(RustType::Int { bits: 8, signed: false }),
        is_padding: true,
    });
    diag(
        &check_ffi(&bundle, &rdesc),
        DiagnosticCode::FieldTypeMismatch,
        "record:S<->struct.S.p",
        "must have type",
    );
    rdesc.records[0].fields.pop();
    diag(
        &check_ffi(&bundle, &rdesc),
        DiagnosticCode::PaddingOverlapsValue,
        "record:S<->struct.S",
        "out of bounds for record size 4",
    );
}

#[test]
fn enum_matching_int_width_and_inferred_abi_passing_edges() {
    let ce = "{\"id\":\"enum.ns::Mode\",\"name\":\"Mode\",\
              \"qualified_name\":\"ns::Mode\",\"bits\":32,\"signed\":false}";
    let re = "{\"rust_name\":\"Mode\",\"cpp_name\":\"enum.Mode\",\
              \"repr_bits\":32,\"repr_signed\":false}";
    let enum_ok = chk(&c64("", ce, ""), &r64("", re, ""));
    assert!(enum_ok.report.ok, "{:#?}", enum_ok.report);

    let bad_w = chk(
        &c64("", "", &c_fn("f24", &int_t(24, true, ""), DI32, true)),
        &r64("", "", &r_fn("f24", "import", &int_t(32, true, ""))),
    );
    let w_msg = "C/C++ integer width 24 is unsupported";
    diag(&bad_w, DiagnosticCode::UnsupportedType, "param[0:a]", w_msg);

    let ch_ty = int_t(8, true, ",\"is_char_like\":true");
    let ch_p = "{\"kind\":\"extend_int\",\"bits\":8,\"sign_ext\":false}";
    let bad_cc = chk(
        &c64("", "", &c_fn("fc", &ch_ty, ch_p, true)),
        &r64("", "", &r_fn("fc", "import", "{\"kind\":\"c_char\"}")),
    );
    let cc_msg = "Rust signed=true vs C/C++ sign_ext=false";
    diag(&bad_cc, DiagnosticCode::ExtendSignMismatch, ".param_passing[0]", cc_msg);

    for (rty, signed, sign_ext, ok) in [
        ("c_long", true, true, true),
        ("c_long", true, false, false),
        ("c_ulong", false, false, true),
        ("c_ulong", false, true, false),
    ] {
        let pass = format!("{{\"kind\":\"extend_int\",\"bits\":32,\"sign_ext\":{sign_ext}}}");
        let out = chk(
            &cb(I686, 32, "32", false, "", "", &c_fn("fl", &int_t(32, signed, ""), &pass, true)),
            &rb(I686, 32, "32", "", "", &r_fn("fl", "import", &format!("{{\"kind\":\"{rty}\"}}"))),
        );
        if ok {
            assert!(out.report.ok, "{rty}: {:#?}", out.report);
        } else {
            let m = "extend_int sign_ext mismatch";
            diag(&out, DiagnosticCode::ExtendSignMismatch, ".param_passing[0]", m);
        }
    }

    let fv = format!("{{\"name\":\"v\",\"offset_bits\":0,\"ty\":{}}}", int_t(64, false, ""));
    let fc_m = c_fn("fm", "{\"kind\":\"record\",\"id\":\"struct.Foo\"}", DI64, true);
    let fr_m = r_fn("fm", "import", "{\"kind\":\"record\",\"name\":\"Foo\"}");
    let miss_r =
        chk(&c64(&c_rec("struct.Foo", "Foo", false, 8, &fv), "", &fc_m), &r64("", "", &fr_m));
    let m_msg = "cannot verify ABI passing for by-value record";
    diag(&miss_r, DiagnosticCode::MissingAbiField, ".param_passing[0]", m_msg);
}

#[test]
fn c_assert_and_lean_emission_edges() {
    let e_ty = int_t(32, false, ",\"enum_name\":\"enum.Mode\"");
    let ce = "{\"name\":\"Mode\",\"bits\":32,\"signed\":false}";
    let re = "{\"rust_name\":\"Mode\",\"cpp_name\":\"Mode\",\
              \"repr_bits\":32,\"repr_signed\":false,\"is_transparent_wrapper\":true}";
    let r_ce = "{\"kind\":\"c_enum\",\"name\":\"Mode\",\"bits\":32,\"signed\":false}";
    let enum_ex = chk(
        &c64("", ce, &c_fn("um", &e_ty, DI32, false)),
        &r64("", re, &r_fn("um", "export", r_ce)),
    );
    assert!(enum_ex.report.ok, "{:#?}", enum_ex.report);
    assert!(emit_c_asserts(&enum_ex).unwrap().contains("sizeof(enum Mode)"));

    let arr_t = format!("{{\"kind\":\"array\",\"len\":4,\"elem\":{}}}", int_t(32, true, ""));
    let c_ref =
        format!("{{\"kind\":\"ref\",\"is_const\":false,\"is_rvalue\":false,\"pointee\":{arr_t}}}");
    let r_ptr =
        format!("{{\"kind\":\"ptr\",\"is_const\":false,\"non_null\":true,\"pointee\":{arr_t}}}");
    let ref_arr = chk(
        &cb(X64, 64, "null", true, "", "", &c_fn("ta", &c_ref, "{\"kind\":\"direct_ptr\"}", false)),
        &r64("", "", &r_fn("ta", "export", &r_ptr)),
    );
    assert!(ref_arr.report.ok, "{:#?}", ref_arr.report);
    assert!(emit_c_asserts(&ref_arr).unwrap().contains("(&)[4]"));

    let err = emit_lean_parity("GoodNs", "x86_64\u{061C}-linux-gnu", &[]).unwrap_err();
    assert!(matches!(err, ParseError::Schema(ref msg) if msg.contains("U+061C")), "{err:?}");
}
