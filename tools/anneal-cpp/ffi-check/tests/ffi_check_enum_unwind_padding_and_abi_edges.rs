// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_ffi_check`: target `char`/`c_long` policy, enum
//! deduplication and `is_scoped` header emission, `c_char`/`c_long`/opaque
//! parity, padding alignment and bounds, unwind closures, and recursion guards.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi,
    cpp_bundle::{
        AbiPassing as A, CppAbiWitness, CppBundle, CppEnum, CppField, CppFunction, CppMethodKind,
        CppParam, CppRecord, CppType as CT,
    },
    cross_check_print_type_sizes_with_bundle, emit_c_asserts, parse_cpp_bundle,
    parse_print_type_sizes, parse_rust_descriptor_json,
    rust_desc::{
        ByteRange, FfiDirection as Dir, RustAbiWitness, RustEnum, RustFfiDescriptor, RustField,
        RustFunction, RustParam, RustRecord, RustType as RT,
    },
    Diagnostic, DiagnosticCategory as Cat, DiagnosticCode as Code, MatchedExport, ParseError,
    WarningCode,
};

const BASE_BUNDLE: &str = r#"{"schema_version":1,"tu_main_file":"e.c",
 "target_triple":"x86_64-unknown-linux-gnu","lang_policy":{"char_is_signed":true,"c_long_bits":64,
 "exceptions_enabled":false,"fast_math":false,"is_cplusplus":false,"lang_standard":"c11",
 "pointer_width_bits":64,"signed_overflow":"iso_ub","strict_aliasing":true},
 "records":[{"align_bytes":4,"fields":[],"id":"T","is_union":false,"name":"T","size_bytes":4}],
 "enums":[{"id":"enum.Mode","name":"Mode","bits":32,"signed":false,"is_fixed":false,
  "is_scoped":null,"enumerators":[{"name":"M0","value_str":"0"}]}],
 "functions":[{"abi_witness":{"cc":"c","param_passing":[],"return_passing":{"kind":"ignore"}},
  "body_stmt":{},"is_definition":true,"is_extern_c":true,"is_variadic":false,"has_prototype":true,
  "params":[],"return_ty":{"kind":"void"},"symbol":"f","unmangled_name":"f"}]}"#;

const BASE_DESC: &str = r#"{"schema_version":1,"target_triple":"x86_64-unknown-linux-gnu",
 "pointer_width_bits":64,"c_char_is_signed":true,"c_long_bits":64,
 "enums":[{"rust_name":"Mode","cpp_name":"enum.Mode","repr_bits":32,"repr_signed":false,
  "is_transparent_wrapper":true}],
 "records":[{"rust_name":"T","cpp_record":"T","repr":"C","is_packed":false,"is_union":false,
  "size_bytes":4,"align_bytes":4,"fields":[]}],
 "functions":[{"rust_name":"f","cpp_symbol":"f","direction":"import","abi":"C","is_variadic":false,
  "return_ty":{"kind":"void"},"params":[]}]}"#;

struct Case {
    b: CppBundle,
    d: RustFfiDescriptor,
    tc: CppRecord,
    tr: RustRecord,
    te: CppEnum,
    tre: RustEnum,
    cf: CppFunction,
    rf: RustFunction,
}

impl Case {
    fn new() -> Self {
        let mut b = parse_cpp_bundle(BASE_BUNDLE).expect("valid bundle");
        let mut d = parse_rust_descriptor_json(BASE_DESC).expect("valid desc");
        let (tc, tr, te) =
            (b.records.pop().unwrap(), d.records.pop().unwrap(), b.enums.pop().unwrap());
        let (tre, cf, rf) =
            (d.enums.pop().unwrap(), b.functions.pop().unwrap(), d.functions.pop().unwrap());
        Self { b, d, tc, tr, te, tre, cf, rf }
    }
    fn add_fn(&mut self, sym: &str, dir: Dir, ps: &[(&str, CT, RT, A)]) {
        let mut cf = self.cf.clone();
        (cf.symbol, cf.unmangled_name, cf.is_definition) =
            (sym.into(), sym.into(), dir == Dir::Import);
        let mut rf = self.rf.clone();
        (rf.rust_name, rf.cpp_symbol, rf.direction) = (sym.into(), sym.into(), dir);
        let mut pp = Vec::new();
        for (n, cp, rp, pass) in ps {
            let (name, cty, rty) = ((*n).into(), cp.clone(), rp.clone());
            cf.params.push(CppParam { name, ty: cty, is_this: false, dtor_symbol: None });
            rf.params.push(RustParam {
                name: (*n).into(),
                ty: rty,
                safety_pre_requires_write: false,
            });
            pp.push(pass.clone());
        }
        cf.abi_witness =
            CppAbiWitness { cc: "c".into(), return_passing: Some(A::Ignore), param_passing: pp };
        self.b.functions.push(cf);
        self.d.functions.push(rf);
    }
    fn fn1(&mut self, sym: &str, dir: Dir, cp: CT, rp: RT, pass: A) {
        self.add_fn(sym, dir, &[("x", cp, rp, pass)]);
    }
    fn fn_rec(&mut self, sym: &str, dir: Dir, rec: &str, pass: A) {
        let (cp, rp) =
            (CT::Record { id: format!("struct.{rec}") }, RT::Record { name: rec.into() });
        self.fn1(sym, dir, cp, rp, pass);
    }
    fn add_callee(&mut self, sym: &str, is_definition: bool) {
        let (symbol, unmangled_name) = (sym.into(), sym.into());
        self.b.functions.push(CppFunction {
            symbol,
            unmangled_name,
            is_definition,
            ..self.cf.clone()
        });
    }
    fn crec(&mut self, id_s: &str, n_s: &str, size_bytes: u64, fields: Vec<CppField>) {
        let (id, name) = (id_s.into(), n_s.into());
        self.b.records.push(CppRecord { id, name, size_bytes, fields, ..self.tc.clone() });
    }
    fn rrec(&mut self, n_s: &str, cpp_s: &str, size_bytes: u64, fields: Vec<RustField>) {
        let (rust_name, cpp_record) = (n_s.into(), cpp_s.into());
        let r = RustRecord { rust_name, cpp_record, size_bytes, fields, ..self.tr.clone() };
        self.d.records.push(r);
    }
    fn rec(&mut self, n: &str, u: bool, sz: u64, cfs: Vec<CppField>, rfs: Vec<RustField>) {
        let id = format!("struct.{n}");
        self.crec(&id, n, sz, cfs);
        self.rrec(n, &id, sz, rfs);
        self.b.records.last_mut().unwrap().is_union = u;
        self.d.records.last_mut().unwrap().is_union = Some(u);
    }
    fn aw(&mut self, idx: usize, pass: A) {
        self.d.functions[idx].abi_witness =
            Some(RustAbiWitness { return_passing: A::Ignore, param_passing: vec![pass] });
    }
    fn chk(&self, rows: &[(Code, Cat, &str, &str)]) {
        chk_ds(&check_ffi(&self.b, &self.d).report.diagnostics, rows);
    }
    fn chk1(&self, code: Code, cat: Cat, sub: &str, msg: &str) {
        self.chk(&[(code, cat, sub, msg)]);
    }
}

fn ci(bits: u64, signed: bool, is_char_like: bool, eid: Option<&str>) -> CT {
    let enum_id = eid.map(str::to_owned);
    CT::Int { bits, signed, is_char_like, enum_id, enum_name: None, c_spelling: None }
}
fn ce(bits: u64, eid: &str) -> CT {
    ci(bits, false, false, Some(eid))
}
fn re(name: &str, bits: u64) -> RT {
    RT::CEnum { name: name.into(), bits, signed: false }
}
fn cfld(n: &str, off: u64, ty: CT) -> CppField {
    CppField { name: n.into(), offset_bits: off, bit_width: None, ty, is_const: Some(false) }
}
fn rfld(n: &str, off: u64, sz: Option<u64>, ty: Option<RT>, is_padding: bool) -> RustField {
    RustField { name: n.into(), offset_bits: off, size_bytes: sz, ty, is_padding }
}
fn rptr(pt: RT, is_const: bool, non_null: bool) -> RT {
    RT::Ptr { pointee: Box::new(pt), is_const, non_null }
}
fn cref(pt: CT, is_const: bool) -> CT {
    CT::Ref { pointee: Box::new(pt), is_const, is_rvalue: false, may_alias: false }
}
fn chk_ds(ds: &[Diagnostic], rows: &[(Code, Cat, &str, &str)]) {
    for &(code, cat, sub, msg) in rows {
        let ok = ds.iter().any(|d| {
            d.code == code && d.category == cat && d.subject == sub && d.message.contains(msg)
        });
        assert!(ok, "missing {code:?} ({cat:?}) at `{sub}` containing `{msg}` in:\n{ds:#?}");
    }
}

#[test]
fn target_policy_char_signedness_c_long_and_finish_tags() {
    assert!(check_ffi(&Case::new().b, &Case::new().d).report.ok);

    // Mismatched `c_char_is_signed` fails and leaves `enum_tags` empty.
    let mut c = Case::new();
    c.b.enums.push(c.te.clone());
    c.fn1("e", Dir::Export, ce(32, "enum.Mode"), re("Mode", 32), A::DirectInt { bits: 32 });
    c.d.c_char_is_signed = Some(false);
    let mut fail = check_ffi(&c.b, &c.d);
    assert!(!fail.report.ok);
    let (k, s) = (Cat::ScalarAndEnum, "target.c_char");
    chk_ds(&fail.report.diagnostics, &[(Code::CCharSignednessMismatch, k, s, "signed (false)")]);
    fail.report.ok = true;
    let (rust, cpp) = (c.d.functions.pop().unwrap(), c.b.functions.pop().unwrap());
    fail.matched_exports.push(MatchedExport { rust, cpp });
    let err = emit_c_asserts(&fail).expect_err("empty enum_tags must fail");
    assert!(matches!(err, ParseError::Schema(ref m) if m.contains("not found")), "{err:?}");

    // Unsupported `rust.c_long_bits` fails even with no target-inferred c_long.
    let mut c2 = Case::new();
    (c2.b.target_triple, c2.b.lang_policy.c_long_bits) = ("wasm64-unknown-unknown".into(), None);
    (c2.d.target_triple, c2.d.c_long_bits) = (Some("wasm64-unknown-unknown".into()), Some(64));
    assert!(check_ffi(&c2.b, &c2.d).report.ok);
    c2.d.c_long_bits = Some(16);
    c2.chk1(Code::CLongWidthMismatch, k, "target.c_long", "is unsupported");
}

#[test]
fn enum_dedup_is_scoped_fallback_and_type_parity_edges() {
    let d32 = A::DirectInt { bits: 32 };

    // `is_scoped: None` defaults to `false` in `enum_tags` and
    // `emit_enum_asserts`; repeated enum refs deduplicate `matched_enums`.
    let mut c = Case::new();
    c.b.enums.push(c.te.clone());
    c.fn1("f", Dir::Export, ce(32, "enum.Mode"), re("Mode", 32), d32.clone());
    c.d.enums.push(c.tre.clone());
    let out = check_ffi(&c.b, &c.d);
    assert!(out.report.ok && out.matched_enums.len() == 1);
    let hdr = emit_c_asserts(&out).expect("c asserts");
    assert!(hdr.contains("sizeof(enum Mode) == 4") && hdr.contains("anneal_proto_f)(enum Mode)"));

    // `rust_enum_matches_cpp`, unsupported C width (24), and `bool` enum.
    let mut c2 = Case::new();
    let oe = CppEnum { id: Some("enum.Other".into()), name: "Other".into(), ..c2.te.clone() };
    let mut be = CppEnum { id: Some("enum.BoolE".into()), name: "BoolE".into(), ..c2.te.clone() };
    (be.bits, be.underlying_is_bool) = (8, true);
    c2.b.enums.extend([c2.te.clone(), oe, be]);
    let ps = [
        ("p0", ce(32, "enum.Other"), re("Mode", 32), d32.clone()),
        ("p1", ce(24, "enum.Mode"), re("Mode", 32), d32),
        ("p2", ce(8, "enum.BoolE"), re("BoolE", 8), A::DirectInt { bits: 8 }),
    ];
    c2.add_fn("f", Dir::Import, &ps);
    let k = Cat::ScalarAndEnum;
    c2.chk(&[
        (Code::EnumTypeMismatch, k, "fn:f<->f.param[0:p0]", "different C/C++ enum `Other`"),
        (Code::UnsupportedType, k, "fn:f<->f.param[1:p1]", "width 24 is unsupported"),
        (Code::BoolU8Conflation, k, "fn:f<->f.param[2:p2]", "has `bool` underlying type"),
    ]);
}

#[test]
fn c_char_c_long_and_opaque_pointee_type_parity() {
    let di = |bits| A::DirectInt { bits };
    let pv = CT::Ptr {
        pointee: Box::new(CT::Void),
        is_const: true,
        is_restrict: false,
        may_alias: false,
    };
    let opq = || RT::Opaque { name: "Opq".into() };

    let mut c_ok = Case::new();
    let ok_ps = [
        ("p0", ci(8, true, true, None), RT::CChar, di(8)),
        ("p1", ci(64, true, false, None), RT::CLong, di(64)),
        ("p2", pv, rptr(opq(), true, false), A::DirectPtr),
    ];
    c_ok.add_fn("ok", Dir::Import, &ok_ps);
    assert!(check_ffi(&c_ok.b, &c_ok.d).report.ok);

    let mut c_bad = Case::new();
    let bad_ps = [
        ("p0", ci(32, true, true, None), RT::CChar, di(8)),
        ("p1", ci(8, true, false, None), RT::CChar, di(8)),
        ("p2", ci(8, false, true, None), RT::CChar, di(8)),
        ("p3", ci(32, true, false, None), RT::CLong, di(64)),
        ("p4", ci(64, false, false, None), RT::CLong, di(64)),
        ("p5", cref(CT::Void, false), rptr(opq(), false, true), A::DirectPtr),
    ];
    c_bad.add_fn("bad", Dir::Import, &bad_ps);
    let k = Cat::ScalarAndEnum;
    c_bad.chk(&[
        (Code::FieldTypeMismatch, k, "fn:bad<->bad.param[0:p0]", "bits=32, is_char_like=true"),
        (Code::FieldTypeMismatch, k, "fn:bad<->bad.param[1:p1]", "bits=8, is_char_like=false"),
        (Code::CCharSignednessMismatch, k, "fn:bad<->bad.param[2:p2]", "char signedness (false)"),
        (Code::CLongWidthMismatch, k, "fn:bad<->bad.param[3:p3]", "integer width (32 bits)"),
        (Code::IntSignednessMismatch, k, "fn:bad<->bad.param[4:p4]", "C/C++ signed=false"),
        (Code::FieldTypeMismatch, k, "fn:bad<->bad.param[5:p5].&pointee", "pointee `Void`"),
    ]);

    let mut c16 = Case::new();
    (c16.b.lang_policy.c_long_bits, c16.d.c_long_bits) = (Some(16), Some(16));
    c16.fn1("l16", Dir::Import, ci(16, true, false, None), RT::CLong, di(16));
    c16.chk1(Code::CLongWidthMismatch, k, "fn:l16<->l16.param[0:x]", "is unsupported");
}

#[test]
fn padding_record_union_and_cpp_type_size_edges() {
    let cf32 = cfld("a", 0, ci(32, false, false, None));
    let rf32 = rfld("a", 0, Some(4), Some(RT::Int { bits: 32, signed: false }), false);
    let pad = |off| rfld("p", off, Some(4), Some(RT::MaybeUninitBytes { len: 4 }), true);
    let br = |s, e| ByteRange { start_byte: s, end_byte: e };

    let mut c_ok = Case::new();
    c_ok.rec("SOk", false, 8, vec![cf32.clone()], vec![rf32.clone(), pad(32)]);
    c_ok.rec("UOk", true, 8, vec![cf32.clone()], vec![rf32.clone()]);
    c_ok.d.records[1].unread_padding_ranges = vec![br(4, 8)];
    assert!(check_ffi(&c_ok.b, &c_ok.d).report.ok);

    let mut c_bad = Case::new();
    c_bad.rec("SBad", false, 8, vec![cf32.clone()], vec![rf32.clone(), pad(33)]);
    c_bad.rec("UZero", true, 8, vec![cf32.clone()], vec![rf32.clone()]);
    c_bad.rec("UOver", true, 8, vec![cf32], vec![rf32]);
    c_bad.d.records[1].unread_padding_ranges = vec![br(4, 4)];
    c_bad.d.records[2].unread_padding_ranges = vec![br(4, 9)];
    let cf24 = cfld("a", 0, ci(24, false, false, None));
    let rf24 = rfld("a", 0, Some(3), Some(RT::Int { bits: 24, signed: false }), false);
    c_bad.rec("Odd", false, 4, vec![cf24], vec![rf24]);
    let p = Cat::Padding;
    c_bad.chk(&[
        (Code::FieldOffsetMismatch, p, "record:SBad<->struct.SBad.p", "offset_bits (33)"),
        (Code::PaddingOverlapsValue, p, "record:UZero<->struct.UZero", "out of bounds"),
        (Code::PaddingOverlapsValue, p, "record:UOver<->struct.UOver", "out of bounds"),
        (Code::UnsupportedType, p, "record:Odd<->struct.Odd.a", "cannot determine byte size"),
    ]);
}

#[test]
fn unwind_virtual_by_value_cycle_and_export_validity_edges() {
    let mut c = Case::new();
    c.rec("R1", false, 4, vec![], vec![]);
    c.rec("R2", false, 4, vec![], vec![]);
    c.b.records[0].has_non_trivial_dtor = true;
    c.b.records[1].dtor_symbol = Some("~R2".into());
    c.crec("struct.Loop", "Loop", 4, vec![cfld("s", 0, CT::Record { id: "struct.Loop".into() })]);
    ["v", "m", "d", "k"].into_iter().for_each(|s| c.add_fn(s, Dir::Import, &[]));
    c.b.functions[0].is_virtual = true;
    c.b.functions[1].method_kind = CppMethodKind::Method;
    c.b.functions[2].is_definition = false;
    c.b.functions[3].direct_callees = vec!["g".into()];
    c.add_callee("g", false);
    c.fn_rec("lp", Dir::Import, "Loop", A::DirectInt { bits: 32 });
    c.aw(4, A::DirectInt { bits: 32 });
    let (u, cc) = (Cat::UnwindAndObjectModel, Cat::CallingConvention);
    c.chk(&[
        (Code::NonTrivialDtorByValue, u, "record:R1<->struct.R1", "non-trivial destructor"),
        (Code::NonTrivialDtorByValue, u, "record:R2<->struct.R2", "non-trivial destructor"),
        (Code::CxxMethodAsExternC, cc, "fn:v<->v", "non-free method `v`"),
        (Code::CxxMethodAsExternC, cc, "fn:m<->m", "non-free method `m`"),
        (Code::UnwindAbiMismatch, u, "fn:d<->d", "only a declaration"),
        (Code::UnwindAbiMismatch, u, "fn:k<->k", "declaration-only callee `g`"),
    ]);

    // Defined callee + `Import` bool emits 0 warnings; `Export` bool emits 1.
    let bp = A::ExtendInt { bits: 1, sign_ext: false };
    let mut ie_ok = Case::new();
    ie_ok.fn1("cal", Dir::Import, CT::Bool, RT::Bool, bp.clone());
    ie_ok.b.functions[0].direct_callees = vec!["g".into()];
    ie_ok.add_callee("g", true);
    ie_ok.fn1("exp", Dir::Export, CT::Bool, RT::Bool, bp);
    let out_ie = check_ffi(&ie_ok.b, &ie_ok.d);
    assert!(out_ie.report.ok && out_ie.report.warnings.len() == 1);
    assert_eq!(out_ie.report.warnings[0].code, WarningCode::ExportValidityObligation);
    assert!(out_ie.report.warnings[0].subject.starts_with("fn:exp"));

    // Cyclic `NonNull<Node>` terminates via `visited`; `is_padding` skips.
    let cf_n = cfld("next", 0, cref(CT::Record { id: "struct.Node".into() }, true));
    let rt_n = RT::Record { name: "Node".into() };
    let rf_n = rfld("next", 0, Some(8), Some(rptr(rt_n, true, true)), false);
    let mut cyc = Case::new();
    cyc.rec("Node", false, 8, vec![cf_n], vec![rf_n]);
    (cyc.b.records[0].align_bytes, cyc.b.records[0].has_mutable) = (8, Some(false));
    cyc.d.records[0].align_bytes = 8;
    cyc.fn_rec("n", Dir::Export, "Node", A::DirectPtr);
    cyc.aw(0, A::DirectPtr);
    let oc = check_ffi(&cyc.b, &cyc.d);
    assert!(oc.report.ok && oc.report.warnings.len() == 1);

    let mut pb = Case::new();
    pb.rec("PB", false, 1, vec![], vec![rfld("p", 0, Some(1), Some(RT::Bool), true)]);
    pb.d.records[0].align_bytes = 1;
    pb.fn_rec("pb", Dir::Export, "PB", A::DirectInt { bits: 8 });
    pb.aw(0, A::DirectInt { bits: 8 });
    assert!(check_ffi(&pb.b, &pb.d).report.warnings.is_empty());
}

#[test]
fn unaligned_subobject_and_find_record_exact_precedence_edges() {
    let mut c = Case::new();
    let rf24 = rfld("x", 0, Some(3), Some(RT::Int { bits: 24, signed: false }), false);
    c.rec("Odd24", false, 4, vec![cfld("x", 0, ci(24, false, false, None))], vec![rf24]);
    c.fn_rec("f", Dir::Import, "Odd24", A::DirectInt { bits: 32 });
    c.chk1(Code::MissingAbiField, Cat::CallingConvention, "fn:f<->f.param_passing[0]", "subobject");

    // `CppBundle::find_record`: duplicate exact `id` fails closed rather than
    // falling back to a unique `name` match on another record.
    let mut cd = Case::new();
    cd.crec("struct.X", "Dup", 4, vec![]);
    cd.crec("Dup", "Y", 4, vec![]);
    cd.crec("Dup", "Z", 4, vec![]);
    let inf = rfld("inner", 0, None, Some(RT::Record { name: "Dup".into() }), false);
    cd.rrec("Outer", "struct.T", 4, vec![inf]);
    cd.rrec("RustInner", "struct.X", 4, vec![]);
    let ts_txt = "print-type-size type: `Outer`: 4 bytes, alignment: 4 bytes\n\
                  print-type-size     field `.inner`: 4 bytes\n\
                  print-type-size type: `RustInner`: 4 bytes, alignment: 4 bytes\n";
    let ts = parse_print_type_sizes(ts_txt).expect("valid print-type-sizes");
    let dsd = cross_check_print_type_sizes_with_bundle(&cd.d, &ts, Some(&cd.b));
    let sub = "record:Outer (print-type-sizes).inner";
    chk_ds(&dsd, &[(Code::PrintTypeSizesMismatch, Cat::CrossCheck, sub, "size_bytes")]);
}
