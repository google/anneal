// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_ffi_check`: `c_asserts`, `union.` lookup,
//! `lean_emit` offsets, enum parity, `const T&`, SysV, and `print-type-sizes`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use anneal_ffi_check::{
    check_ffi,
    cpp_bundle::{
        AbiPassing, CppBundle, CppEnum, CppField, CppFunction, CppParam, CppRecord, CppType,
    },
    cross_check_print_type_sizes, cross_check_print_type_sizes_with_bundle,
    descriptor_from_print_type_sizes, emit_c_asserts, emit_lean_parity, parse_cpp_bundle,
    parse_print_type_sizes, parse_rust_descriptor_json,
    print_type_sizes::TypeSizeKind,
    rust_desc::{
        FfiDirection, RustAbi, RustEnum, RustFfiDescriptor, RustField, RustFunction, RustParam,
        RustRecord, RustType,
    },
    CheckOutcome, Diagnostic, DiagnosticCode as Code, ParseError,
};

const BASE_BUNDLE: &str = r#"{"schema_version":1,"tu_main_file":"e.h",
"target_triple":"x86_64-unknown-linux-gnu","lang_policy":{"char_is_signed":true,"c_long_bits":64,
"exceptions_enabled":false,"fast_math":false,"is_cplusplus":false,"lang_standard":"c11",
"little_endian":true,"pointer_width_bits":64,"signed_overflow":"iso_ub","strict_aliasing":true},
"records":[{"id":"struct.R","name":"R","is_union":false,"size_bytes":4,"align_bytes":4,"fields":[
{"name":"x","offset_bits":0,"ty":{"kind":"int","bits":32,"signed":false}}]}],"enums":[{"id":
"enum.E","name":"E","is_fixed":false,"is_scoped":false,"bits":32,"signed":false,"enumerators":[
{"name":"A","value_str":"0"}]}],"functions":[{"symbol":"f","unmangled_name":"f","is_extern_c":true,
"is_definition":false,"is_variadic":false,"has_prototype":true,"return_ty":{"kind":"void"},
"params":[],"abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},"param_passing":[]}}]}"#;

const BASE_RUST: &str = r#"{"schema_version":1,"target_triple":"x86_64-unknown-linux-gnu",
"pointer_width_bits":64,"c_char_is_signed":true,"c_long_bits":64,"records":[{"rust_name":"R",
"cpp_record":"struct.R","repr":"C","is_packed":false,"is_union":false,"size_bytes":4,
"align_bytes":4,"fields":[{"name":"x","offset_bytes":0,"size_bytes":4,"ty":{"kind":"int",
"bits":32,"signed":false}}]}],"enums":[{"rust_name":"E","cpp_name":"enum.E","repr_bits":32,
"repr_signed":false,"is_transparent_wrapper":true}],"functions":[{"rust_name":"f","cpp_symbol":"f",
"direction":"export","abi":"C","return_ty":{"kind":"void"},"params":[]}]}"#;

struct Fixture {
    bundle: CppBundle,
    rust: RustFfiDescriptor,
    cpp_rec: CppRecord,
    rust_rec: RustRecord,
    cpp_enum: CppEnum,
    rust_enum: RustEnum,
    cpp_fn: CppFunction,
    rust_fn: RustFunction,
}
impl Fixture {
    fn new(is_cxx: bool) -> Self {
        let mut bundle = parse_cpp_bundle(BASE_BUNDLE).unwrap();
        let mut rust = parse_rust_descriptor_json(BASE_RUST).unwrap();
        bundle.lang_policy.is_cplusplus = is_cxx;
        let (cpp_rec, rust_rec) = (bundle.records.pop().unwrap(), rust.records.pop().unwrap());
        let (cpp_enum, rust_enum) = (bundle.enums.pop().unwrap(), rust.enums.pop().unwrap());
        let (cpp_fn, rust_fn) = (bundle.functions.pop().unwrap(), rust.functions.pop().unwrap());
        Self { bundle, rust, cpp_rec, rust_rec, cpp_enum, rust_enum, cpp_fn, rust_fn }
    }
    fn cpp_int(&self, width: u64) -> CppType {
        let mut ty = self.cpp_rec.fields[0].ty.clone();
        if let CppType::Int { bits, .. } = &mut ty {
            *bits = width;
        }
        ty
    }
    fn push_int_record(&mut self, name: &str, size: u64, align: u64, spec: &[(&str, u64, u64)]) {
        let (mut cre, mut rre) = (self.cpp_rec.clone(), self.rust_rec.clone());
        (cre.id, cre.name, cre.size_bytes, cre.align_bytes) =
            (format!("struct.{name}"), name.into(), size, align);
        (rre.rust_name, rre.cpp_record, rre.size_bytes, rre.align_bytes) =
            (name.into(), cre.id.clone(), size, align);
        cre.fields = spec.iter().map(|(k, o, b)| cpp_field(k, *o, self.cpp_int(*b))).collect();
        let to_rf = |&(k, o, b)| rust_field(k, o, Some(b / 8), Some(rust_uint(b)));
        rre.fields = spec.iter().map(to_rf).collect();
        self.bundle.records.push(cre);
        self.rust.records.push(rre);
    }
    fn push_enum(&mut self, id: &str, cpp_name: &str, rust_name: &str, transparent: bool) {
        let ce = CppEnum { id: Some(id.into()), name: cpp_name.into(), ..self.cpp_enum.clone() };
        let mut re = self.rust_enum.clone();
        (re.rust_name, re.cpp_name, re.is_transparent_wrapper) =
            (rust_name.into(), cpp_name.into(), transparent);
        self.bundle.enums.push(ce);
        self.rust.enums.push(re);
    }
    fn push_unary_fn(&mut self, sym: &str, cpp_ty: CppType, rust_ty: RustType, pass: AbiPassing) {
        let (mut cf, mut rf) = (self.cpp_fn.clone(), self.rust_fn.clone());
        (cf.symbol, cf.unmangled_name, rf.rust_name, rf.cpp_symbol) =
            (sym.into(), sym.into(), sym.into(), sym.into());
        let cp = CppParam { name: "x".into(), ty: cpp_ty, is_this: false, dtor_symbol: None };
        let rp = RustParam { name: "x".into(), ty: rust_ty, safety_pre_requires_write: false };
        (cf.params, rf.params, cf.abi_witness.param_passing) = (vec![cp], vec![rp], vec![pass]);
        self.bundle.functions.push(cf);
        self.rust.functions.push(rf);
    }
    fn check(&self) -> CheckOutcome {
        check_ffi(&self.bundle, &self.rust)
    }
}
fn rust_uint(bits: u64) -> RustType {
    RustType::Int { bits, signed: false }
}
fn cpp_field(name: &str, offset_bits: u64, ty: CppType) -> CppField {
    CppField { name: name.into(), offset_bits, bit_width: None, ty, is_const: Some(false) }
}
fn rust_field(name: &str, offset_bits: u64, size: Option<u64>, ty: Option<RustType>) -> RustField {
    RustField { name: name.into(), offset_bits, size_bytes: size, ty, is_padding: false }
}
fn has_diag(diags: &[Diagnostic], code: Code, msg: &str) -> bool {
    diags.iter().any(|diag| diag.code == code && diag.message.contains(msg))
}
fn assert_diag(diags: &[Diagnostic], code: Code, msg: &str) {
    assert!(has_diag(diags, code, msg), "missing {code:?} `{msg}` in {diags:?}");
}

#[test]
fn c_asserts_hash_distinctness_cxx_unscoped_enum_and_control_char_edges() {
    let emit_for = |name: &str| {
        let mut fixture = Fixture::new(false);
        fixture.push_int_record(name, 4, 4, &[("x", 0, 32)]);
        let outcome = fixture.check();
        assert!(outcome.report.ok, "{:?}", outcome.report.diagnostics);
        emit_c_asserts(&outcome).unwrap()
    };
    let guard_of =
        |hdr: &str| hdr.lines().find_map(|line| line.strip_prefix("#ifndef ")).unwrap().to_owned();
    let hdr_s1 = emit_for("S1");
    let guard_s1 = guard_of(&hdr_s1);
    assert_ne!(guard_s1, guard_of(&emit_for("S2")));
    // Verify the header guard matches standard FNV-1a-64 over the emitted body.
    let (_, after_def) = hdr_s1.split_once(&format!("#define {guard_s1}\n\n")).unwrap();
    let body = after_def.strip_suffix(&format!("#endif /* {guard_s1} */\n")).unwrap();
    let expected = body.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |acc, byte| {
        (acc ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    assert_eq!(guard_s1, format!("ANNEAL_FFI_ASSERTS_{expected:016X}_H"));

    let mut fixture = Fixture::new(false);
    fixture.push_int_record("Ok", 4, 4, &[("x", 0, 32)]);
    let mut bad_outcome = fixture.check();
    bad_outcome.matched_records[0].cpp.id = "struct.Ok\n".into();
    let Err(ParseError::Schema(msg)) = emit_c_asserts(&bad_outcome) else { panic!("bad") };
    assert!(msg.contains("disallowed control or bidi character"), "{msg}");

    let mut enum_fixture = Fixture::new(false);
    enum_fixture.push_enum("enum.Color", "Color", "Color", true);
    let mut c_outcome = enum_fixture.check();
    assert!(emit_c_asserts(&c_outcome).unwrap().contains("sizeof(enum Color) == 4"));
    c_outcome.target_policy.is_cplusplus = true;
    let cxx_header = emit_c_asserts(&c_outcome).unwrap();
    assert!(cxx_header.contains("sizeof(Color) == 4") && !cxx_header.contains("enum Color"));
}

#[test]
fn lean_emit_offset_bytes_and_find_record_union_prefix_edges() {
    let mut fixture = Fixture::new(false);
    fixture.push_int_record("R", 16, 8, &[("f0", 0, 64), ("f1", 64, 64)]);
    let outcome = fixture.check();
    let triple = &outcome.target_policy.target_triple;
    let lean = emit_lean_parity("P", triple, &outcome.matched_records).unwrap();
    assert!(lean.contains("rustGeom_R.offsetOf 1 = some 8"));
    assert!(!lean.contains("offsetOf 1 = some 512") && !lean.contains("offsetOf 1 = some 0"));

    let mut union_fixture = Fixture::new(false);
    union_fixture.push_int_record("MyU", 8, 8, &[("u", 0, 64)]);
    let (cre, rre) = (&mut union_fixture.bundle.records[0], &mut union_fixture.rust.records[0]);
    (cre.id, cre.name, cre.is_union) = ("union.MyU".into(), "ns::MyU".into(), true);
    (rre.rust_name, rre.cpp_record, rre.is_union) =
        ("MyUWrap".into(), "ns::MyU".into(), Some(true));
    union_fixture.push_int_record("Wrap", 16, 8, &[("u", 0, 64), ("v", 64, 64)]);
    union_fixture.bundle.records[1].fields[0].ty = CppType::Record { id: "union.MyU".into() };
    union_fixture.rust.records[1].fields[0] =
        rust_field("u", 0, None, Some(RustType::Record { name: "MyU".into() }));
    let pts_header = "print-type-size type: `MyUWrap`: 8 bytes, alignment: 8 bytes\n\
         print-type-size variant `MyUWrap`: 8 bytes\n\
         print-type-size field `.u`: 8 bytes, offset: 0 bytes\n\
         print-type-size type: `Wrap`: 16 bytes, alignment: 8 bytes\n";
    let cross_check = |tail: &str| {
        let recs = parse_print_type_sizes(&format!("{pts_header}{tail}")).unwrap();
        let (b, r) = (&union_fixture.bundle, &union_fixture.rust);
        cross_check_print_type_sizes_with_bundle(r, &recs, Some(b))
    };
    let pts_match = "print-type-size field `.u`: 8 bytes, offset: 0 bytes\n\
         print-type-size field `.v`: 8 bytes, offset: 8 bytes";
    assert!(cross_check(pts_match).is_empty());
    let pts_mismatch = "print-type-size field `.u`: 4 bytes, offset: 0 bytes\n\
         print-type-size padding: 4 bytes\nprint-type-size field `.v`: 8 bytes, offset: 8 bytes";
    assert_diag(&cross_check(pts_mismatch), Code::PrintTypeSizesMismatch, "disagrees with rustc");

    union_fixture.bundle.records.truncate(1);
    (union_fixture.bundle.records[0].id, union_fixture.bundle.records[0].name) =
        ("union.SoloU".into(), "ns::SoloU".into());
    let solo_text = "print-type-size type: `SoloU`: 8 bytes, alignment: 8 bytes\n\
         print-type-size variant `SoloU`: 8 bytes\n\
         print-type-size field `.v`: 8 bytes, offset: 0 bytes";
    let (empty, solo) = (BTreeMap::new(), &union_fixture.bundle);
    let solo_recs = parse_print_type_sizes(solo_text).unwrap();
    let solo_desc = descriptor_from_print_type_sizes(solo, &solo_recs, &empty).unwrap();
    assert_eq!(solo_desc.records[0].cpp_record, "union.SoloU");
}

#[test]
fn check_unsupported_field_types_and_enum_parity_edges() {
    let unsup = |desc: &str| CppType::Unsupported { desc: desc.into() };
    for (cpp_ty, code, msg) in [
        (unsup("double"), Code::UnsupportedType, "double"),
        (CppType::Array { elem: Box::new(unsup("float")), len: 2 }, Code::UnsupportedType, "float"),
        (Fixture::new(false).cpp_int(32), Code::MissingAbiField, "lacks `ty` metadata"),
    ] {
        let mut fixture = Fixture::new(false);
        fixture.push_int_record("R", 4, 4, &[("x", 0, 32)]);
        fixture.bundle.records[0].fields[0].ty = cpp_ty;
        fixture.rust.records[0].fields[0].ty = None;
        let diags = fixture.check().report.diagnostics;
        assert_diag(&diags, code, msg);
        let has_unsup = has_diag(&diags, Code::UnsupportedType, "");
        assert_eq!(has_unsup, code == Code::UnsupportedType, "case=({code:?}, {msg:?}) {diags:?}");
    }

    let mut cpp_enum_ty = Fixture::new(false).cpp_int(32);
    if let CppType::Int { enum_id, enum_name, .. } = &mut cpp_enum_ty {
        (*enum_id, *enum_name) = (Some("enum.E".into()), Some("E".into()));
    }
    let rust_c_enum = RustType::CEnum { name: "E".into(), bits: 32, signed: false };
    let check_enum_binding = |rust_name: &str, is_transparent: bool, rust_ty: RustType| {
        let mut fixture = Fixture::new(false);
        fixture.push_enum("enum.E", "E", rust_name, is_transparent);
        let pass = AbiPassing::DirectInt { bits: 32 };
        fixture.push_unary_fn("f", cpp_enum_ty.clone(), rust_ty, pass);
        fixture.check()
    };

    let res_unmatched = check_enum_binding("Other", false, rust_c_enum.clone());
    let unmatched_c_enum_diags = &res_unmatched.report.diagnostics;
    assert_eq!(unmatched_c_enum_diags.len(), 1, "{unmatched_c_enum_diags:?}");
    let d = unmatched_c_enum_diags;
    assert_diag(d, Code::MissingAbiField, "requires a unique `rust_ffi.enums`");
    assert!(!has_diag(d, Code::EnumTypeMismatch, ""));
    assert!(!has_diag(d, Code::MissingAbiField, "parity"));

    let rust_closed_enum = RustType::Enum { name: "ClE".into(), bits: 32, signed: false };
    let res_closed = check_enum_binding("ClE", true, rust_closed_enum);
    let closed_transparent_diags = &res_closed.report.diagnostics;
    assert_diag(closed_transparent_diags, Code::EnumTypeMismatch, "is_transparent_wrapper: true");
    assert!(!has_diag(closed_transparent_diags, Code::MissingAbiField, ""));

    let matched_outcome = check_enum_binding("E", true, rust_c_enum);
    assert!(matched_outcome.report.ok && matched_outcome.matched_enums.len() == 1);
    assert!(emit_c_asserts(&matched_outcome).unwrap().contains("sizeof(enum E) == 4"));
}

#[test]
fn const_ref_mutability_matched_exports_and_sysv_boundary_edges() {
    let cpp_rec_ty = |id: &str| CppType::Record { id: id.into() };
    let rust_rec_ty = |name: &str| RustType::Record { name: name.into() };
    let cpp_const_ref = |id: &str| CppType::Ref {
        pointee: Box::new(cpp_rec_ty(id)),
        is_const: true,
        is_rvalue: false,
        may_alias: false,
    };
    let rust_ptr = |ty, c, nn| RustType::Ptr { pointee: Box::new(ty), is_const: c, non_null: nn };
    let check_const_ref = |has_mutable: Option<bool>, non_null: bool| {
        let mut fixture = Fixture::new(true);
        fixture.push_int_record("U", 4, 4, &[("x", 0, 32)]);
        let rec = &mut fixture.bundle.records[0];
        (rec.has_mutable, rec.is_cxx_record) = (has_mutable, true);
        let u_ref = cpp_const_ref("struct.U");
        let u_ptr = rust_ptr(rust_rec_ty("U"), true, non_null);
        fixture.push_unary_fn("f", u_ref, u_ptr, AbiPassing::DirectPtr);
        fixture.check().report.diagnostics
    };
    let nullable_const_ref_diags = check_const_ref(None, false);
    assert_diag(&nullable_const_ref_diags, Code::PointerMutOrNullMismatch, "nullable");
    assert!(!has_diag(&nullable_const_ref_diags, Code::MissingAbiField, "has_mutable"));
    assert_diag(&check_const_ref(None, true), Code::MissingAbiField, "has_mutable");

    for inner_mutable in [true, false] {
        let mut fixture = Fixture::new(true);
        fixture.push_int_record("M", 4, 4, &[("x", 0, 32)]);
        fixture.push_int_record("O", 8, 4, &[("a", 0, 64)]);
        fixture.bundle.records[1].fields[0].ty =
            CppType::Array { elem: Box::new(cpp_rec_ty("struct.M")), len: 2 };
        fixture.rust.records[1].fields[0].ty =
            Some(RustType::Array { elem: Box::new(rust_rec_ty("M")), len: 2 });
        for (rec, hm) in fixture.bundle.records.iter_mut().zip([Some(inner_mutable), Some(false)]) {
            (rec.has_mutable, rec.is_cxx_record) = (hm, true);
        }
        let (ref_ty, ptr_ty) = (cpp_const_ref("struct.O"), rust_ptr(rust_rec_ty("O"), true, true));
        fixture.push_unary_fn("f", ref_ty, ptr_ty, AbiPassing::DirectPtr);
        let outcome = fixture.check();
        let diags = &outcome.report.diagnostics;
        assert_eq!(outcome.report.ok, !inner_mutable, "inner={inner_mutable} {diags:?}");
        let has_mut = has_diag(diags, Code::PointerMutOrNullMismatch, "`mutable`");
        assert_eq!(has_mut, inner_mutable, "inner={inner_mutable} {diags:?}");
    }

    let mut exports_fixture = Fixture::new(false);
    let (cpp_u32, pass_32) = (exports_fixture.cpp_int(32), AbiPassing::DirectInt { bits: 32 });
    exports_fixture.push_unary_fn("exp", cpp_u32.clone(), rust_uint(64), pass_32.clone());
    exports_fixture.push_unary_fn("imp", cpp_u32, rust_uint(32), pass_32);
    exports_fixture.bundle.functions[1].is_definition = true;
    (exports_fixture.rust.functions[1].direction, exports_fixture.rust.functions[1].abi) =
        (FfiDirection::Import, RustAbi::CUnwind);
    assert!(exports_fixture.check().matched_exports.is_empty());
    let exp_c64 = exports_fixture.cpp_int(64);
    exports_fixture.bundle.functions[0].params[0].ty = exp_c64;
    let pass_64 = AbiPassing::DirectInt { bits: 64 };
    exports_fixture.bundle.functions[0].abi_witness.param_passing[0] = pass_64.clone();
    assert_eq!(exports_fixture.check().matched_exports.len(), 1);

    let direct_other = |desc: &str| AbiPassing::DirectOther { desc: desc.into() };
    let byval = AbiPassing::Indirect { byval: true };
    let sysv_diags = |tr: Option<&str>, sz: u64, fs: &[(&str, u64, u64)], pass: AbiPassing| {
        let mut fixture = Fixture::new(false);
        if let Some(t) = tr {
            (fixture.bundle.target_triple, fixture.rust.target_triple) = (t.into(), Some(t.into()));
        }
        fixture.push_int_record("S", sz, 8, fs);
        fixture.push_unary_fn("f", cpp_rec_ty("struct.S"), rust_rec_ty("S"), pass);
        fixture.check().report.diagnostics
    };
    let fields_16 = &[("a", 0, 64), ("b", 64, 64)];
    let reg_diags = sysv_diags(None, 16, fields_16, byval.clone());
    assert_diag(&reg_diags, Code::AbiPassingMismatch, "expects register passing");
    let witness_diags = sysv_diags(None, 16, fields_16, direct_other("i64, i64"));
    assert_diag(&witness_diags, Code::MissingAbiField, "explicit Rust `abi_witness`");

    let cpp_void_ptr = CppType::Ptr {
        pointee: Box::new(CppType::Void),
        is_const: false,
        is_restrict: false,
        may_alias: false,
    };
    let rust_void_ptr = rust_ptr(RustType::Void, false, false);
    // Unaligned pointer at byte 4 forces pass-by-memory on SysV x86-64.
    let ptr_cases =
        [(16, 8, 64, direct_other("i64, ptr"), true), (12, 1, 32, byval.clone(), false)];
    for (size, align, first_bits, pass, expect_missing) in ptr_cases {
        let mut fixture = Fixture::new(false);
        fixture.push_int_record("P", size, align, &[("a", 0, first_bits), ("p", first_bits, 64)]);
        fixture.bundle.records[0].fields[1].ty = cpp_void_ptr.clone();
        fixture.rust.records[0].fields[1].ty = Some(rust_void_ptr.clone());
        fixture.push_unary_fn("f", cpp_rec_ty("struct.P"), rust_rec_ty("P"), pass);
        let diags = fixture.check().report.diagnostics;
        let miss = has_diag(&diags, Code::MissingAbiField, "explicit Rust");
        assert_eq!(miss, expect_missing, "size={size} align={align} bits={first_bits} {diags:?}");
        assert!(!has_diag(&diags, Code::AbiPassingMismatch, ""), "size={size} {diags:?}");
    }

    // Element 1 at byte 5 misaligns its u32; a 1-element array stays aligned.
    for (array_len, pass, expect_ok) in [(1u64, direct_other("i40"), false), (2, byval, true)] {
        let mut fixture = Fixture::new(false);
        fixture.push_int_record("P5", 5, 1, &[("a", 0, 32), ("b", 32, 8)]);
        fixture.push_int_record("One", 5 * array_len, 1, &[("arr", 0, 64)]);
        let arr_c = CppType::Array { elem: Box::new(cpp_rec_ty("struct.P5")), len: array_len };
        let arr_r = RustType::Array { elem: Box::new(rust_rec_ty("P5")), len: array_len };
        fixture.bundle.records[1].fields[0].ty = arr_c;
        fixture.rust.records[1].fields[0] = rust_field("arr", 0, Some(5 * array_len), Some(arr_r));
        fixture.push_unary_fn("f", cpp_rec_ty("struct.One"), rust_rec_ty("One"), pass);
        let diags = fixture.check().report.diagnostics;
        let miss = has_diag(&diags, Code::MissingAbiField, "explicit Rust");
        assert_eq!(miss, !expect_ok, "array_len={array_len} {diags:?}");
        assert!(!has_diag(&diags, Code::AbiPassingMismatch, ""), "array_len={array_len} {diags:?}");
    }

    let fields_24 = &[("a", 0, 64), ("b", 64, 64), ("c", 128, 64)];
    for (triple, code, msg) in [
        ("x86_64-unknown-dragonfly", Code::AbiPassingMismatch, "SysV x86-64 classifies"),
        ("x86_64-unknown-elf", Code::AbiPassingMismatch, "SysV x86-64 classifies"),
        ("x86_64-unknown-uefi", Code::MissingAbiField, "only implemented for 64-bit System V"),
    ] {
        assert_diag(&sysv_diags(Some(triple), 24, fields_24, pass_64.clone()), code, msg);
    }
}

#[test]
fn print_type_sizes_single_variant_enum_and_c_enum_refs_edges() {
    let kind_text = "print-type-size type: `M`: 4 bytes, alignment: 4 bytes\n\
         print-type-size discriminant: 1 byte\nprint-type-size variant `M`: 3 bytes\n\
         print-type-size field `.0`: 1 byte\n\
         print-type-size type: `U`: 4 bytes, alignment: 4 bytes\n\
         print-type-size variant `U`: 4 bytes\nprint-type-size field `.0`: 4 bytes\n\
         print-type-size type: `Q`: 8 bytes, alignment: 4 bytes\n\
         print-type-size variant `Q`: 8 bytes\nprint-type-size field `.0`: 4 bytes\n\
         print-type-size field `.1`: 4 bytes";
    let parsed = parse_print_type_sizes(kind_text).unwrap();
    let kinds = (parsed[0].kind, parsed[1].kind, parsed[2].kind);
    assert_eq!(kinds, (TypeSizeKind::Enum, TypeSizeKind::SingleVariantOrUnion, TypeSizeKind::Enum));

    let mut fixture = Fixture::new(false);
    fixture.rust.enums.clear();
    let ce = |n: &str| RustType::CEnum { name: n.into(), bits: 32, signed: false };
    let ce_ptr = |n| RustType::Ptr { pointee: Box::new(ce(n)), is_const: true, non_null: false };
    fixture.push_int_record("H", 24, 8, &[("p", 0, 64), ("a", 64, 64), ("l", 128, 64)]);
    let flds = &mut fixture.rust.records[0].fields;
    flds[0].ty = Some(ce_ptr("P"));
    flds[1].ty = Some(RustType::Array { elem: Box::new(ce("A")), len: 2 });
    flds[2] = rust_field("l", 128, None, Some(RustType::CLong));
    let cross_text = "print-type-size type: `H`: 24 bytes, alignment: 8 bytes\n\
         print-type-size field `.p`: 8 bytes, offset: 0 bytes\n\
         print-type-size field `.a`: 8 bytes, offset: 8 bytes\n\
         print-type-size field `.l`: 8 bytes, offset: 16 bytes\n\
         print-type-size type: `P`: 4 bytes, alignment: 4 bytes\n\
         print-type-size variant `V`: 4 bytes\n\
         print-type-size type: `A`: 4 bytes, alignment: 4 bytes\n\
         print-type-size variant `V`: 4 bytes";
    let cross_recs = parse_print_type_sizes(cross_text).unwrap();
    let diags = cross_check_print_type_sizes(&fixture.rust, &cross_recs);
    let has_mm =
        |s: &str| diags.iter().any(|d| d.subject == s && d.code == Code::PrintTypeSizesMismatch);
    assert!(has_mm("c_enum:P") && has_mm("c_enum:A") && diags.len() == 2, "{diags:?}");
}
