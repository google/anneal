// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Hardening tests for `anneal_ffi_check::emit_c_asserts`, covering target
//! policy checks, record/enum/export validation, declarator and C-spelling
//! formatting, escaping/bidi/trigraph guards, and unique witness naming.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    check_ffi,
    cpp_bundle::{CppParam, CppType},
    emit_c_asserts, parse_cpp_bundle, parse_rust_descriptor_json,
    rust_desc::{RustParam, RustType},
    CheckOutcome, MatchedExport, ParseError,
};

fn base_outcome(is_cplusplus: bool) -> CheckOutcome {
    let cpp_json = r#"{"schema_version":1,"tu_main_file":"sub/dir-1.h",
        "target_triple":"x86_64-unknown-linux-gnu",
        "lang_policy":{"char_is_signed":true,"c_long_bits":64,"exceptions_enabled":false,
        "fast_math":false,"is_cplusplus":false,"lang_standard":"c11","little_endian":true,
        "pointer_width_bits":64,"signed_overflow":"iso_ub","strict_aliasing":true},
        "records":[{"id":"struct.Pair","name":"Pair","is_union":false,"size_bytes":4,
        "align_bytes":4,"fields":[{"name":"val","offset_bits":0,"bit_width":null,"is_const":false,
        "ty":{"kind":"int","bits":32,"signed":false,"is_char_like":false}}]}],
        "enums":[{"id":"enum.Mode","name":"Mode","is_fixed":false,"is_scoped":false,
        "bits":32,"signed":false,"enumerators":[{"name":"MODE_A","value_str":"0"}]}],
        "functions":[{"symbol":"take_void","unmangled_name":"take_void",
        "is_extern_c":true,"is_definition":false,"is_variadic":false,"has_prototype":true,
        "return_ty":{"kind":"void"},"params":[],
        "abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},"param_passing":[]}}]}"#;
    let rust_json = r#"{"schema_version":1,"target_triple":"x86_64-unknown-linux-gnu",
        "pointer_width_bits":64,"c_char_is_signed":true,"c_long_bits":64,
        "records":[{"rust_name":"Pair","cpp_record":"struct.Pair","repr":"C","size_bytes":4,
        "align_bytes":4,"fields":[{"name":"val","offset_bytes":0,"size_bytes":4,
        "ty":{"kind":"int","bits":32,"signed":false}}]}],
        "enums":[{"rust_name":"Mode","cpp_name":"enum.Mode","repr_bits":32,"repr_signed":false,
        "is_transparent_wrapper":true}],
        "functions":[{"rust_name":"take_void","cpp_symbol":"take_void","direction":"export",
        "abi":"C","return_ty":{"kind":"void"},"params":[],
        "abi_witness":{"return_passing":{"kind":"ignore"},"param_passing":[]}}]}"#;
    let mut outcome = check_ffi(
        &parse_cpp_bundle(cpp_json).unwrap(),
        &parse_rust_descriptor_json(rust_json).unwrap(),
    );
    assert!(outcome.report.ok, "unexpected diagnostics: {:?}", outcome.report.diagnostics);
    if is_cplusplus {
        outcome.target_policy.is_cplusplus = true;
        outcome.matched_records[0].cpp.qualified_name = Some("api::Pair".to_owned());
        outcome.matched_enums[0].cpp.qualified_name = Some("api::Mode".to_owned());
        outcome.matched_enums[0].cpp.is_scoped = Some(true);
        outcome.matched_exports[0].cpp.qualified_name = Some("api::take_void".to_owned());
    }
    outcome
}

fn c_int(bits: u64, signed: bool, c_spelling: Option<&str>) -> CppType {
    CppType::Int {
        bits,
        signed,
        is_char_like: false,
        enum_id: None,
        enum_name: None,
        c_spelling: c_spelling.map(str::to_owned),
    }
}

fn c_ptr(pointee: CppType, is_const: bool, is_restrict: bool) -> CppType {
    CppType::Ptr { pointee: Box::new(pointee), is_const, is_restrict, may_alias: false }
}

fn r_ptr(pointee: RustType, is_const: bool, non_null: bool) -> RustType {
    RustType::Ptr { pointee: Box::new(pointee), is_const, non_null }
}

fn r_int(bits: u64, signed: bool) -> RustType {
    RustType::Int { bits, signed }
}

fn assert_emit_err(label: &str, outcome: &CheckOutcome, needle: &str) {
    let err = emit_c_asserts(outcome).expect_err(label);
    let ParseError::Schema(msg) = err else {
        panic!("{label}: expected Schema error, got {err:?}");
    };
    assert!(msg.contains(needle), "{label}: expected `{needle}`, got `{msg}`");
}

fn with_export_types(
    base: &CheckOutcome,
    param_rust: RustType,
    param_cpp: CppType,
    ret_rust: RustType,
    ret_cpp: CppType,
) -> CheckOutcome {
    let mut out = base.clone();
    let exp = &mut out.matched_exports[0];
    exp.rust.params = vec![RustParam {
        name: "arg".to_owned(),
        ty: param_rust,
        safety_pre_requires_write: false,
    }];
    exp.cpp.params =
        vec![CppParam { name: "arg".to_owned(), ty: param_cpp, is_this: false, dtor_symbol: None }];
    exp.rust.return_ty = ret_rust;
    exp.cpp.return_ty = ret_cpp;
    out
}

#[test]
fn policy_sections_header_guard_and_text_sanitization_edges() {
    let base = base_outcome(false);

    let mut failed = base.clone();
    failed.report.ok = false;
    assert_emit_err("failing report", &failed, "refusing to emit C assertion header for a failing");

    // Unsigned char, absent c_long_bits, empty sections, and header guards.
    let mut minimal = base.clone();
    minimal.target_policy.char_is_signed = false;
    minimal.target_policy.c_long_bits = None;
    minimal.matched_records.clear();
    minimal.matched_enums.clear();
    minimal.matched_exports.clear();
    let hdr = emit_c_asserts(&minimal).unwrap();
    assert!(hdr.contains("CHAR_MIN == 0") && !hdr.contains("CHAR_MIN < 0"));
    assert!(!hdr.contains("sizeof(long)") && !hdr.contains("/* Enum size assertions */"));
    assert!(!hdr.contains("/* Record layout assertions */"));
    assert!(!hdr.contains("/* Export prototype witnesses */"));
    let ifndef_line = hdr.lines().find(|line| line.starts_with("#ifndef ")).unwrap();
    let guard = ifndef_line.strip_prefix("#ifndef ").unwrap();
    assert!(
        guard.starts_with("ANNEAL_FFI_ASSERTS_") && hdr.contains(&format!("#define {guard}\n"))
    );
    assert!(hdr.contains(&format!("#endif /* {guard} */")));

    // Comment delimiters, trigraphs, control chars, and bidi chars fail closed.
    for (label, bad_triple, needle) in [
        ("close comment", "x86*/64", "disallowed C comment delimiter or trigraph"),
        ("open comment", "x86/*64", "disallowed C comment delimiter or trigraph"),
        ("trigraph", "x86??/64", "disallowed C comment delimiter or trigraph"),
        ("nul", "x86\0_64", "disallowed control or bidi character U+0000"),
        ("control", "x86\x07_64", "disallowed control or bidi character U+0007"),
        ("bidi rlo", "x86\u{202E}64", "disallowed control or bidi character U+202E"),
        ("bom", "x86\u{FEFF}64", "disallowed control or bidi character U+FEFF"),
    ] {
        let mut out = base.clone();
        out.target_policy.target_triple = bad_triple.to_owned();
        assert_emit_err(label, &out, needle);
    }

    // String-literal escaping rejects control/bidi and escapes `\`, `"`, `?`.
    for bad_id in ["struct.Bad\0", "struct.Bad\u{202E}"] {
        let mut out = base.clone();
        out.matched_records[0].cpp.id = bad_id.to_owned();
        assert_emit_err("bad string id", &out, "C string literal contains disallowed control");
    }
    let mut escaped = base;
    escaped.matched_records[0].cpp.id = r#"struct.Esc\"?A"#.to_owned();
    let esc_hdr = emit_c_asserts(&escaped).unwrap();
    assert!(esc_hdr.contains(r#"sizeof(struct.Esc\\\"\?A)"#), "esc_hdr:\n{esc_hdr}");
}

#[test]
fn record_enum_export_and_identifier_validation_edges() {
    let base = base_outcome(false);

    // Union tag formatting in C mode emits `union Name`.
    let mut union_out = base.clone();
    union_out.matched_records[0].cpp.is_union = true;
    union_out.matched_records[0].cpp.name = "WordUnion".to_owned();
    union_out.matched_records[0].cpp.id = "union.WordUnion".to_owned();
    let union_hdr = emit_c_asserts(&union_out).unwrap();
    assert!(union_hdr.contains("sizeof(union WordUnion) == 4"));
    assert!(union_hdr.contains("offsetof(union WordUnion, val) == 0"));

    // Record, field, enum, and export identifier/alignment negative checks.
    for (label, mutate, needle) in [
        ("unnamed record", 0usize, "unnamed anonymous struct/union"),
        ("empty field", 1, "unnamed field in `struct.Pair`"),
        ("bitfield offset", 2, "non-byte-aligned field `struct.Pair.val`"),
        ("digit field", 3, "not a valid C/C++ identifier"),
        ("unnamed enum", 4, "unnamed anonymous enum"),
        ("0-bit enum", 5, "with width 0 bits"),
        ("12-bit enum", 6, "with width 12 bits"),
        ("empty fn", 7, "export function name cannot be empty"),
        ("c qual fn", 8, "not a valid C/C++ identifier"),
    ] {
        let mut out = base.clone();
        match mutate {
            0 => out.matched_records[0].cpp.name.clear(),
            1 => out.matched_records[0].cpp.fields[0].name.clear(),
            2 => out.matched_records[0].cpp.fields[0].offset_bits = 3,
            3 => out.matched_records[0].cpp.fields[0].name = "1bad".to_owned(),
            4 => out.matched_enums[0].cpp.name.clear(),
            5 => out.matched_enums[0].cpp.bits = 0,
            6 => out.matched_enums[0].cpp.bits = 12,
            7 => out.matched_exports[0].cpp.unmangled_name.clear(),
            _ => out.matched_exports[0].cpp.unmangled_name = "ns::f".to_owned(),
        }
        assert_emit_err(label, &out, needle);
    }

    let mut anon_enum = base.clone();
    anon_enum.matched_enums[0].cpp.is_anonymous_typedef = true;
    anon_enum.matched_enums[0].cpp.name = "AnonEnum".to_owned();
    let anon_hdr = emit_c_asserts(&anon_enum).unwrap();
    assert!(anon_hdr.contains("sizeof(AnonEnum) == 4"));
    assert!(!anon_hdr.contains("sizeof(enum AnonEnum)"));

    let c_hdr = emit_c_asserts(&base).unwrap();
    assert!(c_hdr.contains("#if !defined(__cplusplus)"));
    assert!(c_hdr.contains("sizeof(long) * CHAR_BIT == 64"));
    assert!(c_hdr.contains("Wincompatible-function-pointer-types"));
    assert!(c_hdr.contains("anneal_proto_take_void)(void) = &take_void;"));
    assert!(c_hdr.contains("void take_void(void);"));

    let cxx_hdr = emit_c_asserts(&base_outcome(true)).unwrap();
    assert!(!cxx_hdr.contains("#if !defined(__cplusplus)"));
    assert!(!cxx_hdr.contains("Wincompatible-pointer-types"));
}

#[test]
fn declarator_base_type_c_spelling_and_opaque_record_edges() {
    let base_c = base_outcome(false);
    let base_cxx = base_outcome(true);

    // Array of const restrict ptr and `__int128` / `unsigned __int128`.
    let c_arr_ptr = with_export_types(
        &base_c,
        RustType::Array { len: 3, elem: Box::new(r_ptr(r_int(128, true), true, false)) },
        CppType::Array { len: 3, elem: Box::new(c_ptr(c_int(128, true, None), true, true)) },
        r_int(128, false),
        c_int(128, false, None),
    );
    let arr_hdr = emit_c_asserts(&c_arr_ptr).unwrap();
    assert!(arr_hdr.contains("const __int128 *ANNEAL_RESTRICT [3]"));
    assert!(arr_hdr.contains("static unsigned __int128 (*const ANNEAL_MAYBE_UNUSED"));

    // C++ rvalue ref and pointer-to-array (`(*)[N]` inner-`*` rule).
    let cxx_rref = with_export_types(
        &base_cxx,
        r_ptr(r_int(16, true), false, true),
        CppType::Ref {
            pointee: Box::new(c_int(16, true, Some("signed short int"))),
            is_const: false,
            is_rvalue: true,
            may_alias: false,
        },
        RustType::Bool,
        CppType::Bool,
    );
    let rref_hdr = emit_c_asserts(&cxx_rref).unwrap();
    assert!(rref_hdr.contains("anneal_proto_take_void)(signed short int &&)"));

    let ptr_to_arr = with_export_types(
        &base_c,
        r_ptr(RustType::Array { len: 2, elem: Box::new(r_int(8, false)) }, true, false),
        c_ptr(
            CppType::Array { len: 2, elem: Box::new(c_int(8, false, Some("unsigned char"))) },
            true,
            false,
        ),
        RustType::Void,
        CppType::Void,
    );
    assert!(emit_c_asserts(&ptr_to_arr).unwrap().contains("const unsigned char (*)[2]"));

    // Allowlisted `c_spelling` on CChar, CLong, CULong, Int, and defaults.
    for (rty, bits, signed, spelling, expected) in [
        (RustType::CChar, 8, true, None, "char"),
        (RustType::CChar, 8, true, Some("signed char"), "signed char"),
        (RustType::CLong, 64, true, None, "long"),
        (RustType::CLong, 64, true, Some("signed long long int"), "signed long long int"),
        (RustType::CULong, 64, false, None, "unsigned long"),
        (r_int(16, false), 16, false, Some("unsigned short int"), "unsigned short int"),
        (RustType::CULong, 64, false, Some("unsigned long long"), "unsigned long long"),
        (RustType::CULong, 64, false, Some("unsigned long long int"), "unsigned long long int"),
    ] {
        let out = with_export_types(
            &base_c,
            rty,
            c_int(bits, signed, spelling),
            RustType::Void,
            CppType::Void,
        );
        let hdr = emit_c_asserts(&out).unwrap();
        assert!(hdr.contains(&format!("anneal_proto_take_void)({expected})")));
    }

    // `Opaque` pointee (`Void` and `Record`) success cases.
    let opq_ok = with_export_types(
        &base_c,
        r_ptr(RustType::Opaque { name: "Ctx".to_owned() }, true, false),
        c_ptr(CppType::Record { id: "struct.Pair".to_owned() }, true, false),
        r_ptr(RustType::Opaque { name: "V".to_owned() }, false, false),
        c_ptr(CppType::Void, false, false),
    );
    let opq_hdr = emit_c_asserts(&opq_ok).unwrap();
    assert!(opq_hdr.contains("void *(*const ANNEAL_MAYBE_UNUSED"));
    assert!(opq_hdr.contains("(const struct Pair *)"));

    // Disallowed C integer spelling, invalid bit width, missing tags, mismatch.
    let mut ghost_enum = c_int(32, false, None);
    if let CppType::Int { ref mut enum_id, .. } = ghost_enum {
        *enum_id = Some("enum.Ghost".to_owned());
    }
    for (label, rty, cty, needle) in [
        (
            "bad spelling",
            RustType::CChar,
            c_int(8, true, Some("uint_fast8_t")),
            "unsupported canonical C integer spelling",
        ),
        (
            "24-bit int",
            RustType::Int { bits: 24, signed: true },
            c_int(24, true, None),
            "C integer type for 24-bit signed=true",
        ),
        (
            "missing opq",
            RustType::Opaque { name: "Missing".to_owned() },
            CppType::Record { id: "struct.Nope".to_owned() },
            "record `struct.Nope` not found in bundle",
        ),
        (
            "missing rec",
            RustType::Record { name: "Nope".to_owned() },
            CppType::Record { id: "struct.Nope".to_owned() },
            "record `struct.Nope` not found in bundle",
        ),
        (
            "missing enum id",
            RustType::Enum { name: "E".to_owned(), bits: 32, signed: false },
            c_int(32, false, None),
            "without C enum identity",
        ),
        (
            "missing enum tag",
            RustType::CEnum { name: "Missing".to_owned(), bits: 32, signed: false },
            ghost_enum,
            "enum `enum.Ghost` not found in bundle",
        ),
        ("pair mismatch", RustType::Bool, CppType::Void, "cannot emit C assertion type for Rust"),
    ] {
        let out = with_export_types(&base_c, rty, cty, RustType::Void, CppType::Void);
        assert_emit_err(label, &out, needle);
    }
}

#[test]
fn cxx_id_fallback_tags_and_unique_c_ident_edges() {
    let mut cxx = base_outcome(true);
    cxx.matched_records[0].cpp.qualified_name = None;
    cxx.matched_records[0].cpp.id = "struct.raw_ns::Leaf".to_owned();
    cxx.matched_enums[0].cpp.qualified_name = None;
    cxx.matched_enums[0].cpp.id = Some("enum.raw_ns::Tag".to_owned());

    // Duplicate/non-alnum/digit/empty symbols exercise unique_c_ident suffixes.
    let exp_base = cxx.matched_exports[0].clone();
    let make_exp = |sym: &str, expr_name: &str| -> MatchedExport {
        let mut e = exp_base.clone();
        e.cpp.symbol = sym.to_owned();
        e.cpp.qualified_name = Some(expr_name.to_owned());
        e.cpp.unmangled_name = expr_name.to_owned();
        e
    };
    cxx.matched_exports = vec![
        make_exp("dup", "api::dup_a"),
        make_exp("dup", "api::dup_b"),
        make_exp("dup", "api::dup_c"),
        make_exp("9start", "api::num_sym"),
        make_exp("", "api::empty_sym"),
        make_exp("a$b", "api::sym_san"),
    ];
    let hdr = emit_c_asserts(&cxx).unwrap();
    assert!(hdr.contains("sizeof(raw_ns::Leaf) == 4"));
    assert!(hdr.contains("sizeof(raw_ns::Tag) == 4"));
    assert!(!hdr.contains("sizeof(enum raw_ns::Tag)"));
    for pat in ["dup)", "dup_2)", "dup_3)", "fn_9start)", "fn_)", "a_b)"] {
        assert!(hdr.contains(&format!("anneal_proto_{pat}")), "missing `{pat}`");
    }
}
