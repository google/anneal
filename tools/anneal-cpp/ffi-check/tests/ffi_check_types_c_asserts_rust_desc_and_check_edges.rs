// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case coverage for `anneal_ffi_check`: CLI `--map`/`--help` flags,
//! `print-type-sizes` ambiguous/short lookup and field/padding parity, Lean
//! `nullptr_t` rendering, duplicate record resolution, opaque call flags,
//! triple pointer/long width inference, and `emit_c_asserts` C integer types.

#![forbid(unsafe_code)]

use std::process::Command;

use anneal_ffi_check::{
    check::{inferred_target_c_long_bits, inferred_target_pointer_width_bits},
    check_ffi,
    cpp_bundle::CppType,
    cross_check_print_type_sizes, cross_check_print_type_sizes_with_bundle, emit_c_asserts,
    emit_lean_parity, parse_cpp_bundle, parse_print_type_sizes, parse_rust_descriptor_json,
    CheckOutcome, DiagnosticCode, MatchedExport,
};

fn make_cpp_bundle(extra_rec: &str, fn_body: &str) -> String {
    format!(
        r#"{{"schema_version":1,"tu_main_file":"hdr.h",
        "target_triple":"x86_64-unknown-linux-gnu",
        "lang_policy":{{"char_is_signed":true,"c_long_bits":64,"exceptions_enabled":false,
        "fast_math":false,"is_cplusplus":false,"lang_standard":"c11","little_endian":true,
        "pointer_width_bits":64,"signed_overflow":"iso_ub","strict_aliasing":true}},
        "records":[{{"id":"struct.Pair","name":"Pair","is_union":false,"size_bytes":4,
        "align_bytes":4,"fields":[{{"name":"val","offset_bits":0,"bit_width":null,"is_const":false,
        "ty":{{"kind":"int","bits":32,"signed":false,"is_char_like":false}}}}]}}{extra_rec}],
        "enums":[],"functions":[{{"symbol":"f_ext","unmangled_name":"f_ext",
        "is_extern_c":true,"is_definition":true,"is_variadic":false,"has_prototype":true,
        "return_ty":{{"kind":"void"}},"params":[],
        "abi_witness":{{"cc":"c","return_passing":{{"kind":"ignore"}},"param_passing":[]}},
        "body_stmt":{fn_body}}}]}}"#
    )
}

fn make_rust_desc(extra_rec: &str) -> String {
    format!(
        r#"{{"schema_version":1,"target_triple":"x86_64-unknown-linux-gnu",
        "pointer_width_bits":64,"c_char_is_signed":true,"c_long_bits":64,
        "records":[{{"rust_name":"Pair","cpp_record":"struct.Pair","repr":"C","size_bytes":4,
        "align_bytes":4,"fields":[{{"name":"val","offset_bytes":0,"size_bytes":4,
        "ty":{{"kind":"int","bits":32,"signed":false}}}}]}}{extra_rec}],
        "enums":[],"functions":[]}}"#
    )
}

fn c_int(bits: u64, signed: bool) -> CppType {
    CppType::Int {
        bits,
        signed,
        is_char_like: false,
        enum_id: None,
        enum_name: None,
        c_spelling: None,
    }
}

fn base_outcome() -> CheckOutcome {
    let cpp = parse_cpp_bundle(&make_cpp_bundle("", "null")).unwrap();
    let rust = parse_rust_descriptor_json(&make_rust_desc("")).unwrap();
    let outcome = check_ffi(&cpp, &rust);
    assert!(outcome.report.ok, "unexpected diagnostics: {:?}", outcome.report.diagnostics);
    outcome
}

#[test]
fn cli_help_and_map_flag_validation_edges() {
    let bin = env!("CARGO_BIN_EXE_anneal-ffi-check");

    for flag in ["-h", "--help"] {
        let out = Command::new(bin).arg(flag).output().expect("spawn ffi-check");
        assert!(out.status.success(), "{flag} failed: {:?}", out.status);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("--cpp-bundle"), "missing usage text for {flag}: {stdout}");
    }

    for (arg, needle) in [
        ("Foo:Bar", "invalid --map"),
        ("=Bar", "empty name in mapping"),
        ("Foo=", "empty name in mapping"),
    ] {
        let out = Command::new(bin).args(["--map", arg]).output().expect("spawn ffi-check");
        assert!(!out.status.success(), "--map {arg} unexpectedly succeeded");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(needle), "expected `{needle}` in `{stderr}`");
    }
}

#[test]
fn print_type_sizes_lookup_short_ambiguous_missing_field_and_interior_pad() {
    let rust_desc = parse_rust_descriptor_json(&make_rust_desc("")).unwrap();

    // Ambiguous exact rust_name records in print-type-sizes output.
    let ambig_ts = parse_print_type_sizes(
        "print-type-size type: `Pair`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.val`: 4 bytes\n\
         print-type-size type: `Pair`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.val`: 4 bytes\n",
    )
    .unwrap();
    let diags = cross_check_print_type_sizes(&rust_desc, &ambig_ts);
    assert!(
        diags.iter().any(|d| d.code == DiagnosticCode::PrintTypeSizesMismatch
            && d.message.contains("matches multiple")),
        "missing ambiguous lookup diagnostic: {diags:?}"
    );

    // Unique short-name match (`m::Pair` -> `Pair`) succeeds cleanly.
    let short_ts = parse_print_type_sizes(
        "print-type-size type: `m::Pair`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.val`: 4 bytes\n",
    )
    .unwrap();
    let diags = cross_check_print_type_sizes(&rust_desc, &short_ts);
    assert!(diags.is_empty(), "expected short-name lookup to succeed: {diags:?}");

    // Descriptor field absent from rustc print-type-sizes emits mismatch.
    let missing_field_ts = parse_print_type_sizes(
        "print-type-size type: `Pair`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.other`: 4 bytes\n",
    )
    .unwrap();
    let diags = cross_check_print_type_sizes(&rust_desc, &missing_field_ts);
    assert!(
        diags.iter().any(|d| d.code == DiagnosticCode::PrintTypeSizesMismatch
            && d.message.contains("is absent from rustc print-type-sizes")),
        "missing absent-field diagnostic: {diags:?}"
    );

    // Uncovered interior padding emits InteriorPaddingExposed (not Tail).
    let interior_pad_desc = parse_rust_descriptor_json(
        r#"{"schema_version":1,"target_triple":"x86_64-unknown-linux-gnu",
        "pointer_width_bits":64,"c_char_is_signed":true,"c_long_bits":64,
        "records":[{"rust_name":"Padded","cpp_record":"struct.Padded","repr":"C","size_bytes":8,
        "align_bytes":4,"is_union":false,"fields":[
        {"name":"a","offset_bytes":0,"size_bytes":1,"ty":{"kind":"int","bits":8,"signed":false}},
        {"name":"b","offset_bytes":4,"size_bytes":4,"ty":{"kind":"int","bits":32,"signed":false}}
        ]}],"enums":[],"functions":[]}"#,
    )
    .unwrap();
    let interior_ts = parse_print_type_sizes(
        "print-type-size type: `Padded`: 8 bytes, alignment: 4 bytes\n\
         print-type-size     field `.a`: 1 bytes\n\
         print-type-size     padding: 3 bytes\n\
         print-type-size     field `.b`: 4 bytes\n",
    )
    .unwrap();
    let diags = cross_check_print_type_sizes(&interior_pad_desc, &interior_ts);
    assert!(
        diags.iter().any(|d| d.code == DiagnosticCode::InteriorPaddingExposed),
        "expected InteriorPaddingExposed, got: {diags:?}"
    );
}

#[test]
fn cpp_bundle_duplicate_id_opaque_call_and_duplicate_rust_record_guards() {
    // Duplicate CppRecord id fails closed during cross-check resolution.
    let dup_cpp_json = make_cpp_bundle(
        r#",{"id":"struct.Dup","name":"Alias","is_union":false,"size_bytes":4,
        "align_bytes":4,"fields":[]},
        {"id":"struct.Dup","name":"Other","is_union":false,"size_bytes":4,
        "align_bytes":4,"fields":[]}"#,
        "null",
    );
    let dup_cpp = parse_cpp_bundle(&dup_cpp_json).unwrap();
    let outer_rust = parse_rust_descriptor_json(&make_rust_desc(
        r#",{"rust_name":"Inner","cpp_record":"struct.Dup","repr":"C","size_bytes":4,
        "align_bytes":4,"is_union":false,"fields":[]},
        {"rust_name":"Outer","cpp_record":"struct.Pair","repr":"C","size_bytes":4,
        "align_bytes":4,"is_union":false,"fields":[
        {"name":"sub","offset_bytes":0,"ty":{"kind":"record","name":"Alias"}}]}"#,
    ))
    .unwrap();
    let ts_outer = parse_print_type_sizes(
        "print-type-size type: `Pair`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.val`: 4 bytes\n\
         print-type-size type: `Inner`: 4 bytes, alignment: 4 bytes\n\
         print-type-size type: `Outer`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.sub`: 4 bytes\n",
    )
    .unwrap();
    let diags = cross_check_print_type_sizes_with_bundle(&outer_rust, &ts_outer, Some(&dup_cpp));
    assert!(
        diags.iter().any(|d| d.code == DiagnosticCode::PrintTypeSizesMismatch
            && d.message.contains("cannot cross-check field size")),
        "expected duplicate CppRecord id to block field resolution: {diags:?}"
    );

    // Call expression missing `callee_symbol` marks function as opaque call.
    let opaque_json = make_cpp_bundle(
        "",
        r#"{"kind":"compound","stmts":[{"kind":"expr_stmt","expr":{
        "kind":"call","is_indirect":false,"is_virtual":false}}]}"#,
    );
    assert!(parse_cpp_bundle(&opaque_json).unwrap().functions[0].has_opaque_call);
    let direct_json = make_cpp_bundle(
        "",
        r#"{"kind":"compound","stmts":[{"kind":"expr_stmt","expr":{
        "kind":"call","is_indirect":false,"is_virtual":false,"callee_symbol":"helper"}}]}"#,
    );
    assert!(!parse_cpp_bundle(&direct_json).unwrap().functions[0].has_opaque_call);

    // Duplicate `rust_name` fails closed in resolve_rust_record via
    // MissingAbiField when referenced by a function signature.
    let dup_cpp_fn = r#"{"schema_version":1,"tu_main_file":"hdr.h",
        "target_triple":"x86_64-unknown-linux-gnu",
        "lang_policy":{"char_is_signed":true,"c_long_bits":64,"exceptions_enabled":false,
        "fast_math":false,"is_cplusplus":false,"lang_standard":"c11","little_endian":true,
        "pointer_width_bits":64,"signed_overflow":"iso_ub","strict_aliasing":true},
        "records":[{"id":"struct.Dup","name":"Dup","is_union":false,"size_bytes":4,
        "align_bytes":4,"fields":[{"name":"val","offset_bits":0,"bit_width":null,"is_const":false,
        "ty":{"kind":"int","bits":32,"signed":false,"is_char_like":false}}]}],
        "enums":[],"functions":[{"symbol":"take_dup","unmangled_name":"take_dup",
        "is_extern_c":true,"is_definition":false,"is_variadic":false,"has_prototype":true,
        "return_ty":{"kind":"void"},
        "params":[{"name":"d","ty":{"kind":"record","id":"struct.Dup"}}],
        "abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},
        "param_passing":[{"kind":"direct_int","bits":32}]}}]}"#;
    let dup_rust_fn = r#"{"schema_version":1,"target_triple":"x86_64-unknown-linux-gnu",
        "pointer_width_bits":64,"c_char_is_signed":true,"c_long_bits":64,
        "records":[
        {"rust_name":"Dup","cpp_record":"struct.Dup","repr":"C","size_bytes":4,"align_bytes":4,
        "is_union":false,"fields":[{"name":"val","offset_bytes":0,"size_bytes":4,
        "ty":{"kind":"int","bits":32,"signed":false}}]},
        {"rust_name":"Dup","cpp_record":"struct.Dup","repr":"C","size_bytes":4,"align_bytes":4,
        "is_union":false,"fields":[{"name":"val","offset_bytes":0,"size_bytes":4,
        "ty":{"kind":"int","bits":32,"signed":false}}]}],
        "enums":[],"functions":[{"rust_name":"take_dup","cpp_symbol":"take_dup",
        "direction":"export","abi":"C","return_ty":{"kind":"void"},
        "params":[{"name":"d","ty":{"kind":"record","name":"Dup"}}],
        "abi_witness":{"return_passing":{"kind":"ignore"},
        "param_passing":[{"kind":"direct_int","bits":32}]}}]}"#;
    let res = check_ffi(
        &parse_cpp_bundle(dup_cpp_fn).unwrap(),
        &parse_rust_descriptor_json(dup_rust_fn).unwrap(),
    );
    assert!(!res.report.ok);
    assert!(
        res.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::MissingAbiField
            && d.message.contains("no layout entry in `rust_ffi.records`")),
        "expected MissingAbiField on duplicate rust_name: {:?}",
        res.report.diagnostics
    );
}

#[test]
fn lean_nullptr_c_asserts_scalar_types_and_triple_width_inference() {
    let mut outcome = base_outcome();

    // Render `CppType::NullPtrT` inside MatchedRecord field in Lean output.
    outcome.matched_records[0].cpp.fields[0].ty = CppType::NullPtrT;
    let lean = emit_lean_parity("TestMod", "x86_64-unknown-linux-gnu", &outcome.matched_records)
        .expect("emit_lean_parity succeeds");
    assert!(
        lean.contains("(CppTy.ptr CppTy.void false false false)"),
        "missing nullptr in:\n{lean}"
    );

    // Emit i8, i16, and u16 C integer types when `c_spelling` is None.
    let cpp_fn = parse_cpp_bundle(&make_cpp_bundle("", "null")).unwrap().functions.pop().unwrap();
    let rust_fn = parse_rust_descriptor_json(
        r#"{"schema_version":1,"target_triple":"x86_64-unknown-linux-gnu",
        "pointer_width_bits":64,"c_char_is_signed":true,"c_long_bits":64,
        "records":[],"enums":[],"functions":[{
        "rust_name":"ex","cpp_symbol":"f_ext","direction":"export","abi":"C",
        "return_ty":{"kind":"int","bits":16,"signed":true},"params":[
        {"name":"a","ty":{"kind":"int","bits":8,"signed":true}},
        {"name":"b","ty":{"kind":"int","bits":16,"signed":false}}],
        "abi_witness":{"return_passing":{"kind":"direct_int","bits":16},"param_passing":[
        {"kind":"direct_int","bits":8},{"kind":"direct_int","bits":16}]}}]}"#,
    )
    .unwrap()
    .functions
    .pop()
    .unwrap();
    let mut c_fn = cpp_fn;
    c_fn.return_ty = c_int(16, true);
    c_fn.params = vec![
        anneal_ffi_check::cpp_bundle::CppParam {
            name: "a".into(),
            ty: c_int(8, true),
            is_this: false,
            dtor_symbol: None,
        },
        anneal_ffi_check::cpp_bundle::CppParam {
            name: "b".into(),
            ty: c_int(16, false),
            is_this: false,
            dtor_symbol: None,
        },
    ];
    let mut c_out = base_outcome();
    c_out.matched_exports.push(MatchedExport { rust: rust_fn, cpp: c_fn });
    let c_src = emit_c_asserts(&c_out).expect("emit_c_asserts succeeds");
    assert!(c_src.contains("\nint16_t f_ext(int8_t, uint16_t);"), "missing decl in:\n{c_src}");

    // Target triple inference for x32/ilp32 pointer width and 32-bit c_long.
    assert_eq!(inferred_target_pointer_width_bits("x86_64-unknown-linux-gnux32"), Some(32));
    assert_eq!(inferred_target_c_long_bits("i686-unknown-linux-gnu"), Some(32));
}
