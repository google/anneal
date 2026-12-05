// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeMap;

use anneal_ffi_check::{
    cpp_bundle::{CppField, CppRecord, CppType},
    emit_lean_parity,
    lean_emit::is_valid_lean_namespace,
    parse_cpp_bundle, parse_print_type_sizes, parse_rust_descriptor_json,
    print_type_sizes::TypeSizeKind,
    report::{DiagnosticCode, PaddingKind, ParseError},
    rust_desc::{RustAbi, RustField, RustRecord, RustType},
    verify_ffi_inputs, MatchedRecord,
};
use serde_json::{json, Value};

fn minimal_cpp_bundle(extra_records: Value, extra_funcs: Value) -> String {
    json!({
        "schema_version": 1,
        "tu_main_file": "abi.hpp",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "char_is_signed": true,
            "strict_aliasing": true,
            "signed_overflow": "ub",
            "exceptions_enabled": true,
            "fast_math": false,
            "little_endian": true
        },
        "records": extra_records,
        "enums": [],
        "functions": extra_funcs
    })
    .to_string()
}

fn minimal_rust_desc(records: Value) -> String {
    json!({
        "schema_version": 1,
        "target_triple": "x86_64-unknown-linux-gnu",
        "pointer_width_bits": 64,
        "c_char_is_signed": true,
        "records": records,
        "enums": [],
        "functions": []
    })
    .to_string()
}

fn sample_matched_record() -> MatchedRecord {
    let cpp = CppRecord {
        id: "struct.Pair".into(),
        name: "Pair".into(),
        is_union: false,
        size_bytes: 8,
        align_bytes: 4,
        is_packed: false,
        fields: vec![
            CppField {
                name: "a".into(),
                offset_bits: 0,
                bit_width: None,
                ty: CppType::Int { bits: 32, signed: true, is_char_like: false },
                is_const: Some(false),
            },
            CppField {
                name: "b".into(),
                offset_bits: 32,
                bit_width: None,
                ty: CppType::Int { bits: 8, signed: false, is_char_like: true },
                is_const: Some(true),
            },
        ],
        is_cxx_record: true,
        is_polymorphic: false,
        is_trivially_copyable: true,
        has_non_trivial_dtor: false,
        dtor_symbol: None,
        has_mutable: Some(false),
        bases: vec![],
    };
    let rust = RustRecord {
        rust_name: "PairRs".into(),
        cpp_record: "Pair".into(),
        repr: "C".into(),
        is_packed: Some(false),
        is_union: Some(false),
        size_bytes: 8,
        align_bytes: 4,
        fields: vec![
            RustField {
                name: "a".into(),
                offset_bits: 0,
                size_bytes: Some(4),
                ty: Some(RustType::Int { bits: 32, signed: true }),
                is_padding: false,
            },
            RustField {
                name: "b".into(),
                offset_bits: 32,
                size_bytes: Some(1),
                ty: Some(RustType::CChar),
                is_padding: false,
            },
        ],
        unread_padding_ranges: vec![],
    };
    MatchedRecord { cpp, rust }
}

#[test]
fn print_type_sizes_parser_and_layout_accounting_edges() {
    // Non-print-type-size noise, local/upvar skips, singular `byte`, generic
    // names, and explicit interior/tail padding parse cleanly.
    let raw = "\
        warning: unused variable\n\
        print-type-size type: `demo::GenPair<other::Tag>`: 8 bytes, alignment: 4 bytes\n\
        print-type-size     field `.first`: 2 bytes, alignment: 2 bytes\n\
        print-type-size     padding: 2 bytes\n\
        print-type-size     field `.flag`: 1 byte, offset: 4 bytes\n\
        print-type-size     end padding: 3 bytes\n\
        print-type-size type: `SingleU`: 4 bytes, alignment: 4 bytes\n\
        print-type-size     variant `SingleU`: 4 bytes\n\
        print-type-size     field `.x`: 4 bytes\n\
        print-type-size     local `.tmp`: 4 bytes\n\
        print-type-size     upvar `.cap`: 4 bytes\n\
        print-type-size type: `DistinctEnum`: 4 bytes, alignment: 4 bytes\n\
        print-type-size     variant `Only`: 4 bytes\n\
        print-type-size     field `.v`: 4 bytes\n";
    let recs = parse_print_type_sizes(raw).unwrap();
    assert_eq!(recs.len(), 3);
    assert_eq!(recs[0].short_name(), "GenPair<other::Tag>");
    assert_eq!(recs[0].base_short_name(), "GenPair");
    assert_eq!(recs[0].kind, TypeSizeKind::Struct);
    assert_eq!(recs[0].fields[1].explicit_offset, Some(4));
    assert_eq!(recs[0].padding[0].kind, PaddingKind::Interior);
    assert_eq!(recs[0].padding[1].kind, PaddingKind::Tail);
    assert_eq!(recs[1].kind, TypeSizeKind::SingleVariantOrUnion);
    assert_eq!(recs[2].kind, TypeSizeKind::Enum);

    let bad_inputs: &[(&str, &str)] = &[
        ("warning: nothing here\n", "no `print-type-size` records"),
        ("print-type-size     field `.a`: 4 bytes\n", "before any `type:` header"),
        ("print-type-size type: Foo: 4 bytes, alignment: 4 bytes\n", "backtick-quoted"),
        ("print-type-size type: `Foo: 4 bytes, alignment: 4 bytes\n", "missing closing"),
        ("print-type-size type: `Foo`: 4 bytes\n", "missing `, alignment:`"),
        ("print-type-size type: `Foo`: 4 bytes, bogus: 4 bytes\n", "expected `alignment:`"),
        ("print-type-size type: `Foo`: 4 widgets, alignment: 4 bytes\n", "<N> bytes"),
        ("print-type-size type: `Foo`: xyz bytes, alignment: 4 bytes\n", "invalid byte count"),
        (
            "print-type-size type: `F`: 4 bytes, alignment: 4 bytes\n\
             print-type-size     variant `Unclosed: 4 bytes\n",
            "unterminated backtick",
        ),
        (
            "print-type-size type: `F`: 4 bytes, alignment: 4 bytes\n\
             print-type-size     field `.a`: 4 bytes, foo: bar\n",
            "unknown field attribute",
        ),
        (
            "print-type-size type: `F`: 4 bytes, alignment: 4 bytes\n\
             print-type-size     mysterious: 1 byte\n",
            "unrecognized print-type-size entry",
        ),
        (
            "print-type-size type: `F`: 8 bytes, alignment: 4 bytes\n\
             print-type-size     field `.a`: 4 bytes\n",
            "field/padding byte sum",
        ),
        (
            "print-type-size type: `F`: 18446744073709551615 bytes, alignment: 1 byte\n\
             print-type-size     field `.a`: 18446744073709551615 bytes\n\
             print-type-size     field `.b`: 1 byte\n",
            "byte offset overflow",
        ),
    ];
    for (input, needle) in bad_inputs {
        let err = parse_print_type_sizes(input).unwrap_err();
        assert!(matches!(err, ParseError::TypeSizes(_)), "{input}");
        assert!(err.to_string().contains(needle), "{input}: {err}");
    }
}

#[test]
fn cpp_bundle_and_rust_desc_schema_edges() {
    assert!(matches!(parse_cpp_bundle("{bad"), Err(ParseError::Json(_))));
    assert!(matches!(parse_rust_descriptor_json("{bad"), Err(ParseError::Json(_))));

    let bad_ver = json!({"schema_version": 2}).to_string();
    assert!(parse_cpp_bundle(&bad_ver).unwrap_err().to_string().contains("schema_version 2"));
    assert!(parse_rust_descriptor_json(&bad_ver)
        .unwrap_err()
        .to_string()
        .contains("schema_version 2"));

    // RawCppBundle validates enums array, bit_width, bases, and unknown cc.
    let i32_ty = json!({"kind": "int", "bits": 32, "signed": true});
    let unknown_cc = minimal_cpp_bundle(
        json!([{
            "id": "struct.S",
            "name": "S",
            "is_union": false,
            "size_bytes": 4,
            "align_bytes": 4,
            "fields": [{"name": "x", "offset_bits": 0, "ty": i32_ty}]
        }]),
        json!([{
            "symbol": "fn_unk",
            "unmangled_name": "fn_unk",
            "is_extern_c": true,
            "is_definition": false,
            "is_variadic": false,
            "return_ty": {"kind": "void"},
            "params": [],
            "abi_witness": {"cc": "unknown"}
        }]),
    );
    let parsed_unk = parse_cpp_bundle(&unknown_cc).unwrap();
    assert_eq!(parsed_unk.functions[0].abi_witness.return_passing, None);
    assert!(parsed_unk.functions[0].abi_witness.param_passing.is_empty());

    let mut bad_enums: Value = serde_json::from_str(&unknown_cc).unwrap();
    bad_enums["enums"] = json!(1);
    assert!(parse_cpp_bundle(&bad_enums.to_string()).unwrap_err().to_string().contains("enums"));

    let mut bad_bw: Value = serde_json::from_str(&unknown_cc).unwrap();
    bad_bw["records"][0]["fields"][0]["bit_width"] = json!(-1);
    assert!(parse_cpp_bundle(&bad_bw.to_string()).unwrap_err().to_string().contains("bit_width"));

    let mut bad_mk: Value = serde_json::from_str(&unknown_cc).unwrap();
    bad_mk["functions"][0]["method_kind"] = json!("weird_kind");
    assert!(parse_cpp_bundle(&bad_mk.to_string()).unwrap_err().to_string().contains("method_kind"));

    let mut bad_bases: Value = serde_json::from_str(&unknown_cc).unwrap();
    bad_bases["records"][0]["bases"] =
        json!([{"record_id": "Base", "is_virtual": false, "offset_bytes": -1}]);
    assert!(parse_cpp_bundle(&bad_bases.to_string())
        .unwrap_err()
        .to_string()
        .contains("offset_bytes"));

    // RustFfiDescriptor offset conflicts, missing offsets, overflow, and ABI.
    assert_eq!(RustAbi::C.as_str(), "C");
    assert_eq!(RustAbi::CUnwind.as_str(), "C-unwind");
    assert_eq!(RustAbi::Other("system".into()).as_str(), "system");

    let conflict_off = minimal_rust_desc(json!([{
        "rust_name": "R", "cpp_record": "S", "repr": "C",
        "size_bytes": 4, "align_bytes": 4,
        "fields": [{"name": "x", "offset_bytes": 1, "offset_bits": 16}]
    }]));
    assert!(parse_rust_descriptor_json(&conflict_off)
        .unwrap_err()
        .to_string()
        .contains("conflicting offset_bytes"));

    let missing_off = minimal_rust_desc(json!([{
        "rust_name": "R", "cpp_record": "S", "repr": "C",
        "size_bytes": 4, "align_bytes": 4,
        "fields": [{"name": "x"}]
    }]));
    assert!(parse_rust_descriptor_json(&missing_off)
        .unwrap_err()
        .to_string()
        .contains("missing required `offset_bytes`"));

    let overflow_off = minimal_rust_desc(json!([{
        "rust_name": "R", "cpp_record": "S", "repr": "C",
        "size_bytes": 4, "align_bytes": 4,
        "fields": [{"name": "x", "offset_bytes": u64::MAX}]
    }]));
    assert!(parse_rust_descriptor_json(&overflow_off)
        .unwrap_err()
        .to_string()
        .contains("offset_bytes overflow"));
}

#[test]
fn verify_ffi_inputs_and_descriptor_mapping_edges() {
    let i32_ty = json!({"kind": "int", "bits": 32, "signed": true});
    let cpp = minimal_cpp_bundle(
        json!([{
            "id": "struct.Pt",
            "name": "Pt",
            "is_union": false,
            "size_bytes": 8,
            "align_bytes": 4,
            "fields": [
                {"name": "x", "offset_bits": 0, "ty": i32_ty},
                {"name": "y", "offset_bits": 32, "ty": i32_ty}
            ]
        }]),
        json!([]),
    );
    let rust = minimal_rust_desc(json!([{
        "rust_name": "PtRs", "cpp_record": "Pt", "repr": "C",
        "size_bytes": 8, "align_bytes": 4,
        "fields": [
            {"name": "x", "offset_bytes": 0, "size_bytes": 4, "ty": i32_ty},
            {"name": "y", "offset_bytes": 4, "size_bytes": 4, "ty": i32_ty}
        ]
    }]));
    let empty_maps = BTreeMap::new();
    let mut maps = BTreeMap::new();
    maps.insert("PtRs".into(), "Pt".into());

    assert!(verify_ffi_inputs(&cpp, Some(&rust), None, &maps)
        .unwrap_err()
        .to_string()
        .contains("--map cannot be combined with --rust-ffi"));
    assert!(verify_ffi_inputs(&cpp, None, None, &empty_maps)
        .unwrap_err()
        .to_string()
        .contains("at least one of --rust-ffi or --rust-type-sizes"));

    let ok_ts = "\
        print-type-size type: `PtRs`: 8 bytes, alignment: 4 bytes\n\
        print-type-size     field `.x`: 4 bytes\n\
        print-type-size     field `.y`: 4 bytes\n";
    let ok = verify_ffi_inputs(&cpp, Some(&rust), Some(ok_ts), &empty_maps).unwrap();
    assert!(ok.report.ok && ok.matched_records.len() == 1);

    let bad_ts = "\
        print-type-size type: `PtRs`: 12 bytes, alignment: 4 bytes\n\
        print-type-size     field `.x`: 4 bytes\n\
        print-type-size     field `.y`: 8 bytes\n";
    let cross_fail = verify_ffi_inputs(&cpp, Some(&rust), Some(bad_ts), &empty_maps).unwrap();
    assert!(!cross_fail.report.ok && cross_fail.matched_records.is_empty());

    let standalone = verify_ffi_inputs(&cpp, None, Some(ok_ts), &maps).unwrap();
    assert!(!standalone.report.ok);
    assert!(standalone.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::ReprNotC));
}

#[test]
fn lean_emit_namespace_escaping_and_error_edges() {
    for good in ["Anneal.FfiParity", "MyCrate.Sub_1.Mod2"] {
        assert!(is_valid_lean_namespace(good), "{good}");
    }
    for bad in ["", "Init", "Trusted.Sub", "Lean", "_priv", "My.def", "My.1seg", "My.a-b"] {
        assert!(!is_valid_lean_namespace(bad), "{bad}");
    }

    let matched = [sample_matched_record()];
    assert!(emit_lean_parity("Init.Bad", "x86_64-unknown-linux-gnu", &matched)
        .unwrap_err()
        .to_string()
        .contains("not an allowed Pass-1 Lean namespace"));
    assert!(emit_lean_parity("My.Ffi", "x86_64\n", &matched)
        .unwrap_err()
        .to_string()
        .contains("disallowed control or bidi"));
    assert!(emit_lean_parity("My.Ffi", "x86_\u{202e}64", &matched)
        .unwrap_err()
        .to_string()
        .contains("U+202E"));

    let mut no_const = sample_matched_record();
    no_const.cpp.fields[0].is_const = None;
    assert!(emit_lean_parity("My.Ffi", "x86_64-unknown-linux-gnu", &[no_const])
        .unwrap_err()
        .to_string()
        .contains("is_const"));

    let mut bad_align = sample_matched_record();
    bad_align.rust.align_bytes = 3;
    assert!(emit_lean_parity("My.Ffi", "x86_64-unknown-linux-gnu", &[bad_align])
        .unwrap_err()
        .to_string()
        .contains("power of two"));

    let mut unaligned_bit = sample_matched_record();
    unaligned_bit.rust.fields[0].offset_bits = 4;
    assert!(emit_lean_parity("My.Ffi", "x86_64-unknown-linux-gnu", &[unaligned_bit])
        .unwrap_err()
        .to_string()
        .contains("multiple of 8"));

    let lean = emit_lean_parity("My.Ffi", "x86_64-unknown-linux-gnu", &matched).unwrap();
    assert!(lean.contains("namespace My.Ffi"));
    assert!(lean.contains("def cppRecord_PairRs : CppRecordDef"));
    assert!(lean.contains("theorem PairRs_layout_parity"));
    assert!(lean.contains("isConst := false"));
    assert!(lean.contains("isConst := true"));
}
