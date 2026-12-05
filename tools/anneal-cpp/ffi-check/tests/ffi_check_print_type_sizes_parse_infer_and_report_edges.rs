// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `parse_print_type_sizes`,
//! `descriptor_from_print_type_sizes`, `verify_ffi_inputs`, and `report`
//! formatting/display edges.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use anneal_ffi_check::{
    cpp_bundle::{CppBundle, CppLangPolicy, CppRecord},
    descriptor_from_print_type_sizes, parse_print_type_sizes,
    print_type_sizes::TypeSizeKind,
    report::{
        CheckReport, Diagnostic, DiagnosticCategory, DiagnosticCode, PaddingKind,
        PaddingRegionReport, PaddingResolution, ParseError, Warning, WarningCode,
    },
    verify_ffi_inputs, TypeSizeRecord,
};

fn make_cpp_record(id: &str, name: &str, is_union: bool, size: u64, align: u64) -> CppRecord {
    CppRecord {
        id: id.to_owned(),
        name: name.to_owned(),
        qualified_name: None,
        is_anonymous_typedef: false,
        is_union,
        size_bytes: size,
        align_bytes: align,
        is_packed: false,
        fields: Vec::new(),
        is_cxx_record: false,
        is_polymorphic: false,
        is_trivially_copyable: true,
        has_non_trivial_dtor: false,
        dtor_symbol: None,
        has_mutable: None,
        bases: Vec::new(),
    }
}

fn make_cpp_bundle(records: Vec<CppRecord>) -> CppBundle {
    CppBundle {
        tu_main_file: "unit.h".to_owned(),
        target_triple: "x86_64-unknown-linux-gnu".to_owned(),
        lang_policy: CppLangPolicy {
            is_cplusplus: false,
            lang_standard: "c11".to_owned(),
            pointer_width_bits: 64,
            c_long_bits: Some(64),
            char_is_signed: true,
            strict_aliasing: true,
            signed_overflow: "ub".to_owned(),
            exceptions_enabled: false,
            fast_math: false,
            little_endian: Some(true),
        },
        records,
        enums: Vec::new(),
        functions: Vec::new(),
        jni_registrations: Vec::new(),
        jni_lookups: Vec::new(),
    }
}

fn minimal_cpp_bundle_json(rec_id: &str, rec_name: &str, size: u64, align: u64) -> String {
    format!(
        r#"{{"schema_version":1,"tu_main_file":"unit.h","target_triple":"x86_64-unknown-linux-gnu",
"lang_policy":{{"is_cplusplus":false,"lang_standard":"c11","pointer_width_bits":64,
"c_long_bits":64,"char_is_signed":true,"strict_aliasing":true,"signed_overflow":"ub",
"exceptions_enabled":false,"fast_math":false,"little_endian":true}},
"records":[{{"id":"{rec_id}","name":"{rec_name}","is_union":false,"size_bytes":{size},
"align_bytes":{align},"fields":[{{"name":"val","offset_bits":0,
"ty":{{"kind":"int","bits":32,"signed":false}}}}]}}],"functions":[]}}"#
    )
}

fn minimal_rust_descriptor_json(cpp_record: &str, size: u64, align: u64) -> String {
    format!(
        r#"{{"schema_version":1,"target_triple":"x86_64-unknown-linux-gnu",
"pointer_width_bits":64,"c_char_is_signed":true,"c_long_bits":64,
"records":[{{"rust_name":"crate::Item","cpp_record":"{cpp_record}","repr":"C",
"size_bytes":{size},"align_bytes":{align},"fields":[{{"name":"val","offset_bytes":0,
"size_bytes":4,"ty":{{"kind":"int","bits":32,"signed":false}}}}]}}],
"enums":[],"functions":[]}}"#
    )
}

fn make_padding_report(
    record: &str,
    kind: PaddingKind,
    start_byte: u64,
    end_byte: u64,
    resolution: PaddingResolution,
) -> PaddingRegionReport {
    PaddingRegionReport { record: record.into(), kind, start_byte, end_byte, resolution }
}

fn assert_type_sizes_err(prefix: &str, body: &str, needle: &str) {
    let input = if prefix.is_empty() { body.to_owned() } else { format!("{prefix}\n{body}") };
    let err = parse_print_type_sizes(&input)
        .expect_err(&format!("expected TypeSizes `{needle}` for:\n{input}"));
    match err {
        ParseError::TypeSizes(msg) => {
            assert!(msg.contains(needle), "error `{msg}` missing `{needle}` for:\n{input}");
        }
        other => panic!("expected TypeSizes, got {other:?} for:\n{input}"),
    }
}

#[test]
fn test_type_size_record_short_names_and_valid_layouts() {
    let sample = "\
warning: unrelated compiler output
  print-type-size type: `mod_a::GenStruct<mod_b::Inner>`: 8 bytes, alignment: 4 bytes
    print-type-size field `.tag`: 1 byte
    print-type-size padding: 3 bytes
    print-type-size field `.val`: 4 bytes, offset: 4 bytes, alignment: 4 bytes
    print-type-size local `tmp`: 4 bytes
  print-type-size type: `mod_a::OverlapU`: 8 bytes, alignment: 4 bytes
    print-type-size variant `OverlapU`: 8 bytes
      print-type-size field `.small`: 2 bytes, offset: 0 bytes
      print-type-size field `.wide`: 4 bytes, offset: 0 bytes
      print-type-size end padding: 4 bytes
    print-type-size upvar `cap`: 8 bytes
  print-type-size type: `mod_a::SingleVar`: 8 bytes, alignment: 4 bytes
    print-type-size variant `SingleVar`: 8 bytes
      print-type-size field `.a`: 1 byte, offset: 0 bytes
      print-type-size field `.b`: 4 bytes, offset: 4 bytes
  print-type-size type: `mod_a::RenamedVar`: 4 bytes, alignment: 4 bytes
    print-type-size variant `Only`: 4 bytes
      print-type-size field `.x`: 4 bytes, offset: 0 bytes
  print-type-size type: `mod_a::TagEnum`: 8 bytes, alignment: 4 bytes
    print-type-size discriminant: 1 byte
    print-type-size variant `One`: 8 bytes
      print-type-size field `.p`: 4 bytes, offset: 4 bytes
";
    let records = parse_print_type_sizes(sample).expect("valid print-type-sizes sample");
    assert_eq!(records.len(), 5, "expected 5 parsed records");

    // Generic path helpers must split only outside `<...>`.
    let gen_rec: &TypeSizeRecord = &records[0];
    assert_eq!(gen_rec.short_name(), "GenStruct<mod_b::Inner>");
    assert_eq!(gen_rec.base_short_name(), "GenStruct");
    assert_eq!(gen_rec.kind, TypeSizeKind::Struct);
    assert_eq!(gen_rec.fields[0].name, "tag");
    assert_eq!(gen_rec.fields[0].size_bytes, 1);
    assert_eq!(gen_rec.fields[1].offset_bytes, 4);
    assert_eq!(gen_rec.fields[1].align_bytes, Some(4));
    assert_eq!(gen_rec.fields[1].explicit_offset, Some(4));
    assert_eq!(gen_rec.padding.len(), 1);
    assert_eq!(gen_rec.padding[0].kind, PaddingKind::Interior);
    assert_eq!((gen_rec.padding[0].start_byte, gen_rec.padding[0].end_byte), (1, 4));

    // Union tail padding must anchor at max field end (4), not offset 0.
    let union_rec = &records[1];
    assert_eq!(union_rec.short_name(), "OverlapU");
    assert_eq!(union_rec.kind, TypeSizeKind::Union);
    assert_eq!(union_rec.padding.len(), 1);
    assert_eq!(union_rec.padding[0].kind, PaddingKind::Tail);
    assert_eq!((union_rec.padding[0].start_byte, union_rec.padding[0].end_byte), (4, 8));

    // Single variant with sequential fields classifies as Enum, not Union.
    assert_eq!(records[2].kind, TypeSizeKind::Enum);
    // Single variant whose name differs from type classifies as Enum.
    assert_eq!(records[3].kind, TypeSizeKind::Enum);
    // Explicit discriminant classifies as Enum with exact byte count.
    assert_eq!(records[4].kind, TypeSizeKind::Enum);
    assert_eq!(records[4].discriminant_bytes, Some(1));
}

#[test]
fn test_parse_print_type_sizes_error_paths() {
    let hdr_4 = "print-type-size type: `S`: 4 bytes, alignment: 4 bytes";
    let hdr_8_field = "print-type-size type: `S`: 8 bytes, alignment: 4 bytes\n\
                       print-type-size field `.x`: 4 bytes";
    let max_minus_1 = "18446744073709551614 bytes";
    let cases = [
        ("", "warning: no layout lines here", "no `print-type-size` records"),
        ("", "print-type-size field `.x`: 4 bytes", "detail line before any"),
        (hdr_4, "print-type-size mystery: 1 byte", "unrecognized print-type-size entry"),
        ("", "print-type-size type: S: 4 bytes, alignment: 4 bytes", "expected backtick-quoted"),
        ("", "print-type-size type: `S: 4 bytes, alignment: 4 bytes", "missing closing"),
        ("", "print-type-size type: `S`: 4 bytes", "missing `, alignment:`"),
        ("", "print-type-size type: `S`: 4 bytes, align: 4 bytes", "expected `alignment:`"),
        ("", "print-type-size type: `S`: abc bytes, alignment: 4 bytes", "invalid byte count"),
        ("", "print-type-size type: `S`: 4 bits, alignment: 4 bytes", "expected `<N> bytes`"),
        (hdr_4, "print-type-size variant V", "expected backtick-quoted name"),
        (hdr_4, "print-type-size variant `V", "unterminated backtick name"),
        (hdr_4, "print-type-size field x: 4 bytes", "expected backtick-quoted field name"),
        (hdr_4, "print-type-size field `.x: 4 bytes", "missing `` `: `` in field"),
        (hdr_4, "print-type-size field `.x`: 4 bytes, extra: 1 byte", "unknown field attribute"),
        ("", hdr_8_field, "byte sum (4) != declared size (8)"),
        (
            "print-type-size type: `S`: 8 bytes, alignment: 4 bytes",
            &format!("print-type-size field `.x`: 4 bytes, offset: {max_minus_1}"),
            "byte offset overflow",
        ),
        (hdr_8_field, &format!("print-type-size padding: {max_minus_1}"), "padding overflow"),
        (
            hdr_8_field,
            &format!("print-type-size end padding: {max_minus_1}"),
            "end padding overflow",
        ),
    ];
    for (prefix, body, needle) in cases {
        assert_type_sizes_err(prefix, body, needle);
    }
}

#[test]
fn test_descriptor_from_print_type_sizes_map_and_inference_edges() {
    let ts_text = "\
print-type-size type: `ns_r::AutoPair`: 4 bytes, alignment: 4 bytes
  print-type-size field `.a`: 4 bytes
print-type-size type: `ns_r::MaybeU`: 4 bytes, alignment: 4 bytes
  print-type-size variant `MaybeU`: 4 bytes
    print-type-size field `.only`: 4 bytes, offset: 0 bytes
print-type-size type: `ns_r::Gen<u8>`: 4 bytes, alignment: 4 bytes
  print-type-size field `.v`: 4 bytes
print-type-size type: `ns_r::Dup`: 4 bytes, alignment: 4 bytes
  print-type-size field `.d`: 4 bytes
print-type-size type: `ns_r::OnlyEnum`: 4 bytes, alignment: 4 bytes
  print-type-size discriminant: 1 byte
  print-type-size variant `A`: 4 bytes
";
    let ts_records = parse_print_type_sizes(ts_text).expect("valid ts sample");
    let bundle = make_cpp_bundle(vec![
        make_cpp_record("struct.AutoPair", "AutoPair", false, 4, 4),
        make_cpp_record("ns::CustomCpp", "CustomCpp", false, 4, 4),
        make_cpp_record("struct.MaybeU", "MaybeU", false, 4, 4),
        make_cpp_record("struct.Dup", "Dup", false, 4, 4),
        make_cpp_record("union.Dup", "Dup", true, 4, 4),
        make_cpp_record("struct.OnlyEnum", "OnlyEnum", false, 4, 4),
    ]);

    // Unmatched --map key (including Enum-only key) must fail closed.
    let mut bad_map = BTreeMap::new();
    bad_map.insert("OnlyEnum".to_owned(), "struct.OnlyEnum".to_owned());
    let err = descriptor_from_print_type_sizes(&bundle, &ts_records, &bad_map)
        .expect_err("Enum cannot satisfy --map");
    assert!(err.to_string().contains("--map entry `OnlyEnum` did not match"));

    // Lookups work across full path (`ts.name`), `short_name()`, and
    // `base_short_name()`.
    let mut full_map = BTreeMap::new();
    full_map.insert("ns_r::AutoPair".to_owned(), "ns::CustomCpp".to_owned());
    let full_desc = descriptor_from_print_type_sizes(&bundle, &ts_records, &full_map)
        .expect("full path --map entry must resolve");
    assert_eq!(full_desc.records[0].cpp_record, "ns::CustomCpp");

    let mut short_map = BTreeMap::new();
    short_map.insert("Gen<u8>".to_owned(), "ns::CustomCpp".to_owned());
    let short_desc = descriptor_from_print_type_sizes(&bundle, &ts_records, &short_map)
        .expect("short_name() --map entry must resolve");
    let short_by_name: BTreeMap<&str, _> =
        short_desc.records.iter().map(|r| (r.rust_name.as_str(), r)).collect();
    assert_eq!(short_by_name["ns_r::Gen<u8>"].cpp_record, "ns::CustomCpp");

    // Base short name lookup maps `ns_r::Gen<u8>` via `Gen`.
    let mut good_map = BTreeMap::new();
    good_map.insert("Gen".to_owned(), "ns::CustomCpp".to_owned());
    let desc = descriptor_from_print_type_sizes(&bundle, &ts_records, &good_map)
        .expect("should resolve AutoPair, MaybeU, Gen and skip Dup/OnlyEnum");
    assert_eq!(desc.target_triple, None);
    assert_eq!(desc.pointer_width_bits, None);
    assert_eq!(desc.c_char_is_signed, None);
    assert_eq!(desc.c_long_bits, None);
    assert_eq!(desc.records.len(), 3, "Dup (ambiguous) and OnlyEnum (Enum) skipped");

    let by_name: BTreeMap<&str, _> =
        desc.records.iter().map(|r| (r.rust_name.as_str(), r)).collect();
    assert_eq!(by_name["ns_r::AutoPair"].cpp_record, "struct.AutoPair");
    assert_eq!(by_name["ns_r::AutoPair"].is_union, Some(false));
    assert_eq!(by_name["ns_r::AutoPair"].repr, "unattested(print-type-sizes)");
    assert_eq!(by_name["ns_r::AutoPair"].is_packed, None);
    assert_eq!(by_name["ns_r::MaybeU"].is_union, None);
    assert_eq!(by_name["ns_r::Gen<u8>"].cpp_record, "ns::CustomCpp");

    // Zero matched records must fail closed.
    let empty_bundle =
        make_cpp_bundle(vec![make_cpp_record("struct.OnlyEnum", "OnlyEnum", false, 4, 4)]);
    let zero_err = descriptor_from_print_type_sizes(&empty_bundle, &ts_records, &BTreeMap::new())
        .expect_err("zero matched records must fail closed");
    assert!(zero_err.to_string().contains("matched zero records"));
}

#[test]
fn test_verify_ffi_inputs_and_report_formatting() {
    let empty_map = BTreeMap::new();
    let bundle_json = minimal_cpp_bundle_json("struct.Item", "Item", 4, 4);
    let missing_err = verify_ffi_inputs(&bundle_json, None, None, &empty_map)
        .expect_err("neither --rust-ffi nor --rust-type-sizes should fail");
    assert!(missing_err.to_string().contains("at least one of --rust-ffi or --rust-type-sizes"));

    let conflict_map = BTreeMap::from([("Item".into(), "struct.Item".into())]);
    let conflict_err = verify_ffi_inputs(&bundle_json, Some("{}"), None, &conflict_map)
        .expect_err("--map with --rust-ffi must fail");
    assert!(conflict_err.to_string().contains("--map cannot be combined with --rust-ffi"));

    // Check all three ParseError Display variants.
    assert!(ParseError::Json("bad".into()).to_string().starts_with("JSON parse error: "));
    assert!(ParseError::Schema("bad".into()).to_string().starts_with("schema error: "));
    assert!(ParseError::TypeSizes("bad".into())
        .to_string()
        .starts_with("print-type-sizes parse error: "));

    let rust_json = minimal_rust_descriptor_json("struct.Item", 4, 4);
    let ts_match = "print-type-size type: `crate::Item`: 4 bytes, alignment: 4 bytes\n\
                    print-type-size field `.val`: 4 bytes";
    let ts_mismatch = "print-type-size type: `crate::Item`: 8 bytes, alignment: 4 bytes\n\
                       print-type-size field `.val`: 8 bytes";

    let pass_out = verify_ffi_inputs(&bundle_json, Some(&rust_json), None, &empty_map)
        .expect("matching rust descriptor passes");
    assert!(pass_out.report.ok, "unexpected violations: {:?}", pass_out.report.diagnostics);
    assert_eq!(pass_out.report.records_checked, 1);
    assert!(pass_out.report.format_human().contains("anneal-ffi-check: PASS"));
    assert!(!pass_out.report.to_json_pretty().expect("json").contains("\"warnings\""));

    let cross_fail =
        verify_ffi_inputs(&bundle_json, Some(&rust_json), Some(ts_mismatch), &empty_map)
            .expect("cross-check mismatch returns Err-free failed CheckOutcome");
    assert!(!cross_fail.report.ok);
    assert!(cross_fail.matched_records.is_empty());
    let diags = &cross_fail.report.diagnostics;
    assert!(diags.iter().any(|d| d.code == DiagnosticCode::PrintTypeSizesMismatch));

    let standalone_fail = verify_ffi_inputs(&bundle_json, None, Some(ts_match), &empty_map)
        .expect("standalone type-sizes produces fail-closed outcome");
    assert!(!standalone_fail.report.ok);
    assert!(standalone_fail.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::ReprNotC));

    use PaddingKind::{Interior, Tail};
    use PaddingResolution::{CoveredByMaybeUninit, DeclaredUnread, Exposed};
    let rich_report = CheckReport {
        schema_version: 1,
        ok: false,
        target_triple: "x86_64-unknown-linux-gnu".to_owned(),
        records_checked: 1,
        enums_checked: 0,
        functions_checked: 0,
        padding_regions: vec![
            make_padding_report("A", Interior, 1, 4, CoveredByMaybeUninit),
            make_padding_report("B", Tail, 4, 8, DeclaredUnread),
            make_padding_report("C", Tail, 6, 8, Exposed),
        ],
        diagnostics: vec![Diagnostic {
            code: DiagnosticCode::TailPaddingExposed,
            category: DiagnosticCategory::Padding,
            subject: "C".into(),
            message: "tail padding exposed".into(),
            remediation: "add MaybeUninit pad".into(),
        }],
        warnings: vec![Warning {
            code: WarningCode::ExportValidityObligation,
            subject: "fn f".into(),
            message: "bool arg must be 0 or 1".into(),
            baseline_validity_caveat: "non-flagged args still need init bytes".into(),
        }],
    };
    let human = rich_report.format_human();
    let expected_header = format!(
        "anneal-ffi-check: FAIL (target={}, records=1, enums=0, functions=0, violations=1)",
        "x86_64-unknown-linux-gnu"
    );
    for expected in [
        expected_header.as_str(),
        "padding regions:",
        "A [1..4) (interior): covered(MaybeUninit<u8>)",
        "B [4..8) (tail): declared_unread",
        "C [6..8) (tail): EXPOSED",
        "error[1] (TailPaddingExposed) C: tail padding exposed",
        "  fix: add MaybeUninit pad",
        "warning[1] (ExportValidityObligation) fn f: bool arg must be 0 or 1",
        "  note: non-flagged args still need init bytes",
    ] {
        assert!(human.contains(expected), "format_human missing `{expected}` in:\n{human}");
    }
    let rich_json = rich_report.to_json_pretty().expect("serialize rich report");
    assert!(rich_json.contains("\"EXPORT_VALIDITY_OBLIGATION\""));
}
