// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema, capture-layout, lookup, and binding-error edge tests for
//! `anneal_spec_lower::hint_sites`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use anneal_spec_lower::hint_sites::{
    body_layouts_from_capture_json, parse_mir_span_map, validate_span_map, BodyBlockLayout,
    HintCallSite, HintSite, HintSiteError, HintSiteTable, MirSpanMap, MIR_SPAN_MAP_SCHEMA_VERSION,
};

fn sample_call_site(lo: u32, hi: u32, line: u32, col: u32) -> HintCallSite {
    HintCallSite { file: "src/lib.rs".to_owned(), lo, hi, line, col }
}

fn sample_site(
    body: &str,
    block: usize,
    stmt: usize,
    call_site: HintCallSite,
    macro_path: &str,
) -> HintSite {
    HintSite {
        body: body.to_owned(),
        block,
        stmt,
        hint_invocation_span: call_site.clone(),
        call_site,
        macro_ordinal: 0,
        macro_def_site: None,
        expansion_depth: 1,
        macro_path: macro_path.to_owned(),
        in_scope_locals: Vec::new(),
    }
}

fn span_map_with_entry(body_json: &str, lo_json: &str, macro_path: &str) -> String {
    format!(
        r#"{{
  "schema_version": {MIR_SPAN_MAP_SCHEMA_VERSION},
  "hint_mode": "compact",
  "entries": [{{
    "body": {body_json},
    "block": 0,
    "stmt": 0,
    "call_site": {{"file": "src/lib.rs", "lo": {lo_json}, "hi": 20, "line": 1, "col": 1}},
    "macro_path": "{macro_path}"
  }}]
}}"#
    )
}

#[test]
fn span_map_schema_rejects_malformed_roots_types_bounds_and_trailing_data() {
    assert_eq!(
        parse_mir_span_map("[]"),
        Err(HintSiteError::InvalidSchema("root must be a JSON object".to_owned()))
    );

    let non_array_entries = r#"{"schema_version":1,"hint_mode":"compact","entries":{}}"#;
    assert_eq!(
        parse_mir_span_map(non_array_entries),
        Err(HintSiteError::InvalidSchema("`entries` must be an array".to_owned()))
    );

    // Trailing non-whitespace tokens after a complete JSON value must fail.
    let trailing_map = r#"{"schema_version":1,"hint_mode":"compact","entries":[]} trailing"#;
    assert!(matches!(parse_mir_span_map(trailing_map), Err(HintSiteError::InvalidJson(_))));

    let trailing_capture = r#"{"program":{"bodies":[]}} trailing"#;
    assert!(matches!(
        body_layouts_from_capture_json(trailing_capture),
        Err(HintSiteError::InvalidCaptureJson(_))
    ));

    // Leading/trailing whitespace in string fields fails trimmed validation.
    let untrimmed_body = span_map_with_entry(r#"" demo::f ""#, "1", "demo::m");
    match parse_mir_span_map(&untrimmed_body) {
        Err(HintSiteError::InvalidSchema(msg)) => {
            assert!(msg.contains("entries[0].body must be a non-empty trimmed string"), "{msg}");
        }
        other => panic!("expected untrimmed body error, got {other:?}"),
    }

    // `validate_span_map` enforces the same trimmed invariant on `MirSpanMap`.
    let untrimmed_struct = MirSpanMap {
        schema_version: MIR_SPAN_MAP_SCHEMA_VERSION,
        hint_mode: "compact".to_owned(),
        captured_body_spans: Vec::new(),
        entries: vec![sample_site(" demo::f", 0, 0, sample_call_site(1, 2, 1, 1), "demo::m")],
    };
    match validate_span_map(&untrimmed_struct) {
        Err(HintSiteError::InvalidSchema(msg)) => {
            assert!(msg.contains("entries[0].body must be a non-empty trimmed string"), "{msg}");
        }
        other => panic!("expected validate_span_map untrimmed body error, got {other:?}"),
    }

    // Non-string scalar type for a required string field reports field context.
    let non_string_body = span_map_with_entry("123", "1", "demo::m");
    assert_eq!(
        parse_mir_span_map(&non_string_body),
        Err(HintSiteError::InvalidSchema("entries[0].body must be a string".to_owned()))
    );

    // Span fields overflowing `u32::MAX` must fail closed without truncation.
    let lo_overflow = span_map_with_entry(r#""demo::f""#, "4294967296", "demo::m");
    match parse_mir_span_map(&lo_overflow) {
        Err(HintSiteError::InvalidSchema(msg)) => {
            assert!(msg.contains("entries[0].call_site.lo overflows u32"), "{msg}");
        }
        other => panic!("expected u32 overflow error, got {other:?}"),
    }
}

#[test]
fn macro_path_admits_leading_crate_and_rejects_internal_whitespace() {
    // Multi-segment paths anchored at `crate::` must be admitted.
    let valid_crate_path = span_map_with_entry(r#""demo::f""#, "10", "crate::hint_a");
    let parsed = parse_mir_span_map(&valid_crate_path).expect("crate:: path should parse");
    assert_eq!(parsed.entries.len(), 1);
    assert_eq!(parsed.entries[0].macro_path, "crate::hint_a");

    // Embedded whitespace passes trim checks and must still be rejected.
    let spaced_path = span_map_with_entry(r#""demo::f""#, "10", "c ::m");
    match parse_mir_span_map(&spaced_path) {
        Err(HintSiteError::InvalidSchema(msg)) => {
            assert!(
                msg.contains("entries[0].macro_path `c ::m` is not a valid Rust path"),
                "{msg}"
            );
        }
        other => panic!("expected invalid Rust path error, got {other:?}"),
    }
}

#[test]
fn capture_json_layout_extraction_reports_indexed_schema_errors() {
    let cases = [
        (r#"{"program":{"bodies":[42]}}"#, "program.bodies[0] must be an object"),
        (
            r#"{"program":{"bodies":[{"identity":"","blocks":[]}]}}"#,
            "program.bodies[0] missing non-empty `identity`",
        ),
        (
            r#"{"program":{"bodies":[{"blocks":[]}]}}"#,
            "program.bodies[0] missing non-empty `identity`",
        ),
        (
            r#"{"program":{"bodies":[{"identity":"b"}]}}"#,
            "program.bodies[0] (`b`) missing `blocks` array",
        ),
        (
            r#"{"program":{"bodies":[{"identity":"b","blocks":[{}]}]}}"#,
            "program.bodies[0].blocks[0] missing `statements` array",
        ),
    ];

    for (raw_capture, expected_msg) in cases {
        assert_eq!(
            body_layouts_from_capture_json(raw_capture),
            Err(HintSiteError::InvalidCaptureSchema(expected_msg.to_owned())),
            "case `{raw_capture}`"
        );
    }
}

#[test]
fn table_sites_slice_lookup_miss_and_binding_error_formatting() {
    let cs_early = sample_call_site(10, 20, 3, 5);
    let cs_late = sample_call_site(30, 40, 6, 5);
    let cs_absent = sample_call_site(99, 100, 9, 1);

    let site_early = sample_site("demo::f", 0, 1, cs_early.clone(), "crate::hint_a");
    let site_late = sample_site("demo::f", 1, 0, cs_late.clone(), "demo::hint_b");

    // Pass unsorted entries so `sites()` also verifies deterministic ordering.
    let table = HintSiteTable::from_span_map(MirSpanMap {
        schema_version: MIR_SPAN_MAP_SCHEMA_VERSION,
        hint_mode: "compact".to_owned(),
        captured_body_spans: Vec::new(),
        entries: vec![site_late.clone(), site_early.clone()],
    })
    .expect("build hint site table");

    assert_eq!(table.sites(), &[site_early.clone(), site_late.clone()]);
    assert_eq!(table.by_call_site("demo::f", &cs_early), Some(&site_early));
    assert_eq!(table.by_call_site("demo::f", &cs_absent), None);
    assert_eq!(table.by_call_site("demo::other", &cs_early), None);

    // Verify `UnknownBody` binding failure and exact `Display` formatting.
    let empty_layouts: BTreeMap<String, BodyBlockLayout> = BTreeMap::new();
    let err_unknown = table.bind_to_bodies(&empty_layouts).expect_err("unknown body should fail");
    assert_eq!(err_unknown, HintSiteError::UnknownBody { body: "demo::f".to_owned() });
    assert_eq!(err_unknown.to_string(), "hint site references unknown captured body `demo::f`");

    // Verify `BlockOutOfBounds` binding failure and exact `Display` formatting.
    let one_block_layout =
        BTreeMap::from([("demo::f".to_owned(), BodyBlockLayout { block_stmt_counts: vec![1] })]);
    let err_block =
        table.bind_to_bodies(&one_block_layout).expect_err("out-of-bounds block should fail");
    assert_eq!(
        err_block,
        HintSiteError::BlockOutOfBounds { body: "demo::f".to_owned(), block: 1, block_count: 1 }
    );
    assert_eq!(
        err_block.to_string(),
        "hint site in `demo::f` references bb1, but body has only 1 blocks"
    );

    // Verify `StmtOutOfBounds` binding failure and exact `Display` formatting.
    let stmt_oob_table = HintSiteTable::from_span_map(MirSpanMap {
        schema_version: MIR_SPAN_MAP_SCHEMA_VERSION,
        hint_mode: "compact".to_owned(),
        captured_body_spans: Vec::new(),
        entries: vec![sample_site("demo::f", 0, 2, cs_early, "crate::hint_a")],
    })
    .expect("build stmt-oob table");
    let err_stmt = stmt_oob_table
        .bind_to_bodies(&one_block_layout)
        .expect_err("out-of-bounds statement should fail");
    assert_eq!(
        err_stmt,
        HintSiteError::StmtOutOfBounds {
            body: "demo::f".to_owned(),
            block: 0,
            stmt: 2,
            stmt_count: 1,
        }
    );
    assert_eq!(
        err_stmt.to_string(),
        "hint site in `demo::f` bb0 references statement index 2, but block has only 1 statements"
    );
}
