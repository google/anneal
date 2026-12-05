// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit and integration tests for the `mir_span_map.json` reader and
//! [`HintSiteTable`] binding layer.

use std::collections::BTreeMap;

use anneal_spec_lower::hint_sites::{
    body_cfgs_from_capture_json, body_layouts_from_capture_json, parse_mir_span_map, ArgProjection,
    BodyBlockLayout, HintCallSite, HintSite, HintSiteError, HintSiteTable, InScopeLocalStatus,
    LocalInitState, MirSpanMap, MIR_SPAN_MAP_SCHEMA_VERSION, MIR_SPAN_MAP_SCHEMA_VERSION_V2,
};

const SAMPLE_SPAN_MAP: &str = r#"{
  "schema_version": 1,
  "hint_mode": "compact",
  "entries": [
    {
      "body": "rust-path-v1::align_up_loop",
      "block": 2,
      "stmt": 0,
      "call_site": {
        "file": "src/lib.rs",
        "lo": 240,
        "hi": 268,
        "line": 12,
        "col": 9
      },
      "macro_path": "demo_crate::internal_marker_b"
    },
    {
      "body": "rust-path-v1::align_up_loop",
      "block": 0,
      "stmt": 3,
      "call_site": {
        "file": "src/lib.rs",
        "lo": 120,
        "hi": 144,
        "line": 7,
        "col": 5
      },
      "macro_path": "demo_crate::internal_marker_a"
    },
    {
      "body": "rust-path-v1::align_up_loop",
      "block": 2,
      "stmt": 0,
      "call_site": {
        "file": "src/lib.rs",
        "lo": 200,
        "hi": 230,
        "line": 11,
        "col": 9
      },
      "macro_path": "demo_crate::internal_marker_a"
    }
  ]
}"#;

#[test]
fn parses_sorts_indexes_and_binds_valid_span_map() {
    let parsed = parse_mir_span_map(SAMPLE_SPAN_MAP).expect("parse span map");
    assert_eq!(parsed.schema_version, MIR_SPAN_MAP_SCHEMA_VERSION);
    assert_eq!(parsed.hint_mode, "compact");
    assert_eq!(parsed.entries.len(), 3);

    let table = HintSiteTable::from_span_map(parsed).expect("build table");
    assert_eq!(table.len(), 3);
    assert!(!table.is_empty());

    let body_sites = table.for_body("rust-path-v1::align_up_loop");
    assert_eq!(body_sites.len(), 3);
    assert_eq!(body_sites[0].block, 0);
    assert_eq!(body_sites[0].stmt, 3);
    // Two consecutive hints at bb2:0 sort deterministically by call_site.lo.
    assert_eq!(body_sites[1].block, 2);
    assert_eq!(body_sites[1].stmt, 0);
    assert_eq!(body_sites[1].call_site.lo, 200);
    assert_eq!(body_sites[2].block, 2);
    assert_eq!(body_sites[2].stmt, 0);
    assert_eq!(body_sites[2].call_site.lo, 240);

    assert_eq!(table.for_block("rust-path-v1::align_up_loop", 2).len(), 2);
    assert_eq!(table.at_stmt("rust-path-v1::align_up_loop", 2, 0).len(), 2);
    assert!(table.for_body("rust-path-v1::nonexistent").is_empty());

    let lookup_cs =
        HintCallSite { file: "src/lib.rs".to_owned(), lo: 120, hi: 144, line: 7, col: 5 };
    let found =
        table.by_call_site("rust-path-v1::align_up_loop", &lookup_cs).expect("lookup by call_site");
    assert_eq!(found.block, 0);
    assert_eq!(found.stmt, 3);

    let capture_json = r#"{
      "program": {
        "bodies": [
          {
            "identity": "rust-path-v1::align_up_loop",
            "blocks": [
              { "statements": [{}, {}, {}] },
              { "statements": [{}] },
              { "statements": [{}, {}] }
            ]
          }
        ]
      }
    }"#;
    let layouts = body_layouts_from_capture_json(capture_json).expect("parse capture layouts");
    let bound = table.bind_to_bodies(&layouts).expect("bind sites");
    assert_eq!(bound.len(), 3);
    assert!(bound[0].is_at_block_end());
    assert!(!bound[1].is_at_block_end());
    assert!(!bound[2].is_at_block_end());
}

#[test]
fn empty_entries_table_is_admitted() {
    let raw = r#"{"schema_version": 1, "hint_mode": "compact", "entries": []}"#;
    let table = HintSiteTable::from_json_str(raw).expect("empty table");
    assert!(table.is_empty());
    assert_eq!(table.bind_to_bodies(&BTreeMap::new()).unwrap(), vec![]);
}

#[test]
fn rejects_schema_and_field_violations_fail_closed() {
    let invalid_cases = [
        // Wrong schema version
        r#"{"schema_version": 3, "hint_mode": "compact", "entries": []}"#,
        // Schema v2 missing captured_body_spans
        r#"{"schema_version": 2, "hint_mode": "compact", "entries": []}"#,
        // Schema v1 with unexpected captured_body_spans
        r#"{"schema_version": 1, "hint_mode": "compact", "captured_body_spans": [], "entries": []}"#,
        // Wrong hint_mode
        r#"{"schema_version": 1, "hint_mode": "none", "entries": []}"#,
        // Unexpected top-level key
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [], "extra": 1}"#,
        // Missing entries
        r#"{"schema_version": 1, "hint_mode": "compact"}"#,
        // Inverted lo > hi
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 10, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c::m"
        }]}"#,
        // Zero-based line
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 0, "col": 1},
            "macro_path": "c::m"
        }]}"#,
        // Unknown key in call_site
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1, "extra": 0},
            "macro_path": "c::m"
        }]}"#,
        // Malformed macro_path (empty segment, odd colons, digits, punct)
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c::::m"
        }]}"#,
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c:::m"
        }]}"#,
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c:m"
        }]}"#,
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "123::456"
        }]}"#,
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c::m!()"
        }]}"#,
        // Comment- and bidi-mark-smuggled segments must fail closed
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c/*x*/::m"
        }]}"#,
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c::m//x"
        }]}"#,
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c::m/**/"
        }]}"#,
        "{\"schema_version\": 1, \"hint_mode\": \"compact\", \"entries\": [{\"body\": \"b\", \"block\": 0, \"stmt\": 0, \"call_site\": {\"file\": \"a.rs\", \"lo\": 1, \"hi\": 5, \"line\": 1, \"col\": 1}, \"macro_path\": \"c\u{200e}::m\"}]}",
        // `crate` is only valid as a leading prefix of a multi-segment path
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "crate"
        }]}"#,
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c::crate"
        }]}"#,
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c::crate::m"
        }]}"#,
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "crate::crate"
        }]}"#,
    ];
    for raw in invalid_cases {
        let err = parse_mir_span_map(raw).unwrap_err();
        assert!(
            matches!(err, HintSiteError::InvalidSchema(_)),
            "expected InvalidSchema for {raw}, got {err:?}"
        );
    }
}

#[test]
fn programmatic_from_span_map_enforces_schema_and_span_invariants() {
    let cs = HintCallSite { file: "a.rs".to_owned(), lo: 1, hi: 5, line: 1, col: 1 };
    let valid_entry = HintSite {
        body: "rust-path-v1::f".to_owned(),
        block: 0,
        stmt: 0,
        call_site: cs.clone(),
        hint_invocation_span: cs,
        macro_ordinal: 0,
        macro_def_site: None,
        expansion_depth: 1,
        macro_path: "crate::m".to_owned(),
        in_scope_locals: vec![],
    };
    let bad_maps = [
        MirSpanMap {
            schema_version: 3,
            hint_mode: "compact".to_owned(),
            captured_body_spans: vec![],
            entries: vec![],
        },
        MirSpanMap {
            schema_version: 1,
            hint_mode: "none".to_owned(),
            captured_body_spans: vec![],
            entries: vec![],
        },
        MirSpanMap {
            schema_version: 1,
            hint_mode: "compact".to_owned(),
            captured_body_spans: vec![],
            entries: vec![HintSite { body: "".to_owned(), ..valid_entry.clone() }],
        },
        MirSpanMap {
            schema_version: 1,
            hint_mode: "compact".to_owned(),
            captured_body_spans: vec![],
            entries: vec![HintSite {
                call_site: HintCallSite { lo: 10, hi: 2, ..valid_entry.call_site.clone() },
                ..valid_entry.clone()
            }],
        },
        MirSpanMap {
            schema_version: 1,
            hint_mode: "compact".to_owned(),
            captured_body_spans: vec![],
            entries: vec![HintSite {
                call_site: HintCallSite { col: 0, ..valid_entry.call_site.clone() },
                ..valid_entry.clone()
            }],
        },
        MirSpanMap {
            schema_version: 1,
            hint_mode: "compact".to_owned(),
            captured_body_spans: vec![],
            entries: vec![HintSite { macro_path: "a:::b".to_owned(), ..valid_entry }],
        },
    ];
    for bad in bad_maps {
        assert!(
            matches!(HintSiteTable::from_span_map(bad), Err(HintSiteError::InvalidSchema(_))),
            "expected programmatic MirSpanMap violation to fail closed"
        );
    }
}

#[test]
fn capture_json_errors_report_capture_artifact_in_display() {
    let err_json = body_layouts_from_capture_json("{not json").unwrap_err();
    assert!(matches!(err_json, HintSiteError::InvalidCaptureJson(_)));
    assert!(err_json.to_string().contains("capture.json"));
    assert!(!err_json.to_string().contains("mir_span_map.json"));

    let err_schema = body_layouts_from_capture_json(r#"{"program": {}}"#).unwrap_err();
    assert!(matches!(err_schema, HintSiteError::InvalidCaptureSchema(_)));
    assert!(err_schema.to_string().contains("capture.json"));
    assert!(!err_schema.to_string().contains("mir_span_map.json"));

    let dup_body = r#"{
      "program": {
        "bodies": [
          { "identity": "rust-path-v1::f", "blocks": [] },
          { "identity": "rust-path-v1::f", "blocks": [] }
        ]
      }
    }"#;
    let err_dup = body_layouts_from_capture_json(dup_body).unwrap_err();
    assert!(matches!(err_dup, HintSiteError::InvalidCaptureSchema(_)));
    assert!(err_dup.to_string().contains("duplicate body identity"));
}

#[test]
fn rejects_duplicate_call_site_and_out_of_bounds_bindings() {
    let dup = r#"{
      "schema_version": 1,
      "hint_mode": "compact",
      "entries": [
        {"body": "b", "block": 0, "stmt": 0,
         "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
         "macro_path": "c::m"},
        {"body": "b", "block": 0, "stmt": 1,
         "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
         "macro_path": "c::m"}
      ]
    }"#;
    assert!(matches!(
        HintSiteTable::from_json_str(dup),
        Err(HintSiteError::DuplicateCallSite { .. })
    ));

    let one = r#"{
      "schema_version": 1,
      "hint_mode": "compact",
      "entries": [
        {"body": "rust-path-v1::f", "block": 1, "stmt": 2,
         "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
         "macro_path": "c::m"}
      ]
    }"#;
    let table = HintSiteTable::from_json_str(one).expect("parse one");

    // Unknown body
    assert!(matches!(
        table.bind_to_bodies(&BTreeMap::new()),
        Err(HintSiteError::UnknownBody { .. })
    ));

    // Block out of bounds
    let mut bad_block = BTreeMap::new();
    bad_block.insert("rust-path-v1::f".to_owned(), BodyBlockLayout { block_stmt_counts: vec![5] });
    assert!(matches!(
        table.bind_to_bodies(&bad_block),
        Err(HintSiteError::BlockOutOfBounds { block: 1, block_count: 1, .. })
    ));

    // Statement out of bounds (`stmt == 2 > 1`)
    let mut bad_stmt = BTreeMap::new();
    bad_stmt
        .insert("rust-path-v1::f".to_owned(), BodyBlockLayout { block_stmt_counts: vec![0, 1] });
    assert!(matches!(
        table.bind_to_bodies(&bad_stmt),
        Err(HintSiteError::StmtOutOfBounds { block: 1, stmt: 2, stmt_count: 1, .. })
    ));
}

#[test]
fn rejects_duplicate_json_keys_fail_closed() {
    let dup_span_maps = [
        // Top-level duplicate key
        r#"{"schema_version": 2, "schema_version": 1, "hint_mode": "compact", "entries": []}"#,
        // Nested entry duplicate key
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "block": 1, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c::m"
        }]}"#,
        // Deeply nested call_site duplicate key
        r#"{"schema_version": 1, "hint_mode": "compact", "entries": [{
            "body": "b", "block": 0, "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 1, "lo": 2, "hi": 5, "line": 1, "col": 1},
            "macro_path": "c::m"
        }]}"#,
    ];
    for raw in dup_span_maps {
        let err = parse_mir_span_map(raw).unwrap_err();
        assert!(
            matches!(err, HintSiteError::InvalidJson(ref msg) if msg.contains("duplicate JSON key")),
            "expected duplicate-key InvalidJson for {raw}, got {err:?}"
        );
    }

    let dup_captures = [
        r#"{"program": {"bodies": []}, "program": {"bodies": []}}"#,
        r#"{"program": {"bodies": [{"identity": "a", "identity": "b", "blocks": []}]}}"#,
    ];
    for raw in dup_captures {
        let err = body_layouts_from_capture_json(raw).unwrap_err();
        assert!(
            matches!(err, HintSiteError::InvalidCaptureJson(ref msg) if msg.contains("duplicate JSON key")),
            "expected duplicate-key InvalidCaptureJson for {raw}, got {err:?}"
        );
    }
}

#[test]
fn parses_v2_span_map_with_macro_ordinals_and_in_scope_locals() {
    let raw = r#"{
      "schema_version": 2,
      "hint_mode": "compact",
      "captured_body_spans": [
        { "body": "rust-path-v1::f", "file": "src/lib.rs", "lo": 10, "hi": 300 }
      ],
      "entries": [
        {
          "body": "rust-path-v1::f",
          "block": 2,
          "stmt": 1,
          "call_site": { "file": "src/lib.rs", "lo": 100, "hi": 130, "line": 5, "col": 5 },
          "hint_invocation_span": { "file": "src/lib.rs", "lo": 50, "hi": 75, "line": 2, "col": 9 },
          "macro_ordinal": 0,
          "macro_def_site": null,
          "expansion_depth": 2,
          "macro_path": "anneal::loop_invariant",
          "in_scope_locals": [
            {
              "name": "a",
              "status": "ok",
              "local_id": 2,
              "ty_index": 2,
              "scope": 0,
              "is_arg": true,
              "arg_projection": { "param_local": 1, "fields": [0] },
              "init_state": "initialized",
              "uninit_projections": []
            },
            {
              "name": "t",
              "status": "ok",
              "local_id": 3,
              "ty_index": 3,
              "scope": 1,
              "is_arg": false,
              "arg_projection": null,
              "init_state": "partially_uninit",
              "uninit_projections": [".0"]
            },
            {
              "name": "mac_z",
              "status": "poisoned_macro_binding",
              "scope": 1
            }
          ]
        },
        {
          "body": "rust-path-v1::f",
          "block": 2,
          "stmt": 1,
          "call_site": { "file": "src/lib.rs", "lo": 100, "hi": 130, "line": 5, "col": 5 },
          "hint_invocation_span": { "file": "src/lib.rs", "lo": 50, "hi": 75, "line": 2, "col": 9 },
          "macro_ordinal": 1,
          "macro_def_site": { "file": "src/lib.rs", "lo": 20, "hi": 40, "line": 1, "col": 1 },
          "expansion_depth": 2,
          "macro_path": "anneal::loop_invariant",
          "in_scope_locals": []
        }
      ]
    }"#;
    let table = HintSiteTable::from_json_str(raw).expect("parse v2");
    assert_eq!(table.schema_version(), MIR_SPAN_MAP_SCHEMA_VERSION_V2);
    assert_eq!(table.captured_body_spans().len(), 1);
    assert_eq!(table.len(), 2);
    let sites = table.for_body("rust-path-v1::f");
    assert_eq!(sites[0].macro_ordinal, 0);
    assert_eq!(sites[1].macro_ordinal, 1);
    assert!(matches!(
        &sites[0].in_scope_locals[0].status,
        InScopeLocalStatus::Ok {
            arg_projection: Some(ArgProjection { param_local: 1, fields }),
            init_state: LocalInitState::Initialized,
            ..
        } if fields == &[0]
    ));
    assert!(matches!(
        &sites[0].in_scope_locals[1].status,
        InScopeLocalStatus::Ok {
            init_state: LocalInitState::PartiallyUninit,
            uninit_projections,
            ..
        } if uninit_projections == &[".0"]
    ));
    assert_eq!(sites[0].in_scope_locals[2].status, InScopeLocalStatus::PoisonedMacroBinding);

    let capture_json = r#"{
      "program": {
        "bodies": [
          {
            "identity": "rust-path-v1::f",
            "blocks": [
              { "statements": [], "terminator": { "kind": "goto", "block": 1 } },
              { "statements": [], "terminator": { "kind": "switch_int", "operand": {"kind":"constant"}, "targets": [["1", 2]], "otherwise": 3 } },
              { "statements": [{}], "terminator": { "kind": "goto", "block": 1 } },
              { "statements": [], "terminator": { "kind": "ret" } }
            ]
          }
        ]
      }
    }"#;
    let cfgs = body_cfgs_from_capture_json(capture_json).expect("cfgs");
    assert_eq!(cfgs["rust-path-v1::f"].block_succs, vec![vec![1], vec![2, 3], vec![1], vec![]]);
}

#[test]
fn body_cfgs_fail_closed_on_malformed_or_oob_terminators() {
    // 0-successor terminators and explicit `target: null` on calls are valid.
    let ok_json = r#"{
      "program": {
        "bodies": [
          {
            "identity": "rust-path-v1::ok",
            "blocks": [
              { "statements": [], "terminator": { "kind": "call", "target": null } },
              { "statements": [], "terminator": { "kind": "ret" } },
              { "statements": [], "terminator": { "kind": "unreachable" } },
              { "statements": [], "terminator": { "kind": "unwind_resume" } },
              { "statements": [], "terminator": { "kind": "unsupported" } }
            ]
          }
        ]
      }
    }"#;
    let ok = body_cfgs_from_capture_json(ok_json).expect("valid terminators");
    assert_eq!(ok["rust-path-v1::ok"].block_succs, vec![Vec::<usize>::new(); 5]);

    // Layout-only v1 fixtures without `terminator` remain accepted by
    // `body_layouts_from_capture_json`, while `body_cfgs_from_capture_json`
    // rejects them fail-closed.
    let layout_only = r#"{
      "program": { "bodies": [{ "identity": "rust-path-v1::lo", "blocks": [{ "statements": [{}] }] }] }
    }"#;
    assert_eq!(
        body_layouts_from_capture_json(layout_only).unwrap()["rust-path-v1::lo"].block_stmt_counts,
        vec![1]
    );
    assert!(matches!(
        body_cfgs_from_capture_json(layout_only),
        Err(HintSiteError::InvalidCaptureSchema(_))
    ));

    // Malformed, unknown, missing-target, and out-of-bounds terminators fail
    // closed.
    for (label, term) in [
        ("non-object terminator", r#"123"#),
        ("missing kind", r#"{}"#),
        ("unknown kind", r#"{"kind": "tail_call", "block": 0}"#),
        ("goto missing block", r#"{"kind": "goto"}"#),
        ("goto oob", r#"{"kind": "goto", "block": 1}"#),
        ("switch_int missing targets", r#"{"kind": "switch_int", "otherwise": 0}"#),
        ("switch_int bad pair", r#"{"kind": "switch_int", "targets": [["0"]], "otherwise": 0}"#),
        (
            "switch_int oob target",
            r#"{"kind": "switch_int", "targets": [["0", 5]], "otherwise": 0}"#,
        ),
        ("switch_int oob otherwise", r#"{"kind": "switch_int", "targets": [], "otherwise": 1}"#),
        ("assert null target", r#"{"kind": "assert", "target": null}"#),
        ("drop oob target", r#"{"kind": "drop", "target": 2}"#),
        ("call missing target", r#"{"kind": "call"}"#),
        ("call oob target", r#"{"kind": "call", "target": 1}"#),
        ("core_call string target", r#"{"kind": "core_call", "target": "0"}"#),
    ] {
        let raw = format!(
            r#"{{"program": {{"bodies": [{{"identity": "rust-path-v1::bad", "blocks": [{{"statements": [], "terminator": {term}}}]}}]}}}}"#
        );
        assert!(
            matches!(
                body_cfgs_from_capture_json(&raw),
                Err(HintSiteError::InvalidCaptureSchema(_))
            ),
            "{label}: expected InvalidCaptureSchema for {raw}"
        );
    }
}
