// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `CanonName`, `NdjsonSource` helpers, and record parsing
//! in `anneal_ndjson_merge::ndjson`.

#![forbid(unsafe_code)]

use anneal_ndjson_merge::{
    MergeError,
    ndjson::{CanonName, CompactExpr, NameSegment, parse_ndjson_bytes},
};

const META_LINE: &str = "{\"meta\":{\"exporter\":{\"name\":\"leanexport\",\"version\":\"3.1.0\"},\
\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0123456789abcdef\",\
\"version\":\"4.35.0\"}}}";

fn parse_ok(lines: &[&str]) -> anneal_ndjson_merge::ndjson::NdjsonSource {
    let mut body = String::from(META_LINE);
    for line in lines {
        body.push('\n');
        body.push_str(line);
    }
    body.push('\n');
    parse_ndjson_bytes(body.as_bytes(), "test", 1024 * 1024).expect("valid ndjson stream")
}

fn parse_malformed(lines: &[&str], needle: &str) {
    let mut body = String::from(META_LINE);
    for line in lines {
        body.push('\n');
        body.push_str(line);
    }
    body.push('\n');
    let err = parse_ndjson_bytes(body.as_bytes(), "test", 1024 * 1024)
        .expect_err("expected malformed ndjson");
    match err {
        MergeError::MalformedNdjson(msg) => {
            assert!(msg.contains(needle), "expected `{needle}` in `{msg}`");
        }
        other => panic!("expected MalformedNdjson containing `{needle}`, got {other:?}"),
    }
}

#[test]
fn canon_name_parse_and_render_edges() {
    // Reject unclosed guillemet, empty guillemets, and embedded delimiters.
    assert_eq!(CanonName::parse_lean_name("\u{00ab}foo"), None);
    assert_eq!(CanonName::parse_lean_name("\u{00ab}\u{00bb}"), None);
    assert_eq!(CanonName::parse_lean_name("a\u{00ab}b"), None);
    assert_eq!(CanonName::parse_lean_name("a\u{00bb}b"), None);
    assert_eq!(CanonName::parse_lean_name("a\nb"), None);
    assert_eq!(CanonName::parse_lean_name("a\rb"), None);

    let quoted = CanonName::parse_lean_name("\u{00ab}a.b\u{00bb}.0").expect("valid quoted name");
    assert_eq!(quoted, CanonName(vec![NameSegment::Str("a.b".into()), NameSegment::Num(0)]));
    assert_eq!(quoted.render_leanexport_name().as_deref(), Some("\u{00ab}a.b\u{00bb}.0"));

    let num_seg = CanonName::parse_lean_name("Foo.0").expect("valid numeric suffix");
    assert_eq!(num_seg, CanonName(vec![NameSegment::Str("Foo".into()), NameSegment::Num(0)]));
    assert_eq!(num_seg.render_leanexport_name().as_deref(), Some("Foo.0"));

    // Single-segment names must not gain a leading dot.
    assert_eq!(CanonName::from_dotted("Foo").render_leanexport_name().as_deref(), Some("Foo"));
    // Multi-char underscore names stay unquoted, unlike bare `_`.
    assert_eq!(CanonName::from_dotted("_a").render_leanexport_name().as_deref(), Some("_a"));
    assert_eq!(
        CanonName::from_dotted("_").render_leanexport_name().as_deref(),
        Some("\u{00ab}_\u{00bb}")
    );

    // Invalid structural segments fail closed when rendering.
    assert_eq!(CanonName(vec![NameSegment::Num(0)]).render_leanexport_name(), None);
    assert_eq!(CanonName(vec![NameSegment::Str("".into())]).render_leanexport_name(), None);
    assert_eq!(
        CanonName(vec![NameSegment::Str("a\u{00ab}b".into())]).render_leanexport_name(),
        None
    );
    assert_eq!(
        CanonName(vec![NameSegment::Str("a\u{00bb}b".into())]).render_leanexport_name(),
        None
    );
    assert_eq!(CanonName(vec![NameSegment::Str("a\nb".into())]).render_leanexport_name(), None);
    assert_eq!(CanonName(vec![NameSegment::Str("a\rb".into())]).render_leanexport_name(), None);
}

#[test]
fn source_accessors_const_us_and_lam_record() {
    let src = parse_ok(&[
        r#"{"in":1,"str":{"pre":0,"str":"Foo"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"x"}}"#,
        r#"{"il":1,"succ":0}"#,
        r#"{"il":2,"succ":1}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"const":{"name":1,"us":[1]}}"#,
        r#"{"ie":2,"const":{"name":1,"us":[0,2]}}"#,
        r#"{"ie":3,"lam":{"binderInfo":"default","body":0,"name":2,"type":0}}"#,
    ]);

    assert_eq!(src.name_str(1), "Foo");
    assert_eq!(src.const_us(0, 1), &[1]);
    assert_eq!(src.const_us(1, 2), &[0, 2]);
    assert!(matches!(src.exprs[1], CompactExpr::Const { name: 1, us_start: 0, us_len: 1 }));
    assert!(matches!(src.exprs[2], CompactExpr::Const { name: 1, us_start: 1, us_len: 2 }));
    assert!(matches!(src.exprs[3], CompactExpr::Lam { name: 2, ty: 0, body: 0, .. }));
}

#[test]
fn compute_expr_reaches_mask_propagates_selected_variants() {
    let src = parse_ok(&[
        r#"{"in":1,"str":{"pre":0,"str":"TargetType"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"OtherType"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"x"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"natVal":"7"}"#,
        r#"{"ie":2,"strVal":"hi"}"#,
        r#"{"ie":3,"app":{"fn":0,"arg":1}}"#,
        r#"{"ie":4,"app":{"fn":1,"arg":0}}"#,
        r#"{"ie":5,"lam":{"binderInfo":"default","name":3,"type":1,"body":0}}"#,
        r#"{"ie":6,"lam":{"binderInfo":"default","name":3,"type":0,"body":1}}"#,
        r#"{"ie":7,"letE":{"name":3,"nondep":true,"type":1,"value":0,"body":0}}"#,
        r#"{"ie":8,"letE":{"name":3,"nondep":true,"type":0,"value":1,"body":0}}"#,
        r#"{"ie":9,"letE":{"name":3,"nondep":true,"type":0,"value":0,"body":1}}"#,
        r#"{"ie":10,"letE":{"name":3,"nondep":true,"type":0,"value":0,"body":0}}"#,
        r#"{"ie":11,"proj":{"typeName":1,"idx":0,"struct":0}}"#,
        r#"{"ie":12,"proj":{"typeName":2,"idx":0,"struct":1}}"#,
        r#"{"ie":13,"proj":{"typeName":2,"idx":0,"struct":0}}"#,
    ]);

    let nat_mask = src.compute_expr_reaches_mask(|n| *n == CanonName::from_dotted("Nat"));
    assert_eq!(
        nat_mask,
        vec![
            false, true, false, true, true, true, true, true, true, true, false, false, true, false
        ]
    );

    let target_mask = src.compute_expr_reaches_mask(|n| *n == CanonName::from_dotted("TargetType"));
    assert_eq!(
        target_mask,
        vec![
            false, false, false, false, false, false, false, false, false, false, false, true,
            false, false
        ]
    );

    let char_mask = src.compute_expr_reaches_mask(|n| *n == CanonName::from_dotted("Char.ofNat"));
    assert!(char_mask[2]);
    assert!(!char_mask[1]);

    let str_of_list_mask =
        src.compute_expr_reaches_mask(|n| *n == CanonName::from_dotted("String.ofList"));
    assert!(str_of_list_mask[2]);
    assert!(!str_of_list_mask[1]);

    let string_mask = src.compute_expr_reaches_mask(|n| *n == CanonName::from_dotted("String"));
    assert!(string_mask[2]);
    assert!(!string_mask[1]);
}

#[test]
fn collect_consts_filtered_epoch_handles_u32_max_and_increments() {
    let src = parse_ok(&[
        r#"{"in":1,"str":{"pre":0,"str":"Alpha"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"Beta"}}"#,
        r#"{"ie":0,"const":{"name":1,"us":[]}}"#,
        r#"{"ie":1,"const":{"name":2,"us":[]}}"#,
        r#"{"ie":2,"app":{"fn":0,"arg":1}}"#,
    ]);

    let mut vis_epoch = vec![1u32; src.exprs.len()];
    let mut epoch = u32::MAX;
    let mut out = Vec::new();
    src.collect_consts_filtered_epoch(&[2], None, &mut vis_epoch, &mut epoch, &mut out);
    assert_eq!(epoch, 1);
    assert_eq!(vis_epoch, vec![1, 1, 1]);
    assert_eq!(out, vec![CanonName::from_dotted("Beta"), CanonName::from_dotted("Alpha")]);

    let mut epoch2 = 0u32;
    let mut vis2 = vec![0u32; src.exprs.len()];
    let mut out2 = Vec::new();
    src.collect_consts_filtered_epoch(&[2], None, &mut vis2, &mut epoch2, &mut out2);
    assert_eq!(epoch2, 1);
    assert_eq!(out2.len(), 2);

    out2.clear();
    src.collect_consts_filtered_epoch(&[2], None, &mut vis2, &mut epoch2, &mut out2);
    assert_eq!(epoch2, 2);
    assert_eq!(vis2, vec![2, 2, 2]);
    assert_eq!(out2.len(), 2);
}

#[test]
fn nat_val_validation_accepts_canonical_and_rejects_malformed() {
    let ok = parse_ok(&[
        r#"{"ie":0,"natVal":"0"}"#,
        r#"{"ie":1,"natVal":"10"}"#,
        r#"{"ie":2,"natVal":"42"}"#,
    ]);
    let lits: Vec<&str> = ok.nat_lits.iter().map(AsRef::as_ref).collect();
    assert_eq!(lits, vec!["0", "10", "42"]);

    for bad in ["", "12a", "01", "001"] {
        let line = format!(r#"{{"ie":0,"natVal":"{bad}"}}"#);
        parse_malformed(&[&line], "natVal");
    }
}

#[test]
fn parse_chunk_reader_rejects_level_and_expr_forward_refs() {
    parse_malformed(&[r#"{"il":1,"succ":1}"#], "forward-references");
    parse_malformed(&[r#"{"il":1,"max":[1,0]}"#], "forward-references");
    parse_malformed(&[r#"{"il":1,"max":[0,1]}"#], "forward-references");
    parse_malformed(&[r#"{"il":1,"imax":[1,0]}"#], "forward-references");
    parse_malformed(&[r#"{"il":1,"imax":[0,1]}"#], "forward-references");

    let base_name = r#"{"in":1,"str":{"pre":0,"str":"x"}}"#;
    let base_sort = r#"{"ie":0,"sort":0}"#;

    let bad_exprs = [
        r#"{"ie":1,"app":{"fn":1,"arg":0}}"#,
        r#"{"ie":1,"app":{"fn":0,"arg":1}}"#,
        r#"{"ie":1,"lam":{"binderInfo":"default","name":1,"type":1,"body":0}}"#,
        r#"{"ie":1,"lam":{"binderInfo":"default","name":1,"type":0,"body":1}}"#,
        r#"{"ie":1,"forallE":{"binderInfo":"default","name":1,"type":1,"body":0}}"#,
        r#"{"ie":1,"forallE":{"binderInfo":"default","name":1,"type":0,"body":1}}"#,
        r#"{"ie":1,"letE":{"name":1,"nondep":true,"type":1,"value":0,"body":0}}"#,
        r#"{"ie":1,"letE":{"name":1,"nondep":true,"type":0,"value":1,"body":0}}"#,
        r#"{"ie":1,"letE":{"name":1,"nondep":true,"type":0,"value":0,"body":1}}"#,
    ];
    for expr in bad_exprs {
        parse_malformed(&[base_name, base_sort, expr], "non-backward expr reference");
    }
}

#[test]
fn record_visitor_reports_expecting_on_type_mismatch() {
    parse_malformed(&["123"], "Lean 3.1.0 NDJSON record object");
    parse_malformed(&[r#"{"ie":0,"const":123}"#], "Expr.const object");
    parse_malformed(&[r#"{"ie":0,"const":{"name":1,"us":123}}"#], "array of u32 indices");
    parse_malformed(
        &[r#"{"ie":0,"mdata":{"data":123,"expr":0}}"#],
        "JSON object mapping strings to strings with unique keys",
    );
    parse_malformed(
        &[
            r#"{"in":1,"str":{"pre":0,"str":"f"}}"#,
            r#"{"ie":0,"sort":0}"#,
            "{\"def\":{\"all\":[1],\"hints\":123,\"levelParams\":[],\"name\":1,\
\"safety\":\"safe\",\"type\":0,\"value\":0}}",
        ],
        "\"opaque\", \"abbrev\", or {\"regular\": u32}",
    );
}
