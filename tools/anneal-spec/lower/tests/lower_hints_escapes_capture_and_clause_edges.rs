// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case integration tests for `anneal_spec_lower`: `mir_span_map.json`
//! error formatting and schema validation, Lean string literal escaping,
//! capture manifest diagnostics, `external_spec!` token checking, and
//! expression/clause lowering edge cases.

#![forbid(unsafe_code)]

use std::{collections::BTreeMap, str::FromStr};

use anneal_spec_lower::{
    ast::{Clause, Expr, ExprKind, IntTy, Param, SpannedClause, SpecFn, Ty},
    check::{lower_fn, Env, HelperSig, Uses},
    closure::parse_capture_json,
    hint_sites::{
        HintCallSite, HintSite, HintSiteError, HintSiteTable, MirSpanMap,
        MIR_SPAN_MAP_SCHEMA_VERSION,
    },
    lower, lower_with,
    parse::check_external_syntax,
    Diagnostic, Format, LowerError, Lowered, Options, Source,
};
use proc_macro2::{Span, TokenStream};
use serde_json::{json, Value};

fn src(text: &str) -> [Source; 1] {
    [Source { label: "spec.rs".into(), text: text.into(), module: Vec::new() }]
}

fn lower_ok(sources: &[Source], opts: &Options) -> Lowered {
    lower_with(sources, opts)
        .unwrap_or_else(|errs| panic!("lowering failed:\n{}", errs[0].render(sources)))
}

fn lower_errs(sources: &[Source], opts: &Options) -> Vec<LowerError> {
    match lower_with(sources, opts) {
        Ok(_) => panic!("expected lowering failure"),
        Err(errs) => errs,
    }
}

fn lower_fn_errs(spec_fn: &SpecFn, helpers: &BTreeMap<String, HelperSig>) -> Vec<Diagnostic> {
    match lower_fn(spec_fn, helpers, &Uses::default()) {
        Ok(_) => panic!("expected lower_fn failure"),
        Err(errs) => errs,
    }
}

fn unit_body(identity: &str, is_external: bool, bad_ty: bool) -> Value {
    let ty = if bad_ty { json!({"kind": "bad"}) } else { json!({"kind": "unit"}) };
    json!({
        "identity": identity,
        "is_unsafe": false,
        "is_external": is_external,
        "arg_count": 0,
        "local_tys": [ty],
    })
}

fn parse_cap_val(doc: Value) -> anneal_spec_lower::CapturedProgramSummary {
    parse_capture_json(&doc.to_string()).expect("parse synthetic capture JSON")
}

#[test]
fn hint_site_errors_format_and_validate_integer_fields() {
    let err_json = HintSiteTable::from_json_str("{").expect_err("invalid JSON");
    assert!(matches!(err_json, HintSiteError::InvalidJson(_)));
    assert!(err_json.to_string().contains("invalid mir_span_map.json JSON"), "{err_json}");

    let err_schema = HintSiteTable::from_json_str("{}").expect_err("missing fields");
    assert!(matches!(err_schema, HintSiteError::InvalidSchema(_)));
    assert!(err_schema.to_string().contains("invalid mir_span_map.json schema"), "{err_schema}");

    let call_site = HintCallSite { file: "src/lib.rs".into(), lo: 10, hi: 20, line: 7, col: 5 };
    let site = HintSite {
        body: "rust-path-v1::demo".into(),
        block: 0,
        stmt: 0,
        call_site,
        macro_path: "demo::mark".into(),
    };
    let dup_map = MirSpanMap {
        schema_version: MIR_SPAN_MAP_SCHEMA_VERSION,
        hint_mode: "compact".into(),
        entries: vec![site.clone(), site],
    };
    let err_dup = HintSiteTable::from_span_map(dup_map).expect_err("duplicate call site");
    let dup_msg = err_dup.to_string();
    assert!(dup_msg.contains("duplicate hint call site"), "{dup_msg}");
    assert!(dup_msg.contains("src/lib.rs:7:5 (10..20)"), "{dup_msg}");

    let bad_lo = json!({
        "schema_version": 1,
        "hint_mode": "compact",
        "entries": [{
            "body": "rust-path-v1::demo",
            "block": 0,
            "stmt": 0,
            "call_site": {"file": "src/lib.rs", "lo": -1, "hi": 2, "line": 1, "col": 1},
            "macro_path": "demo::mark"
        }]
    });
    let err_u32 = HintSiteTable::from_json_str(&bad_lo.to_string()).expect_err("negative lo");
    let has_u32_msg = matches!(
        err_u32,
        HintSiteError::InvalidSchema(ref m) if m.contains("non-negative integer")
    );
    assert!(has_u32_msg, "{err_u32:?}");

    let bad_block = json!({
        "schema_version": 1,
        "hint_mode": "compact",
        "entries": [{
            "body": "rust-path-v1::demo",
            "block": "bad",
            "stmt": 0,
            "call_site": {"file": "src/lib.rs", "lo": 1, "hi": 2, "line": 1, "col": 1},
            "macro_path": "demo::mark"
        }]
    });
    let err_usize =
        HintSiteTable::from_json_str(&bad_block.to_string()).expect_err("non-int block");
    assert!(
        matches!(
            err_usize,
            HintSiteError::InvalidSchema(ref m) if m.contains("non-negative integer")
        ),
        "{err_usize:?}"
    );
}

#[test]
fn lean_string_escapes_quotes_backslashes_and_newlines() {
    let s = src("#[cfg_attr(anneal, anneal::spec(ensures(|r| r == 0)))]\npub fn f() -> u32 { 0 }");
    let cap = parse_cap_val(json!({
        "bodies": [
            unit_body("f", false, false),
            unit_body("esc_\"_\\_line1\nline2", false, false),
        ]
    }));
    let opts = Options { capture: Some(cap), ..Options::default() };
    let lowered = lower_ok(&s, &opts);
    assert!(
        lowered.spec_lean.contains("\"rust-path-v1::esc_\\\"_\\\\_line1\\nline2\""),
        "{}",
        lowered.spec_lean
    );
}

#[test]
fn capture_manifest_diagnostics_cover_empty_truncation_and_bad_types() {
    let s_missing =
        src("#[cfg_attr(anneal, anneal::spec(ensures(|r| r == 0)))]\npub fn miss() -> u32 { 0 }");

    let cap_empty = parse_cap_val(json!({"bodies": []}));
    let errs = lower_errs(&s_missing, &Options { capture: Some(cap_empty), ..Options::default() });
    let rendered = errs[0].render(&s_missing);
    assert!(rendered.contains("capture manifest contains 0 bodies"), "{rendered}");

    let many: Vec<Value> = (0..7).map(|i| unit_body(&format!("other_{i}"), false, false)).collect();
    let cap_many = parse_cap_val(json!({"bodies": many}));
    let errs = lower_errs(&s_missing, &Options { capture: Some(cap_many), ..Options::default() });
    let rendered = errs[0].render(&s_missing);
    assert!(rendered.contains("(and 2 more)"), "{rendered}");

    let s_unit = src("#[cfg_attr(anneal, anneal::spec(requires(true)))]\npub fn target_fn() {}");
    let cap_bad_matched = parse_cap_val(json!({
        "mir_profile_version": 2,
        "bodies": [unit_body("target_fn", false, true)]
    }));
    let opts_v2 =
        Options { format: Format::V2Specs, capture: Some(cap_bad_matched), ..Options::default() };
    let errs = lower_errs(&s_unit, &opts_v2);
    assert_eq!(errs[0].diag.code, "E_ANNEAL_UNSUPPORTED_CAPTURE_TYPE");

    let cap_bad_stub = parse_cap_val(json!({
        "bodies": [
            unit_body("target_fn", false, false),
            unit_body("ext_stub", true, true),
        ]
    }));
    let opts_v1 = Options { format: Format::V1, capture: Some(cap_bad_stub), ..Options::default() };
    let errs = lower_errs(&s_unit, &opts_v1);
    assert_eq!(errs[0].diag.code, "E_ANNEAL_UNSUPPORTED_CAPTURE_TYPE");
}

#[test]
fn check_external_syntax_and_unary_neg_type_error() {
    let bad_ts = TokenStream::from_str("fn bad() -> u32;").expect("tokenize invalid stub");
    assert!(check_external_syntax(bad_ts).is_err());

    let ok_ts =
        TokenStream::from_str("#[spec(requires(true))] fn ok() -> u32;").expect("tokenize ok");
    check_external_syntax(ok_ts).expect("valid external_spec tokens must pass");

    let s_neg_bool = src("#[cfg_attr(anneal, anneal::spec(requires(-true)))]\npub fn bad_neg() {}");
    let errs = match lower(&s_neg_bool) {
        Ok(_) => panic!("unary minus on bool must fail"),
        Err(errs) => errs,
    };
    assert_eq!(errs[0].diag.code, "E_ANNEAL_SPEC_TYPE_MISMATCH");
    assert!(errs[0].diag.message.contains("expects an integer"), "{}", errs[0].diag.message);
}

#[test]
fn helper_unit_param_unit_call_untyped_if_and_duplicate_clauses() {
    let s_if = src("\
#[cfg_attr(anneal, anneal::pure)]
pub fn id_u32(x: u32) -> u32 { x }

#[cfg_attr(anneal, anneal::spec(requires(id_u32(if true { 1 } else { 2 }) == 1)))]
pub fn call_if() {}
");
    let lowered = lower_ok(&s_if, &Options::default());
    assert!(lowered.spec_lean.contains("pure_id_u32"), "{}", lowered.spec_lean);

    // Exercise `Binding::HelperParam(_, Ty::Unit)` via `Env::for_helper`.
    let helpers_empty = BTreeMap::new();
    let uses = Uses::default();
    let unit_param = Param { name: "u".into(), ty: Ty::Unit, span: Span::call_site() };
    let env = Env::for_helper(&[unit_param], &helpers_empty, &uses);
    let eq_unit = Expr {
        kind: ExprKind::Binary(
            anneal_spec_lower::ast::BinOp::Eq,
            Box::new(Expr { kind: ExprKind::Ident("u".into()), span: Span::call_site() }),
            Box::new(Expr { kind: ExprKind::Unit, span: Span::call_site() }),
        ),
        span: Span::call_site(),
    };
    let lowered_prop = env.lower_prop(&eq_unit, &mut Vec::new()).expect("lower helper unit param");
    assert!(lowered_prop.contains("\u{00ab}u\u{00bb} ="), "{lowered_prop}");
    assert!(!lowered_prop.contains("() ="), "{lowered_prop}");

    // Exercise `Ty::Unit` helper call lowering and duplicate clause guards.
    let mut helpers = BTreeMap::new();
    helpers.insert(
        "unit_fn".into(),
        HelperSig { lean_name: "pure_unit_fn".into(), params: Vec::new(), ret: Ty::Unit },
    );
    let unit_call_eq = Expr {
        kind: ExprKind::Binary(
            anneal_spec_lower::ast::BinOp::Eq,
            Box::new(Expr {
                kind: ExprKind::Call("unit_fn".into(), Vec::new()),
                span: Span::call_site(),
            }),
            Box::new(Expr { kind: ExprKind::Unit, span: Span::call_site() }),
        ),
        span: Span::call_site(),
    };
    let spec_fn = SpecFn {
        path: "demo".into(),
        params: vec![Param { name: "x".into(), ty: Ty::Int(IntTy::U8), span: Span::call_site() }],
        ret: Ty::Unit,
        is_unsafe: false,
        clauses: vec![SpannedClause {
            clause: Clause::Requires(unit_call_eq),
            span: Span::call_site(),
        }],
        vacuous_ok: None,
        claim: None,
        external: false,
        sig_span: Span::call_site(),
        attr_span: Span::call_site(),
        file: 0,
    };
    let lowered_unit_call = lower_fn(&spec_fn, &helpers, &Uses::default())
        .unwrap_or_else(|errs| panic!("lower unit helper call failed: {}", errs[0].message));
    assert!(
        lowered_unit_call.behavior_pre.as_deref().unwrap_or("").contains("pure_unit_fn"),
        "{:?}",
        lowered_unit_call.behavior_pre
    );

    let mut dup_target = spec_fn.clone();
    dup_target.clauses = vec![
        SpannedClause { clause: Clause::Target("a".into()), span: Span::call_site() },
        SpannedClause { clause: Clause::Target("b".into()), span: Span::call_site() },
    ];
    let errs_target = lower_fn_errs(&dup_target, &helpers);
    assert_eq!(errs_target[0].code, "E_ANNEAL_DUPLICATE_CLAUSE");
    assert!(errs_target[0].message.contains("target"), "{}", errs_target[0].message);

    let mut dup_claim = spec_fn;
    dup_claim.clauses = vec![
        SpannedClause { clause: Clause::Claim("a".into()), span: Span::call_site() },
        SpannedClause { clause: Clause::Claim("b".into()), span: Span::call_site() },
    ];
    let errs_claim = lower_fn_errs(&dup_claim, &helpers);
    assert_eq!(errs_claim[0].code, "E_ANNEAL_DUPLICATE_CLAUSE");
    assert!(errs_claim[0].message.contains("claim"), "{}", errs_claim[0].message);
}
