// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for match range ordering, shifts, integer constants,
//! diagnostics/suggestions, binder wrapping/literal settling, and MIR
//! capture metadata traversal in `anneal-spec-lower`.

#![forbid(unsafe_code)]

use anneal_spec_lower::{
    closure::parse_capture_json, lower, Diagnostic, LowerError, Lowered, Source, SourceMap, SrcSpan,
};
use proc_macro2::Span;
use serde_json::{json, Value};

fn src(text: &str) -> [Source; 1] {
    [Source { label: "spec.rs".into(), text: text.into(), module: Vec::new() }]
}

fn lower_err_raw(sources: &[Source]) -> Vec<LowerError> {
    match lower(sources) {
        Ok(low) => panic!("expected lowering failure, succeeded:\n{}", low.spec_lean),
        Err(errs) => errs,
    }
}

fn lower_spec(body: &str) -> Lowered {
    let wrapped = format!("external_spec! {{ {body} }}");
    let sources = src(&wrapped);
    lower(&sources).unwrap_or_else(|errs| panic!("lowering failed:\n{}", errs[0].render(&sources)))
}

fn expect_spec_err(body: &str, code: &str) -> Diagnostic {
    let wrapped = format!("external_spec! {{ {body} }}");
    let sources = src(&wrapped);
    let errs = match lower(&sources) {
        Ok(low) => panic!("expected {code}, succeeded:\n{}", low.spec_lean),
        Err(errs) => errs,
    };
    let msgs: Vec<String> = errs.iter().map(|e| format!("{}", e.diag)).collect();
    errs.into_iter()
        .map(|e| e.diag)
        .find(|d| d.code == code)
        .unwrap_or_else(|| panic!("expected {code} in {wrapped}, got: {msgs:?}"))
}

#[test]
fn test_match_ranges_shift_terms_and_int_const_edges() {
    // Crossing -1 -> 0, mixed signs, -0, and i128 bounds must cover cleanly.
    let ok = lower_spec(
        "#[spec(
            requires(match a { -128..=-2 => true, -1..=0 => true, _ => false }),
            ensures(match b { i128::MIN..=-1 => true, -0..=i128::MAX => true, _ => false }),
            ensures(wrapping_shr(x, 1u32) == x && wrapping_shl(x, 1u32) == x),
            ensures(wrapping_shl(y, 1u32) == y && x >= i16::MIN && x <= i16::MAX),
            ensures(u16::BITS == 16u32),
        )] fn f(a: i8, b: i128, x: i16, y: u16);",
    );
    assert!(ok.spec_lean.contains("Trusted.MirSemantics.intShiftRight"));
    assert!(ok
        .spec_lean
        .contains("(Trusted.MirSemantics.intEmod (Trusted.MirSemantics.intShiftLeft"));
    assert!(ok.spec_lean.contains("+ 32768) 65536 - 32768)"));
    assert!(ok.spec_lean.contains(") 65536)"));

    // Earlier disjoint/overlapping intervals cover -5..=0 across -1 -> 0.
    let covered = expect_spec_err(
        "#[spec(requires(match a { \
            -5..=-2 => true, -3..=-1 => true, 0 => true, -5..=0 => false, _ => true \
         }))] fn f(a: i8);",
        "E_ANNEAL_UNREACHABLE_MATCH_ARM",
    );
    assert!(covered.message.contains("`-5..=0` is already matched"), "got: {}", covered.message);

    // Gap at -3 leaves -5..=0 uncovered; 0..=5 leaves -1 uncovered.
    let gapped = lower_spec(
        "#[spec(
            requires(match a { -5..=-4 => true, -2..=0 => true, -5..=0 => false, _ => true }),
            ensures(match a { 0..=5 => true, -1..=5 => false, _ => true }),
        )] fn f(a: i8);",
    );
    assert!(gapped.spec_lean.contains("fn0_pre"));

    // Negative and mixed lit_le checks: reversed negative range fails cleanly.
    let rev_neg = expect_spec_err(
        "#[spec(requires(match a { -2..=-5 => true, _ => false }))] fn f(a: i8);",
        "E_ANNEAL_UNREACHABLE_MATCH_ARM",
    );
    assert!(rev_neg.message.contains("lower bound exceeds"), "got: {}", rev_neg.message);

    let rev_mixed = expect_spec_err(
        "#[spec(requires(match a { 0..=-1 => true, _ => false }))] fn f(a: i8);",
        "E_ANNEAL_UNREACHABLE_MATCH_ARM",
    );
    assert!(rev_mixed.message.contains("lower bound exceeds"), "got: {}", rev_mixed.message);
}

#[test]
fn test_suggest_undecidable_if_ambiguous_arith_and_wrap_low_edges() {
    // Levenshtein distance <= 2 (inserts or deletes) suggests; >= 3 omits help.
    let near1 = expect_spec_err(
        "#[pure] fn alpha_beta(x: u8) -> u8 { x }
         #[spec(ensures(alpha_beeeta(1u8) == 1u8))] fn f();",
        "E_ANNEAL_SPEC_UNKNOWN_FN",
    );
    assert_eq!(near1.help.as_deref(), Some("did you mean `alpha_beta`?"));

    let ident_near = expect_spec_err(
        "#[spec(requires(cont == 0u8))] fn f(count: u8);",
        "E_ANNEAL_SPEC_UNKNOWN_IDENT",
    );
    assert_eq!(ident_near.help.as_deref(), Some("a binding with a similar name exists: `count`"));

    let near2 = expect_spec_err(
        "#[pure] fn alpha_beta(x: u8) -> u8 { x }
         #[spec(ensures(alpha_ba(1u8) == 1u8))] fn f();",
        "E_ANNEAL_SPEC_UNKNOWN_FN",
    );
    assert_eq!(near2.help.as_deref(), Some("did you mean `alpha_beta`?"));

    let far = expect_spec_err(
        "#[pure] fn alpha_beta(x: u8) -> u8 { x }
         #[spec(ensures(alpha_b(1u8) == 1u8))] fn f();",
        "E_ANNEAL_SPEC_UNKNOWN_FN",
    );
    assert!(far.help.is_none(), "expected no help at distance >= 3, got {:?}", far.help);

    // prop_local propagates undecidable condition & requires decidable if.
    let undec = expect_spec_err(
        "#[spec(requires({ let c: bool = (() == ()); 1u8 == if c { 1u8 } else { 2u8 } }))]
         fn f();",
        "E_ANNEAL_UNDECIDABLE_SPEC_IF",
    );
    assert!(undec.help.as_deref().unwrap_or("").contains("choose between `bool` facts"));

    // Ambiguous integer arithmetic mentions op, type, and help.
    let ambig = expect_spec_err(
        "#[spec(requires(x + 1u8 == 2u8))] fn f(x: u8);",
        "E_ANNEAL_AMBIGUOUS_SPEC_ARITH",
    );
    assert!(ambig.message.contains("`+` on `u8` is ambiguous:"));
    assert!(ambig.help.as_deref().unwrap_or("").contains("write `math(a) + math(b)`"));

    // wrap_low filters shadowed binder facts & wraps Prop/Int/Unit/UntypedIf.
    let leak_err = expect_spec_err(
        "#[spec(requires(({ let z = d; z != 0usize }) && ({ let z = d; math(1 / z) == 0 })))]
         fn f(d: usize);",
        "E_ANNEAL_UNGUARDED_SPEC_DIV",
    );
    assert!(leak_err.message.contains("may be zero"));
    let wrapped = lower_spec(
        "#[spec(
            requires(if ({ let z = 0usize; d != z }) { d != 0usize } else { true }),
            requires(({ let x = 1u8; wrapping_add(x, 1u8) }) == 2u8),
            requires(({ let u = (); u }) == ()),
            ensures(|ret| ret == { let k = flag; if k { 2 } else { 3 } }),
        )] fn f(d: usize, flag: bool) -> u8;",
    );
    assert!(wrapped.spec_lean.contains("(let \u{00ab}x\u{00bb}"), "got:\n{}", wrapped.spec_lean);
    assert!(wrapped.spec_lean.contains("(let \u{00ab}u\u{00bb}"), "got:\n{}", wrapped.spec_lean);
    assert!(wrapped.spec_lean.contains("(let \u{00ab}k\u{00bb}"), "got:\n{}", wrapped.spec_lean);

    // Out-of-range literal leaf inside nested UntypedIf triggers check_range.
    let range_err = expect_spec_err(
        "#[spec(requires(x == if b { 1 } else { if c { 2 } else { 300 } }))]
         fn f(x: u8, b: bool, c: bool);",
        "E_ANNEAL_SPEC_LITERAL_RANGE",
    );
    assert!(range_err.message.contains("literal `300` is out of range for `u8`"));

    // int_term rejects bool, (), and untyped-if with exact describe() strings.
    let bool_err = expect_spec_err(
        "#[spec(requires(math { true + 1 } == 0))] fn f();",
        "E_ANNEAL_SPEC_TYPE_MISMATCH",
    );
    assert!(bool_err.message.contains("found `bool`"), "got: {}", bool_err.message);
    let unit_err = expect_spec_err(
        "#[spec(requires(math { () + 1 } == 0))] fn f();",
        "E_ANNEAL_SPEC_TYPE_MISMATCH",
    );
    assert!(unit_err.message.contains("found `()`"), "got: {}", unit_err.message);
    let uif_err = expect_spec_err(
        "#[spec(requires((if b { 1 } else { 2 }) == ()))] fn f(b: bool);",
        "E_ANNEAL_SPEC_TYPE_MISMATCH",
    );
    assert!(uif_err.message.contains("an `if` of integer literals"), "got: {}", uif_err.message);
}

#[test]
fn test_diag_span_join_sourcemap_utf8_and_render_edges() {
    // SrcSpan::join is symmetric and merges min start / max end.
    let a = SrcSpan { start_byte: 5, end_byte: 10, lo_line: 1, lo_col: 6, hi_line: 1, hi_col: 11 };
    let b = SrcSpan { start_byte: 15, end_byte: 22, lo_line: 2, lo_col: 3, hi_line: 2, hi_col: 10 };
    assert_eq!(a.join(b), b.join(a));
    assert_eq!(
        a.join(b),
        SrcSpan { start_byte: 5, end_byte: 22, lo_line: 1, lo_col: 6, hi_line: 2, hi_col: 10 }
    );

    // UTF-8 multi-byte chars advance 1 scalar column; single-line width holds.
    let line_txt =
        "/* \u{00e9}\u{1f980} */ external_spec! { #[spec(requires(true == 1u8))] fn f(); }";
    let sources = src(line_txt);
    let errs = lower_err_raw(&sources);
    let map = SourceMap::new(line_txt);
    let s = map.span(errs[0].diag.span);
    assert_eq!(s.lo_line, 1);
    assert_eq!(&line_txt[s.start_byte..s.end_byte], "true == 1u8");
    assert_eq!(s.hi_col - s.lo_col, 11);
    let single_rendered = errs[0].diag.render("spec.rs", &map);
    let caret_pad = " ".repeat(s.lo_col - 1);
    assert!(
        single_rendered.contains(&format!(" | {caret_pad}^^^^^^^^^^^")),
        "got:\n{single_rendered}"
    );

    // Multiline error renders width-1 caret and honors OOB line clamp cleanly.
    let multi = "external_spec! {\n#[spec(requires(\ntrue ==\n1u8\n))]\nfn f(); }";
    let multi_src = src(multi);
    let multi_err = lower_err_raw(&multi_src).pop().unwrap().diag;
    let multi_render = multi_err.render("m.rs", &SourceMap::new(multi));
    let caret_line = multi_render.lines().last().unwrap();
    assert!(caret_line.trim().ends_with('^') && !caret_line.contains("^^"), "got:\n{multi_render}");
    assert_eq!(SourceMap::new("abc").span(multi_err.span).start_byte, 3);

    // Diagnostic::fmt prints `(help: ...)` iff help is Some; gutter aligns.
    let d_no_help = Diagnostic::new("E_CODE", Span::call_site(), "plain msg");
    assert_eq!(format!("{d_no_help}"), "error[E_CODE]: plain msg");
    assert!(d_no_help.render("z.rs", &SourceMap::new("")).contains(" | ^\n"));
    let d_help = Diagnostic::new("E_CODE", Span::call_site(), "msg").help("fix it");
    assert_eq!(format!("{d_help}"), "error[E_CODE]: msg (help: fix it)");
    assert!(d_help.render("x.rs", &SourceMap::new("")).contains(" = help: fix it\n"));

    let pad_text =
        format!("{}external_spec! {{ #[spec(requires(true == 1u8))] fn f(); }}", "\n".repeat(9));
    let pad_err = lower_err_raw(&src(&pad_text)).pop().unwrap().diag;
    let pad_render = pad_err.render("p.rs", &SourceMap::new(&pad_text));
    assert!(
        pad_render.contains("\n  --> p.rs:10:34\n   |\n10 | external_spec!"),
        "got:\n{pad_render}"
    );
}

#[test]
fn test_closure_capture_ptr_metadata_proj_rv_term_and_enum_tag_edges() {
    let parse_ok = |val: Value| parse_capture_json(&val.to_string()).expect("valid capture JSON");
    let make_enum_body = |tag_repr: Value, discrs: Value| {
        json!({
            "scope": "crate",
            "bodies": [{
                "identity": "rust-path-v1::e",
                "is_unsafe": false,
                "arg_count": 0,
                "local_tys": [{
                    "kind": "enum",
                    "id": 1,
                    "discr_width": "i8",
                    "discr_signed": false,
                    "tag_repr": tag_repr,
                    "discriminants": discrs
                }]
            }]
        })
    };

    // Valid zero_sized & scalar tag_repr + string/uint discriminants.
    let e_zero = parse_ok(make_enum_body(json!({"kind": "zero_sized"}), json!(["0", 1])));
    assert_eq!(
        e_zero.bodies[0].signature.as_ref().unwrap().ret_lean,
        ".enum { id := 1, discrWidth := .i8, discrSigned := false, \
         tagRepr := .zeroSized, discriminants := [0, 1] }"
    );
    let e_scalar = parse_ok(make_enum_body(
        json!({"kind": "scalar", "width": "i8", "signed": false}),
        json!([0]),
    ));
    assert!(e_scalar.bodies[0].signature.as_ref().unwrap().ret_lean.contains(".scalar .i8 false"));

    // Invalid tag_repr and discriminants record lazy signature errors.
    for (bad_tag, bad_discr, needle) in [
        (json!({"kind": "niche"}), json!([0]), "unknown enum tag_repr kind"),
        (json!({"kind": "zero_sized"}), json!([""]), "invalid enum discriminant string"),
        (json!({"kind": "zero_sized"}), json!(["-1"]), "invalid enum discriminant string"),
        (json!({"kind": "zero_sized"}), json!([true]), "invalid enum discriminant true"),
    ] {
        let cap = parse_ok(make_enum_body(bad_tag, bad_discr));
        let err = cap.bodies[0].signature.as_ref().unwrap_err();
        assert!(err.contains(needle), "expected `{needle}`, got `{err}`");
    }

    // Fake ptr metadata elimination vs arg_count/nop/assign_place/mentions.
    let fake_rv = json!({
        "kind": "fake_address_of",
        "place": {"local": 1, "projection": [{"kind": "deref"}]}
    });
    let raw_ptr = |arg_count: usize, mutability: &str, stmts: Vec<Value>, term: Value| {
        let doc = json!({
            "scope": "crate",
            "bodies": [{
                "identity": "rust-path-v1::m",
                "is_unsafe": false,
                "arg_count": arg_count,
                "local_tys": [
                    {"kind": "unit"},
                    {"kind": "ref", "mutability": "shared", "pointee": {"kind": "unit"}},
                    {"kind": "raw_ptr", "mutability": mutability, "pointee": {"kind": "unit"}}
                ],
                "blocks": [{"statements": stmts, "terminator": term}]
            }]
        });
        parse_ok(doc).bodies[0].has_raw_ptr_local
    };
    let ptr_body = |m: &str, ex: Option<Value>, t: Value| {
        let mut stmts = vec![json!({"kind": "assign", "local": 2, "value": fake_rv})];
        stmts.extend(ex);
        raw_ptr(1, m, stmts, t)
    };

    // Clean *const fake local & nop/assign_place pass; lid <= arg_count fails.
    assert!(!ptr_body("shared", Some(json!({"kind": "nop"})), json!({"kind": "ret"})));
    assert!(raw_ptr(
        2,
        "shared",
        vec![json!({"kind": "assign", "local": 2, "value": fake_rv})],
        json!({"kind": "ret"}),
    ));
    assert!(ptr_body("mut", None, json!({"kind": "ret"})));
    assert!(!raw_ptr(
        1,
        "shared",
        vec![json!({
            "kind": "assign_place",
            "place": {"local": 2, "projection": []},
            "value": fake_rv
        })],
        json!({"kind": "ret"}),
    ));

    let use_2 = json!({"kind": "copy", "local": 2});
    let safe_const = json!({"kind": "constant"});
    for bad_rv in [
        json!({"kind": "binary", "left": safe_const, "right": use_2}),
        json!({"kind": "binary", "left": use_2, "right": safe_const}),
        json!({"kind": "aggregate_range", "start": use_2, "end": safe_const}),
        json!({"kind": "aggregate_range_to", "end": use_2}),
        json!({"kind": "aggregate_range_from", "start": use_2}),
        json!({"kind": "aggregate_option", "payload": use_2}),
        json!({"kind": "aggregate_array", "elems": [use_2]}),
        json!({"kind": "repeat", "operand": use_2}),
        json!({"kind": "use_retag", "operand": use_2}),
        json!({
            "kind": "ref",
            "place": {"local": 1, "projection": [{"kind": "deref"}, {"kind": "index", "local": 2}]}
        }),
    ] {
        let st = json!({"kind": "assign", "local": 0, "value": bad_rv});
        assert!(ptr_body("shared", Some(st), json!({"kind": "ret"})));
    }
    for ok_rv in [
        json!({"kind": "binary", "left": safe_const, "right": safe_const}),
        json!({"kind": "aggregate_range", "start": safe_const, "end": safe_const}),
        json!({"kind": "aggregate_range_to", "end": safe_const}),
        json!({"kind": "aggregate_range_from", "start": safe_const}),
        json!({"kind": "aggregate_option", "payload": safe_const}),
        json!({"kind": "aggregate_array", "elems": [safe_const]}),
        json!({"kind": "repeat", "operand": safe_const}),
        json!({"kind": "use_retag", "operand": safe_const}),
    ] {
        let st = json!({"kind": "assign", "local": 0, "value": ok_rv});
        assert!(!ptr_body("shared", Some(st), json!({"kind": "ret"})));
    }
    for bad_term in [
        json!({"kind": "drop", "place": {"local": 2, "projection": []}}),
        json!({"kind": "assert", "cond": use_2}),
        json!({"kind": "switch_int", "operand": use_2}),
        json!({"kind": "call_ne", "args": [], "dst": 2}),
        json!({"kind": "call_ne", "args": [use_2], "dst": 0}),
    ] {
        assert!(ptr_body("shared", None, bad_term));
    }
    for ok_term in [
        json!({"kind": "drop", "place": {"local": 1, "projection": []}}),
        json!({"kind": "assert", "cond": safe_const}),
        json!({"kind": "switch_int", "operand": safe_const}),
        json!({"kind": "call_ne", "args": [safe_const], "dst": 0}),
    ] {
        assert!(!ptr_body("shared", None, ok_term));
    }
}
