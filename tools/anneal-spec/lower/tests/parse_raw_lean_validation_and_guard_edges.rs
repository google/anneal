// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge-case tests for `anneal_spec_lower::parse` raw-Lean allowlist checks,
//! attribute syntax helpers, `HintCheckConfig` import/tail guards, and
//! `parse_hint_invocation_slice_with_cfg`.

use anneal_spec_lower::{
    ast::{HintBody, HintVerb},
    parse::{
        check_clause_syntax, check_external_syntax, check_hints_in_source, check_invariant_syntax,
        check_model_syntax, ignored_anneal_paths, parse_hint_body, parse_hint_invocation_slice,
        parse_hint_invocation_slice_with_cfg, HintCheckConfig,
    },
};
use proc_macro2::{Span, TokenStream};

fn parse_ts(src: &str) -> TokenStream {
    src.parse().expect("valid token stream")
}

#[test]
fn raw_lean_expr_validation_allowlist_and_rejection_edges() {
    // Disallowed characters (escaped for Rust string literals).
    for (bad_lean, needle) in [
        ("x $ y", "disallowed character"),
        ("x ? y", "disallowed character"),
        ("x ` y", "disallowed character"),
        ("x \\ y", "disallowed character"),
        ("x ; y", "disallowed character"),
        ("x\x07y", "disallowed character"),
        ("   ", "non-empty single-line"),
        ("x ) y", "unbalanced"),
        ("x ] y", "unbalanced"),
        ("x } y", "unbalanced"),
        ("x \u{27E9} y", "unbalanced"),
        ("(x", "unclosed delimiters"),
        ("[x", "unclosed delimiters"),
        ("{x", "unclosed delimiters"),
        ("\u{27E8}x", "unclosed delimiters"),
        ("(x]", "unbalanced"),
        ("\u{27E8}x)", "unbalanced"),
        ("lcProof", "top-level Lean command"),
        ("ofReduceBool", "top-level Lean command"),
        ("ofReduceNat", "top-level Lean command"),
        ("init_quot", "top-level Lean command"),
        ("declare_syntax_cat", "top-level Lean command"),
        ("term_parser", "top-level Lean command"),
        ("noncomputable", "top-level Lean command"),
        ("mutual", "top-level Lean command"),
        ("deriving", "top-level Lean command"),
    ] {
        let escaped = bad_lean.escape_default().to_string();
        let slice = format!("anneal::loop_invariant!(lean: \"{escaped}\");");
        let err = parse_hint_invocation_slice(&slice, HintVerb::LoopInvariant)
            .expect_err(&format!("expected syntax error for `{slice}`"));
        assert_eq!(err.code, "E_ANNEAL_SPEC_SYNTAX", "for `{slice}`: {}", err.message);
        assert!(
            err.message.contains(needle),
            "expected `{needle}` for `{slice}`, got `{}`",
            err.message
        );
    }

    for (bad_kv, needle) in
        [("lean = \"True\"", "colon, not"), ("lean: 123", "expects a string literal")]
    {
        let err = parse_hint_body(HintVerb::LoopInvariant, parse_ts(bad_kv), Span::call_site())
            .expect_err(&format!("expected error for `{bad_kv}`"));
        assert_eq!(err.code, "E_ANNEAL_SPEC_SYNTAX");
        assert!(err.message.contains(needle), "got `{}`", err.message);
    }

    // Valid Unicode quantifiers/math symbols and benign substring identifiers.
    let unicode_lean = "\u{2200} n : \u{2115}, \u{2203} m : \u{2124}, \
        \u{27E8}n, m\u{27E9} = \u{27E8}n, m\u{27E9} \u{2227} \
        (n \u{2264} n \u{2228} \u{00AC}(n \u{2265} 0 \u{2192} n \u{2194} n \u{2260} 1))";
    let ok_unicode = format!("lean: \"{unicode_lean}\"");
    assert!(matches!(
        parse_hint_body(HintVerb::LoopInvariant, parse_ts(&ok_unicode), Span::call_site()),
        Ok(HintBody::LoopInvariant { lean: Some(_), .. })
    ));

    let ok_substrings = "lean: \"by_val = mutual_ok && lcProof_ok && unsafe_ok && partial_sum\"";
    assert!(matches!(
        parse_hint_body(HintVerb::LoopInvariant, parse_ts(ok_substrings), Span::call_site()),
        Ok(HintBody::LoopInvariant { lean: Some(_), .. })
    ));
}

#[test]
fn invariant_model_clause_and_external_syntax_helpers() {
    let ok_invs =
        ["self.lo <= self.hi", "bounds: self.lo <= self.hi", "u8::MAX > 0", "r#law: true"];
    for ok_inv in ok_invs {
        check_invariant_syntax(parse_ts(ok_inv), Span::call_site())
            .unwrap_or_else(|d| panic!("expected ok invariant `{ok_inv}`: {}", d.message));
    }
    for (bad_inv, needle) in [
        ("", "expected an expression"),
        ("bounds:", "expected an invariant predicate after `:`"),
        ("_: true", "unexpected `:`"),
    ] {
        let err = check_invariant_syntax(parse_ts(bad_inv), Span::call_site())
            .expect_err(&format!("expected invariant error for `{bad_inv}`"));
        assert_eq!(err.code, "E_ANNEAL_SPEC_SYNTAX");
        assert!(err.message.contains(needle), "for `{bad_inv}`: `{}`", err.message);
    }

    let full_model = "footprint = |self, idx| self, \
        ty = fn(u8, u16) -> Map<K, V>, \
        fields = (A, B), \
        decode = |a, b| Foo::<X, Y>::bar(a, b), \
        decode_opt(opt_fn), \
        card = singleton, \
        vacuous_ok = \"unit\"";
    check_model_syntax(parse_ts(full_model), Span::call_site())
        .unwrap_or_else(|d| panic!("expected ok model: {}", d.message));

    for (bad_model, code, needle) in [
        ("123", "E_ANNEAL_SPEC_SYNTAX", "expected a clause name"),
        ("footprint = self", "E_ANNEAL_SPEC_SYNTAX", "requires a closure"),
        ("footprint = |a,| a", "E_ANNEAL_SPEC_SYNTAX", "trailing comma"),
        ("footprint = |a + b| a", "E_ANNEAL_SPEC_SYNTAX", "invalid parameter"),
        ("footprint = |self|", "E_ANNEAL_SPEC_SYNTAX", "expected an expression after `|`"),
        (
            "footprint = |self| self, footprint = |self| self",
            "E_ANNEAL_DUPLICATE_CLAUSE",
            "footprint",
        ),
        ("ty = A, ty = B", "E_ANNEAL_DUPLICATE_CLAUSE", "ty"),
        ("fields = A, fields = B", "E_ANNEAL_DUPLICATE_CLAUSE", "fields"),
        ("decode = f, decode = g", "E_ANNEAL_DUPLICATE_CLAUSE", "decode"),
        ("decode_opt = f, decode_opt = g", "E_ANNEAL_DUPLICATE_CLAUSE", "decode_opt"),
        ("vacuous_ok = \"a\", vacuous_ok = \"b\"", "E_ANNEAL_DUPLICATE_CLAUSE", "vacuous_ok"),
        ("card = 123", "E_ANNEAL_SPEC_SYNTAX", "`card` takes"),
        ("ty =", "E_ANNEAL_SPEC_SYNTAX", "malformed `ty`"),
        ("decode()", "E_ANNEAL_SPEC_SYNTAX", "malformed `decode`"),
        ("ty = Map<K, V", "E_ANNEAL_SPEC_SYNTAX", "unclosed `<...>`"),
        ("decode = |a, b", "E_ANNEAL_SPEC_SYNTAX", "unclosed `|...|`"),
        ("vacuous_ok = \"   \"", "E_ANNEAL_VACUOUS_OK_REASON", "non-empty string literal"),
        ("vacuous_ok = 1", "E_ANNEAL_VACUOUS_OK_REASON", "non-empty string literal"),
        ("unknown_key = 1", "E_ANNEAL_UNKNOWN_CLAUSE", "unknown `anneal::model` clause"),
    ] {
        let err = check_model_syntax(parse_ts(bad_model), Span::call_site())
            .expect_err(&format!("expected model error for `{bad_model}`"));
        assert_eq!(err.code, code, "for `{bad_model}`: {}", err.message);
        assert!(err.message.contains(needle), "for `{bad_model}`: `{}`", err.message);
    }

    check_clause_syntax(parse_ts("requires(x > 0u8), ensures(|r| r == x)"), Span::call_site())
        .unwrap();
    assert_eq!(
        check_clause_syntax(parse_ts("total"), Span::call_site()).unwrap_err().code,
        "E_ANNEAL_REDUNDANT_EFFECT_DEFAULT"
    );
    assert_eq!(
        check_clause_syntax(parse_ts("bogus"), Span::call_site()).unwrap_err().code,
        "E_ANNEAL_UNKNOWN_CLAUSE"
    );

    check_external_syntax(parse_ts("#[spec(ensures(true))] fn f();")).unwrap();
    assert_eq!(
        check_external_syntax(parse_ts("#[spec] fn f() {}")).unwrap_err().code,
        "E_ANNEAL_SPEC_SYNTAX"
    );
}

#[test]
fn check_hints_match_arm_tail_shim_imports_and_ignored_paths() {
    let default_cfg = HintCheckConfig::default();

    // Unbraced match arm ending in `,` places hint in expression position.
    let match_tail = "#[cfg_attr(anneal, anneal::spec)]\npub fn f(x: u64) {\n    \
        match x { 0 => anneal::proof_assert!(x == 0), _ => {} }\n}\n";
    let lo = match_tail.find("anneal::proof_assert!(x == 0)").unwrap() as u32;
    let hi = lo + "anneal::proof_assert!(x == 0)".len() as u32;
    let tail_diags = check_hints_in_source(
        parse_ts(match_tail),
        match_tail,
        &[(0, match_tail.len() as u32)],
        &[(lo, hi)],
        &[(lo, hi)],
        &default_cfg,
        true,
    );
    let tail_codes: Vec<&str> = tail_diags.iter().map(|d| d.code).collect();
    assert_eq!(tail_codes, vec!["E_ANNEAL_HINT_TAIL_POSITION"]);

    // Braced match arm with `;` produces zero diagnostics.
    let match_ok = "#[cfg_attr(anneal, anneal::spec)]\npub fn f(x: u64) {\n    \
        match x { 0 => { anneal::proof_assert!(x == 0); }, _ => {} }\n}\n";
    let ok_lo = match_ok.find("anneal::proof_assert!(x == 0);").unwrap() as u32;
    let ok_hi = ok_lo + "anneal::proof_assert!(x == 0);".len() as u32;
    assert!(check_hints_in_source(
        parse_ts(match_ok),
        match_ok,
        &[(0, match_ok.len() as u32)],
        &[(ok_lo, ok_hi)],
        &[(ok_lo, ok_hi)],
        &default_cfg,
        true,
    )
    .is_empty());

    // Configured shim module imports fail closed across all forms.
    let shim_cfg = HintCheckConfig {
        marker_paths: vec![
            HintCheckConfig::split_marker_path("zerocopy::anneal_hints::loop_invariant"),
            HintCheckConfig::split_marker_path("zerocopy::anneal_hints::snapshot"),
        ],
        marker_verbs: Vec::new(),
    };
    for bad_use in [
        "use crate::anneal_hints::{self, snapshot};",
        "use crate::anneal_hints as ah;",
        "use crate::anneal_hints::*;",
        "use zerocopy::anneal_hints::loop_invariant;",
    ] {
        let diags =
            check_hints_in_source(parse_ts(bad_use), bad_use, &[], &[], &[], &shim_cfg, false);
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec!["E_ANNEAL_UNSUPPORTED_IMPORT"],
            "for `{bad_use}`"
        );
    }

    // Non-import `use` tokens (field/path positions) must not false-positive.
    let benign_cases =
        ["fn ok(x: u8) { let _ = x.use; let _ = foo::use; }", "fn g() -> impl use<'a> {}"];
    for benign in benign_cases {
        assert!(
            check_hints_in_source(parse_ts(benign), benign, &[], &[], &[], &shim_cfg, false)
                .is_empty(),
            "false positive on `{benign}`"
        );
    }

    // `ignored_anneal_paths` classifies unhandled raw-ident cfg_attr & hints.
    let unhandled = "#[r#cfg_attr(all(), anneal::spec)] fn h() {}\n\
        fn k() { anneal::assume!(true); anneal::bogus!(1); anneal::decreases!(1); }";
    let ignored_codes: Vec<&str> =
        ignored_anneal_paths(parse_ts(unhandled), &[]).into_iter().map(|(_, c)| c).collect();
    assert_eq!(
        ignored_codes,
        vec![
            "E_ANNEAL_IGNORED_ATTRIBUTE",
            "E_ANNEAL_FORBIDDEN_ASSUME_HINT",
            "E_ANNEAL_UNKNOWN_HINT_MACRO",
            "E_ANNEAL_RETIRED_HINT_MACRO",
        ]
    );
}

#[test]
fn hint_slice_parser_cfg_mismatch_and_raw_ident_edges() {
    let custom_cfg = HintCheckConfig {
        marker_paths: Vec::new(),
        marker_verbs: vec![("mycrate::hints::check".to_owned(), HintVerb::ProofAssert)],
    };

    assert!(parse_hint_invocation_slice_with_cfg(
        "mycrate::hints::check!(x == x);",
        HintVerb::ProofAssert,
        &custom_cfg,
    )
    .is_ok());

    let wrong_cfg = parse_hint_invocation_slice_with_cfg(
        "other::hints::check!(x == x);",
        HintVerb::ProofAssert,
        &custom_cfg,
    )
    .unwrap_err();
    assert_eq!(wrong_cfg.code, "E_ANNEAL_UNKNOWN_HINT_MACRO");

    // Raw-identifier clause/sub-hint keys normalize cleanly.
    let raw_by = parse_hint_invocation_slice(
        "anneal::proof_assert!(x == x, r#by { r#snapshot!(s = x); r#proof_assert!(s == x); });",
        HintVerb::ProofAssert,
    )
    .expect("r#by sub-hints");
    assert!(matches!(raw_by.body, HintBody::ProofAssert { sub_hints, .. } if sub_hints.len() == 2));

    let raw_loop = parse_hint_invocation_slice(
        "anneal::loop_invariant!(r#lean: \"True\", r#decreases: x);",
        HintVerb::LoopInvariant,
    )
    .expect("r#lean and r#decreases");
    assert!(matches!(
        raw_loop.body,
        HintBody::LoopInvariant { lean: Some(_), decreases: Some(_), .. }
    ));

    for (bad_slice, verb, code, needle) in [
        (
            "anneal::proof_assert!(x == x);",
            HintVerb::Snapshot,
            "E_ANNEAL_SPEC_SYNTAX",
            "resolved to",
        ),
        (
            "anneal::proof_assert(x == x)",
            HintVerb::ProofAssert,
            "E_ANNEAL_SPEC_SYNTAX",
            "expected macro invocation",
        ),
        (
            "anneal::proof_assert! x",
            HintVerb::ProofAssert,
            "E_ANNEAL_SPEC_SYNTAX",
            "expected macro delimiter group",
        ),
        (
            "anneal::proof_assert!(x == x) extra",
            HintVerb::ProofAssert,
            "E_ANNEAL_SPEC_SYNTAX",
            "unexpected tokens after",
        ),
        ("!(x)", HintVerb::ProofAssert, "E_ANNEAL_SPEC_SYNTAX", "expected valid macro path"),
        (
            "anneal:proof_assert!(x)",
            HintVerb::ProofAssert,
            "E_ANNEAL_SPEC_SYNTAX",
            "expected valid macro path",
        ),
        (
            "anneal : + proof_assert!(x)",
            HintVerb::ProofAssert,
            "E_ANNEAL_SPEC_SYNTAX",
            "expected `::` separator",
        ),
        (
            "anneal::loop_invariant!(decreases = x);",
            HintVerb::LoopInvariant,
            "E_ANNEAL_SPEC_SYNTAX",
            "colon, not",
        ),
        (
            "anneal::proof_assert!(true, other {});",
            HintVerb::ProofAssert,
            "E_ANNEAL_SPEC_SYNTAX",
            "second argument",
        ),
        (
            "anneal::proof_assert!(true, foo);",
            HintVerb::ProofAssert,
            "E_ANNEAL_SPEC_SYNTAX",
            "second argument",
        ),
        (
            "anneal::snapshot!(x);",
            HintVerb::Snapshot,
            "E_ANNEAL_SPEC_SYNTAX",
            "expects `name = expr`",
        ),
        (
            "anneal::snapshot!(x = );",
            HintVerb::Snapshot,
            "E_ANNEAL_SPEC_SYNTAX",
            "expects `name = expr`",
        ),
        (
            "anneal::snapshot!(1 = x);",
            HintVerb::Snapshot,
            "E_ANNEAL_SPEC_SYNTAX",
            "expects `name = expr`",
        ),
    ] {
        let err = parse_hint_invocation_slice_with_cfg(bad_slice, verb, &custom_cfg)
            .expect_err(&format!("expected failure for `{bad_slice}`"));
        assert_eq!(err.code, code, "for `{bad_slice}`: {}", err.message);
        assert!(err.message.contains(needle), "for `{bad_slice}`: `{}`", err.message);
    }
}
