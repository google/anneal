// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `anneal_spec_lower`: parser precedence, unparenthesized
//! blocks, bare attributes, `external_spec!` targets, and `check` methods.

use anneal_spec_lower::{
    ast::{BinOp, Expr, ExprKind},
    lower,
    parse::{parse_expr, parse_external, Collected},
    Lowered, Source, SourceMap,
};
use proc_macro2::{Span, TokenStream};

fn lower_spec(body: &str) -> Result<Lowered, Vec<(String, String)>> {
    let text = format!("external_spec! {{ {body} }}");
    let sources = [Source { label: "edge_spec.rs".into(), text, module: Vec::new() }];
    lower(&sources).map_err(|errs| {
        errs.iter().map(|err| (err.diag.code.to_string(), err.render(&sources))).collect()
    })
}

fn assert_lower_ok(body: &str) -> Lowered {
    lower_spec(body).unwrap_or_else(|errs| {
        panic!("expected lowering to pass for:\n{body}\ngot errors: {errs:#?}")
    })
}

fn assert_lower_err(body: &str, code: &str, needle: &str) {
    match lower_spec(body) {
        Ok(low) => panic!(
            "expected {code} containing {needle:?} for:\n{body}\ngot lean:\n{}",
            low.spec_lean
        ),
        Err(errs) => {
            let matched =
                errs.iter().any(|(err_code, msg)| err_code == code && msg.contains(needle));
            assert!(
                matched,
                "expected {code} containing {needle:?} for:\n{body}\ngot errors: {errs:#?}"
            );
        }
    }
}

fn parse_spec_expr(text: &str) -> Result<Expr, (String, String)> {
    let tokens: TokenStream = text.parse().expect("valid token stream");
    parse_expr(tokens, Span::call_site())
        .map_err(|diag| (diag.code.to_string(), diag.render("expr.rs", &SourceMap::new(text))))
}

#[test]
fn parse_unparen_unary_iff_implies_and_cfg_attr_edges() {
    // `<==>` has lower precedence than `==>`, and `==>` is right-associative.
    let iff_expr = parse_spec_expr("a ==> b <==> c ==> d").expect("iff+implies expr");
    match &iff_expr.kind {
        ExprKind::Binary(BinOp::Iff, left, right) => {
            assert!(
                matches!(left.kind, ExprKind::Binary(BinOp::Implies, ..)),
                "expected `==>` on left of `<==>`; got {left:?}"
            );
            assert!(
                matches!(right.kind, ExprKind::Binary(BinOp::Implies, ..)),
                "expected `==>` on right of `<==>`; got {right:?}"
            );
        }
        other => panic!("expected top-level `<==>`; got {other:?}"),
    }

    let imp_expr = parse_spec_expr("a ==> b ==> c").expect("chained implies");
    match &imp_expr.kind {
        ExprKind::Binary(BinOp::Implies, left, right) => {
            assert!(matches!(left.kind, ExprKind::Ident(ref name) if name == "a"));
            assert!(
                matches!(right.kind, ExprKind::Binary(BinOp::Implies, ..)),
                "expected right-associated `==>` on RHS; got {right:?}"
            );
        }
        other => panic!("expected `==>`; got {other:?}"),
    }

    // Unwrapping unary `!` / `-` catches unparenthesized `if`/`let`/`match`.
    for (bad_expr, needle) in [
        ("!if c { true } else { false } && true", "an `if` expression"),
        ("!{ let flag = true; flag } && true", "a block"),
        ("!match c { true => true, false => false } || false", "a `match` expression"),
        ("-if c { 1 } else { 2 } + 1", "parenthesize the expression"),
    ] {
        let err = parse_spec_expr(bad_expr)
            .expect_err(&format!("expected unparenthesized error for {bad_expr}"));
        assert_eq!(err.0, "E_ANNEAL_SPEC_SYNTAX", "unexpected code for {bad_expr}: {err:?}");
        assert!(err.1.contains(needle), "missing needle {needle:?} for {bad_expr}:\n{}", err.1);
    }
    let parenthesized = "(!if c { true } else { false }) && true";
    assert!(parse_spec_expr(parenthesized).is_ok(), "parenthesized unary if must parse");

    // Bare attributes inside `external_spec!`, `cfg_attr`, and malformed attrs.
    for (body, code, needle) in [
        ("#[cfg_attr(not(anneal), spec(total))] fn f();", "E_ANNEAL_SPEC_SYNTAX", "needs an"),
        ("#[cfg_attr(anneal, spec(total))] fn f();", "E_ANNEAL_SPEC_SYNTAX", "needs an"),
        (
            "#[spec(total)] #[vacuous_ok(reason = \"\")] fn f();",
            "E_ANNEAL_VACUOUS_OK_REASON",
            "non-empty",
        ),
        (
            "#[spec(total)] #[vacuous_ok(reason = \"\\u{202E}x\")] fn f();",
            "E_ANNEAL_VACUOUS_OK_REASON",
            "control",
        ),
        (
            "#[spec(total)] #[assume_stub(reason = \"  \")] fn f();",
            "E_ANNEAL_ASSUME_STUB_REASON",
            "non-empty",
        ),
        (
            "#[spec(total)] #[assume_stub(reason = \"\\u{200B}x\")] fn f();",
            "E_ANNEAL_ASSUME_STUB_REASON",
            "control",
        ),
        ("#[spec(total)] #[feature(123)] fn f();", "E_ANNEAL_SPEC_SYNTAX", "expects a single"),
        (
            "#[spec(total)] #[feature(bogus_feat)] fn f();",
            "E_ANNEAL_UNKNOWN_UNSTABLE_FEATURE",
            "bogus_feat",
        ),
        ("#[spec] fn f();", "E_ANNEAL_SPEC_SYNTAX", "malformed"),
        ("#[pure(1)] fn f() {}", "E_ANNEAL_SPEC_SYNTAX", "malformed"),
        ("#[vacuous_ok] #[spec(total)] fn f();", "E_ANNEAL_SPEC_SYNTAX", "malformed"),
        (
            "#[cfg_attr(anneal, spec, extra)] #[spec(total)] fn f();",
            "E_ANNEAL_BARE_OR_COMPOUND_CFG",
            "reserved",
        ),
    ] {
        assert_lower_err(body, code, needle);
    }
    assert_lower_ok("#[cfg_attr(other_flag, pure)] #[spec(total)] fn f(x: u8) -> u8;");
}

#[test]
fn external_spec_impl_self_mod_and_int_lit_edges() {
    // `parse_external` resolves `impl Trait for bool/()/usize` `Self` & `mod`.
    let ext_src =
        "impl Marker for bool { #[spec(total, ensures(|r| r == !self))] fn flip(self) -> Self; }
        impl Marker for () { #[spec(total, ensures(|r| r == self))] fn noop(self) -> Self; }
        mod inner::sub { #[spec(total, ensures(|r| r == val))] fn id_u8(val: u8) -> u8; }";
    let ext_tokens: TokenStream = ext_src.parse().expect("valid external_spec tokens");
    let mut collected = Collected::default();
    parse_external(ext_tokens, &mut collected).expect("parse_external ok");
    assert_eq!(collected.fns.len(), 3, "expected 3 external fns");
    assert!(
        collected.fns.iter().any(|spec| spec.path == "inner::sub::id_u8"),
        "expected mod-qualified path; got {:?}",
        collected.fns.iter().map(|spec| &spec.path).collect::<Vec<_>>()
    );

    assert_lower_err("#[pure] fn helper_no_body(x: u8) -> u8;", "E_ANNEAL_SPEC_SYNTAX", "body");
    assert_lower_err(
        "#[spec(total)] fn with_body(x: u8) -> u8 { x }",
        "E_ANNEAL_SPEC_SYNTAX",
        "take no body",
    );
    assert_lower_err("fn no_spec_attr(x: u8) -> u8;", "E_ANNEAL_SPEC_SYNTAX", "needs an");

    // `IntLit` `-0` normalization, negative `to_lean`, and exact bounds.
    let neg_zero = assert_lower_ok(
        "#[spec(total, requires(-0i8 == 0i8), ensures(|r| r == -5i8))] fn nz(x: i8) -> i8;",
    );
    assert!(
        neg_zero.spec_lean.contains("(0 : Int) = (0 : Int)"),
        "expected `-0` normalized to `(0 : Int)`:\n{}",
        neg_zero.spec_lean
    );
    assert!(
        neg_zero.spec_lean.contains("(Int.neg 5)"),
        "expected negative IntLit Lean syntax:\n{}",
        neg_zero.spec_lean
    );
    assert_lower_ok(
        "#[spec(total, requires(x >= -128i8 && x <= 127i8))] fn i8_bounds(x: i8) -> i8;",
    );
    assert_lower_ok(
        "#[spec(total, requires(x >= -170141183460469231731687303715884105728i128 \
         && x <= 170141183460469231731687303715884105727i128))] fn i128_bounds(x: i128) -> i128;",
    );
    for (lit, ty_name) in [
        ("-129i8", "i8"),
        ("128i8", "i8"),
        ("-170141183460469231731687303715884105729i128", "i128"),
        ("170141183460469231731687303715884105728i128", "i128"),
    ] {
        let body = format!("#[spec(total, requires(x == {lit}))] fn oob(x: {ty_name});");
        assert_lower_err(&body, "E_ANNEAL_SPEC_LITERAL_RANGE", "out of range");
    }

    // `known_bound` takes `.min()`, independent of clause order.
    assert_lower_ok(
        "#[spec(total, requires(x <= 200u8 && x <= 128u8), \
         ensures(|r| r == x.next_power_of_two()))] fn p2_hi_then_lo(x: u8) -> u8;",
    );
    assert_lower_ok(
        "#[spec(total, requires(x <= 128u8 && x <= 200u8), \
         ensures(|r| r == x.next_power_of_two()))] fn p2_lo_then_hi(x: u8) -> u8;",
    );
    assert_lower_err(
        "#[spec(total, requires(x <= 129u8 && x <= 200u8), \
         ensures(|r| r == x.next_power_of_two()))] fn p2_too_high(x: u8) -> u8;",
        "E_ANNEAL_UNGUARDED_SPEC_OVERFLOW",
        "may overflow",
    );
}

#[test]
fn check_ident_bind_const_clamp_and_settle_edges() {
    // Identifier typo suggestion, `ret` help, typed `let`, and `max_steps`.
    for (body, code, needle) in [
        (
            "#[spec(total, requires(countt == 0u8))] fn typo(count: u8);",
            "E_ANNEAL_SPEC_UNKNOWN_IDENT",
            "similar name exists: `count`",
        ),
        (
            "#[spec(total, ensures(|result_val| ret == 0u8))] fn renamed_ret() -> u8;",
            "E_ANNEAL_SPEC_UNKNOWN_IDENT",
            "the return value is bound as `result_val`",
        ),
        (
            "#[spec(total, ensures(ret == 0u8))] fn unbound_ret() -> u8;",
            "E_ANNEAL_SPEC_UNKNOWN_IDENT",
            "bind the return value with a closure parameter",
        ),
        (
            "#[spec(total, requires(ret == 0u8))] fn req_ret() -> u8;",
            "E_ANNEAL_SPEC_UNKNOWN_IDENT",
            "only in scope inside",
        ),
        (
            "#[spec(total, ensures(|_| ret == 0u8))] fn never_ret() -> !;",
            "E_ANNEAL_SPEC_UNKNOWN_IDENT",
            "never return normally",
        ),
        (
            "#[spec(total, requires({ let bad: () = 1u8; true }))] fn bad_let();",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "is declared `()`, but its initializer has `u8`",
        ),
        (
            "#[spec(total, max_steps = { let steps: i32 = 1; steps })] fn signed_steps();",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "is declared signed `i32`",
        ),
        (
            "#[spec(total, ensures(|r| r == x.clamp(y, 10u8)))] fn nc_lo(x: u8, y: u8) -> u8;",
            "E_ANNEAL_AMBIGUOUS_SPEC_ARITH",
            "bounds that are not constants",
        ),
        (
            "#[spec(total, ensures(|r| r == x.clamp(0u8, y)))] fn nc_hi(x: u8, y: u8) -> u8;",
            "E_ANNEAL_AMBIGUOUS_SPEC_ARITH",
            "bounds that are not constants",
        ),
        (
            "#[spec(total, ensures(|r| r == x.clamp(10u8, 5u8)))] fn bad_ord(x: u8) -> u8;",
            "E_ANNEAL_SPEC_LITERAL_RANGE",
            "out of order",
        ),
        (
            "#[spec(total, requires(x == if c { 1 } else { 300 }))] fn leaf2(x: u8, c: bool);",
            "E_ANNEAL_SPEC_LITERAL_RANGE",
            "300",
        ),
        (
            "#[spec(total, requires(math(x) + true == math(0u8)))] fn non_int_bin(x: u8);",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "expects integers, found",
        ),
    ] {
        assert_lower_err(body, code, needle);
    }

    assert_lower_ok(
        "#[spec(total, max_steps = { let flag = true; if flag { 1 } else { 2 } })] \
         fn bool_in_steps();",
    );
    let const_clamp = assert_lower_ok(
        "#[spec(total, ensures(|r| r == { let lo: i8 = -5; let hi: i8 = 10; \
         x.clamp((lo), hi) }))] fn clamp_lets(x: i8) -> i8;",
    );
    assert!(
        const_clamp.spec_lean.contains("Int.neg 5"),
        "expected const_value negative clamp bound:\n{}",
        const_clamp.spec_lean
    );
}

#[test]
fn check_ascii_swar_pow2_multiple_room_and_bit_ops() {
    // `ascii_test` single-byte `lo == hi` (`0x7f`), graphic `ranges.len()==1`.
    let ascii_low = assert_lower_ok(
        "#[spec(total, requires(b.is_ascii_control() && b.is_ascii_graphic()), \
         ensures(|r| r == b.to_ascii_uppercase().to_ascii_lowercase()))] \
         fn ascii_edges(b: u8) -> u8;",
    );
    assert!(
        ascii_low.spec_lean.contains("\u{ab}ascii\u{bb} = (127 : Int)"),
        "expected single-byte `lo == hi` equality in ascii_control:\n{}",
        ascii_low.spec_lean
    );
    assert_lower_err(
        "#[spec(total, requires(val.is_ascii_digit()))] fn non_u8_ascii(val: u16);",
        "E_ANNEAL_SPEC_TYPE_MISMATCH",
        "needs a `u8`",
    );

    // SWAR reverse masks, `copy_down_stages`, and `apply_fun` (`saturate`).
    let bit_ops = assert_lower_ok(
        "#[spec(total, requires(u32_in > 0u32 && (
            a8.reverse_bits() == 0u8
            && a16.reverse_bits() == 0i16
            && a16.count_zeros() == 0u32
            && u32_in.reverse_bits() == 0u32
            && u32_in.leading_zeros() == 0u32
            && u32_in.ilog2() >= 0u32
            && a64.reverse_bits() == 0u64
            && a64.leading_ones() >= 0u32
            && a8.trailing_zeros() >= 0u32
            && u16_in.trailing_ones() >= 0u32
            && a8.saturating_add(b8).saturating_add(1u8) >= 0u8
            && a8.swap_bytes() == a8
            && u32_in.swap_bytes() >= 0u32
        )))]
        fn swar_all(a8: u8, b8: u8, a16: i16, u16_in: u16, u32_in: u32, a64: u64);",
    );
    let swar_frags = [
        "&&& 85) |||",
        "&&& 51) |||",
        "&&& 15) |||",
        "&&& 21845) |||",
        "&&& 6148914691236517205) |||",
        "&&& 4294967295) |||",
        "(((\u{ab}x\u{bb} >>> 0) % 256) <<< 24)",
        "((specInt (specArg _q__anneal 0)) = (specInt (specArg _q__anneal 0)))",
        "\u{ab}x\u{bb} ||| (\u{ab}x\u{bb} >>> 16)",
        "\u{ab}saturating\u{bb}",
    ];
    for expected in swar_frags {
        assert!(
            bit_ops.spec_lean.contains(expected),
            "missing {expected:?}:\n{}",
            bit_ops.spec_lean
        );
    }

    // Tight `require_power_of_two_room` and `require_multiple_room` boundaries.
    assert_lower_ok(
        "#[spec(total, ensures(|r| r == 128u8.next_power_of_two()))] fn const_p2_ok() -> u8;",
    );
    assert_lower_err(
        "#[spec(total, ensures(|r| r == 129u8.next_power_of_two()))] fn const_p2_oob() -> u8;",
        "E_ANNEAL_UNGUARDED_SPEC_OVERFLOW",
        "may overflow",
    );
    assert_lower_ok(
        "#[spec(total, requires(x <= 255u8), \
         ensures(|r| r == x.next_multiple_of(5u8)))] fn mul_const_ok(x: u8) -> u8;",
    );
    assert_lower_err(
        "#[spec(total, requires(x <= 251u8), \
         ensures(|r| r == x.next_multiple_of(8u8)))] fn mul_const_oob(x: u8) -> u8;",
        "E_ANNEAL_UNGUARDED_SPEC_OVERFLOW",
        "may overflow",
    );
    assert_lower_ok(
        "#[spec(total, requires(x <= 248u8 && d > 0u8 && d <= 8u8), \
         ensures(|r| r == x.next_multiple_of(d)))] fn mul_var_ok(x: u8, d: u8) -> u8;",
    );
    assert_lower_err(
        "#[spec(total, requires(x <= 249u8 && d > 0u8 && d <= 8u8), \
         ensures(|r| r == x.next_multiple_of(d)))] fn mul_var_oob(x: u8, d: u8) -> u8;",
        "E_ANNEAL_UNGUARDED_SPEC_OVERFLOW",
        "may overflow",
    );
}
