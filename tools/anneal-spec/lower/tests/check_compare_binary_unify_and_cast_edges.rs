// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_spec_lower::check`: branch unification, pair
//! unification, untyped-`if` casts, binary operators, `next_multiple_of`
//! overflow bounds, comparison zero/positive facts, helper calls, and literal
//! unwrapping.

#![forbid(unsafe_code)]

use anneal_spec_lower::{lower, Lowered, Source};

const TYPE_MISMATCH: &str = "E_ANNEAL_SPEC_TYPE_MISMATCH";
const UNGUARDED_DIV: &str = "E_ANNEAL_UNGUARDED_SPEC_DIV";
const UNGUARDED_LOG: &str = "E_ANNEAL_UNGUARDED_SPEC_LOG";
const UNGUARDED_OVERFLOW: &str = "E_ANNEAL_UNGUARDED_SPEC_OVERFLOW";

fn lower_body(body: &str) -> Lowered {
    let wrapped = format!("external_spec! {{ {body} }}");
    let sources = [Source { label: "spec.rs".into(), text: wrapped, module: Vec::new() }];
    lower(&sources).unwrap_or_else(|errs| {
        let msgs: Vec<_> = errs.iter().map(|e| (e.diag.code, e.diag.message.as_str())).collect();
        panic!("expected Ok, got {msgs:?}");
    })
}

fn lower_fn(attr: &str, sig: &str) -> Lowered {
    lower_body(&format!("#[spec({attr})] {sig};"))
}

fn expect_diag(body: &str, code: &str, msg_needle: &str) {
    let wrapped = format!("external_spec! {{ {body} }}");
    let sources = [Source { label: "spec.rs".into(), text: wrapped, module: Vec::new() }];
    let errs = match lower(&sources) {
        Ok(low) => panic!("expected {code} `{msg_needle}`, succeeded:\n{}", low.spec_lean),
        Err(errs) => errs,
    };
    let found = errs.iter().any(|e| e.diag.code == code && e.diag.message.contains(msg_needle));
    if !found {
        let all: Vec<_> = errs.iter().map(|e| (e.diag.code, e.diag.message.as_str())).collect();
        panic!("expected {code} `{msg_needle}`, got {all:?}");
    }
}

fn spec_err(attr: &str, sig: &str, code: &str, msg_needle: &str) {
    expect_diag(&format!("#[spec({attr})] {sig};"), code, msg_needle);
}

#[test]
fn combine_branches_unify_pair_and_cast_edges() {
    // Typed-vs-typed `if` branches in both orders must report mismatch cleanly,
    // while untyped-vs-typed branches in both orders settle and succeed.
    spec_err(
        "requires((if c { 1u16 } else { 1u8 }) == 1u16)",
        "fn f(c: bool)",
        TYPE_MISMATCH,
        "mismatched types `u16` and `u8`",
    );
    spec_err(
        "requires((if c { 1u8 } else { 1u16 }) == 1u8)",
        "fn f(c: bool)",
        TYPE_MISMATCH,
        "mismatched types `u8` and `u16`",
    );
    let ok_left = lower_fn("requires((if c { 1 } else { 1u8 }) == 1u8)", "fn f(c: bool)");
    assert!(ok_left.spec_lean.contains("(1 : Int)"));
    let ok_right = lower_fn("requires((if c { 1u8 } else { 1 }) == 1u8)", "fn f(c: bool)");
    assert!(ok_right.spec_lean.contains("(1 : Int)"));

    // Typed-vs-typed comparisons in both orders must reject mismatched widths,
    // while untyped literals unify with either side.
    spec_err("requires(1u8 == 1u16)", "fn f()", TYPE_MISMATCH, "`u8` and `u16`");
    spec_err("requires(1u16 == 1u8)", "fn f()", TYPE_MISMATCH, "`u16` and `u8`");
    let _ = lower_fn("requires(1 == 1u8)", "fn f()");
    let _ = lower_fn("requires(1u8 == 1)", "fn f()");

    // Untyped `if` defaults to `i32`, which fits in `i64` without `intEmod`.
    let widened =
        lower_fn("ensures(|r| r == ((if c { 1 } else { 2 }) as i64))", "fn f(c: bool) -> i64");
    assert!(
        widened.spec_lean.contains("then (1 : Int) else (2 : Int)"),
        "expected direct untyped-if lowering:\n{}",
        widened.spec_lean
    );
    assert!(
        !widened.spec_lean.contains("intEmod"),
        "widening `i32` to `i64` should not wrap:\n{}",
        widened.spec_lean
    );

    let narrowed =
        lower_fn("ensures(|r| r == ((if c { 1 } else { 2 }) as u8))", "fn f(c: bool) -> u8");
    assert!(narrowed.spec_lean.contains("intEmod"));
}

#[test]
fn binary_implies_sub_const_lit_and_unit_compare_edges() {
    let imp = lower_fn("requires(a ==> b)", "fn f(a: bool, b: bool)");
    assert!(imp.spec_lean.contains("\u{2192}"), "expected implication arrow:\n{}", imp.spec_lean);
    assert!(!imp.spec_lean.contains("\u{2194}"), "unexpected iff arrow:\n{}", imp.spec_lean);

    let sub = lower_fn("ensures(|r| r == math(x - y))", "fn f(x: i32, y: i32) -> i32");
    assert!(sub.spec_lean.contains(" - "), "expected subtraction:\n{}", sub.spec_lean);
    assert!(!sub.spec_lean.contains("intTmod"), "unexpected rem fallback:\n{}", sub.spec_lean);

    spec_err("requires(() < ())", "fn f()", TYPE_MISMATCH, "cannot compare `()` with `()`");
    let _ = lower_fn("requires(() == ())", "fn f()");

    expect_diag(
        "#[pure] fn helper(x: u8) -> u8 { x }
         #[spec(requires(helper(1u16) == 1u8))] fn f();",
        TYPE_MISMATCH,
        "expected `u8`, found `u16`",
    );
    let _ = lower_body(
        "#[pure] fn helper(x: u8) -> u8 { x }
         #[spec(requires(helper(1u8) == 1u8))] fn f();",
    );

    // Parenthesized and `math(..)` constants unwrapped by `const_int_lit`.
    let _ = lower_fn("requires(1i8.wrapping_div(-(2)) == 0i8)", "fn f()");
    let shl = lower_fn("requires((1u8 << (2u8)) == 4u8)", "fn f()");
    assert!(!shl.spec_lean.contains("Int.toNat"), "unexpected term shift:\n{}", shl.spec_lean);
    let _ = lower_fn("requires(math(1u8 / math(2)) == 0)", "fn f()");
}

#[test]
fn require_multiple_room_zero_divisor_edge() {
    // When `0 != 0` puts `0` in `facts`, `require_nonzero_divisor` passes, so
    // `require_multiple_room` must reject `d == 0` without calling `div_ceil`.
    spec_err(
        "requires(0u8 != 0u8 ==> 1u8.next_multiple_of(0u8) == 1u8)",
        "fn f()",
        UNGUARDED_OVERFLOW,
        "may overflow `u8`",
    );
    let _ = lower_fn("requires(0u8 != 0u8 ==> 1u8.next_multiple_of(1u8) == 1u8)", "fn f()");
    spec_err(
        "requires(1u8.next_multiple_of(0u8) == 1u8)",
        "fn f()",
        UNGUARDED_DIV,
        "divisor of `next_multiple_of` may be zero",
    );
}

#[test]
fn compare_zero_and_positive_fact_guards() {
    // Accepted zero-comparison guards on the LHS.
    let _ = lower_fn(
        "ensures(|r| r == if 0 != d { 1u8.div_ceil(d) } else { 0u8 })",
        "fn f(d: u8) -> u8",
    );
    let _ = lower_fn(
        "ensures(|r| r == if 0 == d { 0u8 } else { 1u8.div_ceil(d) })",
        "fn f(d: u8) -> u8",
    );

    // Non-zero constants must NOT satisfy zero-comparison divisor guards.
    for (expr, sig) in [
        ("if 1 != d { 1u8.div_ceil(d) } else { 0u8 }", "fn f(d: u8) -> u8"),
        ("if -1 < d { 1i8.wrapping_div(d) } else { 0i8 }", "fn f(d: i8) -> i8"),
        ("if d == 1 { 0u8 } else { 1u8.div_ceil(d) }", "fn f(d: u8) -> u8"),
        ("if 1 == d { 0u8 } else { 1u8.div_ceil(d) }", "fn f(d: u8) -> u8"),
        ("if d <= -1 { 0i8 } else { 1i8.wrapping_div(d) }", "fn f(d: i8) -> i8"),
        ("if -1 >= d { 0i8 } else { 1i8.wrapping_div(d) }", "fn f(d: i8) -> i8"),
    ] {
        spec_err(&format!("ensures(|r| r == {expr})"), sig, UNGUARDED_DIV, "may be zero");
    }

    // Comparisons permitting `d == 0` must NOT satisfy `ilog2` positivity.
    let _ = lower_fn("ensures(|r| r == if 0 < d { d.ilog2() } else { 0 })", "fn f(d: i8) -> u32");
    for expr in [
        "if d <= -1 { 0 } else { d.ilog2() }",
        "if -1 < d { d.ilog2() } else { 0 }",
        "if 0 <= d { d.ilog2() } else { 0 }",
        "if -1 >= d { 0 } else { d.ilog2() }",
        "if 0 > d { 0 } else { d.ilog2() }",
    ] {
        spec_err(
            &format!("ensures(|r| r == {expr})"),
            "fn f(d: i8) -> u32",
            UNGUARDED_LOG,
            "may not be positive",
        );
    }
}
