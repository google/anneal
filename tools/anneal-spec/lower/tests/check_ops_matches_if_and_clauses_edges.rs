// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_spec_lower::check`: identifier and helper lookup
//! hints, `max_steps` expression bounds, unary/binary operator typechecking,
//! `match` exhaustiveness/arms, `if`/cast decidability, and clause conflicts.

#![forbid(unsafe_code)]

use anneal_spec_lower::{lower, Source};

const UNKNOWN_IDENT: &str = "E_ANNEAL_SPEC_UNKNOWN_IDENT";
const TYPE_MISMATCH: &str = "E_ANNEAL_SPEC_TYPE_MISMATCH";
const UNDEC_IF: &str = "E_ANNEAL_UNDECIDABLE_SPEC_IF";
const CONFLICT: &str = "E_ANNEAL_CONFLICTING_EFFECTS";

fn expect_diag(body: &str, code: &str, msg_needle: &str, help_needle: &str) {
    let wrapped = format!("external_spec! {{ {body} }}");
    let sources = [Source { label: "spec.rs".into(), text: wrapped, module: Vec::new() }];
    let errs = match lower(&sources) {
        Ok(low) => panic!("expected {code} `{msg_needle}`, succeeded:\n{}", low.spec_lean),
        Err(errs) => errs,
    };
    let found = errs.iter().find(|e| e.diag.code == code && e.diag.message.contains(msg_needle));
    let Some(err) = found else {
        let all: Vec<_> = errs
            .iter()
            .map(|e| (e.diag.code, e.diag.message.as_str(), e.diag.help.as_deref()))
            .collect();
        panic!("expected {code} `{msg_needle}`, got {all:?}");
    };
    if !help_needle.is_empty() {
        let help = err.diag.help.as_deref().unwrap_or("");
        assert!(help.contains(help_needle), "expected help `{help_needle}`, got `{help}`");
    }
}

fn spec_fn(attr: &str, sig: &str, code: &str, msg: &str, help: &str) {
    let body = format!("#[spec({attr})] {sig};");
    expect_diag(&body, code, msg, help);
}

#[test]
fn ident_hints_old_and_unary_operator_edges() {
    // Identifier lookup hints (similar name, `ret` scopes, similar helper).
    for (attr, sig, code, msg, help) in [
        ("ensures(alph == 0u8)", "fn f(alpha: u8)", UNKNOWN_IDENT, "cannot find `alph`", "`alpha`"),
        ("requires(ret == 0u8)", "fn f() -> u8", UNKNOWN_IDENT, "cannot find `ret`", "`ensures"),
        ("may_panic, ensures(ret == 0u8)", "fn f() -> !", UNKNOWN_IDENT, "`ret`", "`-> !`"),
        ("ensures(ret == 0u8)", "fn f() -> u8", UNKNOWN_IDENT, "`ret`", "closure parameter"),
        ("ensures(|answer| ret == 0u8)", "fn f() -> u8", UNKNOWN_IDENT, "`ret`", "as `answer`"),
        ("ensures(old(x) == x)", "fn f(x: u8)", "E_ANNEAL_UNSUPPORTED_OLD", "profile v1", "value"),
        (
            "requires((!5) == 0u8)",
            "fn f()",
            "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
            "operand of `!`",
            "5u8",
        ),
        ("requires(!())", "fn f()", TYPE_MISMATCH, "`!` expects `bool` or a fixed-width", ""),
        (
            "requires(math(!1u8) == 0)",
            "fn f()",
            TYPE_MISMATCH,
            "`!` on an integer inside `math`",
            "",
        ),
        ("requires(math(-5u8) == 0)", "fn f()", TYPE_MISMATCH, "unary `-` to unsigned `u8`", ""),
        ("requires(-5u8 == 0u8)", "fn f()", "E_ANNEAL_AMBIGUOUS_SPEC_ARITH", "`-` on `u8`", ""),
    ] {
        spec_fn(attr, sig, code, msg, help);
    }

    expect_diag(
        "#[pure] fn my_helper(x: u8) -> u8 { x }
         #[spec(ensures(my_helpr(1u8) == 1u8))] fn f();",
        "E_ANNEAL_SPEC_UNKNOWN_FN",
        "built-in intrinsic",
        "did you mean `my_helper`?",
    );
}

#[test]
fn max_steps_expression_and_bound_type_edges() {
    for (attr, sig, code, msg, help) in [
        (
            "max_steps = old(n)",
            "fn f(n: usize)",
            "E_ANNEAL_OLD_IN_PRECONDITION",
            "meaningless in `max_steps`",
            "",
        ),
        ("max_steps = true", "fn f()", TYPE_MISMATCH, "integer for `max_steps`, found `bool`", ""),
        ("max_steps = ()", "fn f()", TYPE_MISMATCH, "integer for `max_steps`, found `()`", ""),
        (
            "max_steps = -1i32",
            "fn f()",
            TYPE_MISMATCH,
            "unary `-` is not allowed in `max_steps`",
            "",
        ),
        ("max_steps = !(-1i32)", "fn f()", TYPE_MISMATCH, "this `!` has signed type `i32`", ""),
        ("max_steps = !true", "fn f()", TYPE_MISMATCH, "for `max_steps`, found `bool`", ""),
        (
            "max_steps = n / d",
            "fn f(n: usize, d: usize)",
            "E_ANNEAL_UNGUARDED_SPEC_DIV",
            "divisor of `/` may be zero",
            "requires(d != 0usize)",
        ),
        (
            "max_steps = n - 1usize",
            "fn f(n: usize)",
            TYPE_MISMATCH,
            "subtraction `-` is not allowed in `max_steps`",
            "rewrite the bound",
        ),
        (
            "max_steps = n & 1i32",
            "fn f(n: i32)",
            TYPE_MISMATCH,
            "this `&` has signed type `i32`",
            "",
        ),
        (
            "max_steps = 1usize < 2usize",
            "fn f()",
            TYPE_MISMATCH,
            "integer for `max_steps`, found `bool`",
            "",
        ),
        (
            "max_steps = if () == () { 1usize } else { 2usize }",
            "fn f()",
            UNDEC_IF,
            "needs a decidable condition",
            "",
        ),
    ] {
        spec_fn(attr, sig, code, msg, help);
    }

    expect_diag(
        "#[pure] fn signed_h(x: i32) -> i32 { x }
         #[spec(max_steps = signed_h(1i32))] fn f();",
        TYPE_MISMATCH,
        "`signed_h` returns signed `i32`",
        "",
    );
    expect_diag(
        "#[pure] fn bool_h() -> bool { true }
         #[spec(max_steps = bool_h())] fn f();",
        TYPE_MISMATCH,
        "`max_steps` expects a non-negative integer, found `bool`",
        "",
    );
}

#[test]
fn match_exhaustiveness_arm_kinds_and_binary_op_edges() {
    for (attr, sig, code, msg, help) in [
        ("requires(match () { _ => true })", "fn f()", TYPE_MISMATCH, "cannot examine a `()`", ""),
        (
            "requires(match 5 { _ => true })",
            "fn f()",
            "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
            "scrutinee cannot be inferred",
            "5usize",
        ),
        (
            "requires(match x { _ => true, 1u8 => false })",
            "fn f(x: u8)",
            "E_ANNEAL_UNREACHABLE_MATCH_ARM",
            "earlier arms already match every value",
            "remove the pattern",
        ),
        (
            "requires(match b { true => true, true => false, false => true })",
            "fn f(b: bool)",
            "E_ANNEAL_UNREACHABLE_MATCH_ARM",
            "`true` is already matched",
            "",
        ),
        (
            "requires(match x { true => true, _ => false })",
            "fn f(x: u8)",
            TYPE_MISMATCH,
            "a `bool` pattern cannot match `u8`",
            "",
        ),
        (
            "requires(match x { unused => true })",
            "fn f(x: u8)",
            "E_ANNEAL_UNUSED_LET",
            "pattern binding `unused` is never used",
            "write `_` instead",
        ),
        (
            "requires(match b { true => true })",
            "fn f(b: bool)",
            "E_ANNEAL_NON_EXHAUSTIVE_MATCH",
            "does not match `false`",
            "_ => ..",
        ),
        (
            "requires(match x { 0u8 => true })",
            "fn f(x: u8)",
            "E_ANNEAL_NON_EXHAUSTIVE_MATCH",
            "must end with a `_` or name arm",
            "",
        ),
        (
            "requires(a & b)",
            "fn f(a: bool, b: bool)",
            "E_ANNEAL_EAGER_CLAUSE_JOIN",
            "`&` evaluates both",
            "use `&&`",
        ),
        (
            "requires(a | b)",
            "fn f(a: bool, b: bool)",
            "E_ANNEAL_EAGER_CLAUSE_JOIN",
            "`|` evaluates both",
            "use `||`",
        ),
        (
            "requires(a ^ b)",
            "fn f(a: bool, b: bool)",
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            "`^` on `bool`",
            "use `!=`",
        ),
        (
            "requires(math(a / d) == 0)",
            "fn f(a: u8, d: u8)",
            "E_ANNEAL_UNGUARDED_SPEC_DIV",
            "divisor of `/`",
            "d != 0 ==>",
        ),
        (
            "requires((1u8 << true) == 0u8)",
            "fn f()",
            TYPE_MISMATCH,
            "shift amount must be an integer",
            "",
        ),
        (
            "requires((1u8 << n) == 0u8)",
            "fn f(n: u8)",
            "E_ANNEAL_AMBIGUOUS_SPEC_ARITH",
            "`<<` by an amount that is not a constant",
            "wrapping_shl",
        ),
        (
            "requires((1u8 << 8u8) == 0u8)",
            "fn f()",
            "E_ANNEAL_SPEC_LITERAL_RANGE",
            "less than 8",
            "",
        ),
    ] {
        spec_fn(attr, sig, code, msg, help);
    }
}

#[test]
fn if_casts_comparisons_and_clause_conflict_edges() {
    for (attr, sig, code, msg, help) in [
        (
            "requires((if x == 0u8 { 1u8 } else { 2u16 }) == 1u8)",
            "fn f(x: u8)",
            TYPE_MISMATCH,
            "mismatched types `u8` and `u16`",
            "wrapping both in `math(..)`",
        ),
        (
            "requires(((() == ()) as u8) == 0u8)",
            "fn f()",
            UNDEC_IF,
            "casting a `bool` to an integer needs a decidable `bool`, \
             but `()` values have no decidable equality",
            "",
        ),
        (
            "requires((if () == () { 1u8 } else { 2u8 }) == 1u8)",
            "fn f()",
            UNDEC_IF,
            "an `if` that chooses a value needs a decidable condition",
            "test integer values",
        ),
        ("requires((() as u8) == 0u8)", "fn f()", TYPE_MISMATCH, "cannot cast `()` to an int", ""),
        ("requires(true < false)", "fn f()", TYPE_MISMATCH, "ordering comparisons on `bool`", ""),
        ("max_steps = 1, max_steps = 2", "fn f()", "E_ANNEAL_DUPLICATE_CLAUSE", "`max_steps`", ""),
        ("target = \"a\", target = \"b\"", "fn f()", "E_ANNEAL_DUPLICATE_CLAUSE", "`target`", ""),
        ("claim = \"a\", claim = \"b\"", "fn f()", "E_ANNEAL_DUPLICATE_CLAUSE", "`claim`", ""),
        (
            "instantiate = [[\"u8\"]]",
            "fn f()",
            "E_ANNEAL_UNSUPPORTED_CLAUSE",
            "`instantiate` is not supported by the profile v1 lowering",
            "",
        ),
        (
            "terminates, may_diverge",
            "fn f()",
            "E_ANNEAL_REDUNDANT_EFFECT_DEFAULT",
            "`terminates` is redundant",
            "omit it",
        ),
        (
            "max_steps = 1, may_diverge",
            "fn f()",
            CONFLICT,
            "`max_steps` conflicts with `may_diverge`",
            "",
        ),
        (
            "no_unwind, may_unwind",
            "fn f()",
            "E_ANNEAL_REDUNDANT_EFFECT_DEFAULT",
            "`no_unwind` is redundant",
            "omit it",
        ),
        (
            "total, may_panic",
            "fn f()",
            "E_ANNEAL_REDUNDANT_EFFECT_DEFAULT",
            "`total` is redundant",
            "omit it",
        ),
        (
            "ensures(false)",
            "fn f() -> !",
            "E_ANNEAL_UNSATISFIABLE_NEVER_EFFECTS",
            "`-> !` function cannot return normally",
            "add `may_panic`",
        ),
    ] {
        spec_fn(attr, sig, code, msg, help);
    }

    expect_diag(
        "#[pure] fn opaque_bool() -> bool { true }
         #[spec(requires((opaque_bool() as u8) == 0u8))] fn f();",
        UNDEC_IF,
        "needs a decidable `bool`, but `opaque_bool`",
        "",
    );
}
