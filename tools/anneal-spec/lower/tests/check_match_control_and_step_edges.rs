// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `check.rs` match planning, `max_steps`, `old(x)`,
//! `let`/`if`, shifts, casts, and comparisons.

#![forbid(unsafe_code)]

use anneal_spec_lower::{lower, Lowered, Source};

const MISMATCH: &str = "E_ANNEAL_SPEC_TYPE_MISMATCH";

fn ext(body: &str) -> [Source; 1] {
    [Source {
        label: "edges.rs".into(),
        text: format!("external_spec! {{ {body} }}"),
        module: Vec::new(),
    }]
}

fn lower_ok(body: &str) -> Lowered {
    lower(&ext(body)).unwrap_or_else(|errs| panic!("unexpected: {}", errs[0].diag))
}

fn bad_h(body: &str, code: &str, needle: &str, help_needle: &str) {
    let errs = match lower(&ext(body)) {
        Err(errs) => errs,
        Ok(_) => panic!("expected {code} `{needle}` in:\n{body}"),
    };
    let hit = errs
        .iter()
        .find(|e| e.diag.code == code && e.diag.message.contains(needle))
        .unwrap_or_else(|| {
            let summary: Vec<_> = errs.iter().map(|e| (&e.diag.code, &e.diag.message)).collect();
            panic!("expected {code} `{needle}`, got {summary:?}")
        });
    if !help_needle.is_empty() {
        let got = hit.diag.help.as_deref().unwrap_or("");
        assert!(got.contains(help_needle), "expected help `{help_needle}`, got `{got}`");
    }
}

fn bad(body: &str, code: &str, needle: &str) {
    bad_h(body, code, needle, "");
}

fn ens(expr: &str, sig: &str, code: &str, needle: &str) {
    bad(&format!("#[spec(ensures(|_| {expr}))] fn f({sig});"), code, needle);
}

fn ens_h(expr: &str, sig: &str, code: &str, needle: &str, help: &str) {
    bad_h(&format!("#[spec(ensures(|_| {expr}))] fn f({sig});"), code, needle, help);
}

fn ms(bound: &str, sig: &str, code: &str, needle: &str) {
    bad(&format!("#[spec(max_steps = {bound}, ensures(|_| true))] fn f({sig});"), code, needle);
}

fn ms_h(bound: &str, sig: &str, code: &str, needle: &str, help: &str) {
    bad_h(
        &format!("#[spec(max_steps = {bound}, ensures(|_| true))] fn f({sig});"),
        code,
        needle,
        help,
    );
}

#[test]
fn match_exhaustiveness_ranges_bounds_and_errors() {
    let ok = lower_ok(
        "#[spec(
            max_steps = (match u { 0u8..=1u8 => 1, _ => 2 })
                + (match flag { true => 0, false => 1 }),
            ensures(|r| math(r) == (match x { -128i8..=0i8 => math(1), _ => math(10 / x) })
                && (match u { 129u8..=255u8 => 1u8, _ => u.next_power_of_two() }) > 0u8
                && (match math(5) { 1 => true, _ => false })
                && match flag { true => true, false => false })
        )]
        fn ok(x: i8, u: u8, flag: bool) -> i8;",
    );
    assert!(ok.spec_lean.contains("Trusted.MirSemantics.intTdiv (10 : Int)"));

    // Cross zero in negative order (`lit_pred(0) = -1`) via `max_uncovered`.
    let neg_cross = lower_ok(
        "#[spec(ensures(|r| math(r) == match x { 0i8..=127i8 => math(1), _ => math(10 / x) }))]
         fn g(x: i8) -> i8;",
    );
    assert!(neg_cross.spec_lean.contains("Trusted.MirSemantics.intTdiv (10 : Int)"));

    bad(
        "#[spec(ensures(|r| r == match () { _ => 1u8 }))] fn f() -> u8;",
        MISMATCH,
        "examine a `()`",
    );
    ms("match () { _ => 1 }", "", MISMATCH, "examine a `()`");
    ens_h(
        "match 5 { 1 => true, _ => false }",
        "",
        "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
        "type of this `match` scrutinee cannot be inferred",
        "math(...)",
    );
    bad(
        "#[spec(ensures(|r| match r { 1 => true, _ => false }))] fn f() -> bool;",
        MISMATCH,
        "cannot match `bool`",
    );
    ms("match u { -1 => 1, _ => 2 }", "u: u8", MISMATCH, "non-negative and unsigned");
    ms("match u { 1i32 => 1, _ => 2 }", "u: u8", MISMATCH, "non-negative and unsigned");
    ens(
        "match u { 1u16 => true, _ => false }",
        "u: u8",
        MISMATCH,
        "a `u16` pattern cannot match `u8`",
    );
    ens(
        "match u { -0 => true, _ => false }",
        "u: u8",
        "E_ANNEAL_SPEC_LITERAL_RANGE",
        "out of range for `u8`",
    );
    ens(
        "match math(1) { 0u8..=2u16 => true, _ => false }",
        "",
        MISMATCH,
        "have different types `u8` and `u16`",
    );
}

#[test]
fn match_arm_reachability_and_exhaustiveness_edges() {
    ens_h(
        "match u { 3u8..=1u8 => true, _ => false }",
        "u: u8",
        "E_ANNEAL_UNREACHABLE_MATCH_ARM",
        "lower bound exceeds",
        "remove the pattern",
    );
    ens(
        "match u { 0u8..=5u8 => true, 2u8..=3u8 => false, _ => false }",
        "u: u8",
        "E_ANNEAL_UNREACHABLE_MATCH_ARM",
        "already matched",
    );
    ens(
        "match u { _ => true, 2u8 => false }",
        "u: u8",
        "E_ANNEAL_UNREACHABLE_MATCH_ARM",
        "earlier arms already match",
    );
    ens(
        "match b { true | false => true, _ => false }",
        "b: bool",
        "E_ANNEAL_UNREACHABLE_MATCH_ARM",
        "earlier arms already match",
    );
    ens(
        "match b { true => true, true => false, _ => false }",
        "b: bool",
        "E_ANNEAL_UNREACHABLE_MATCH_ARM",
        "`true` is already matched",
    );
    ens("match u { true => true, _ => false }", "u: u8", MISMATCH, "`bool` pattern cannot match");
    ens_h(
        "match b { true => true }",
        "b: bool",
        "E_ANNEAL_NON_EXHAUSTIVE_MATCH",
        "does not match `false`",
        "final `_ => ..`",
    );
    ens(
        "match b { false => false }",
        "b: bool",
        "E_ANNEAL_NON_EXHAUSTIVE_MATCH",
        "does not match `true`",
    );
    ens(
        "match u { 0u8..=255u8 => true }",
        "u: u8",
        "E_ANNEAL_NON_EXHAUSTIVE_MATCH",
        "must end with a `_` or name arm",
    );
    ens_h(
        "match u { p => true }",
        "u: u8",
        "E_ANNEAL_UNUSED_LET",
        "pattern binding `p` is never used",
        "write `_`",
    );
    ens(
        "match u { u => u == 0u8 }",
        "u: u8",
        "E_ANNEAL_SPEC_SHADOWING",
        "pattern binding `u` shadows a parameter",
    );
}

#[test]
fn max_steps_old_and_duplicate_clause_edges() {
    let ok = lower_ok(
        "#[pure] fn id_u(v: u32) -> u32 { v }
         #[spec(requires(d != 0u32),
                max_steps = ({ let k = u / d; k + (u % d) * 2 + (u & 3u32) + (b as u32) })
                    + id_u(1u32),
                ensures(|_| true))]
         fn ok(u: u32, d: u32, b: bool);",
    );
    assert!(ok.spec_lean.contains("Nat.mod"));

    ms_h("i32::MAX", "", MISMATCH, "found signed `i32::MAX`", "unsigned integer");
    ms("x", "x: i32", MISMATCH, "has signed type `i32`");
    ms("b", "b: bool", MISMATCH, "found `bool`");
    ms("u", "u: ()", MISMATCH, "found `()`");
    ms("old(u)", "u: u32", "E_ANNEAL_OLD_IN_PRECONDITION", "meaningless in `max_steps`");
    bad_h(
        "#[spec(ensures(|r| r == old(x)))] fn f(x: u32) -> u32;",
        "E_ANNEAL_UNSUPPORTED_OLD",
        "not supported by the profile v1",
        "passed by value",
    );
    ms("true", "", MISMATCH, "found `bool`");
    ms("()", "", MISMATCH, "found `()`");
    ms("-1", "", MISMATCH, "unary `-` is not allowed in `max_steps`");
    ms_h("u / d", "u: u32, d: u32", "E_ANNEAL_UNGUARDED_SPEC_DIV", "divisor of `/`", "requires");
    ms("u % d", "u: u32, d: u32", "E_ANNEAL_UNGUARDED_SPEC_DIV", "divisor of `%`");
    ms_h("u - 1", "u: u32", MISMATCH, "subtraction `-` is not allowed in `max_steps`", "using `+`");
    bad(
        "#[pure] fn sg(v: i32) -> i32 { v }
         #[spec(max_steps = sg(1i32), ensures(|_| true))] fn f();",
        MISMATCH,
        "returns signed `i32`",
    );
    bad(
        "#[pure] fn pb() -> bool { true }
         #[spec(max_steps = pb(), ensures(|_| true))] fn f();",
        MISMATCH,
        "found `bool`",
    );
    ms("(1u32 as i32)", "", MISMATCH, "has signed type `i32`");
    ms("!x", "x: i32", MISMATCH, "has signed type `i32`");
    bad(
        "#[spec(max_steps = 1, max_steps = 2, ensures(|_| true))] fn f();",
        "E_ANNEAL_DUPLICATE_CLAUSE",
        "at most one `max_steps`",
    );
    ms("{ let k: i32 = 1; k }", "", MISMATCH, "declared signed `i32`");
    ms_h(
        "{ let k: u32 = u + 1; k }",
        "u: u32",
        MISMATCH,
        "mathematical step arithmetic",
        "omit the type annotation",
    );
}

#[test]
fn let_if_div_shift_cast_cmp_and_pure_return_edges() {
    let ok = lower_ok(
        "#[spec(ensures(|r| math(r) == math(if d != 0 { a / d } else { 0 })
            && ({ let s = 2u32; (a << s) == (a << 2) && (a >> 1) >= 0u32 })
            && ({ let sv = -2i8; (sv >> 1) == -1i8 && (sv << 1) == -4i8 })
            && ({ let nz = math(3); math(a / nz) >= math(0) })
            && (u == () || flag)
            && (flag as u32) <= 1u32))]
         fn ok(a: u32, d: i32, u: (), flag: bool) -> i32;",
    );
    assert!(ok.spec_lean.contains("Trusted.MirSemantics.intTdiv"));
    assert!(ok.spec_lean.contains("Trusted.MirSemantics.intShiftRight"));

    ens_h("{ let tmp = 1u32; true }", "", "E_ANNEAL_UNUSED_LET", "`tmp` is never used", "remove");
    ens_h(
        "{ let old = 1u32; old == 1u32 }",
        "",
        "E_ANNEAL_RESERVED_PARAM_NAME",
        "reserved by the generated Lean",
        "rename",
    );
    ens("{ let x = 1u32; x == 1u32 }", "x: u32", "E_ANNEAL_SPEC_SHADOWING", "shadows a parameter");
    bad(
        "#[spec(ensures(|ret| { let ret = true; ret }))] fn f() -> bool;",
        "E_ANNEAL_SPEC_SHADOWING",
        "shadows the `ensures` return binder",
    );
    ens(
        "{ let k = 1u32; let k = 2u32; k == 2u32 }",
        "",
        "E_ANNEAL_SPEC_SHADOWING",
        "shadows an enclosing binding",
    );
    bad(
        "#[pure] fn helper() -> bool { true }
         #[spec(ensures(|_| { let helper = true; helper }))] fn f();",
        "E_ANNEAL_SPEC_SHADOWING",
        "pure]` helper",
    );
    ens(
        "{ let n = 1; n == 1u32 }",
        "",
        "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
        "cannot be inferred from an untyped integer",
    );
    ens_h(
        "(if b { 1u8 } else { 2u16 }) == 1u8",
        "b: bool",
        MISMATCH,
        "mismatched types `u8` and `u16`",
        "math(..)",
    );
    ens(
        "{ let v = if b { 1u8 } else { () }; v == 1u8 }",
        "b: bool",
        MISMATCH,
        "incompatible types",
    );
    ens_h("a & b", "a: bool, b: bool", "E_ANNEAL_EAGER_CLAUSE_JOIN", "eagerly", "`&&`");
    ens_h("a | b", "a: bool, b: bool", "E_ANNEAL_EAGER_CLAUSE_JOIN", "eagerly", "`||`");
    ens_h(
        "a ^ b",
        "a: bool, b: bool",
        "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
        "`^` on `bool` is not supported",
        "`!=`",
    );
    ens_h(
        "math(x / d) == 0",
        "x: i32, d: i32",
        "E_ANNEAL_UNGUARDED_SPEC_DIV",
        "divisor of `/`",
        "==>",
    );
    ens("(1 << 2) == 4u32", "", "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED", "left operand of `<<`");
    ens("(x << true) == 0u32", "x: u32", MISMATCH, "shift amount must be an integer");
    ens_h(
        "(x << y) == 0u32",
        "x: u32, y: u32",
        "E_ANNEAL_AMBIGUOUS_SPEC_ARITH",
        "not a constant is ambiguous",
        "wrapping_shl",
    );
    ens(
        "(x << 32) == 0u32",
        "x: u32",
        "E_ANNEAL_SPEC_LITERAL_RANGE",
        "shift amount `32` is out of range for `u32`",
    );
    ens(
        "(x >> -1) == 0u32",
        "x: u32",
        "E_ANNEAL_SPEC_LITERAL_RANGE",
        "shift amount `-1` is out of range for `u32`",
    );
    ens("((u == ()) as u32) == 1u32", "u: ()", "E_ANNEAL_UNDECIDABLE_SPEC_IF", "casting a `bool`");
    ens("(() as u32) == 0u32", "", MISMATCH, "cannot cast `()` to an integer");
    ens("a < b", "a: bool, b: bool", MISMATCH, "ordering comparisons on `bool` are not supported");
    bad_h(
        "#[pure] fn bad_math(x: u32) -> u32 { math(x + 1u32) }
         #[spec(ensures(|_| bad_math(0u32) == 1u32))] fn f();",
        MISMATCH,
        "returns `u32`, but its body has",
        "mathematical result cannot be returned",
    );
}
