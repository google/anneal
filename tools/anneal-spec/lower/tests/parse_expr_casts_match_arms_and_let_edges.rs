// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit tests for specification expression, `if`, `match`, pattern, cast, and
//! `let`-block parsing edges in `parse.rs`.

#![forbid(unsafe_code)]

use anneal_spec_lower::{lower, Lowered, Source};

const SYNTAX: &str = "E_ANNEAL_SPEC_SYNTAX";
const MISMATCH: &str = "E_ANNEAL_SPEC_TYPE_MISMATCH";
const UNSUP_TY: &str = "E_ANNEAL_UNSUPPORTED_TYPE";
const UNSUP_EXPR: &str = "E_ANNEAL_SPEC_UNSUPPORTED_EXPR";
const IMPURE: &str = "E_ANNEAL_IMPURE_SPEC_EXPR";
const NON_EXH: &str = "E_ANNEAL_NON_EXHAUSTIVE_MATCH";

fn wrap_u8_fn(clause: &str) -> String {
    format!("external_spec! {{ #[spec(total, {clause})] fn check_u8(x: u8) -> i16; }}")
}

fn lower_clause(clause: &str) -> Result<Lowered, Vec<(String, String)>> {
    let sources =
        [Source { label: "spec.rs".into(), text: wrap_u8_fn(clause), module: Vec::new() }];
    lower(&sources).map_err(|errs| {
        errs.iter().map(|err| (err.diag.code.to_string(), err.render(&sources))).collect()
    })
}

fn lower_ok(clause: &str) -> Lowered {
    lower_clause(clause).unwrap_or_else(|errs| panic!("expected Ok, got {errs:?}"))
}

fn expect_diag(label: &str, clause: &str, code: &str) -> String {
    match lower_clause(clause) {
        Ok(lowered) => panic!("[{label}] expected {code}, got Ok:\n{}", lowered.spec_lean),
        Err(errs) => errs
            .iter()
            .find(|(c, _)| c == code)
            .unwrap_or_else(|| panic!("[{label}] expected {code}, got {errs:?}"))
            .1
            .clone(),
    }
}

fn check_cases(cases: &[(&str, &str, &str, &str, &str)], wrap: impl Fn(&str) -> String) {
    for &(label, expr, code, msg_needle, help_needle) in cases {
        let rendered = expect_diag(label, &wrap(expr), code);
        assert!(rendered.contains(msg_needle), "[{label}] missing {msg_needle:?}:\n{rendered}");
        if !help_needle.is_empty() {
            assert!(
                rendered.contains(help_needle),
                "[{label}] missing help {help_needle:?}:\n{rendered}"
            );
        }
    }
}

#[test]
fn if_match_and_cast_edges() {
    let cases = [
        (
            "if_missing_cond",
            "if { 1i16 } else { 0i16 }",
            SYNTAX,
            "expected a condition after `if`",
            "",
        ),
        (
            "if_missing_then_brace",
            "if x > 0u8",
            SYNTAX,
            "expected `{` after the `if` condition",
            "",
        ),
        (
            "if_without_else",
            "if x > 0u8 { 1i16 }",
            SYNTAX,
            "`if` without `else`",
            "needs an `else` branch",
        ),
        (
            "if_missing_else_brace",
            "if x > 0u8 { 1i16 } else 0i16",
            SYNTAX,
            "expected `{` after `else`",
            "",
        ),
        (
            "match_missing_scrut",
            "match { _ => 0i16 }",
            SYNTAX,
            "expected a scrutinee after `match`",
            "",
        ),
        ("match_missing_brace", "match x", SYNTAX, "expected `{` after the `match` scrutinee", ""),
    ];
    check_cases(&cases, |e| format!("ensures(|r| r == {e})"));

    let cast_cases = [
        ("cast_bool", "(x as bool) == true", MISMATCH, "cannot cast to `bool` with `as`", "!= 0"),
        ("cast_unit", "(x as ()) == ()", MISMATCH, "cannot cast to `()` with `as`", ""),
        (
            "cast_ptr",
            "(x as *const u8) == (x as *const u8)",
            UNSUP_TY,
            "pointer and reference casts",
            "fixed-width integer targets",
        ),
        ("cast_ref", "(x as &u8) == (x as &u8)", UNSUP_TY, "pointer and reference casts", ""),
        (
            "cast_char",
            "(x as char) == 0u8",
            UNSUP_TY,
            "unsupported `as` cast target type `char`",
            "",
        ),
        ("cast_lit_ty", "(x as 1) == 0u8", SYNTAX, "expected an integer type after `as`", ""),
        ("cast_eof_ty", "x as", SYNTAX, "expected an integer type after `as`", ""),
        (
            "cast_lt",
            "x as u16 < 10u16",
            SYNTAX,
            "`<` after a cast is read as generic arguments of `u16`",
            "parenthesize",
        ),
        (
            "cast_shl",
            "(x as u16 << 1u16) == 0u16",
            SYNTAX,
            "`<<` after a cast is read as generic arguments of `u16`",
            "",
        ),
        (
            "cast_method",
            "x as u16.min(1u16) == 0u16",
            SYNTAX,
            "a cast cannot be followed by a method call",
            "parenthesize",
        ),
    ];
    check_cases(&cast_cases, |e| format!("requires({e})"));

    let ok = lower_ok(
        "ensures(|r| r == if x == 0u8 { 1i16 } else if (x as u16) < 10u16 { 2i16 } else { 3i16 })",
    );
    assert!(ok.spec_lean.contains("if "), "expected lowered `if`:\n{}", ok.spec_lean);
}

#[test]
fn match_arms_guards_and_patterns_edges() {
    let arm_cases = [
        (
            "arm_comma",
            "1u8, _ => 0i16",
            SYNTAX,
            "expected `=>` after the pattern of a `match` arm",
            "",
        ),
        (
            "arm_after_blk",
            "1u8 => { 1i16 } 2u8",
            SYNTAX,
            "expected `=>` after the pattern of a `match` arm",
            "ends at its `}`",
        ),
        ("arm_no_body", "1u8 => , _ => 0i16", SYNTAX, "expected an expression after `=>`", ""),
        ("match_empty", "", NON_EXH, "a `match` must have at least one arm", ""),
        ("guard_empty", "n if => 0i16, _ => 1i16", SYNTAX, "expected a guard after `if`", ""),
        ("at_wild", "_ @ 1u8 => 0i16, _ => 1i16", UNSUP_EXPR, "unsupported pattern", ""),
        ("at_mut", "mut @ 1u8 => 0i16, _ => 1i16", UNSUP_EXPR, "unsupported pattern", ""),
        ("at_raw", "r#a @ 1u8 => 0i16, _ => 1i16", UNSUP_EXPR, "unsupported pattern", ""),
        ("at_no_pat", "n @ => 0i16", SYNTAX, "expected a pattern after `@`", ""),
        (
            "at_unparen_or",
            "n @ 1u8 | 2u8 => 0i16, _ => 1i16",
            UNSUP_EXPR,
            "parenthesize the alternatives that `n @` binds",
            "n @ (a | b)",
        ),
        (
            "at_nested",
            "n @ (m @ 1u8) => 0i16, _ => 1i16",
            UNSUP_EXPR,
            "nested `@` bindings are not supported",
            "",
        ),
        (
            "at_wild_sub",
            "n @ _ => 0i16",
            UNSUP_EXPR,
            "`n @` must bind a pattern other than `_` or a name; write `n`",
            "",
        ),
        (
            "at_name_sub",
            "n @ m => 0i16",
            UNSUP_EXPR,
            "`n @` must bind a pattern other than `_` or a name; write `n`",
            "",
        ),
        (
            "at_in_or",
            "1u8 | n @ 2u8 => 0i16, _ => 1i16",
            UNSUP_EXPR,
            "a binding `name @ ..` must cover the whole pattern",
            "",
        ),
        (
            "guard_in_pat",
            "n @ (1u8 if true) => 0i16, _ => 1i16",
            UNSUP_EXPR,
            "a guard must follow the whole pattern of its arm",
            "",
        ),
        ("pat_empty", "=> 0i16", SYNTAX, "expected a pattern before `=>`", ""),
        ("or_empty_alt", "1u8 | | 2u8 => 0i16, _ => 1i16", SYNTAX, "empty pattern", ""),
        (
            "range_excl",
            "1u8..2u8 => 0i16, _ => 1i16",
            UNSUP_EXPR,
            "only inclusive range patterns `lo..=hi`, with both bounds, are supported",
            "",
        ),
        (
            "range_open_hi",
            "1u8.. => 0i16, _ => 1i16",
            UNSUP_EXPR,
            "only inclusive range patterns `lo..=hi`",
            "",
        ),
        (
            "range_open_lo",
            "..2u8 => 0i16, _ => 1i16",
            UNSUP_EXPR,
            "only inclusive range patterns `lo..=hi`",
            "",
        ),
        ("mut_pat", "mut => 0i16, _ => 1i16", UNSUP_EXPR, "unsupported pattern", ""),
        ("raw_pat", "r#a => 0i16", UNSUP_EXPR, "unsupported pattern", ""),
        (
            "wild_in_or",
            "1u8 | _ => 0i16",
            UNSUP_EXPR,
            "`_` and names cannot be alternatives of an or-pattern",
            "",
        ),
        (
            "name_in_or",
            "1u8 | k => 0i16",
            UNSUP_EXPR,
            "`_` and names cannot be alternatives of an or-pattern",
            "",
        ),
        ("bad_int_const", "u8::NOPE => 0i16, _ => 1i16", UNSUP_EXPR, "unsupported pattern", ""),
        (
            "bad_int_lit",
            "\"a\" => 0i16, _ => 1i16",
            UNSUP_EXPR,
            "only integer, byte, and boolean literals are supported in profile v1",
            "",
        ),
    ];
    check_cases(&arm_cases, |arms| format!("ensures(|r| r == match x {{ {arms} }})"));

    let bool_range = expect_diag(
        "range_bool_bound",
        "ensures(|r| r == match x == 0u8 { true..=false => 0i16, _ => 1i16 })",
        UNSUP_EXPR,
    );
    assert!(
        bool_range.contains("a range bound must be an integer literal or an integer constant"),
        "missing bool range msg:\n{bool_range}"
    );

    let comma_err =
        expect_diag("arm_comma_no_help", "ensures(|r| r == match x { 1u8, _ => 0i16 })", SYNTAX);
    assert!(!comma_err.contains("ends at its `}`"), "unexpected block help:\n{comma_err}");

    let ok = lower_ok(
        "ensures(|r| (r == match x { \
            u8::MIN => { 0i16 } \
            n @ (1u8 | 2u8) if n > 0u8 => n as i16, \
            b'a' => 1i16, \
            3u8..=u8::MAX => -1i16, \
            _ => 0i16, \
        }) && match r { -2i16..=-1i16 => true, _ => true })",
    );
    assert!(ok.spec_lean.contains("if "), "expected guarded/arm `if` lowering:\n{}", ok.spec_lean);
}

#[test]
fn block_and_let_edges() {
    let cases = [
        (
            "blk_semi",
            "{ let a = x; a; }",
            SYNTAX,
            "a block must end with an expression, not `;`",
            "remove the final `;`",
        ),
        (
            "blk_bare",
            "{ x }",
            IMPURE,
            "block expressions are not allowed in a specification",
            "a block must bind a name",
        ),
        (
            "blk_non_let",
            "{ x; x }",
            SYNTAX,
            "only `let` statements may come before the final expression of a block",
            "",
        ),
        ("blk_empty_stmt", "{ ; x }", SYNTAX, "expected a `let` statement before `;`", ""),
        (
            "let_mut",
            "{ let mut a = x; a }",
            IMPURE,
            "`let mut` is not allowed: specification bindings are immutable",
            "",
        ),
        (
            "let_wild",
            "{ let _ = x; x }",
            IMPURE,
            "a `let` statement may bind only a simple identifier",
            "raw identifiers",
        ),
        (
            "let_raw",
            "{ let r#a = x; x }",
            IMPURE,
            "a `let` statement may bind only a simple identifier",
            "",
        ),
        ("let_no_name", "{ let; x }", SYNTAX, "expected a name after `let`", ""),
        (
            "let_ref_ty",
            "{ let a: &u8 = x; x }",
            UNSUP_TY,
            "a `let` type annotation must be `bool`, `()`, or a fixed-width integer type",
            "",
        ),
        ("let_no_ty", "{ let a:; x }", SYNTAX, "expected a type after `:`", ""),
        ("let_no_init_eq", "{ let a = ; x }", SYNTAX, "expected an expression after `=`", ""),
        (
            "let_tuple_pat",
            "{ let (a, b) = x; x }",
            IMPURE,
            "a `let` statement may bind only a simple identifier",
            "",
        ),
        ("let_no_eq", "{ let a 1u8; x }", SYNTAX, "expected `=` after `a`", ""),
        ("let_no_init", "{ let a; x }", SYNTAX, "`let a` needs an initializer", "let x = e;"),
        (
            "let_else",
            "{ let a = x else { 0u8 }; a }",
            IMPURE,
            "`let ... else` is not allowed in a specification",
            "",
        ),
        (
            "let_char_ty",
            "{ let a: char = x; a }",
            UNSUP_TY,
            "unsupported `let` type `char`",
            "fixed-width integer type",
        ),
    ];
    check_cases(&cases, |b| format!("requires({b} == 0u8)"));

    let ok = lower_ok(
        "requires({ let u: () = (); let b: bool = x > 0u8; \
         let y: u8 = x; b && y == x && u == () })",
    );
    assert!(ok.spec_lean.contains("let "), "expected `let` bindings in:\n{}", ok.spec_lean);
}
