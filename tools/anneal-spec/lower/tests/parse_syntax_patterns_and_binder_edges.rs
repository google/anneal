// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `anneal_spec_lower::{parse, check}` using bare
//! `external_spec!` declarations: expression syntax, cast/path/field/`let`
//! errors, signature/helper rejections, `max_steps` bounds, and binder rules.

#![forbid(unsafe_code)]

use anneal_spec_lower::{lower, Source};

fn assert_spec_err(body: &str, expected_code: &str, expected_substr: &str) {
    let wrapped = format!("external_spec! {{ {body} }}");
    let sources = [Source { label: "spec.rs".into(), text: wrapped, module: Vec::new() }];
    let Err(errs) = lower(&sources) else {
        panic!("expected {expected_code}, but lowering succeeded for:\n{body}");
    };
    let matched = errs.iter().find(|err| err.diag.code == expected_code).unwrap_or_else(|| {
        let codes: Vec<_> = errs.iter().map(|err| err.diag.code).collect();
        panic!("expected {expected_code}, got {codes:?} for:\n{body}");
    });
    let rendered = matched.render(&sources);
    assert!(
        rendered.contains(expected_substr),
        "missing `{expected_substr}` in {expected_code}:\n{rendered}",
    );
}

#[test]
fn parse_expression_syntax_and_literal_guards() {
    let cases = [
        ("as u8", "E_ANNEAL_SPEC_SYNTAX", "expected an expression, found keyword `as`"),
        ("foo::bar", "E_ANNEAL_SPEC_UNSUPPORTED_EXPR", "paths are not supported"),
        (
            "if math { true } { 1u8 == 1u8 } else { false }",
            "E_ANNEAL_SPEC_SYNTAX",
            "cannot appear in an `if` condition",
        ),
        ("assert!(true)", "E_ANNEAL_SPEC_UNSUPPORTED_EXPR", "the macro `assert!` is not supported"),
        ("matches![x, 1]", "E_ANNEAL_SPEC_UNSUPPORTED_EXPR", "is not supported in profile v1"),
        (
            "x as *const u8",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "pointer and reference casts are not supported",
        ),
        ("x as &u8", "E_ANNEAL_UNSUPPORTED_TYPE", "pointer and reference casts are not supported"),
        ("u8::(0)", "E_ANNEAL_SPEC_UNSUPPORTED_EXPR", "paths are not supported"),
        ("u8::", "E_ANNEAL_SPEC_SYNTAX", "expected a constant name after `::`"),
        ("u8::MAX::extra", "E_ANNEAL_SPEC_UNSUPPORTED_EXPR", "paths are not supported"),
        ("u8::MAX(1)", "E_ANNEAL_SPEC_UNSUPPORTED_EXPR", "`u8::MAX` is a constant, not a function"),
        ("x.foo", "E_ANNEAL_SPEC_UNSUPPORTED_EXPR", "field accesses are not supported"),
        ("x.", "E_ANNEAL_SPEC_SYNTAX", "expected a method name after `.`"),
        (
            "{ let a = 1u8; }",
            "E_ANNEAL_SPEC_SYNTAX",
            "a block must end with an expression, not `;`",
        ),
        (
            "{ let mut a = 1u8; a == x }",
            "E_ANNEAL_IMPURE_SPEC_EXPR",
            "specification bindings are immutable",
        ),
        ("{ let _ = 1u8; true }", "E_ANNEAL_IMPURE_SPEC_EXPR", "bind only a simple identifier"),
        ("{ let r#a = 1u8; true }", "E_ANNEAL_IMPURE_SPEC_EXPR", "bind only a simple identifier"),
        (
            "{ let (a, b) = 1u8; true }",
            "E_ANNEAL_IMPURE_SPEC_EXPR",
            "bind only a simple identifier",
        ),
        ("{ let a 1u8; a == x }", "E_ANNEAL_SPEC_SYNTAX", "expected `=` after `a`"),
        ("{ let a; x == 0u8 }", "E_ANNEAL_SPEC_SYNTAX", "`let a` needs an initializer"),
        ("b'a'u8 == x", "E_ANNEAL_SPEC_SYNTAX", "byte literal cannot have suffix `u8`"),
        ("1u9 == x", "E_ANNEAL_UNSUPPORTED_TYPE", "unsupported integer suffix `u9`"),
        ("x += 1u8", "E_ANNEAL_IMPURE_SPEC_EXPR", "assignment `+=` is not allowed"),
        ("*x == 0u8", "E_ANNEAL_SPEC_UNSUPPORTED_EXPR", "references and dereferences"),
        ("unsafe { true }", "E_ANNEAL_IMPURE_SPEC_EXPR", "`unsafe` is not allowed"),
        (
            "match x { ref @ 1 => true, _ => false }",
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            "unsupported pattern",
        ),
        (
            "match x { 1 | box => true, _ => false }",
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            "unsupported pattern",
        ),
        ("{ let a: ; a == x }", "E_ANNEAL_SPEC_SYNTAX", "expected a type after `:`"),
        ("{ let a = ; a == x }", "E_ANNEAL_SPEC_SYNTAX", "expected an expression after `=`"),
    ];
    for (expr, code, needle) in cases {
        assert_spec_err(&format!("#[spec(requires({expr}))] fn f(x: u8);"), code, needle);
    }
}

#[test]
fn parse_signature_clause_trait_and_helper_guards() {
    let cases = [
        (
            "#[spec(no_abort)] fn f();",
            "E_ANNEAL_UNSUPPORTED_CLAUSE",
            "`no_abort` is not supported: aborting is already ruled out in \
             `v1`/`v2-module` and by default in `v2-specs` (use `no_panic` \
             or omit it)",
        ),
        (
            "#[spec(total)] fn f() -> Self;",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "`Self` is only meaningful inside an `impl` block",
        ),
        (
            "#[spec(total)] fn f() -> *const u8;",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "is not supported by profile v1 specifications",
        ),
        (
            "#[spec(total)] fn f<T>(x: T);",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "generic functions are not supported",
        ),
        (
            "#[spec(total)] fn f(x: u8) where u8: Copy;",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "generic functions are not supported",
        ),
        (
            "impl Tr for u8 { #[spec(total)] fn f(&self); }",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "only a by-value `self` receiver is supported",
        ),
        (
            "#[spec(total)] fn f(self);",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "`self` is only meaningful inside an `impl` block",
        ),
        (
            "impl Tr for u8 { #[spec(total)] fn f(self, self); }",
            "E_ANNEAL_SPEC_SYNTAX",
            "unexpected second method receiver",
        ),
        (
            "#[spec(total)] fn f(x: u8, x: u8);",
            "E_ANNEAL_SPEC_SYNTAX",
            "duplicate parameter name `x`",
        ),
        (
            "#[spec(total)] fn f((a, b): (u8, u8));",
            "E_ANNEAL_SPEC_SYNTAX",
            "parameters must be plain identifiers",
        ),
        (
            "#[pure] fn old(x: u8) -> u8 { x }",
            "E_ANNEAL_RESERVED_HELPER_NAME",
            "is reserved for an intrinsic or is not an ASCII identifier",
        ),
        (
            "#[pure] fn abs_diff(x: u8) -> u8 { x }",
            "E_ANNEAL_RESERVED_HELPER_NAME",
            "is reserved for an intrinsic or is not an ASCII identifier",
        ),
        (
            "#[pure] fn wrapping_foo(x: u8) -> u8 { x }",
            "E_ANNEAL_RESERVED_HELPER_NAME",
            "is reserved for an intrinsic or is not an ASCII identifier",
        ),
        (
            "#[pure] unsafe fn h(x: u8) -> u8 { x }",
            "E_ANNEAL_IMPURE_SPEC_EXPR",
            "cannot be `unsafe`",
        ),
        (
            "#[pure] fn h(x: u8) -> u8 { let a = x; }",
            "E_ANNEAL_IMPURE_SPEC_EXPR",
            "helper body must be `let` statements followed by an expression",
        ),
        (
            "impl Tr<u8> for S { #[spec(total)] fn f(self); }",
            "E_ANNEAL_SPEC_SYNTAX",
            "expected `for`",
        ),
        (
            "impl Tr for S<u8> { #[spec(total)] fn f(self); }",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "is not supported by profile v1 specifications",
        ),
        ("fn f();", "E_ANNEAL_SPEC_SYNTAX", "a function declared in `external_spec!` needs"),
        ("#[pure] fn h(x: u8) -> u8;", "E_ANNEAL_SPEC_SYNTAX", "helper needs a body"),
        (
            "#[spec(total)] fn f() {}",
            "E_ANNEAL_SPEC_SYNTAX",
            "functions declared in `external_spec!` take no body",
        ),
        ("#[spec(target = 1)] fn f();", "E_ANNEAL_SPEC_SYNTAX", "`target` takes a string literal"),
        ("#[spec(claim = 1)] fn f();", "E_ANNEAL_SPEC_SYNTAX", "`claim` takes a string literal"),
        (
            "#[pure] #[spec(total)] fn h(x: u8) -> u8 { x }",
            "E_ANNEAL_SPEC_SYNTAX",
            "cannot also carry",
        ),
        (
            "#[pure] #[vacuous_ok(reason = \"ok\")] fn h(x: u8) -> u8 { x }",
            "E_ANNEAL_VACUOUS_OK_REASON",
            "`vacuous_ok` has no effect",
        ),
        (
            "#[spec(total)] #[vacuous_ok(reason = \"a\\u{200B}b\")] fn f();",
            "E_ANNEAL_VACUOUS_OK_REASON",
            "without control or invisible characters",
        ),
        (
            "#[spec(total)] #[spec(total)] fn f();",
            "E_ANNEAL_DUPLICATE_CLAUSE",
            "an item may carry at most one",
        ),
        ("#[pure(x)] fn h(x: u8) -> u8 { x }", "E_ANNEAL_SPEC_SYNTAX", "malformed"),
    ];
    for (body, code, needle) in cases {
        assert_spec_err(body, code, needle);
    }
}

#[test]
fn check_max_steps_let_unify_and_binder_guards() {
    let cases = [
        (
            "#[spec(max_steps = match n { -1 => 1, _ => 0 })] fn f(n: u8);",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "`max_steps` patterns must be non-negative and unsigned",
        ),
        (
            "#[spec(max_steps = 1i32)] fn f();",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "`max_steps` requires a non-negative integer, found signed `i32`",
        ),
        (
            "#[spec(max_steps = i8::MAX)] fn f();",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "`max_steps` requires a non-negative integer, found signed `i8::MAX`",
        ),
        (
            "#[spec(max_steps = n)] fn f(n: i32);",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "`max_steps` requires a non-negative integer, but `n` has signed type `i32`",
        ),
        (
            "#[spec(max_steps = { let y: u64 = 1 + 2; y })] fn f();",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "omit the type annotation for mathematical step arithmetic",
        ),
        (
            "#[spec(requires({ let y = 1; y == x }))] fn f(x: u8);",
            "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
            "the type of `y` cannot be inferred from an untyped integer",
        ),
        (
            "#[spec(ensures(|ret| { let dead = ret; true }))] fn f() -> u8;",
            "E_ANNEAL_UNUSED_LET",
            "the `let` binding `dead` is never used",
        ),
        (
            "#[spec(requires({ let old = 1u8; old == x }))] fn f(x: u8);",
            "E_ANNEAL_RESERVED_PARAM_NAME",
            "reserved by the generated Lean or names an intrinsic",
        ),
        (
            "#[spec(requires({ let x = 1u8; x == 1u8 }))] fn f(x: u8);",
            "E_ANNEAL_SPEC_SHADOWING",
            "the `let` binding `x` shadows a parameter",
        ),
        (
            "#[spec(requires(1 + 2 == 3))] fn f();",
            "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
            "the type of this integer literal cannot be inferred",
        ),
        (
            "#[spec(total)] fn f(x__anneal: u8);",
            "E_ANNEAL_RESERVED_PARAM_NAME",
            "identifiers containing `__anneal` are reserved",
        ),
        (
            "#[spec(ensures(|r__anneal| true))] fn f() -> u8;",
            "E_ANNEAL_RESERVED_PARAM_NAME",
            "identifiers containing `__anneal` are reserved",
        ),
        (
            "#[spec(ensures(|x| x == 0u8))] fn f(x: u8) -> u8;",
            "E_ANNEAL_SPEC_SHADOWING",
            "the return binder `x` shadows a parameter",
        ),
        (
            "#[pure] fn h(Spec: u8) -> u8 { Spec } #[spec(requires(h(x) == 0u8))] fn f(x: u8);",
            "E_ANNEAL_RESERVED_PARAM_NAME",
            "it is reserved by the generated Lean",
        ),
        (
            "#[pure] fn h(x: u8) -> u8 { math(x) + 1 } #[spec(requires(h(x) == 0u8))] fn f(x: u8);",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "a mathematical result cannot be returned as a fixed-width integer implicitly",
        ),
        (
            "#[spec(requires(math(-1u8) == 0))] fn f();",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "cannot apply unary `-` to unsigned `u8`",
        ),
        (
            "#[spec(requires(x.is_ascii_digit()))] fn f(x: u16);",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "on `u8` but not on other integer types",
        ),
        (
            "#[spec(requires(saturating_neg(x) == 0u8))] fn f(x: u8);",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "only on signed integer types",
        ),
        (
            "#[spec(target = \"a\", target = \"b\", total)] fn f();",
            "E_ANNEAL_DUPLICATE_CLAUSE",
            "at most one `target` and one `claim` clause are allowed",
        ),
        (
            "#[spec(claim = \"a\", claim = \"b\", total)] fn f();",
            "E_ANNEAL_DUPLICATE_CLAUSE",
            "at most one `target` and one `claim` clause are allowed",
        ),
        (
            "#[pure] fn h(u: ()) -> u8 { 0u8 } #[spec(requires(h(()) == 0u8))] fn f();",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "`()` parameters are not supported in helpers",
        ),
    ];
    for (body, code, needle) in cases {
        assert_spec_err(body, code, needle);
    }
}
