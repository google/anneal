// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use anneal_spec_lower::{
    ast::{mangle_slug, BinOp, Clause, Effect, Expr, ExprKind, IntTy, Ty, UnOp},
    check::{
        helper_lean_name, lean_ident, reserved_param_name, DEFAULT_NO_UNWIND, DEFAULT_TERMINATES,
        INT, SPECS_ROOT, SPEC_NAMESPACE, VAL,
    },
    module_path,
    parse::{check_clause_syntax, int_ty, is_claim_ident, parse_clauses, parse_expr, parse_type},
    Diagnostic,
};
use proc_macro2::{Span, TokenStream};

fn parse_ts(src: &str) -> TokenStream {
    src.parse::<TokenStream>().unwrap()
}

fn expect_diag(diag: Diagnostic, code: &str, needle: &str) {
    assert_eq!(diag.code, code, "unexpected code in {diag}");
    assert!(diag.message.contains(needle), "expected {needle:?} in {:?}", diag.message);
}

fn as_ident(expr: &Expr) -> &str {
    match &expr.kind {
        ExprKind::Ident(name) => name,
        other => panic!("expected Ident, got {other:?}"),
    }
}

fn as_bin(expr: &Expr) -> (BinOp, &Expr, &Expr) {
    match &expr.kind {
        ExprKind::Binary(op, lhs, rhs) => (*op, lhs, rhs),
        other => panic!("expected Binary, got {other:?}"),
    }
}

#[test]
fn int_ty_and_parse_type_edges() {
    let expected_ints = [
        ("u8", 8, false, false),
        ("u16", 16, false, false),
        ("u32", 32, false, false),
        ("u64", 64, false, false),
        ("u128", 128, false, false),
        ("usize", 64, false, true),
        ("i8", 8, true, false),
        ("i16", 16, true, false),
        ("i32", 32, true, false),
        ("i64", 64, true, false),
        ("i128", 128, true, false),
        ("isize", 64, true, true),
    ];
    for (name, bits, signed, pointer_sized) in expected_ints {
        assert_eq!(int_ty(name), Some(IntTy { bits, signed, pointer_sized }), "{name}");
    }
    for non_int in ["bool", "U8", "u256", ""] {
        assert_eq!(int_ty(non_int), None, "{non_int}");
    }

    assert_eq!(parse_type(&syn::parse_str("()").unwrap(), None).unwrap(), Ty::Unit);
    assert_eq!(parse_type(&syn::parse_str("(())").unwrap(), None).unwrap(), Ty::Unit);
    assert_eq!(parse_type(&syn::parse_str("(bool)").unwrap(), None).unwrap(), Ty::Bool);
    assert_eq!(
        parse_type(&syn::parse_str("((u16))").unwrap(), None).unwrap(),
        Ty::Int(IntTy { bits: 16, signed: false, pointer_sized: false })
    );
    assert_eq!(
        parse_type(&syn::parse_str("Self").unwrap(), Some(Ty::Int(IntTy::U8))).unwrap(),
        Ty::Int(IntTy::U8)
    );
    expect_diag(
        parse_type(&syn::parse_str("Self").unwrap(), None).unwrap_err(),
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "only meaningful inside an `impl` block",
    );

    for bad_ty in ["&u8", "Vec<u8>", "<T as Tr>::Item", "std::u8", "[u8]", "(u8, bool)", "String"] {
        let parsed: syn::Type = syn::parse_str(bad_ty).unwrap();
        expect_diag(
            parse_type(&parsed, None).unwrap_err(),
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "not supported by profile v1",
        );
    }
}

#[test]
fn parse_expr_literals_precedence_and_rejections() {
    let call_site = Span::call_site();
    assert!(matches!(parse_expr(parse_ts("42"), call_site).unwrap().kind, ExprKind::Int(42, None)));
    assert!(matches!(
        parse_expr(parse_ts("7u16"), call_site).unwrap().kind,
        ExprKind::Int(7, Some(IntTy { bits: 16, signed: false, pointer_sized: false }))
    ));
    assert!(matches!(
        parse_expr(parse_ts("b'A'"), call_site).unwrap().kind,
        ExprKind::Int(65, Some(IntTy::U8))
    ));
    assert!(matches!(parse_expr(parse_ts("true"), call_site).unwrap().kind, ExprKind::Bool(true)));
    assert!(matches!(
        parse_expr(parse_ts("false"), call_site).unwrap().kind,
        ExprKind::Bool(false)
    ));
    assert!(matches!(parse_expr(parse_ts("()"), call_site).unwrap().kind, ExprKind::Unit));

    // Precedence: `*` binds tighter than `+`; parentheses override it.
    let add_mul = parse_expr(parse_ts("a + b * c"), call_site).unwrap();
    let (op_top, lhs_a, rhs_mul) = as_bin(&add_mul);
    assert_eq!(op_top, BinOp::Add);
    assert_eq!(as_ident(lhs_a), "a");
    let (op_mul, lhs_b, rhs_c) = as_bin(rhs_mul);
    assert_eq!((op_mul, as_ident(lhs_b), as_ident(rhs_c)), (BinOp::Mul, "b", "c"));

    let paren_mul = parse_expr(parse_ts("(a + b) * c"), call_site).unwrap();
    let (op_outer, lhs_paren, rhs_c2) = as_bin(&paren_mul);
    assert_eq!((op_outer, as_ident(rhs_c2)), (BinOp::Mul, "c"));
    let ExprKind::Paren(inner) = &lhs_paren.kind else { panic!("expected Paren") };
    let (op_inner, inner_a, inner_b) = as_bin(inner);
    assert_eq!((op_inner, as_ident(inner_a), as_ident(inner_b)), (BinOp::Add, "a", "b"));

    // Associativity: `-` is left-associative, `==>` is right-associative.
    let sub_chain = parse_expr(parse_ts("a - b - c"), call_site).unwrap();
    let (sub_outer, sub_lhs, sub_c) = as_bin(&sub_chain);
    assert_eq!((sub_outer, as_ident(sub_c)), (BinOp::Sub, "c"));
    let (sub_inner, sub_a, sub_b) = as_bin(sub_lhs);
    assert_eq!((sub_inner, as_ident(sub_a), as_ident(sub_b)), (BinOp::Sub, "a", "b"));

    let imp_chain = parse_expr(parse_ts("a ==> b ==> c"), call_site).unwrap();
    let (imp_outer, imp_a, imp_rhs) = as_bin(&imp_chain);
    assert_eq!((imp_outer, as_ident(imp_a)), (BinOp::Implies, "a"));
    let (imp_inner, imp_b, imp_c) = as_bin(imp_rhs);
    assert_eq!((imp_inner, as_ident(imp_b), as_ident(imp_c)), (BinOp::Implies, "b", "c"));

    // Unary ops, comparisons, `&&`, and `||` preserve Rust precedence.
    let logic = parse_expr(parse_ts("!flag && x < y || ready"), call_site).unwrap();
    let (op_or, lhs_and, rhs_ready) = as_bin(&logic);
    assert_eq!((op_or, as_ident(rhs_ready)), (BinOp::Or, "ready"));
    let (op_and, lhs_not, rhs_cmp) = as_bin(lhs_and);
    assert_eq!(op_and, BinOp::And);
    assert!(
        matches!(&lhs_not.kind, ExprKind::Unary(UnOp::Not, inner) if as_ident(inner) == "flag")
    );
    let (op_lt, cmp_x, cmp_y) = as_bin(rhs_cmp);
    assert_eq!((op_lt, as_ident(cmp_x), as_ident(cmp_y)), (BinOp::Lt, "x", "y"));

    let neg = parse_expr(parse_ts("-x + 1"), call_site).unwrap();
    let (op_plus, neg_x, one) = as_bin(&neg);
    assert_eq!(op_plus, BinOp::Add);
    assert!(matches!(&neg_x.kind, ExprKind::Unary(UnOp::Neg, inner) if as_ident(inner) == "x"));
    assert!(matches!(one.kind, ExprKind::Int(1, None)));

    for bad_lit in ["\"hello\"", "1.5", "'z'"] {
        expect_diag(
            parse_expr(parse_ts(bad_lit), call_site).unwrap_err(),
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            "only integer, byte, and boolean literals",
        );
    }
    expect_diag(
        parse_expr(parse_ts("a < b < c"), call_site).unwrap_err(),
        "E_ANNEAL_CHAINED_COMPARISON",
        "comparison operators cannot be chained",
    );
}

#[test]
fn parse_clauses_and_check_clause_syntax_edges() {
    let call_site = Span::call_site();
    assert!(parse_clauses(parse_ts(""), call_site).unwrap().is_empty());
    assert_eq!(parse_clauses(parse_ts("total,"), call_site).unwrap().len(), 1);

    let all_src = "requires(x > 0), safety_requires(y != 0), ensures(|ret| ret == x), \
        ensures(|_| true), ensures(|| false), total, terminates, no_panic, no_unwind, \
        may_diverge, may_unwind, may_panic, max_steps = 100, target = \"crate::foo\", \
        claim = \"my_claim\", instantiate = [[\"u8\", \"bool\"], [\"i32\"]]";
    let clauses = parse_clauses(parse_ts(all_src), call_site).unwrap();
    check_clause_syntax(parse_ts(all_src), call_site).unwrap();
    assert_eq!(clauses.len(), 16);
    assert!(matches!(&clauses[0].clause, Clause::Requires(_)));
    assert!(matches!(&clauses[1].clause, Clause::SafetyRequires(_)));
    assert!(matches!(&clauses[2].clause, Clause::Ensures { binder: Some(b), .. } if b == "ret"));
    assert!(matches!(&clauses[3].clause, Clause::Ensures { binder: None, .. }));
    assert!(matches!(&clauses[4].clause, Clause::Ensures { binder: None, .. }));
    let expected_effects = [
        Effect::Total,
        Effect::Terminates,
        Effect::NoPanic,
        Effect::NoUnwind,
        Effect::MayDiverge,
        Effect::MayUnwind,
        Effect::MayPanic,
    ];
    for (idx, eff) in expected_effects.iter().enumerate() {
        assert!(matches!(&clauses[5 + idx].clause, Clause::Effect(e) if e == eff));
    }
    assert!(matches!(&clauses[12].clause, Clause::MaxSteps(_)));
    assert!(matches!(&clauses[13].clause, Clause::Target(p) if p == "crate::foo"));
    assert!(matches!(&clauses[14].clause, Clause::Claim(id) if id == "my_claim"));
    assert!(matches!(
        &clauses[15].clause,
        Clause::Instantiate(list) if list == &vec![vec!["u8", "bool"], vec!["i32"]]
    ));

    let bad_clauses = [
        (", total", "E_ANNEAL_SPEC_SYNTAX", "expected a clause name"),
        ("123", "E_ANNEAL_SPEC_SYNTAX", "expected a clause name"),
        ("bogus(1)", "E_ANNEAL_UNKNOWN_CLAUSE", "unknown specification clause"),
        ("no_abort", "E_ANNEAL_UNSUPPORTED_CLAUSE", "not supported"),
        ("decreases(n)", "E_ANNEAL_UNSUPPORTED_CLAUSE", "not supported"),
        ("ensures(|1| true)", "E_ANNEAL_SPEC_SYNTAX", "unexpected `|`"),
        ("ensures(|ret|)", "E_ANNEAL_SPEC_SYNTAX", "expected an expression"),
        ("total extra", "E_ANNEAL_SPEC_SYNTAX", "malformed `total` clause"),
        ("requires(true) junk", "E_ANNEAL_SPEC_SYNTAX", "malformed `requires` clause"),
        ("max_steps =", "E_ANNEAL_SPEC_SYNTAX", "expected an expression"),
    ];
    for (src, code, needle) in bad_clauses {
        expect_diag(parse_clauses(parse_ts(src), call_site).unwrap_err(), code, needle);
        expect_diag(check_clause_syntax(parse_ts(src), call_site).unwrap_err(), code, needle);
    }
}

#[test]
fn claim_ident_mangle_slug_check_helpers_and_module_path_edges() {
    assert!(is_claim_ident("a"));
    assert!(is_claim_ident("a_1"));
    assert!(is_claim_ident(&"a".repeat(64)));
    assert!(!is_claim_ident(""));
    assert!(!is_claim_ident(&"a".repeat(65)));
    assert!(!is_claim_ident("_x"));
    assert!(!is_claim_ident("1x"));
    assert!(!is_claim_ident("a-b"));
    assert!(!is_claim_ident("a\u{00e9}"));
    for reserved in ["Trusted", "trusted", "TRUSTED", "theorem", "ThEoReM", "sliceOrPanic"] {
        assert!(!is_claim_ident(reserved), "{reserved}");
    }

    assert_eq!(mangle_slug("crate::foo::bar"), "crate__foo__bar");
    assert_eq!(mangle_slug("<T as Tr>::f"), "impl_Tr_for_T__f");
    assert_eq!(mangle_slug("()"), "unit");
    assert_eq!(mangle_slug("<() as Tr>::f"), "impl_Tr_for_unit__f");
    assert_eq!(mangle_slug("foo-bar.baz"), "foo_bar_baz");
    assert_eq!(mangle_slug("123foo"), "c_123foo");
    assert_eq!(mangle_slug("_priv"), "c__priv");
    assert_eq!(mangle_slug("a\u{00e9}b"), "a_b");
    assert_eq!(mangle_slug("\u{00e9}x"), "c__x");

    assert_eq!(lean_ident("match"), "\u{00ab}match\u{00bb}");
    assert_eq!(lean_ident("x"), "\u{00ab}x\u{00bb}");
    assert_eq!(helper_lean_name("Spec", "add"), "Spec.pure_add");
    for bad_param in ["_root_", "x__anneal", "Int", "Nat", "Trusted", "Spec", "Specs", "Min", "Max"]
    {
        assert!(reserved_param_name(bad_param), "{bad_param}");
    }
    for ok_param in ["x", "TrustedHelper", "spec", "root"] {
        assert!(!reserved_param_name(ok_param), "{ok_param}");
    }
    assert_eq!(INT, "Int");
    assert_eq!(VAL, "Trusted.MirSemantics.Val");
    assert_eq!(SPEC_NAMESPACE, "Spec");
    assert_eq!(SPECS_ROOT, "Specs");
    const { assert!(DEFAULT_TERMINATES && DEFAULT_NO_UNWIND) };

    assert!(module_path("lib.rs").is_empty());
    assert!(module_path("main.rs").is_empty());
    assert!(module_path("mod.rs").is_empty());
    assert_eq!(module_path("a.rs"), ["a"]);
    assert_eq!(module_path("a/b.rs"), ["a", "b"]);
    assert_eq!(module_path("a/b/mod.rs"), ["a", "b"]);
    assert_eq!(module_path("/a//b.rs"), ["a", "b"]);
    assert_eq!(module_path("a/lib.rs"), ["a", "lib"]);
}
