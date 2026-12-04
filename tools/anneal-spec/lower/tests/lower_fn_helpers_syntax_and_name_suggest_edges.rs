// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `ast` predicates, `check` helpers, `calls_in`,
//! name-suggestion cutoffs, `mentions`, and `external_spec!` attr guards.

use std::collections::BTreeMap;

use anneal_spec_lower::{
    ast::{
        mangle_slug, Arm, BinOp, Clause, Effect, Expr, ExprKind, IntConst, IntTy, LetBinding,
        Param, Pat, PatKind, PureFn, SpannedClause, SpecFn, Ty, UnOp,
    },
    check::{
        calls_in, lean_ident, lower_fn, lower_helper, HelperSig, Uses, DEFAULT_NO_UNWIND,
        DEFAULT_TERMINATES,
    },
    lower, Source,
};
use proc_macro2::Span;

const U8: IntTy = IntTy::U8;
const I8: IntTy = IntTy { bits: 8, signed: true, pointer_sized: false };
const U16: IntTy = IntTy { bits: 16, signed: false, pointer_sized: false };
const I16: IntTy = IntTy { bits: 16, signed: true, pointer_sized: false };
const U64: IntTy = IntTy { bits: 64, signed: false, pointer_sized: false };
const USIZE: IntTy = IntTy { bits: 64, signed: false, pointer_sized: true };
const U128: IntTy = IntTy { bits: 128, signed: false, pointer_sized: false };

fn param(name: &str, ty: Ty) -> Param {
    Param { name: name.into(), ty, span: Span::call_site() }
}

fn expr(kind: ExprKind) -> Expr {
    Expr { kind, span: Span::call_site() }
}

fn boxed(kind: ExprKind) -> Box<Expr> {
    Box::new(expr(kind))
}

fn call_expr(name: &str) -> Expr {
    expr(ExprKind::Call(name.into(), Vec::new()))
}

fn wild_arm(guard_call: &str, body_call: &str) -> Arm {
    Arm {
        at: None,
        pats: vec![Pat { kind: PatKind::Wild, span: Span::call_site() }],
        guard: Some(call_expr(guard_call)),
        body: call_expr(body_call),
        span: Span::call_site(),
    }
}

type LowerDiag = (&'static str, String, Option<String>);

fn lower_ext(body: &str) -> Result<String, Vec<LowerDiag>> {
    let src = Source {
        label: "edge.rs".into(),
        text: format!("external_spec! {{\n{body}\n}}\n"),
        module: Vec::new(),
    };
    lower(&[src]).map(|l| l.spec_lean).map_err(|errs| {
        errs.into_iter().map(|e| (e.diag.code, e.diag.message, e.diag.help)).collect()
    })
}

fn assert_ext_err(body: &str, code: &str, needle: &str) {
    let errs = lower_ext(body).expect_err("expected lowering failure");
    assert!(
        errs.iter().any(|(c, m, _)| *c == code && m.contains(needle)),
        "missing ({code}, {needle:?}) in {errs:?}"
    );
}

fn spec_fn_stub(params: Vec<Param>, ret: Ty, is_unsafe: bool, clauses: Vec<Clause>) -> SpecFn {
    let span = Span::call_site();
    SpecFn {
        path: "demo".into(),
        params,
        ret,
        is_unsafe,
        clauses: clauses.into_iter().map(|clause| SpannedClause { clause, span }).collect(),
        vacuous_ok: None,
        claim: None,
        external: true,
        doc_items: Vec::new(),
        sig_span: span,
        attr_span: span,
        file: 0,
    }
}

fn assert_fn_diag(f: &SpecFn, code: &str, needle: &str) {
    let diags = lower_fn(f, &BTreeMap::new(), &Uses::default()).err().expect("lower_fn err");
    assert!(
        diags.iter().any(|d| d.code == code && d.message.contains(needle)),
        "missing ({code}, {needle:?}) in {diags:?}"
    );
}

#[test]
fn ast_predicates_int_consts_and_mangle_slug_edges() {
    assert!(U8.fits_in(I16) && U8.fits_in(U16) && U64.fits_in(USIZE));
    assert!(!U8.fits_in(I8) && !I8.fits_in(U16) && !U128.fits_in(USIZE));

    assert!(Ty::Int(U8).is_integer() && Ty::Math.is_integer());
    assert!(!Ty::Bool.is_integer() && !Ty::Unit.is_integer() && !Ty::Never.is_integer());

    let cmp_ops = [BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge];
    let arith_ops = [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div, BinOp::Rem];
    assert!(cmp_ops.iter().all(|op| op.is_comparison() && !op.is_arith()));
    assert!(arith_ops.iter().all(|op| op.is_arith() && !op.is_comparison()));
    for op in [BinOp::Iff, BinOp::Implies, BinOp::Or, BinOp::And, BinOp::BitOr] {
        assert!(!op.is_comparison() && !op.is_arith());
    }
    for op in [BinOp::BitXor, BinOp::BitAnd, BinOp::Shl, BinOp::Shr] {
        assert!(!op.is_comparison() && !op.is_arith());
    }

    for (ic, name) in [(IntConst::Min, "MIN"), (IntConst::Max, "MAX"), (IntConst::Bits, "BITS")] {
        assert_eq!((ic.rust_name(), IntConst::from_rust_name(name)), (name, Some(ic)));
    }
    assert_eq!(IntConst::from_rust_name("OTHER"), None);

    assert_eq!(mangle_slug("()"), "unit");
    assert_eq!(mangle_slug("0x"), "c_0x");
    assert_eq!(mangle_slug("<u8 as foo::Bar>::baz"), "impl_foo__Bar_for_u8__baz");
    assert_eq!(mangle_slug("<() as Tr>::f"), "impl_Tr_for_unit__f");
    assert_eq!(lean_ident("type"), "\u{00AB}type\u{00BB}");
}

#[test]
fn lower_fn_effects_safety_uses_never_and_const_int_lit() {
    assert!(std::hint::black_box(DEFAULT_TERMINATES) && std::hint::black_box(DEFAULT_NO_UNWIND));

    let helpers = BTreeMap::<String, HelperSig>::new();
    let runtime = Uses::default();
    let plain_fn = spec_fn_stub(vec![], Ty::Unit, false, vec![]);
    let plain_low = lower_fn(&plain_fn, &helpers, &runtime).expect("plain fn lowers");
    assert!(plain_low.terminates && plain_low.no_unwind);

    let total_fn = spec_fn_stub(
        vec![param("x", Ty::Int(U8))],
        Ty::Int(U8),
        true,
        vec![
            Clause::Effect(Effect::Total),
            Clause::SafetyRequires(expr(ExprKind::Binary(
                BinOp::Gt,
                boxed(ExprKind::Ident("x".into())),
                boxed(ExprKind::Int(0, Some(U8))),
            ))),
            Clause::Requires(expr(ExprKind::Bool(true))),
        ],
    );
    let lowered = lower_fn(&total_fn, &helpers, &runtime).expect("total unsafe fn lowers");
    assert!(
        lowered.terminates && lowered.no_unwind && lowered.uses_safety_q && !lowered.uses_pre_q
    );

    // Conflicting effects, safe safety_requires, and never-return errors.
    let t_bool = expr(ExprKind::Bool(true));
    let chk_fn = |ret, clauses, code, needle| {
        assert_fn_diag(&spec_fn_stub(vec![], ret, false, clauses), code, needle);
    };
    chk_fn(
        Ty::Unit,
        vec![Clause::SafetyRequires(t_bool.clone())],
        "E_ANNEAL_SAFETY_REQUIRES_ON_SAFE_FN",
        "cannot excuse",
    );
    chk_fn(
        Ty::Unit,
        vec![Clause::Effect(Effect::Total), Clause::Effect(Effect::MayDiverge)],
        "E_ANNEAL_CONFLICTING_EFFECTS",
        "`total`",
    );
    chk_fn(
        Ty::Unit,
        vec![Clause::Effect(Effect::NoPanic), Clause::Effect(Effect::MayPanic)],
        "E_ANNEAL_CONFLICTING_EFFECTS",
        "`no_panic`",
    );
    chk_fn(
        Ty::Never,
        vec![
            Clause::Effect(Effect::MayPanic),
            Clause::Ensures { binder: Some("r".into()), body: t_bool },
        ],
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "return value",
    );

    // `safety_requires` facts must not discharge guards in `requires`.
    assert_ext_err(
        "#[spec(safety_requires(x != 0), requires(math(10 / x) > 0))] unsafe fn f(x: u8) -> u8;",
        "E_ANNEAL_UNGUARDED_SPEC_DIV",
        "divisor",
    );

    // `max_steps` runtime helper flags propagate independently of `requires`.
    let steps_fn = spec_fn_stub(
        vec![param("x", Ty::Int(USIZE)), param("y", Ty::Int(U8)), param("b", Ty::Bool)],
        Ty::Unit,
        false,
        vec![Clause::MaxSteps(expr(ExprKind::If(
            boxed(ExprKind::Binary(
                BinOp::And,
                boxed(ExprKind::Ident("b".into())),
                boxed(ExprKind::Binary(
                    BinOp::Eq,
                    boxed(ExprKind::Ident("y".into())),
                    boxed(ExprKind::Int(0, Some(U8))),
                )),
            )),
            boxed(ExprKind::Binary(
                BinOp::Add,
                boxed(ExprKind::Ident("x".into())),
                boxed(ExprKind::Int(1, Some(USIZE))),
            )),
            boxed(ExprKind::Int(0, Some(USIZE))),
        )))],
    );
    let steps_uses = Uses::default();
    let steps_low = lower_fn(&steps_fn, &helpers, &steps_uses).expect("max_steps lowers");
    assert!(steps_low.uses_max_steps_q);
    assert!(steps_uses.val_int.get() && steps_uses.val_nat.get());
    assert!(steps_uses.val_bool.get() && steps_uses.arg.get());

    // `const_int_lit`: in-range cast/neg prove nonzero; wrapping cast fails.
    let lean = lower_ext(
        "#[spec(
            requires(math(10 / (2u16 as u8)) > 0 && math(10 / (-2i16)) == -5),
            ensures(|_| (match x > 0 { v => v }) && (match y { k => k > 0 })),
            max_steps = match n { m => m + 1usize }
        )]
        fn f(x: u8, y: u8, n: usize) -> u8;",
    )
    .expect("const_int_lit and match binder prefixes should lower");
    assert!(lean.contains("let \u{00AB}match\u{00BB} : Prop :="));
    assert!(lean.contains("let \u{00AB}match\u{00BB} : Int :="));
    assert!(lean.contains("let \u{00AB}match\u{00BB} : Nat :="));
    assert_ext_err(
        "#[spec(requires(math(10 / (256u16 as u8)) > 0))] fn f() -> u8;",
        "E_ANNEAL_UNGUARDED_SPEC_DIV",
        "divisor",
    );
}

#[test]
fn lower_helper_suggest_distance_mentions_and_calls_in() {
    let helpers = BTreeMap::<String, HelperSig>::new();
    let runtime = Uses::default();
    let pure_err = |name: &str, params: Vec<Param>, ret: Ty, kind: ExprKind| {
        let pure = PureFn {
            name: name.into(),
            params,
            ret,
            body: expr(kind),
            span: Span::call_site(),
            file: 0,
        };
        lower_helper(&pure, &helpers, &runtime).unwrap_err().code
    };
    let bad_ret_code = pure_err(
        "bad_ret",
        vec![param("x", Ty::Int(U8))],
        Ty::Int(U16),
        ExprKind::Ident("x".into()),
    );
    assert_eq!(bad_ret_code, "E_ANNEAL_SPEC_TYPE_MISMATCH");
    let bad_lit_code = pure_err("bad_lit", Vec::new(), Ty::Int(U8), ExprKind::Int(256, None));
    assert_eq!(bad_lit_code, "E_ANNEAL_SPEC_LITERAL_RANGE");

    // Edit-distance suggestion cutoff: distance 2 suggests, distance 3 omits.
    let dist2 = lower_ext("#[spec(requires(vluee > 0))] fn f(value: u8);").unwrap_err();
    assert_eq!(dist2[0].0, "E_ANNEAL_SPEC_UNKNOWN_IDENT");
    assert!(dist2[0].2.as_deref().is_some_and(|h| h.contains("`value`")));
    let dist3 = lower_ext("#[spec(requires(vxyze > 0))] fn f(value: u8);").unwrap_err();
    assert_eq!(dist3[0].0, "E_ANNEAL_SPEC_UNKNOWN_IDENT");
    assert!(dist3[0].2.is_none());

    // `mentions`: final wild match does not emit scrutinee; non-final Int does.
    assert_ext_err(
        "#[spec(requires({ let k = 1u8; match k { _ => true } }))] fn f();",
        "E_ANNEAL_UNUSED_LET",
        "never used",
    );
    lower_ext(
        "#[spec(
            requires({ let a = 1u8; match a { 0 => true, _ => false } }),
            requires({ let b = 1u8; (b as u16) == 1u16 }),
            requires({ let c = 1u8; math(c + 1) > 0 }),
            requires({ let d = true; !d }),
            requires({ let e = true; if e { true } else { false } }),
            requires({ let g = 1u8; let h = g; h == 1u8 }),
            requires({ let j = true; matches!(1u8, 1u8 if j) })
        )]
        fn f();",
    )
    .expect("mentions across Unary/Cast/Math/If/Let/Match/Matches");

    // `mentions` sees through `ExprKind::Old`, returning old-error.
    let old_fn = spec_fn_stub(
        vec![],
        Ty::Unit,
        false,
        vec![Clause::Ensures {
            binder: None,
            body: expr(ExprKind::Let(
                Box::new(LetBinding {
                    name: "k".into(),
                    ty: Some(Ty::Int(U8)),
                    init: expr(ExprKind::Int(1, Some(U8))),
                    name_span: Span::call_site(),
                }),
                boxed(ExprKind::Binary(
                    BinOp::Eq,
                    boxed(ExprKind::Old(boxed(ExprKind::Ident("k".into())))),
                    boxed(ExprKind::Int(1, Some(U8))),
                )),
            )),
        }],
    );
    assert_fn_diag(&old_fn, "E_ANNEAL_UNSUPPORTED_OLD", "not supported");

    // `calls_in` visits all nested `ExprKind`s including `Match` guards.
    let bin = |l: ExprKind, r: ExprKind| ExprKind::Binary(BinOp::And, boxed(l), boxed(r));
    let let_bind = LetBinding {
        name: "x".into(),
        ty: None,
        init: expr(ExprKind::Math(Box::new(call_expr("math_c")))),
        name_span: Span::call_site(),
    };
    let let_body = bin(
        ExprKind::Match(
            boxed(ExprKind::Old(Box::new(call_expr("m_scrut")))),
            vec![wild_arm("m_guard", "m_body")],
        ),
        ExprKind::Matches(
            boxed(ExprKind::Paren(Box::new(call_expr("ms_scrut")))),
            vec![wild_arm("ms_guard", "ms_body")],
        ),
    );
    let tree = expr(ExprKind::If(
        boxed(ExprKind::Unary(UnOp::Not, Box::new(call_expr("un")))),
        boxed(bin(
            ExprKind::Cast(Box::new(call_expr("cst")), U16),
            ExprKind::Method("m".into(), Box::new(call_expr("recv")), vec![call_expr("arg")]),
        )),
        boxed(ExprKind::Let(Box::new(let_bind), boxed(let_body))),
    ));
    let mut called = Vec::new();
    calls_in(&tree, &mut called);
    calls_in(&expr(ExprKind::Unit), &mut called);
    let expected = [
        "un", "cst", "recv", "arg", "math_c", "m_scrut", "m_guard", "m_body", "ms_scrut",
        "ms_guard", "ms_body",
    ];
    assert_eq!(called, expected);
}

#[test]
fn parse_errors_ambiguous_negation_and_external_spec_attr_guards() {
    for expr_src in ["!a != b", "!a == b"] {
        let src = format!("#[spec(ensures({expr_src}))] fn f(a: bool, b: bool);");
        assert_ext_err(&src, "E_ANNEAL_AMBIGUOUS_NEGATION", "negates only `a`");
    }
    let dup = "#[assume_stub(reason = \"a\")] #[assume_stub(reason = \"b\")] fn f();";
    assert_ext_err(dup, "E_ANNEAL_DUPLICATE_CLAUSE", "at most one");
    assert_ext_err(
        "#[assume_stub(reason = \"ok\")] fn f();",
        "E_ANNEAL_ASSUME_STUB_REASON",
        "inside",
    );
    assert_ext_err("#[pure] fn h() -> u8;", "E_ANNEAL_SPEC_SYNTAX", "needs a body");
    assert_ext_err("#[spec(ensures(true))] fn f() {}", "E_ANNEAL_SPEC_SYNTAX", "take no body");
}
