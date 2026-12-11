// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `Options::validate`, `emit` escaping/layout/span maps,
//! never-return checking, integer unary ops, symmetric nonzero facts,
//! `max_steps` `Nat` locals, and `lower_helper` binder rules.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use anneal_spec_lower::{
    ast::{IntTy, Param, PureFn, Ty},
    check::{lower_helper, Uses},
    lower, lower_with, parse, CapturedBodySummary, CapturedProgramSummary, CapturedSignature,
    Format, Lowered, Options, Scope, Source,
};
use proc_macro2::Span;
use serde_json::Value;

fn src(label: &str, text: &str) -> Source {
    Source { label: label.into(), text: text.into(), module: Vec::new() }
}

fn wrap_spec(attr: &str, sig: &str) -> String {
    format!("external_spec! {{ #[spec({attr})] {sig}; }}")
}

fn lower_bare(text: &str) -> Result<Lowered, Vec<(String, String)>> {
    let sources = [src("spec.rs", text)];
    lower(&sources).map_err(|errs| {
        errs.iter().map(|e| (e.diag.code.to_string(), e.render(&sources))).collect()
    })
}

fn expect_ok(text: &str) -> Lowered {
    lower_bare(text).unwrap_or_else(|e| panic!("unexpected lowering failure: {e:?}"))
}

fn expect_err(text: &str, code: &str, sub: &str) {
    let errs = match lower_bare(text) {
        Ok(l) => panic!("expected {code}/{sub:?}, got success:\n{}", l.spec_lean),
        Err(errs) => errs,
    };
    assert!(
        errs.iter().any(|(c, msg)| c == code && msg.contains(sub)),
        "expected {code}/{sub:?}, got {errs:?}"
    );
}

fn make_cap(scope: Scope, ver: u32, id: &str, external: bool) -> CapturedProgramSummary {
    let sig = CapturedSignature { params_lean: Vec::new(), ret_lean: ".unit".into() };
    let body = CapturedBodySummary {
        identity: id.into(),
        is_unsafe: false,
        is_external: external,
        signature: Ok(sig),
        has_raw_ptr_local: false,
    };
    CapturedProgramSummary { scope, mir_profile_version: ver, bodies: vec![body] }
}

fn make_helper(name: &str, params: Vec<Param>, ret: Ty, expr: &str) -> PureFn {
    let body = parse::parse_expr(expr.parse().unwrap(), Span::call_site()).unwrap();
    PureFn { name: name.into(), params, ret, body, span: Span::call_site(), file: 0 }
}

fn must_lower(srcs: &[Source], opts: &Options) -> Lowered {
    lower_with(srcs, opts).unwrap_or_else(|e| panic!("{}", e[0].render(srcs)))
}

fn param(name: &str, ty: Ty) -> Param {
    Param { name: name.into(), ty, span: Span::call_site() }
}

#[test]
fn options_validation_v2_module_outputs_and_duplicate_targets() {
    let srcs = [src("spec.rs", &wrap_spec("ensures(|ret| ret == 1u8)", "fn f() -> u8"))];
    assert_eq!(Options::default().validate().as_deref(), Ok("Spec"));

    let v1_out = must_lower(&srcs, &Options::default());
    let v1_paths: Vec<&str> = v1_out.outputs().iter().map(|(p, _)| *p).collect();
    assert_eq!(v1_paths, ["Spec.lean", "spec_span_map.json", "spec-surface.golden.json"]);
    assert!(!v1_out.spec_lean.contains("module\n"));
    assert!(v1_out.spec_lean.contains("prelude\nimport Trusted.MirSemantics\n"));
    assert!(!v1_out.span_map.is_empty());

    let bad_v1 = Options { crate_slug: Some("c".into()), ..Options::default() };
    assert!(bad_v1.validate().unwrap_err().contains("--crate-slug"));
    let err_v1 = lower_with(&srcs, &bad_v1).err().unwrap();
    assert_eq!(err_v1[0].diag.code, "E_ANNEAL_INVALID_OPTIONS");

    let missing_slug =
        Options { format: Format::V2Module, claim: Some("f".into()), ..Options::default() };
    assert!(missing_slug.validate().unwrap_err().contains("--format v2-module"));
    let missing_claim =
        Options { format: Format::V2Module, crate_slug: Some("c".into()), ..Options::default() };
    assert!(missing_claim.validate().unwrap_err().contains("--format v2-module"));

    let bad_slug = Options {
        format: Format::V2Module,
        crate_slug: Some("1bad".into()),
        claim: Some("f".into()),
        ..Options::default()
    };
    assert!(bad_slug.validate().unwrap_err().contains("not a valid crate slug"));

    let v2 = Options {
        format: Format::V2Module,
        crate_slug: Some("my_crate".into()),
        claim: Some("f".into()),
        ..Options::default()
    };
    assert_eq!(v2.validate().as_deref(), Ok("Specs.\u{00ab}my_crate\u{00bb}.\u{00ab}f\u{00bb}"));
    let v2_out = must_lower(&srcs, &v2);
    let v2_paths: Vec<&str> = v2_out.outputs().iter().map(|(p, _)| *p).collect();
    assert_eq!(v2_paths, ["Specs/my_crate/f.lean", "spec-surface.golden.json"]);
    assert!(v2_out.span_map.is_empty());
    assert!(v2_out.spec_lean.contains("module\nprelude\npublic import Trusted.MirSemantics\n"));
    assert!(v2_out
        .spec_lean
        .contains("namespace Specs.\u{00ab}my_crate\u{00bb}.\u{00ab}f\u{00bb}"));

    let bad_ver =
        Options { capture: Some(make_cap(Scope::Unit, 3, "g", false)), ..Options::default() };
    assert!(bad_ver.validate().unwrap_err().contains("mir_profile_version"));
    let bad_scope =
        Options { capture: Some(make_cap(Scope::Crate, 2, "g", false)), ..Options::default() };
    assert!(bad_scope.validate().unwrap_err().contains("conflicts with capture"));

    let dup = [src("a.rs", &srcs[0].text), src("b.rs", &srcs[0].text)];
    let dup_err = lower(&dup).err().unwrap();
    assert_eq!(dup_err[0].diag.code, "E_ANNEAL_DUPLICATE_TARGET");
    assert!(dup_err[0].diag.message.contains("is specified more than once"));
}

#[test]
fn emit_lean_string_escaping_doc_defusal_and_unicode_span_map() {
    let stub_id = "rust-path-v1::s_\"q\\/-open-/close";
    let cap = make_cap(Scope::Unit, 2, stub_id, true);
    let opts = Options { capture: Some(cap), ..Options::default() };
    let sig = "fn f(a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64, a6: u64, a7: u64) -> u64";
    let srcs = [src("sub/m.rs", &wrap_spec("ensures(|ret| ret == a0)", sig))];
    let out = must_lower(&srcs, &opts);

    // Verify `lean_string` escaping (`"`, `\`, `\n`) and `doc_text` defusal.
    assert!(out.spec_lean.contains("\"rust-path-v1::s_\\\"q\\\\/-open-/close\""));
    assert!(out.spec_lean.contains("Assumed external stub `s_\"q\\/ -open- /close`"));
    assert!(out.spec_lean.contains("assumed stub `s_\"q\\/ -open- /close`."));
    let nl_cap = make_cap(Scope::Unit, 2, "rust-path-v1::n\\l\nz", true);
    let nl_opts = Options { capture: Some(nl_cap), ..Options::default() };
    assert!(must_lower(&srcs, &nl_opts).spec_lean.contains("\"rust-path-v1::n\\\\l\\nz\""));

    // Verify `doc_comment` keeps code spans unbroken and closes `-/` inline.
    assert!(out.spec_lean.contains(&format!("/--\n`{sig}` -/\n")));
    let mut in_doc = false;
    for line in out.spec_lean.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("/--") {
            in_doc = true;
        }
        if in_doc {
            assert_ne!(trimmed, "-/", "closing `-/` landed alone in:\n{}", out.spec_lean);
            assert_eq!(trimmed.matches('`').count() % 2, 0, "split code span in `{trimmed}`");
            if trimmed.ends_with("-/") {
                in_doc = false;
            }
        }
    }
    assert!(!in_doc);

    // Verify 1-based Unicode scalar column offsets in `spec_span_map.json`.
    let spec_src = src(
        "u.rs",
        "/* \u{00e9}\u{00e9} */ external_spec! { #[spec(ensures(|r| r == 0u8))] fn g() -> u8; }",
    );
    let u_out = must_lower(&[spec_src], &Options::default());
    let map_val: Value = serde_json::from_str(&u_out.span_map).unwrap();
    let entries = map_val["entries"].as_array().unwrap();
    let fn_ent = entries.iter().find(|v| v["lean_decl"] == "Spec.fn0_id").unwrap();
    assert_eq!(fn_ent["rust"]["file"], "u.rs");
    assert_eq!(fn_ent["rust"]["lo_line"], 1);
    assert_eq!(fn_ent["rust"]["lo_col"], 58);
    assert_eq!(fn_ent["rust"]["hi_col"], 70);
    assert_eq!(fn_ent["rust"]["start_byte"], 59);

    // Safe unannotated callee under `Scope::Crate` also defuses `/-` & `-/`.
    let callee_cap = make_cap(Scope::Crate, 2, "rust-path-v1::c_/-x-/", false);
    let c_opts = Options { scope: Scope::Crate, capture: Some(callee_cap), ..Options::default() };
    let c_out = must_lower(&srcs, &c_opts);
    assert!(c_out.spec_lean.contains("c_/ -x- /"));
    assert!(c_out.spec_lean.lines().filter(|l| l.starts_with("/--")).all(|l| !l.contains("/-x-/")));
}

#[test]
fn never_return_int_not_untyped_neg_and_nat_local_edges() {
    let never_sig = "fn abort_now(x: u8) -> !";
    expect_err(
        &wrap_spec("ensures(|_| ret == 0u8)", never_sig),
        "E_ANNEAL_SPEC_UNKNOWN_IDENT",
        "never return normally and have no return value",
    );
    expect_err(
        &wrap_spec("ensures(|r| r == 0u8)", never_sig),
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "`-> !` functions never return normally",
    );

    // Unary `!` on signed i8 vs unsigned u8, plus ambiguous `math(!x)` / `!1`.
    let not_out = expect_ok(&wrap_spec(
        "ensures(|ret| ((!a) == -1i8) && ((!b) == 255u8) && ret)",
        "fn bit_not(a: i8, b: u8) -> bool",
    ));
    assert!(not_out.spec_lean.contains("(Int.neg (specInt (specArg _q__anneal 0)) - 1)"));
    assert!(not_out.spec_lean.contains("((255 : Int) - (specInt (specArg _q__anneal 1)))"));
    expect_err(
        &wrap_spec("ensures(|ret| math(!a) == 0 && ret)", "fn m_not(a: u8) -> bool"),
        "E_ANNEAL_SPEC_TYPE_MISMATCH",
        "width",
    );
    expect_err(
        &wrap_spec("ensures(|ret| (!1) == 0u8 && ret)", "fn u_not() -> bool"),
        "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
        "operand of `!`",
    );

    // Unary `-` on `UntypedIf`, `math(x)`, and rejected `bool`.
    expect_ok(&wrap_spec(
        "ensures(|ret| ret == -(if c { 1 } else { 2 }))",
        "fn neg_if(c: bool) -> i8",
    ));
    let neg_math =
        expect_ok(&wrap_spec("ensures(|ret| ret == -math(a))", "fn n_m(a: i8) -> isize"));
    assert!(neg_math.spec_lean.contains("(Int.neg (specInt (specArg _q__anneal 0)))"));
    expect_err(
        &wrap_spec("ensures(|ret| ret == -(if c { 129 } else { 0 }))", "fn neg_ovf(c: bool) -> i8"),
        "E_ANNEAL_SPEC_LITERAL_RANGE",
        "-129",
    );
    expect_err(
        &wrap_spec("ensures(|ret| (-c) == 0 && ret)", "fn neg_bool(c: bool) -> bool"),
        "E_ANNEAL_SPEC_TYPE_MISMATCH",
        "`-` expects an integer, found `bool`",
    );

    // Non-constant `LocalKind::Nat` in `max_steps` propagates `(Int.ofNat n)`.
    let nat_out = expect_ok(&wrap_spec(
        "requires(0 < math(x)), max_steps = { let n = x; if 1 / n == 0 { n } else { 1 } }, \
         ensures(|ret| ret == x)",
        "fn nat_step(x: usize) -> usize",
    ));
    assert!(nat_out
        .spec_lean
        .contains("let \u{00ab}n\u{00bb} : Nat := (specNat (specArg _q__anneal 0));"));
    assert!(nat_out.spec_lean.contains("(Int.ofNat \u{00ab}n\u{00bb})"));
}

#[test]
fn unify_pair_symmetric_zero_facts_branch_isolation_and_shifts() {
    // Untyped comparison needs a suffix or `math(...)`; `math` settles both.
    expect_err(
        &wrap_spec("ensures(|ret| 1 == 2 && ret)", "fn untyped_eq() -> bool"),
        "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
        "cannot be inferred",
    );
    expect_ok(&wrap_spec("ensures(|ret| math(1 == 2) == ret)", "fn math_eq() -> bool"));

    // Ordering and `!=` comparisons on `bool`.
    expect_err(
        &wrap_spec("requires(a < b), ensures(|ret| ret)", "fn bool_lt(a: bool, b: bool) -> bool"),
        "E_ANNEAL_SPEC_TYPE_MISMATCH",
        "ordering comparisons on `bool`",
    );
    let bne = expect_ok(&wrap_spec(
        "ensures(|ret| (a != b) == ret)",
        "fn bool_ne(a: bool, b: bool) -> bool",
    ));
    assert!(bne.spec_lean.contains("(\u{00ac} ((specBool (specArg _q__anneal 0) = true) \u{2194}"));

    // Symmetric zero facts (`0 != x`, `!(0 == x)`) as nonzero divisors.
    let facts_spec = "requires(0 != math(b) && !(0 == math(c))), \
                      ensures(|ret| ret == 1 / math(b) + 1 / math(c))";
    expect_ok(&wrap_spec(facts_spec, "fn sym_zero(b: u8, c: u8) -> isize"));

    // Facts from the `then` branch must not leak into the `else` branch.
    expect_err(
        &wrap_spec(
            "ensures(|ret| if 0 < math(x) { ret == 1 / math(x) } else { ret == 1 / math(x) })",
            "fn no_leak(x: u8) -> isize",
        ),
        "E_ANNEAL_UNGUARDED_SPEC_DIV",
        "may be zero",
    );

    // `const_int_lit` peels `math(...)`, parens, and valid casts in shifts.
    let sh_out = expect_ok(&wrap_spec(
        "ensures(|ret| ret == (x << math(2)) && (x << (2)) == ret && (x << (2u8 as u16)) == ret)",
        "fn const_sh(x: u16) -> u16",
    ));
    assert!(!sh_out.spec_lean.contains("Int.toNat"));
}

#[test]
fn helper_params_untyped_if_return_math_mismatch_and_match_mentions() {
    let helpers = BTreeMap::new();
    let uses = Uses::default();
    let u8_ty = Ty::Int(IntTy::U8);

    // `()` parameter is rejected in helpers.
    let unit_h = make_helper("h_unit", vec![param("u", Ty::Unit)], Ty::Bool, "true");
    let unit_err = lower_helper(&unit_h, &helpers, &uses).unwrap_err();
    assert_eq!(unit_err.code, "E_ANNEAL_SPEC_TYPE_MISMATCH");
    assert!(unit_err.message.contains("`()` parameters are not supported"));

    // `bool` helper param lowers to undecidable `Prop` (fails value `if`).
    let bool_h =
        make_helper("h_bool", vec![param("flag", Ty::Bool)], u8_ty, "if flag { 1u8 } else { 0u8 }");
    let bool_err = lower_helper(&bool_h, &helpers, &uses).unwrap_err();
    assert_eq!(bool_err.code, "E_ANNEAL_UNDECIDABLE_SPEC_IF");
    assert!(bool_err
        .message
        .contains("`flag` is a `bool` helper parameter, which lowers to a `Prop`"));

    // `UntypedIf` settles to `h.ret`; `math(...)` return is rejected.
    let if_h = make_helper("h_if", vec![param("x", u8_ty)], u8_ty, "if x == 0u8 { 1 } else { 2 }");
    let if_lean = lower_helper(&if_h, &helpers, &uses).unwrap();
    assert!(if_lean.contains("\u{00ab}x\u{00bb} = (0 : Int)"), "unexpected helper term: {if_lean}");
    assert!(if_lean.contains("then (1 : Int) else (2 : Int)"), "unexpected term: {if_lean}");
    let math_h = make_helper("h_math", vec![param("x", u8_ty)], u8_ty, "math(x) + 1");
    let math_err = lower_helper(&math_h, &helpers, &uses).unwrap_err();
    assert_eq!(math_err.code, "E_ANNEAL_SPEC_TYPE_MISMATCH");
    assert!(math_err.message.contains("returns `u8`, but its body has `math integer`"));
    let u16_ty = Ty::Int(IntTy { bits: 16, signed: false, pointer_sized: false });
    let w_err =
        lower_helper(&make_helper("h_w", vec![param("x", u16_ty)], u8_ty, "x"), &helpers, &uses)
            .unwrap_err();
    assert_eq!(w_err.code, "E_ANNEAL_SPEC_TYPE_MISMATCH");
    let lit_err =
        lower_helper(&make_helper("h_ovf", vec![], u8_ty, "256"), &helpers, &uses).unwrap_err();
    assert_eq!(lit_err.code, "E_ANNEAL_SPEC_LITERAL_RANGE");
    let sh_h = make_helper("h_sh", vec![param("x", u8_ty)], u8_ty, "{ let x = 1u8; x }");
    let sh_err = lower_helper(&sh_h, &helpers, &uses).unwrap_err();
    assert_eq!(sh_err.code, "E_ANNEAL_SPEC_SHADOWING");
    assert!(sh_err.message.contains("shadows a parameter"));

    // `mentions`: wildcard `match` drops scrutinee; `@`/bind keeps it.
    expect_err(
        &wrap_spec(
            "ensures(|ret| { let unused = 5u8; match unused { _ => ret } })",
            "fn m_wild() -> bool",
        ),
        "E_ANNEAL_UNUSED_LET",
        "is never used",
    );
    expect_ok(&wrap_spec(
        "ensures(|ret| { let k = 5u8; (match k { v @ 0..=10 => v, _ => 0u8 }) == ret })",
        "fn m_used() -> u8",
    ));
}
