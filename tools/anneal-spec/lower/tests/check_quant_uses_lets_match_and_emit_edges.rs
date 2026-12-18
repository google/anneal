// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_spec_lower`: quantifier-use span matching, `let`
//! binder propagation and reserved names, `match` bounds and spans, runtime
//! helper tracking, closure raw-pointer filtering, and entry emission.

#![forbid(unsafe_code)]

use anneal_spec_lower::{
    closure::parse_capture_json,
    emit_checks::{emit_checks, EmitChecksOptions},
    lower, lower_with, Format, LowerError, Lowered, Options, SafetyDocsPolicy, Source, SourceMap,
};
use serde_json::{json, Value};

fn src(text: &str) -> [Source; 1] {
    [Source { label: "spec.rs".into(), text: text.into(), module: Vec::new() }]
}

fn lower_with_ok(sources: &[Source], opts: &Options) -> Lowered {
    lower_with(sources, opts).unwrap_or_else(|errs| {
        let rendered: Vec<String> = errs.iter().map(|e| e.render(sources)).collect();
        panic!("expected lowering to succeed, got:\n{}", rendered.join("\n"))
    })
}

fn lower_ok(text: &str) -> Lowered {
    lower_with_ok(&src(text), &Options::default())
}

fn lower_err_first(text: &str, code: &str) -> (String, LowerError, [Source; 1]) {
    let sources = src(text);
    match lower(&sources) {
        Ok(low) => panic!("expected {code}, succeeded:\n{}", low.spec_lean),
        Err(errs) => {
            let mut found = None;
            let mut summary = Vec::new();
            for err in errs {
                summary.push(format!("{}: {}", err.diag.code, err.diag.message));
                if found.is_none() && err.diag.code == code {
                    let rendered = err.render(&sources);
                    found = Some((rendered, err));
                }
            }
            let (rendered, err) =
                found.unwrap_or_else(|| panic!("expected {code}, got:\n{}", summary.join("\n")));
            (rendered, err, sources)
        }
    }
}

fn has_all(haystack: &str, needles: &[&str]) {
    for needle in needles {
        assert!(haystack.contains(needle), "missing expected `{needle}` in:\n{haystack}");
    }
}

#[test]
fn safety_docs_selected_metadata_and_v2_unsafe_precondition() {
    let documented = "\
/// # Safety
///
/// The caller must guarantee:
///
/// - `x > 0u8`
#[cfg_attr(anneal, anneal::spec(requires(x > 0u8)))]
pub unsafe fn u(x: u8) {}
";
    let undocumented = "\
#[cfg_attr(anneal, anneal::spec(requires(x > 0u8)))]
pub unsafe fn u(x: u8) {}
";

    let err_opts = Options {
        targets: vec!["u".into()],
        safety_docs: SafetyDocsPolicy::Error,
        ..Options::default()
    };
    let with_docs = lower_with_ok(&src(documented), &err_opts);
    let closure_with: Value =
        serde_json::from_str(&with_docs.spec_closure).expect("valid closure JSON");
    let entry_with = &closure_with["non_normative_context"]["expanded_contracts"][0];
    assert_eq!(entry_with["safety_clauses"], json!(["x > 0u8"]));
    assert!(entry_with["safety_doc"].as_str().is_some_and(|d| d.contains("# Safety")));

    let allow_opts = Options {
        targets: vec!["u".into()],
        safety_docs: SafetyDocsPolicy::Allow,
        ..Options::default()
    };
    let no_docs = lower_with_ok(&src(undocumented), &allow_opts);
    let closure_no: Value =
        serde_json::from_str(&no_docs.spec_closure).expect("valid closure JSON");
    let entry_no = &closure_no["non_normative_context"]["expanded_contracts"][0];
    assert!(entry_no.get("safety_clauses").is_none());
    assert!(entry_no.get("safety_doc").is_none());

    let v2_opts = Options {
        format: Format::V2Specs,
        safety_docs: SafetyDocsPolicy::Allow,
        ..Options::default()
    };
    let v2_src = src("external_spec! { #[spec(ensures(true))] unsafe fn u(); }");
    let v2 = lower_with_ok(&v2_src, &v2_opts);
    has_all(&v2.spec_lean, &["  behaviorPre := fun _ => True\n"]);
    assert!(!v2.spec_lean.contains("fn0_safety"), "unexpected safety ref:\n{}", v2.spec_lean);
}

#[test]
fn emit_checks_quant_use_span_and_unused_let() {
    // Place `forall` exactly 4 bytes after `true`'s end span (`})&&`).
    let unused_quant_src = src(
        "#[cfg_attr(anneal, anneal::spec(ensures(({let a=1u8;true})&&forall(|k: u8| k == a))))]\n\
         pub fn f() {}\n",
    );
    let errs = match emit_checks(&unused_quant_src, &EmitChecksOptions::default()) {
        Ok(ok) => panic!("expected E_ANNEAL_UNUSED_LET, got:\n{}", ok.wrappers_rs),
        Err(errs) => errs,
    };
    assert!(
        errs.iter().any(|e| e.diag.code == "E_ANNEAL_UNUSED_LET" && e.diag.message.contains("`a`")),
        "expected E_ANNEAL_UNUSED_LET for `a`, got: {:?}",
        errs.iter().map(|e| (e.diag.code, &e.diag.message)).collect::<Vec<_>>()
    );

    let else_only = lower_ok(
        "external_spec! {
            #[spec(requires({ let x = 1u8; (if flag { 0u8 } else { x }) == 0u8 }))]
            fn f(flag: bool);
        }",
    );
    has_all(&else_only.spec_lean, &["let \u{00ab}x\u{00bb} : Int :="]);
}

#[test]
fn match_neg_range_uncovered_bounds_and_one_arm_edges() {
    let neg_range = lower_ok(
        "external_spec! {
            #[spec(ensures(|r| r == match x { -10..=127 => 0u8, _ => 1u8 }))]
            fn f(x: i8) -> u8;
        }",
    );
    has_all(&neg_range.spec_lean, &["\u{00ab}match\u{00bb}"]);

    let (rendered, _, _) = lower_err_first(
        "external_spec! {
            #[spec(ensures(|r| r == match x { 0..=255 => 0u8, _ => x.next_power_of_two() }))]
            fn f(x: u8) -> u8;
        }",
        "E_ANNEAL_UNGUARDED_SPEC_OVERFLOW",
    );
    assert!(rendered.contains("next_power_of_two"), "unexpected diagnostic:\n{rendered}");

    let single_arm_steps = lower_ok(
        "external_spec! {
            #[spec(max_steps = match () == () { _ => 1 })]
            fn f();
        }",
    );
    has_all(&single_arm_steps.spec_lean, &["fn0_max_steps", "(1 : Nat)"]);

    let mismatch_text = "external_spec! {\n\
        #[spec(ensures(|r| r == match x { 0 => 1u8, 1 => 2u8, _ => 3u16 }))]\n\
        fn f(x: u8) -> u8;\n\
    }";
    let (mismatch_rendered, mismatch_err, mismatch_srcs) =
        lower_err_first(mismatch_text, "E_ANNEAL_SPEC_TYPE_MISMATCH");
    has_all(&mismatch_rendered, &["`match` arms have mismatched types `u8` and `u16`"]);
    let span = SourceMap::new(&mismatch_srcs[0].text).span(mismatch_err.diag.span);
    let line_2 = mismatch_text.lines().nth(1).expect("line 2");
    let expected_start = line_2.find("3u16").expect("3u16 on line 2") + 1;
    assert_eq!(span.lo_line, 2);
    assert_eq!(span.lo_col, expected_start);

    let one_arm_bool = lower_ok(
        "external_spec! {
            #[spec(ensures(|r| r == match b { true | false => 1u8 }))]
            fn f(b: bool) -> u8;
        }",
    );
    assert!(
        !one_arm_bool.spec_lean.contains("let \u{00ab}match\u{00bb}"),
        "single-arm exhaustive bool match should not bind scrutinee:\n{}",
        one_arm_bool.spec_lean
    );
}

#[test]
fn let_binding_max_steps_and_reserved_names() {
    let untyped_bool_let = lower_ok(
        "external_spec! {
            #[spec(requires({ let a = (x > 0u8); a }))]
            fn f(x: u8);
        }",
    );
    has_all(&untyped_bool_let.spec_lean, &["let \u{00ab}a\u{00bb} : Prop :="]);

    let (rendered, _, _) = lower_err_first(
        "external_spec! {
            #[spec(max_steps = { let a: u8 = (-1 + 2); 1 })]
            fn f();
        }",
        "E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED",
    );
    assert!(
        !rendered.contains("mathematical step arithmetic"),
        "expected untyped annotation error, got:\n{rendered}"
    );

    let nat_div = lower_ok(
        "external_spec! {
            #[spec(requires(d != 0usize), max_steps = { let n = d; 10 / n })]
            fn f(d: usize);
        }",
    );
    has_all(&nat_div.spec_lean, &["let \u{00ab}n\u{00bb} : Nat :=", "(Nat.div (10 : Nat)"]);

    let (reserved_rendered, _, _) = lower_err_first(
        "external_spec! {
            #[spec(requires({ let no_overflow_x = 1u8; no_overflow_x == 1u8 }))]
            fn f();
        }",
        "E_ANNEAL_RESERVED_PARAM_NAME",
    );
    assert!(reserved_rendered.contains("no_overflow_x"), "unexpected:\n{reserved_rendered}");
}

#[test]
fn runtime_uses_accumulation_and_entry_separators() {
    let unit_a = lower_ok(
        "external_spec! {
            #[spec(max_steps = n)]
            fn a(n: usize);
            #[spec(ensures(true))]
            fn b();
        }",
    );
    has_all(
        &unit_a.spec_lean,
        &[
            "noncomputable def specNat : Val \u{2192} Nat",
            "    { identity := fn0_id, sig := fn0_sig, contract := fn0_contract },\n    \
                 { identity := fn1_id, sig := fn1_sig, contract := fn1_contract }\n  ]",
        ],
    );

    let unit_b = lower_ok(
        "external_spec! {
            #[spec(requires(b && x > 0u8), ensures(|r| r == (b && x > 0u8)))]
            fn f(x: u8, b: bool) -> bool;
        }",
    );
    has_all(
        &unit_b.spec_lean,
        &[
            "noncomputable def specInt : Val \u{2192} Int",
            "noncomputable def specBool : Val \u{2192} Bool",
            "noncomputable def specArg (_q__anneal : Query) (_i__anneal : Nat)",
        ],
    );

    let unit_c = lower_ok(
        "external_spec! {
            #[spec(requires(x > 0u8), ensures(true))]
            fn f(x: u8);
        }",
    );
    has_all(
        &unit_c.spec_lean,
        &["noncomputable def specArg (_q__anneal : Query) (_i__anneal : Nat)"],
    );

    let unit_d = lower_ok(
        "external_spec! {
            #[spec(requires(b && i > 0i32), max_steps = if b && i > 0i32 { u } else { 1 })]
            fn a(i: i32, u: usize, b: bool);
            #[spec(max_steps = m)]
            fn b(m: usize);
        }",
    );
    has_all(
        &unit_d.spec_lean,
        &[
            "noncomputable def specInt : Val \u{2192} Int",
            "noncomputable def specNat : Val \u{2192} Nat",
            "noncomputable def specBool : Val \u{2192} Bool",
        ],
    );
}

#[test]
fn closure_mut_raw_ptr_not_elided_as_fake_ptr_metadata() {
    let ref_str = json!({"kind": "ref", "mutability": "shared", "pointee": {"kind": "str"}});
    let raw_mut_str = json!({"kind": "raw_ptr", "mutability": "mut", "pointee": {"kind": "str"}});
    let unit_ty = json!({"kind": "unit"});
    let fake_assign = json!({
        "kind": "assign",
        "local": 2,
        "value": {
            "kind": "fake_address_of",
            "place": {"local": 1, "projection": [{"kind": "deref"}]}
        }
    });
    let ptr_meta_read = json!({
        "kind": "assign_place",
        "place": {"local": 0, "projection": []},
        "value": {
            "kind": "unary",
            "op": "ptr_metadata",
            "operand": {"kind": "copy_place", "place": {"local": 2, "projection": []}}
        }
    });
    let cap_json = json!({
        "program": {
            "scope": "unit",
            "mir_profile_version": 2,
            "bodies": [{
                "identity": "rust-path-v1::f",
                "is_unsafe": false,
                "arg_count": 0,
                "local_tys": [unit_ty, ref_str, raw_mut_str],
                "blocks": [{
                    "statements": [fake_assign, ptr_meta_read],
                    "terminator": {"kind": "ret"}
                }]
            }]
        }
    })
    .to_string();

    let cap = parse_capture_json(&cap_json).expect("valid Profile v2 capture");
    assert!(cap.bodies[0].has_raw_ptr_local, "*mut ptr_metadata local must not be elided");

    let sources = src("#[cfg_attr(anneal, anneal::spec(ensures(true)))] fn f() {}");
    let opts = Options { format: Format::V1, capture: Some(cap), ..Options::default() };
    let out = lower_with_ok(&sources, &opts);
    has_all(&out.spec_lean, &[".callerRawPtrAliasing \"mir_profile_v2\""]);
}
