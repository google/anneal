// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for capture closure raw-pointer filtering, helper/doc
//! emission, parser error diagnostics, and `max_steps` / `match` checking in
//! `anneal-spec-lower`.

#![forbid(unsafe_code)]

use anneal_spec_lower::{
    closure::parse_capture_json, lower, lower_with, CapturedProgramSummary, Format, LowerError,
    Lowered, Options, Scope, Source,
};
use serde_json::{json, Value};

fn src(label: &str, text: &str) -> [Source; 1] {
    [Source { label: label.into(), text: text.into(), module: Vec::new() }]
}

fn lower_v1_ok(sources: &[Source], capture: CapturedProgramSummary) -> Lowered {
    let opts = Options {
        format: Format::V1,
        scope: Scope::Unit,
        capture: Some(capture),
        ..Options::default()
    };
    lower_with(sources, &opts).unwrap_or_else(|errs| {
        let rendered: Vec<String> = errs.iter().map(|e| e.render(sources)).collect();
        panic!("expected Ok, got:\n{}", rendered.join("\n"))
    })
}

fn lower_ok(text: &str) -> Lowered {
    let sources = src("spec.rs", text);
    lower(&sources).unwrap_or_else(|errs| {
        let rendered: Vec<String> = errs.iter().map(|e| e.render(&sources)).collect();
        panic!("expected Ok, got:\n{}", rendered.join("\n"))
    })
}

fn lower_err_all(label: &str, text: &str) -> Vec<(String, &'static str)> {
    let sources = src(label, text);
    match lower(&sources) {
        Ok(l) => panic!("expected Err, got Ok:\n{}", l.spec_lean),
        Err(errs) => errs
            .into_iter()
            .map(|e: LowerError| {
                let code = e.diag.code;
                (e.render(&sources), code)
            })
            .collect(),
    }
}

fn expect_err(text: &str, code: &str, needle: &str) {
    let errs = lower_err_all("spec.rs", text);
    let matched = errs.iter().any(|(msg, c)| *c == code && msg.contains(needle));
    assert!(matched, "expected code `{code}` containing `{needle}`, got:\n{errs:#?}");
}

fn ref_str_ty() -> Value {
    json!({"kind": "ref", "mutability": "shared", "pointee": {"kind": "str"}})
}

fn raw_const_str_ty() -> Value {
    json!({"kind": "raw_ptr", "mutability": "shared", "pointee": {"kind": "str"}})
}

fn unit_ty() -> Value {
    json!({"kind": "unit"})
}

fn cap_with_stmts(stmts: Value) -> String {
    json!({
        "program": {
            "scope": "unit",
            "mir_profile_version": 2,
            "bodies": [{
                "identity": "rust-path-v1::f",
                "is_unsafe": false,
                "arg_count": 0,
                "local_tys": [unit_ty(), ref_str_ty(), raw_const_str_ty()],
                "blocks": [{
                    "statements": stmts,
                    "terminator": {"kind": "ret"}
                }]
            }]
        }
    })
    .to_string()
}

#[test]
fn fake_ptr_metadata_closure_rejects_non_fake_assign_and_non_meta_place_read() {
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

    // Control: pure fake_address_of plus ptr_metadata read elides gap.
    let valid_json = cap_with_stmts(json!([fake_assign.clone(), ptr_meta_read]));
    let valid_cap = parse_capture_json(&valid_json).expect("valid capture");
    assert!(!valid_cap.bodies[0].has_raw_ptr_local);

    let sources = src("spec.rs", "#[cfg_attr(anneal, anneal::spec(ensures(true)))] fn f() {}");
    let valid_out = lower_v1_ok(&sources, valid_cap);
    assert!(!valid_out.spec_lean.contains(".callerRawPtrAliasing"));

    // Secondary address_of assignment disqualifies fake-metadata status.
    let real_addr_of = json!({
        "kind": "assign",
        "local": 2,
        "value": {
            "kind": "address_of",
            "place": {"local": 1, "projection": [{"kind": "deref"}]}
        }
    });
    let nonfake_cap =
        parse_capture_json(&cap_with_stmts(json!([fake_assign.clone(), real_addr_of])))
            .expect("valid capture");
    assert!(nonfake_cap.bodies[0].has_raw_ptr_local);
    let nonfake_out = lower_v1_ok(&sources, nonfake_cap);
    assert!(nonfake_out.spec_lean.contains(".callerRawPtrAliasing \"mir_profile_v2\""));

    // assign_place reading candidate local without ptr_metadata keeps gap.
    let copy_read = json!({
        "kind": "assign_place",
        "place": {"local": 0, "projection": []},
        "value": {
            "kind": "use",
            "operand": {"kind": "copy_place", "place": {"local": 2, "projection": []}}
        }
    });
    let copy_cap = parse_capture_json(&cap_with_stmts(json!([fake_assign, copy_read])))
        .expect("valid capture");
    assert!(copy_cap.bodies[0].has_raw_ptr_local);
}

#[test]
fn emit_nested_comment_escaping_in_callee_identity() {
    let cap_json = json!({
        "program": {
            "scope": "unit",
            "mir_profile_version": 1,
            "bodies": [
                {
                    "identity": "rust-path-v1::f",
                    "is_unsafe": false,
                    "arg_count": 0,
                    "local_tys": [unit_ty()]
                },
                {
                    "identity": "rust-path-v1::crate::callee /- nest -/",
                    "is_unsafe": false,
                    "arg_count": 0,
                    "local_tys": [unit_ty()]
                }
            ]
        }
    })
    .to_string();
    let cap = parse_capture_json(&cap_json).expect("valid v1 capture");
    let sources = src("spec.rs", "#[cfg_attr(anneal, anneal::spec(ensures(true)))] fn f() {}");
    let out = lower_with(
        &sources,
        &Options {
            format: Format::V1,
            scope: Scope::Unit,
            capture: Some(cap),
            ..Options::default()
        },
    )
    .unwrap_or_else(|errs| panic!("{}", errs[0].render(&sources)));
    assert!(
        out.spec_lean.contains("/ - nest - /"),
        "expected nested Lean block comment markers escaped:\n{}",
        out.spec_lean
    );
}

#[test]
fn parse_error_reporting_syntax_patterns_attributes_and_impls() {
    // Unparseable source surfaces syn parse error, not E_ANNEAL_EMPTY_UNIT.
    let parse_errs = lower_err_all("broken.rs", "fn broken( {");
    assert!(
        parse_errs.iter().all(|(_, code)| *code != "E_ANNEAL_EMPTY_UNIT"),
        "expected syntax error instead of empty unit: {parse_errs:#?}"
    );
    assert!(
        parse_errs
            .iter()
            .any(|(msg, code)| *code == "E_ANNEAL_SPEC_SYNTAX" && msg.contains("broken.rs")),
        "expected E_ANNEAL_SPEC_SYNTAX for broken.rs: {parse_errs:#?}"
    );

    // Stray comma inside a block tail and unknown operator in an `if` guard.
    expect_err(
        "#[cfg_attr(anneal, anneal::spec(ensures({ let b = true; b, false })))] fn f() {}",
        "E_ANNEAL_SPEC_SYNTAX",
        "unexpected `,`",
    );
    expect_err(
        "#[cfg_attr(anneal, anneal::spec(ensures(if true @ 2 { true } else { false })))] fn f() {}",
        "E_ANNEAL_SPEC_SYNTAX",
        "unexpected `@`",
    );

    // Unknown unstable feature name fails closed after attribute parse.
    expect_err(
        "#[anneal::feature(unknown_flag)]\n\
         #[cfg_attr(anneal, anneal::spec(ensures(true)))] fn f() {}\n",
        "E_ANNEAL_UNKNOWN_UNSTABLE_FEATURE",
        "unknown unstable specification feature `unknown_flag`",
    );

    // Generic trait impl fails closed in trait_path.
    expect_err(
        "trait Tr<T> { fn f(); }\n\
         struct S;\n\
         impl Tr<u8> for S {\n\
             #[cfg_attr(anneal, anneal::spec(ensures(true)))]\n\
             fn f() {}\n\
         }\n",
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "generic traits are not supported",
    );

    // Non-anneal bare attribute inside external_spec! is ignored cleanly.
    let ext_ok = lower_ok(
        "anneal::external_spec! {\n\
             #[inline]\n\
             #[spec(ensures(true))]\n\
             fn f();\n\
         }\n",
    );
    assert!(ext_ok.spec_lean.contains("rust-path-v1::f"));

    // Impl method carrying vacuous_ok without anneal::spec fails closed.
    expect_err(
        "struct S;\n\
         impl S {\n\
             #[cfg_attr(anneal, anneal::vacuous_ok(reason = \"unused\"))]\n\
             fn no_spec() {}\n\
         }\n",
        "E_ANNEAL_VACUOUS_OK_REASON",
        "without an `anneal::spec` attribute",
    );

    // Inherent impl method without explicit `target = "..."` requires target.
    expect_err(
        "struct S;\n\
         impl S {\n\
             #[cfg_attr(anneal, anneal::spec(ensures(true)))]\n\
             fn f() {}\n\
         }\n",
        "E_ANNEAL_TARGET_REQUIRED",
        "requires an explicit `target = \"...\"`",
    );

    // ForeignMod rejects #[anneal::pure] and #[anneal::spec].
    expect_err(
        "extern \"C\" { #[cfg_attr(anneal, anneal::pure)] fn ext_p(); }\n\
         #[cfg_attr(anneal, anneal::spec(ensures(true)))] fn ok() {}\n",
        "E_ANNEAL_SPEC_SYNTAX",
        "`#[anneal::pure]` helpers must be free functions",
    );
    expect_err(
        "extern \"C\" { #[cfg_attr(anneal, anneal::spec(ensures(true)))] fn ext_s(); }\n\
         #[cfg_attr(anneal, anneal::spec(ensures(true)))] fn ok() {}\n",
        "E_ANNEAL_SPEC_SYNTAX",
        "`#[anneal::spec]` is not supported directly on `extern` items",
    );

    // Non-parenthesized `anneal::spec = ...` inside cfg_attr is rejected.
    expect_err(
        "#[cfg_attr(anneal, anneal::spec = 1)]\n\
         fn bad_cfg_attr() {}\n",
        "E_ANNEAL_BARE_OR_COMPOUND_CFG",
        "specification attributes",
    );
}

#[test]
fn check_untyped_literal_arith_and_max_steps_diagnostics() {
    // Untyped integer literals in arithmetic keep their exact Lean values.
    let arith =
        lower_ok("#[cfg_attr(anneal, anneal::spec(ensures(math(41 + 1) == 42)))] fn f() {}");
    assert!(
        arith.spec_lean.contains("((41 : Int) + (1 : Int)) = (42 : Int)"),
        "expected exact untyped literal addition:\n{}",
        arith.spec_lean
    );

    // Unknown identifier inside max_steps suggests similar parameter name.
    expect_err(
        "#[cfg_attr(anneal, anneal::spec(max_steps = xx, ensures(true)))] fn f(xy: u8) {}",
        "E_ANNEAL_SPEC_UNKNOWN_IDENT",
        "similar name exists: `xy`",
    );

    // Non-nat let binding in max_steps names `()`, and unrelated errors in
    // typed let initializers propagate unchanged.
    expect_err(
        "#[cfg_attr(anneal, anneal::spec(max_steps = { let u = (); u }, ensures(true)))]\n\
         fn f() {}",
        "E_ANNEAL_SPEC_TYPE_MISMATCH",
        "found `()`",
    );
    expect_err(
        "#[cfg_attr(anneal, anneal::spec(max_steps = { let n: u32 = missing; n },\n\
         ensures(true)))] fn f() {}",
        "E_ANNEAL_SPEC_UNKNOWN_IDENT",
        "cannot find `missing`",
    );

    // Pure helper call checks unsuffixed integer literal arguments for range.
    let helper_lit = lower_ok(
        "#[cfg_attr(anneal, anneal::pure)] fn id_u8(x: u8) -> u8 { x }\n\
         #[cfg_attr(anneal, anneal::spec(ensures(id_u8(42) == 42u8)))] fn f() {}\n",
    );
    assert!(helper_lit.spec_lean.contains("id_u8 (42 : Int)"));
    expect_err(
        "#[cfg_attr(anneal, anneal::pure)] fn id_u8(x: u8) -> u8 { x }\n\
         #[cfg_attr(anneal, anneal::spec(ensures(id_u8(256) == 0u8)))] fn f() {}\n",
        "E_ANNEAL_SPEC_LITERAL_RANGE",
        "out of range for `u8`",
    );

    // Multi-arm max_steps match binds the scrutinee once, whereas a lone
    // catch-all arm needs no binder prefix.
    let step_match = lower_ok(
        "#[cfg_attr(anneal, anneal::spec(max_steps = match x { 0u8 => 1u8, _ => 2u8 },\n\
         ensures(true)))] fn f(x: u8) {}",
    );
    let expected_if = "; (if (\u{00ab}match\u{00bb} = (0 : Nat)) then (1 : Nat) else (2 : Nat)))";
    assert!(
        step_match.spec_lean.contains(expected_if),
        "expected exact match body in max_steps:\n{}",
        step_match.spec_lean
    );

    let single_arm = lower_ok(
        "#[cfg_attr(anneal, anneal::spec(max_steps = match x { _ => 1u8 },\n\
         ensures(true)))] fn f(x: u8) {}",
    );
    assert!(
        single_arm.spec_lean.contains("fn0_max_steps (_q__anneal : Query) : Nat :=\n  (1 : Nat)"),
        "expected unprefixed single-arm match in max_steps:\n{}",
        single_arm.spec_lean
    );
}
