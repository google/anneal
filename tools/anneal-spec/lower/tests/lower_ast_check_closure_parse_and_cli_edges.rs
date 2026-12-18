// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_spec_lower`: `BinOp::rust` spellings, typed
//! pattern/scrutinee mismatches, `Ty::Never` parameter diagnostics, pure-call
//! literal bounds, profile v2 `fake_address_of` closure checks, `math`/`old`
//! arity and `u128` literal overflow parsing, and CLI output-dir creation
//! errors.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    fs,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_spec_lower::{
    ast::{BinOp, Expr, ExprKind, Param, SpecFn, Ty},
    check::{Env, Uses},
    closure::parse_capture_json,
    lower, Source,
};
use proc_macro2::Span;
use serde_json::{json, Value};

fn expect_lower_err(body: &str, expected_code: &str, expected_msg: &str) {
    let wrapped = format!("external_spec! {{ {body} }}");
    let sources = [Source { label: "spec.rs".into(), text: wrapped, module: Vec::new() }];
    let errs = match lower(&sources) {
        Ok(low) => panic!("expected {expected_code}, lowering succeeded:\n{}", low.spec_lean),
        Err(errs) => errs,
    };
    let found = errs.iter().find(|e| e.diag.code == expected_code);
    let Some(err) = found else {
        let codes: Vec<_> = errs.iter().map(|e| e.diag.code).collect();
        panic!("expected {expected_code}, got {codes:?} for:\n{body}");
    };
    assert!(
        err.diag.message.contains(expected_msg),
        "missing `{expected_msg}` in message `{}`",
        err.diag.message
    );
}

#[test]
fn ast_binop_rust_spellings() {
    for (op, expected) in [
        (BinOp::Iff, "<==>"),
        (BinOp::Implies, "==>"),
        (BinOp::Or, "||"),
        (BinOp::And, "&&"),
        (BinOp::Eq, "=="),
        (BinOp::Ne, "!="),
        (BinOp::Lt, "<"),
        (BinOp::Le, "<="),
        (BinOp::Gt, ">"),
        (BinOp::Ge, ">="),
        (BinOp::BitOr, "|"),
        (BinOp::BitXor, "^"),
        (BinOp::BitAnd, "&"),
        (BinOp::Shl, "<<"),
        (BinOp::Shr, ">>"),
        (BinOp::Add, "+"),
        (BinOp::Sub, "-"),
        (BinOp::Mul, "*"),
        (BinOp::Div, "/"),
        (BinOp::Rem, "%"),
    ] {
        assert_eq!(op.rust(), expected);
    }
}

#[test]
fn check_pat_mismatch_u128_match_never_param_and_pure_call_range() {
    expect_lower_err(
        "#[spec(requires(match true { 1u8 => true, _ => false }))] fn f();",
        "E_ANNEAL_SPEC_TYPE_MISMATCH",
        "a `u8` pattern cannot match `bool`",
    );
    expect_lower_err(
        "#[spec(requires(match x { 0u128..=340282366920938463463374607431768211455u128 => true }))]
         fn f(x: u128);",
        "E_ANNEAL_NON_EXHAUSTIVE_MATCH",
        "must end with a `_` or name arm",
    );
    expect_lower_err(
        "#[spec(requires(match x {
             0u128..=340282366920938463463374607431768211455u128 => true,
             u128::MAX => false,
             _ => false,
         }))]
         fn f(x: u128);",
        "E_ANNEAL_UNREACHABLE_MATCH_ARM",
        "is already matched",
    );
    expect_lower_err(
        "#[spec(requires(match x { -1i8 => true, 0i8 => true, -1i8..=0i8 => false, _ => false }))]
         fn f(x: i8);",
        "E_ANNEAL_UNREACHABLE_MATCH_ARM",
        "is already matched",
    );
    expect_lower_err(
        "#[spec(may_panic, ensures(|r| r == 0))] fn div_fn() -> !;",
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "`-> !` functions never return normally",
    );
    expect_lower_err(
        "#[pure] fn id_u8(x: u8) -> u8 { x }
         #[spec(requires(id_u8(256) == 0u8))] fn f();",
        "E_ANNEAL_SPEC_LITERAL_RANGE",
        "out of range for `u8`",
    );

    // Exercise `Env::ident` directly with a `Ty::Never` parameter.
    let span = Span::call_site();
    let spec_fn = SpecFn {
        path: "div_fn".into(),
        params: vec![Param { name: "r".into(), ty: Ty::Never, span }],
        ret: Ty::Bool,
        is_unsafe: false,
        clauses: Vec::new(),
        vacuous_ok: None,
        claim: None,
        external: true,
        sig_span: span,
        attr_span: span,
        file: 0,
    };
    let helpers = BTreeMap::new();
    let uses = Uses::default();
    let env = Env::for_fn(&spec_fn, &helpers, &uses);
    let expr = Expr { kind: ExprKind::Ident("r".into()), span };
    let diag = env.lower_prop(&expr, &mut Vec::new()).expect_err("expected Ty::Never error");
    assert_eq!(diag.code, "E_ANNEAL_UNSUPPORTED_TYPE");
    assert!(diag.message.contains("`-> !` functions never return normally"));
}

fn capture_with_fake_ptr_metadata(extra_stmt: Option<Value>, terminator: Value) -> bool {
    let slice_u8 = json!({
        "kind": "slice",
        "elem": {"kind": "int", "width": "i8", "signed": false},
    });
    let mut stmts = vec![json!({
        "kind": "assign",
        "local": 2,
        "value": {
            "kind": "fake_address_of",
            "place": {"local": 1, "projection": [{"kind": "deref"}]},
        },
    })];
    if let Some(stmt) = extra_stmt {
        stmts.push(stmt);
    }
    let doc = json!({
        "program": {
            "scope": "unit",
            "mir_profile_version": 2,
            "bodies": [{
                "identity": "f",
                "is_unsafe": false,
                "arg_count": 1,
                "local_tys": [
                    {"kind": "unit"},
                    {"kind": "ref", "mutability": "shared", "pointee": slice_u8},
                    {"kind": "raw_ptr", "mutability": "shared", "pointee": slice_u8},
                    {"kind": "unit"},
                ],
                "blocks": [{
                    "statements": stmts,
                    "terminator": terminator,
                }],
            }],
        }
    });
    let cap = parse_capture_json(&doc.to_string()).expect("valid capture JSON");
    cap.bodies[0].has_raw_ptr_local
}

#[test]
fn closure_v2_fake_ptr_metadata_edge_cases() {
    let ret = json!({"kind": "ret"});
    // Null `aggregate_option` payload on an unrelated local preserves metadata
    // recognition (`has_raw_ptr_local == false`).
    assert!(!capture_with_fake_ptr_metadata(
        Some(json!({
            "kind": "assign",
            "local": 3,
            "value": {"kind": "aggregate_option", "payload": null},
        })),
        ret.clone(),
    ));
    // Unrecognized projection elements, rvalues, and terminators fail closed.
    assert!(capture_with_fake_ptr_metadata(
        Some(json!({
            "kind": "assign",
            "local": 3,
            "value": {
                "kind": "ref",
                "place": {
                    "local": 1,
                    "projection": [{"kind": "subslice", "from": 0, "to": 1, "from_end": false}],
                },
            },
        })),
        ret.clone(),
    ));
    assert!(capture_with_fake_ptr_metadata(
        Some(json!({
            "kind": "assign",
            "local": 3,
            "value": {"kind": "shallow_init_box"},
        })),
        ret,
    ));
    assert!(capture_with_fake_ptr_metadata(None, json!({"kind": "inline_asm"})));
}

#[test]
fn parse_math_old_arity_and_u128_overflow() {
    expect_lower_err(
        "#[spec(requires(math(1, 2) == 0))] fn f();",
        "E_ANNEAL_SPEC_SYNTAX",
        "`math` takes exactly one argument",
    );
    expect_lower_err(
        "#[spec(requires(old(1, 2) == 0))] fn f();",
        "E_ANNEAL_SPEC_SYNTAX",
        "`old` takes exactly one argument",
    );
    expect_lower_err(
        "#[spec(requires(9999999999999999999999999999999999999999 == 0))] fn f();",
        "E_ANNEAL_SPEC_SYNTAX",
        "invalid integer",
    );
}

#[test]
fn cli_out_dir_fails_when_parent_is_regular_file() {
    static NEXT_ID: AtomicU64 = AtomicU64::new(0);
    let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let tmp = std::env::temp_dir().join(format!("anneal-spec-cli-{}-{seq}", std::process::id()));
    fs::create_dir_all(&tmp).expect("create temp dir");
    fs::write(
        tmp.join("spec.rs"),
        "external_spec! { #[spec(total, ensures(|_r| true))] fn ok(); }",
    )
    .expect("write spec.rs");
    let blocker = tmp.join("blocker");
    fs::write(&blocker, "not a directory").expect("write blocker file");

    let out = Command::new(env!("CARGO_BIN_EXE_anneal-spec-lower"))
        .arg("--src-root")
        .arg(&tmp)
        .arg("--out-dir")
        .arg(blocker.join("sub"))
        .arg("spec.rs")
        .output()
        .expect("run anneal-spec-lower");

    let _ = fs::remove_dir_all(&tmp);
    assert_eq!(out.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("cannot create "), "unexpected stderr: {stderr}");
}
