// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case coverage for `anneal_lower_cpp`: `raw` parser checks on
//! `method_kind`, `value_category`, `cast_kind`, and unary/binary operators,
//! plus `ir::lean_terms` string escaping, 128-bit widths, logical NOT, and
//! `Terminator::Unreachable` Lean emission.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{Expr, Sign, Ty, UnOp, Width},
    lower_bundle_json, lower_bundle_json_to_lean, raw, EmitOptions, Options,
};
use serde_json::{json, Value};

fn int_ty(bits: u64, signed: bool) -> Value {
    json!({"kind": "int", "bits": bits, "signed": signed, "is_char_like": false})
}

fn i32_t() -> Value {
    int_ty(32, true)
}

fn bool_t() -> Value {
    json!({"kind": "bool"})
}

fn lit_i32(value: i64) -> Value {
    json!({
        "kind": "int_lit", "value_str": value.to_string(),
        "bits": 32, "signed": true, "ty": i32_t(), "value_category": "prvalue"
    })
}

fn pass_int(bits: u64) -> Value {
    json!({"kind": "direct_int", "bits": bits})
}

fn make_fn(
    sym: &str,
    method_kind: Option<&str>,
    ret: Value,
    params: Value,
    rp: Value,
    pp: Value,
    body: Option<Value>,
) -> Value {
    let mut f = json!({
        "symbol": sym, "unmangled_name": sym, "is_definition": body.is_some(),
        "return_ty": ret, "params": params,
        "abi_witness": {"cc": "c", "return_passing": rp, "param_passing": pp},
        "body_stmt": body
    });
    if let Some(mk) = method_kind {
        f["method_kind"] = Value::String(mk.to_owned());
    }
    f
}

fn make_bundle(functions: Value) -> Value {
    json!({
        "schema_version": 1, "tu_main_file": "test.cc",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": true, "lang_standard": "c++20",
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": false,
            "signed_overflow": "iso_ub", "exceptions_enabled": false, "fast_math": false,
            "little_endian": true
        },
        "records": [], "functions": functions
    })
}

fn assert_err_kind(bundle: &Value, expected_kind: &str, needle: &str) {
    let txt = bundle.to_string();
    let err = lower_bundle_json(&txt, &Options::default()).unwrap_err();
    assert_eq!(err.kind_name(), expected_kind, "unexpected error kind: {err:?}");
    let msg = err.to_string();
    assert!(msg.contains(needle), "expected `{needle}` in `{msg}`");
}

#[test]
fn raw_parser_method_kind_op_strings_and_unsupported_categories() {
    // Positive control: explicit "method_kind": "free" parses and lowers.
    let ok_fn = make_fn(
        "id_fn",
        Some("free"),
        i32_t(),
        json!([{"name": "x", "ty": i32_t(), "is_const": false}]),
        pass_int(32),
        json!([pass_int(32)]),
        Some(json!({
            "kind": "compound",
            "stmts": [{"kind": "return", "expr": lit_i32(7)}]
        })),
    );
    let ok_json = make_bundle(json!([ok_fn])).to_string();
    lower_bundle_json(&ok_json, &Options::default()).expect("positive free function lowers");

    // Unknown method_kind must fail schema parsing as malformed.
    let bad_mk = make_fn(
        "bad_mk",
        Some("bogus_kind"),
        i32_t(),
        json!([]),
        pass_int(32),
        json!([]),
        Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": lit_i32(0)}]})),
    );
    assert_err_kind(&make_bundle(json!([bad_mk])), "Schema", "unknown method_kind");

    // Unknown unary op spelling must fail schema parsing as malformed.
    let bad_unop_expr = json!({
        "kind": "unary_op", "op": "bogus_unop", "sub": lit_i32(1),
        "ty": i32_t(), "value_category": "prvalue"
    });
    let bad_unop_fn = make_fn(
        "bad_un",
        None,
        i32_t(),
        json!([]),
        pass_int(32),
        json!([]),
        Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": bad_unop_expr}]})),
    );
    assert_err_kind(&make_bundle(json!([bad_unop_fn])), "Schema", "unknown unary op");

    // Unknown binary op spelling must fail schema parsing as malformed.
    let bad_binop_expr = json!({
        "kind": "binary_op", "op": "bogus_binop", "lhs": lit_i32(1), "rhs": lit_i32(2),
        "ty": i32_t(), "value_category": "prvalue"
    });
    let bad_binop_fn = make_fn(
        "bad_bin",
        None,
        i32_t(),
        json!([]),
        pass_int(32),
        json!([]),
        Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": bad_binop_expr}]})),
    );
    assert_err_kind(&make_bundle(json!([bad_binop_fn])), "Schema", "unknown binary op");

    // Unrecognized value_category becomes RawExprKind::Unsupported, not schema.
    let bad_cat_lit = json!({
        "kind": "int_lit", "value_str": "1",
        "bits": 32, "signed": true, "ty": i32_t(), "value_category": "weird_cat"
    });
    let bad_cat_fn = make_fn(
        "bad_cat",
        None,
        i32_t(),
        json!([]),
        pass_int(32),
        json!([]),
        Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": bad_cat_lit}]})),
    );
    let bad_cat_bundle = make_bundle(json!([bad_cat_fn]));
    assert!(raw::parse_bundle(&bad_cat_bundle.to_string()).is_ok());
    assert_err_kind(&bad_cat_bundle, "UnsupportedConstruct", "value category `weird_cat`");

    // Unrecognized cast_kind becomes RawExprKind::Unsupported during lowering.
    let bad_cast_expr = json!({
        "kind": "cast", "cast_kind": "WeirdUnknownCast", "sub": lit_i32(5),
        "ty": i32_t(), "value_category": "prvalue"
    });
    let bad_cast_fn = make_fn(
        "bad_cast",
        None,
        i32_t(),
        json!([]),
        pass_int(32),
        json!([]),
        Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": bad_cast_expr}]})),
    );
    let bad_cast_bundle = make_bundle(json!([bad_cast_fn]));
    assert!(raw::parse_bundle(&bad_cast_bundle.to_string()).is_ok());
    assert_err_kind(&bad_cast_bundle, "UnsupportedConstruct", "cast kind `WeirdUnknownCast`");
}

#[test]
fn lean_terms_escapes_w128_lognot_and_unreachable_emission() {
    // Direct ir::Ty and ir::Expr checks for lean_str, W128, and LogNot.
    assert_eq!(Ty::Record("a\"b\\c\td".into()).lean(), "(CppTy.record \"a\\\"b\\\\c\\td\")");
    assert_eq!(
        Ty::Int(Width::W128, Sign::Unsigned, false).lean(),
        "(CppTy.int CppIntWidth.w128 Signedness.unsigned false)"
    );
    assert_eq!(
        Expr::Unary(UnOp::LogNot, Ty::Bool, Box::new(Expr::ConstBool(true))).lean(),
        "(CppExpr.unary CppUnOp.logNot CppTy.bool (CppExpr.constBool true))"
    );

    // End-to-end bundle lowering emitting escaped identity, W128, LogNot, and
    // Terminator::Unreachable (non-void function falling off body end).
    let bool_lit =
        json!({"kind": "bool_lit", "value": true, "ty": bool_t(), "value_category": "prvalue"});
    let not_expr = json!({
        "kind": "unary_op", "op": "log_not", "sub": bool_lit,
        "ty": bool_t(), "value_category": "prvalue"
    });
    let u128_t = int_ty(128, false);
    let entry_fn = make_fn(
        "f\"a\\b\tc",
        None,
        i32_t(),
        json!([{"name": "w", "ty": u128_t, "is_const": false}]),
        pass_int(32),
        json!([pass_int(128)]),
        Some(json!({
            "kind": "compound",
            "stmts": [{"kind": "expr_stmt", "expr": not_expr}]
        })),
    );
    let lean = lower_bundle_json_to_lean(
        &make_bundle(json!([entry_fn])).to_string(),
        &EmitOptions::default(),
    )
    .expect("bundle should lower cleanly");

    assert!(lean.contains("\"f\\\"a\\\\b\\tc\""), "missing escaped identity in:\n{lean}");
    assert!(lean.contains("CppIntWidth.w128"), "missing W128 in:\n{lean}");
    assert!(lean.contains("CppUnOp.logNot"), "missing LogNot in:\n{lean}");
    assert!(
        lean.contains("CppTerminator.unreachable"),
        "missing unreachable terminator in:\n{lean}"
    );
}
