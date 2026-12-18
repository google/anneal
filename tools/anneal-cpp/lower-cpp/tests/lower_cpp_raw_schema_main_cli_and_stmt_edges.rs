// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-lower-cpp` covering `raw.rs` and
//! `raw/bundle/function.rs` schema error guards, CLI missing-value and
//! missing-input handling, `ssenf::strip_parens` array-decay unwrapping,
//! `lean_int` negative encoding, `ArithOp::Shr`, `collect_case_labels` inside
//! `if`, `this_ty` outside member functions, and scalar `InitList` rejection.

#![forbid(unsafe_code)]

use std::{collections::HashSet, process::Command};

use anneal_lower_cpp::{
    ir::{BinOp, Expr, Stmt, Terminator},
    lower_bundle_json, lower_bundle_json_to_lean, raw, ssenf, EmitOptions, LowerError, Options,
};
use serde_json::{json, Value};

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-lower-cpp")
}

fn i32_t() -> Value {
    json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false})
}

fn ptr_t(pointee: Value) -> Value {
    json!({
        "kind": "ptr", "pointee": pointee,
        "is_const": false, "is_restrict": false, "may_alias": false
    })
}

fn lit32(v: i64) -> Value {
    json!({
        "kind": "int_lit", "value_str": v.to_string(),
        "bits": 32, "signed": true, "ty": i32_t(), "value_category": "prvalue"
    })
}

fn fn_json(body_stmt: Value) -> Value {
    json!({
        "symbol": "entry_fn", "unmangled_name": "entry_fn",
        "is_extern_c": true, "is_definition": true, "is_variadic": false,
        "return_ty": i32_t(), "params": [],
        "abi_witness": {
            "cc": "c", "param_passing": [], "return_passing": {"kind": "direct_int", "bits": 32}
        },
        "body_stmt": body_stmt
    })
}

fn base_bundle(funcs: Vec<Value>) -> Value {
    json!({
        "schema_version": 1,
        "target_triple": "x86_64-unknown-linux-gnu",
        "tu_main_file": "c.c",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": false, "lang_standard": "c11"
        },
        "records": [],
        "functions": funcs
    })
}

fn ret_bundle(expr: Value) -> String {
    let f = fn_json(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": expr}]}));
    base_bundle(vec![f]).to_string()
}

fn assert_schema_err(json_val: &Value, needle: &str) {
    let err = raw::parse_bundle(&json_val.to_string()).unwrap_err();
    match err {
        LowerError::Schema { detail } => assert!(detail.contains(needle), "{detail}"),
        other => panic!("expected Schema containing `{needle}`, got {other:?}"),
    }
}

#[test]
fn raw_schema_guards_and_cli_missing_args_edges() {
    // `raw.rs` (`get_str`, `get_bool`, `get_bool_or`, `get_u64`, `get_u32`,
    // `parse_i128`) rejects wrong JSON value types and out-of-range ints.
    let mut b_str = base_bundle(vec![]);
    b_str["target_triple"] = json!(123);
    assert_schema_err(&b_str, "must be a string");

    let mut b_bool = base_bundle(vec![]);
    b_bool["lang_policy"]["is_cplusplus"] = json!(1);
    assert_schema_err(&b_bool, "must be a bool");

    let mut b_opt_bool = base_bundle(vec![fn_json(json!({"kind": "compound", "stmts": []}))]);
    b_opt_bool["functions"][0]["is_extern_c"] = json!("yes");
    assert_schema_err(&b_opt_bool, "must be a bool");

    let mut b_u64 = base_bundle(vec![]);
    b_u64["lang_policy"]["pointer_width_bits"] = json!(-8);
    assert_schema_err(&b_u64, "must be a non-negative integer");

    let b_u32 = base_bundle(vec![fn_json(json!({
        "kind": "compound",
        "stmts": [{
            "kind": "decl_stmt", "var_id": 5_000_000_000u64,
            "name": "x", "ty": i32_t(), "is_const": false
        }]
    }))]);
    assert_schema_err(&b_u32, "exceeds u32");

    let b_i128 = base_bundle(vec![fn_json(json!({
        "kind": "compound",
        "stmts": [{
            "kind": "return",
            "expr": {
                "kind": "int_lit", "value_str": "not_an_int",
                "bits": 32, "signed": true, "ty": i32_t(), "value_category": "prvalue"
            }
        }]
    }))]);
    assert_schema_err(&b_i128, "not a decimal integer in i128 range");

    // `parse_function` rejects non-array `ctor_inits` and `member_dtors`.
    let mut b_ci = base_bundle(vec![fn_json(json!({"kind": "compound", "stmts": []}))]);
    b_ci["functions"][0]["ctor_inits"] = json!("bad");
    assert_schema_err(&b_ci, "ctor_inits must be an array");

    let mut b_md = base_bundle(vec![fn_json(json!({"kind": "compound", "stmts": []}))]);
    b_md["functions"][0]["member_dtors"] = json!(42);
    assert_schema_err(&b_md, "member_dtors must be an array");

    // CLI exits 1 on missing flag value and missing positional bundle path.
    for flag in ["--entry", "--namespace", "-o"] {
        let out = Command::new(bin_path()).arg(flag).output().unwrap();
        assert_eq!(out.status.code(), Some(1));
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(&format!("missing value for {flag}")), "{err}");
    }
    let no_in = Command::new(bin_path()).output().unwrap();
    assert_eq!(no_in.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&no_in.stderr).contains("usage: anneal-lower-cpp"));
}

#[test]
fn ssenf_strip_parens_lean_int_shr_switch_this_and_init_list_edges() {
    // `ssenf::strip_parens` unwraps `Paren` around `ArrayToPointerDecay` in
    // `ArraySubscript` so `a` stays unescaped in `collect_escaped`.
    let arr_t = json!({"kind": "array", "elem": i32_t(), "len": 2});
    let var_a = json!({
        "kind": "var_ref", "var_id": 1, "is_param": false, "param_idx": null,
        "ty": arr_t, "value_category": "lvalue"
    });
    let decay = json!({
        "kind": "cast", "cast_kind": "array_to_pointer_decay", "sub": var_a,
        "ty": ptr_t(i32_t()), "value_category": "prvalue"
    });
    let paren2 = json!({
        "kind": "paren",
        "sub": {"kind": "paren", "sub": decay, "ty": ptr_t(i32_t()), "value_category": "prvalue"},
        "ty": ptr_t(i32_t()), "value_category": "prvalue"
    });
    let sub_expr = json!({
        "kind": "array_subscript", "base": paren2, "idx": lit32(0),
        "ty": i32_t(), "value_category": "lvalue"
    });
    let lval_read = json!({
        "kind": "cast", "cast_kind": "lvalue_to_rvalue", "sub": sub_expr.clone(),
        "ty": i32_t(), "value_category": "prvalue"
    });
    let b_sub = base_bundle(vec![fn_json(json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 1, "name": "a", "ty": arr_t, "is_const": false},
            {"kind": "return", "expr": lval_read}
        ]
    }))]);
    let parsed_sub = raw::parse_bundle(&b_sub.to_string()).unwrap();
    let mut escaped = HashSet::new();
    let raw::RawStmt::Compound(stmts) = parsed_sub.functions[0].body.as_ref().unwrap() else {
        panic!("expected compound");
    };
    let raw::RawStmt::Return(Some(ret_e)) = &stmts[1] else { panic!("expected ret") };
    ssenf::collect_escaped(ret_e, &mut escaped);
    assert!(!escaped.contains(&1), "paren-wrapped array subscript escaped: {escaped:?}");

    // `lean_int` renders `-5` as `(Int.negSucc 4)`, and `ArithOp::Shr` inside
    // `shr_assign` (`x >>= 1`) lowers to `BinOp::Shr`.
    let var_x = json!({
        "kind": "var_ref", "var_id": 1, "is_param": false,
        "param_idx": null, "ty": i32_t(), "value_category": "lvalue"
    });
    let shr_raw = base_bundle(vec![fn_json(json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "decl_stmt", "var_id": 1, "name": "x",
                "ty": i32_t(), "is_const": false, "init": lit32(-5)
            },
            {
                "kind": "expr_stmt",
                "expr": {
                    "kind": "binary_op", "op": "shr_assign",
                    "lhs": var_x.clone(), "rhs": lit32(1),
                    "compute_lhs_ty": i32_t(), "compute_result_ty": i32_t(),
                    "ty": i32_t(), "value_category": "lvalue"
                }
            },
            {
                "kind": "return",
                "expr": {
                    "kind": "cast", "cast_kind": "lvalue_to_rvalue",
                    "sub": var_x, "ty": i32_t(), "value_category": "prvalue"
                }
            }
        ]
    }))])
    .to_string();
    let shr_prog = lower_bundle_json(&shr_raw, &Options::default()).unwrap();
    let has_shr = shr_prog.bodies[0]
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .any(|s| matches!(s, Stmt::Assign(_, _, Expr::Binary(BinOp::Shr, _, _, _))));
    assert!(has_shr, "expected BinOp::Shr: {:?}", shr_prog.bodies[0]);
    let shr_lean = lower_bundle_json_to_lean(&shr_raw, &EmitOptions::default()).unwrap();
    assert!(shr_lean.contains("(Int.negSucc 4)"), "{shr_lean}");

    // `collect_case_labels` recurses into `RawStmt::If` `then_branch` and
    // `else_branch` inside `switch`.
    let sw_body = json!({
        "kind": "compound",
        "stmts": [{
            "kind": "switch",
            "cond": lit32(0),
            "body": {
                "kind": "compound",
                "stmts": [{
                    "kind": "if",
                    "cond": lit32(1),
                    "then_branch": {
                        "kind": "case", "value_str": "0",
                        "sub": {"kind": "return", "expr": lit32(1)}
                    },
                    "else_branch": {"kind": "default", "sub": {"kind": "return", "expr": lit32(2)}}
                }]
            }
        }, {"kind": "return", "expr": lit32(0)}]
    });
    let sw_prog =
        lower_bundle_json(&base_bundle(vec![fn_json(sw_body)]).to_string(), &Options::default())
            .expect("switch with case/default inside if should lower");
    assert!(sw_prog.bodies[0].blocks.iter().any(|b| matches!(b.term, Terminator::Branch(..))));

    // `this_ty` rejects `cxx_this` in a non-member function as `Malformed`.
    let this_raw =
        ret_bundle(json!({"kind": "cxx_this", "ty": ptr_t(i32_t()), "value_category": "prvalue"}));
    match lower_bundle_json(&this_raw, &Options::default()).unwrap_err() {
        LowerError::Malformed { detail } => {
            assert!(detail.contains("`this` outside a non-static member function"), "{detail}")
        }
        other => panic!("expected Malformed for cxx_this, got {other:?}"),
    }

    // `init_list_into` returns `LowerError::UnsupportedConstruct` (not
    // `Malformed`) for scalar `InitList`.
    let il_raw = base_bundle(vec![fn_json(json!({
        "kind": "compound",
        "stmts": [{
            "kind": "decl_stmt",
            "var_id": 1,
            "name": "x",
            "ty": i32_t(),
            "is_const": false,
            "init": {
                "kind": "init_list",
                "inits": [lit32(1), lit32(2)],
                "is_transparent": false,
                "is_const": false,
                "ty": i32_t(),
                "value_category": "prvalue"
            }
        }, {"kind": "return", "expr": lit32(0)}]
    }))])
    .to_string();
    match lower_bundle_json(&il_raw, &Options::default()).unwrap_err() {
        LowerError::UnsupportedConstruct { detail } => {
            assert!(detail.contains("initializer list for"), "{detail}")
        }
        other => panic!("expected UnsupportedConstruct for scalar init_list, got {other:?}"),
    }
}
