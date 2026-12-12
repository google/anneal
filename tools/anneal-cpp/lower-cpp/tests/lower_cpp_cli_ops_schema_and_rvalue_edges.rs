// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Integration tests for `anneal_lower_cpp` covering CLI `--output` and exit
//! status codes, `Width::W128`, Lean `/-` comment splitting, `may_alias`
//! pointers, `^` and `^=` lowering, raw JSON schema rejections, non-arrow
//! member type checks, un-converted lvalues, literal bounds, duplicate record
//! IDs, increment/decrement SSENF store conflicts, and cast/compare checks.

use std::{env, fs, path::PathBuf, process::Command};

use anneal_lower_common::digest::sha256sum_line;
use anneal_lower_cpp::{ir::Width, lower_bundle_json_to_lean, EmitOptions};
use serde_json::{json, Value};

fn int_ty(bits: u64, signed: bool) -> Value {
    json!({"kind": "int", "bits": bits, "signed": signed, "is_char_like": false})
}
fn i32_ty() -> Value {
    int_ty(32, true)
}
fn void_ty() -> Value {
    json!({"kind": "void"})
}
fn ptr_ty(pointee: &Value, may_alias: bool) -> Value {
    json!({
        "kind": "ptr", "pointee": pointee, "is_const": false,
        "is_restrict": false, "may_alias": may_alias
    })
}
fn rec_ty(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}
fn int_lit(val: &str, bits: u64, signed: bool) -> Value {
    json!({
        "kind": "int_lit", "value_str": val, "bits": bits,
        "signed": signed, "ty": int_ty(bits, signed), "value_category": "prvalue"
    })
}
fn var_ref(id: u32, is_param: bool, param_idx: Option<u32>, ty: &Value) -> Value {
    let mut v = json!({
        "kind": "var_ref", "var_id": id, "is_param": is_param,
        "ty": ty, "value_category": "lvalue"
    });
    if let Some(idx) = param_idx {
        v["param_idx"] = json!(idx);
    }
    v
}
fn cast_expr(kind: &str, ty: &Value, vcat: &str, sub: Value) -> Value {
    json!({"kind": "cast", "cast_kind": kind, "sub": sub, "ty": ty, "value_category": vcat})
}
fn l2r(ty: &Value, sub: Value) -> Value {
    cast_expr("lvalue_to_rvalue", ty, "prvalue", sub)
}
fn unary_expr(op: &str, ty: &Value, vcat: &str, sub: Value) -> Value {
    json!({"kind": "unary_op", "op": op, "sub": sub, "ty": ty, "value_category": vcat})
}
fn binary_expr(op: &str, ty: &Value, vcat: &str, lhs: Value, rhs: Value) -> Value {
    json!({
        "kind": "binary_op", "op": op, "lhs": lhs, "rhs": rhs,
        "ty": ty, "value_category": vcat
    })
}
fn decl_stmt(id: u32, name: &str, ty: &Value) -> Value {
    json!({
        "kind": "decl_stmt", "var_id": id, "name": name,
        "ty": ty, "is_const": false, "is_ref": false
    })
}
fn record_def(id: &str) -> Value {
    let field = json!({
        "name": "x", "offset_bits": 0, "bit_width": null, "ty": i32_ty(), "is_const": false
    });
    json!({"id": id, "is_union": false, "size_bytes": 4, "align_bytes": 4, "fields": [field]})
}
fn fn_def(sym: &str, params: Vec<(&str, Value, Value)>, ret: &Value, stmts: Vec<Value>) -> Value {
    let rp = if ret["kind"].as_str() == Some("void") {
        json!({"kind": "ignore"})
    } else {
        json!({"kind": "direct_int", "bits": 32})
    };
    let raw_params: Vec<Value> =
        params.iter().map(|(n, ty, _)| json!({"name": n, "ty": ty, "is_const": false})).collect();
    let param_pass: Vec<Value> = params.into_iter().map(|(_, _, pass)| pass).collect();
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true, "is_definition": true,
        "is_variadic": false, "return_ty": ret, "params": raw_params,
        "abi_witness": {"cc": "c", "param_passing": param_pass, "return_passing": rp},
        "body_stmt": {"kind": "compound", "stmts": stmts}
    })
}
fn ret_fn(sym: &str, expr: Value) -> Value {
    fn_def(sym, vec![], &i32_ty(), vec![json!({"kind": "return", "expr": expr})])
}
fn bundle_json(cxx: bool, main_file: &str, recs: Vec<Value>, fns: Vec<Value>) -> String {
    let std = if cxx { "c++20" } else { "c11" };
    serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "tu_main_file": main_file,
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": cxx, "lang_standard": std
        },
        "records": recs, "functions": fns
    }))
    .expect("serialize bundle")
}
fn assert_err_kind(
    cxx: bool,
    recs: Vec<Value>,
    fns: Vec<Value>,
    expected_kind: &str,
    needle: &str,
) {
    let text = bundle_json(cxx, "edges.c", recs, fns);
    let err = lower_bundle_json_to_lean(&text, &EmitOptions::default()).expect_err(needle);
    assert_eq!(err.kind_name(), expected_kind, "wrong kind for `{needle}`: {err}");
    assert!(err.to_string().contains(needle), "expected `{needle}`, got `{err}`");
}

#[test]
fn cli_long_output_flag_and_exact_exit_codes() {
    struct TempDir(PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    let dir =
        TempDir(env::temp_dir().join(format!("anneal-lcpp-cli-edges-{}", std::process::id())));
    fs::create_dir_all(&dir.0).expect("create temp dir");
    let valid_bundle = dir.0.join("valid.json");
    let bad_schema = dir.0.join("bad_schema.json");
    let missing = dir.0.join("does_not_exist.json");
    let out_lean = dir.0.join("out.lean");
    let out_sha = dir.0.join("out.lean.sha256");

    let f = ret_fn("id_fn", int_lit("0", 32, true));
    fs::write(&valid_bundle, bundle_json(false, "edges.c", vec![], vec![f])).expect("write");
    fs::write(&bad_schema, "{}").expect("write bad schema");

    let bin = env!("CARGO_BIN_EXE_anneal-lower-cpp");
    // `--output` alias writes both the Lean output and `.sha256` sidecar.
    let ok = Command::new(bin)
        .args(["--output"])
        .arg(&out_lean)
        .arg(&valid_bundle)
        .output()
        .expect("run anneal-lower-cpp --output");
    assert!(ok.status.success(), "--output failed: {}", String::from_utf8_lossy(&ok.stderr));
    let lean = fs::read_to_string(&out_lean).expect("read out.lean");
    let sha = fs::read_to_string(&out_sha).expect("read out.lean.sha256");
    assert_eq!(sha, sha256sum_line(lean.as_bytes(), "out.lean"));

    // Unreadable input exits with status 1, while lowering errors exit with 2.
    let io_err = Command::new(bin).arg(&missing).output().expect("run missing input");
    assert_eq!(io_err.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&io_err.stderr).contains("cannot read"));

    let lower_err = Command::new(bin).arg(&bad_schema).output().expect("run bad schema");
    assert_eq!(lower_err.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&lower_err.stderr).contains("error:"));
}

#[test]
fn lean_emission_bit_xor_comment_split_may_alias_and_width_128() {
    assert_eq!(Width::W128.bits(), 128);

    let pass_i32 = json!({"kind": "direct_int", "bits": 32});
    let pass_ptr = json!({"kind": "direct_ptr"});
    let a = l2r(&i32_ty(), var_ref(1, true, Some(0), &i32_ty()));
    let b = l2r(&i32_ty(), var_ref(2, true, Some(1), &i32_ty()));
    let xor_expr = binary_expr("bit_xor", &i32_ty(), "prvalue", a, b);

    let mut xor_assign = binary_expr(
        "xor_assign",
        &i32_ty(),
        "prvalue",
        var_ref(1, true, Some(0), &i32_ty()),
        l2r(&i32_ty(), var_ref(2, true, Some(1), &i32_ty())),
    );
    xor_assign["compute_lhs_ty"] = i32_ty();
    xor_assign["compute_result_ty"] = i32_ty();

    let f_xor = fn_def(
        "xor_ops",
        vec![("a", i32_ty(), pass_i32.clone()), ("b", i32_ty(), pass_i32)],
        &i32_ty(),
        vec![
            json!({"kind": "expr_stmt", "expr": xor_assign}),
            json!({"kind": "return", "expr": xor_expr}),
        ],
    );
    let f_alias = fn_def(
        "alias_ptr_fn",
        vec![("p", ptr_ty(&i32_ty(), true), pass_ptr)],
        &void_ty(),
        vec![json!({"kind": "return"})],
    );

    let text = bundle_json(false, "dir/-main.c", vec![], vec![f_xor, f_alias]);
    let lean = lower_bundle_json_to_lean(&text, &EmitOptions::default()).expect("must lower");
    assert!(lean.contains("-- tu_main_file: dir/ -main.c"), "missing split `/-`:\n{lean}");
    assert!(
        lean.contains("CppStmt.assign ") && lean.matches("CppBinOp.bitXor").count() >= 2,
        "missing bitXor/xor_assign lowering:\n{lean}"
    );
    let alias_ty =
        "(CppTy.ptr (CppTy.int CppIntWidth.w32 Signedness.signed false) false false true)";
    assert!(lean.contains(alias_ty), "missing may_alias=true on CppTy.ptr:\n{lean}");
}

#[test]
fn raw_schema_method_kind_int_lit_ops_and_duplicate_records() {
    let mut bad_method = fn_def("m", vec![], &void_ty(), vec![json!({"kind": "return"})]);
    bad_method["method_kind"] = json!("bogus");
    assert_err_kind(true, vec![], vec![bad_method], "Schema", "unknown method_kind");

    let mismatched_lit = json!({
        "kind": "int_lit", "value_str": "1", "bits": 32,
        "signed": false, "ty": i32_ty(), "value_category": "prvalue"
    });
    assert_err_kind(
        false,
        vec![],
        vec![ret_fn("bad_lit", mismatched_lit)],
        "Schema",
        "bits/signed disagree with",
    );

    let bad_un = unary_expr("bogus", &i32_ty(), "prvalue", int_lit("1", 32, true));
    assert_err_kind(false, vec![], vec![ret_fn("bad_un", bad_un)], "Schema", "unknown unary op");

    let bad_bin =
        binary_expr("bogus", &i32_ty(), "prvalue", int_lit("1", 32, true), int_lit("2", 32, true));
    assert_err_kind(false, vec![], vec![ret_fn("bad_bin", bad_bin)], "Schema", "unknown binary op");

    assert_err_kind(
        false,
        vec![record_def("DupRec"), record_def("DupRec")],
        vec![],
        "Malformed",
        "duplicate record id",
    );
}

#[test]
fn lowering_member_rvalue_bounds_ssenf_incdec_and_casts() {
    // Non-arrow `.field` on a mismatched record base type fails closed.
    let bad_mem = json!({
        "kind": "member", "base": var_ref(1, false, None, &rec_ty("RecB")),
        "is_arrow": false, "field_name": "x", "record_id": "RecA",
        "field_idx": 0, "is_bitfield": false, "ty": i32_ty(), "value_category": "lvalue"
    });
    let f_mem = fn_def(
        "bad_member",
        vec![],
        &i32_ty(),
        vec![
            decl_stmt(1, "s", &rec_ty("RecB")),
            json!({"kind": "return", "expr": l2r(&i32_ty(), bad_mem)}),
        ],
    );
    assert_err_kind(
        false,
        vec![record_def("RecA"), record_def("RecB")],
        vec![f_mem],
        "Malformed",
        "`.x` on",
    );

    // Conditional lvalue used directly in an rvalue slot fails closed.
    let cond_b = json!({
        "kind": "bool_lit", "value": true, "ty": {"kind": "bool"}, "value_category": "prvalue"
    });
    let cond_lval = json!({
        "kind": "conditional", "cond": cond_b,
        "then_expr": var_ref(1, false, None, &i32_ty()),
        "else_expr": var_ref(1, false, None, &i32_ty()),
        "ty": i32_ty(), "value_category": "lvalue"
    });
    let f_lval = fn_def(
        "raw_lval",
        vec![],
        &i32_ty(),
        vec![decl_stmt(1, "x", &i32_ty()), json!({"kind": "return", "expr": cond_lval})],
    );
    assert_err_kind(true, vec![], vec![f_lval], "Malformed", "without lvalue-to-rvalue");

    // Out-of-range integer literal for i8 fails bounds validation.
    let f_oob = ret_fn(
        "oob_lit",
        cast_expr("integral_cast", &i32_ty(), "prvalue", int_lit("200", 8, true)),
    );
    assert_err_kind(false, vec![], vec![f_oob], "Malformed", "does not fit");

    // Unsequenced memory store inside increment operand fails SSENF.
    let ptr_i32 = ptr_ty(&i32_ty(), false);
    let pass_ptr = json!({"kind": "direct_ptr"});
    let deref_q = unary_expr(
        "deref",
        &i32_ty(),
        "lvalue",
        l2r(&ptr_i32, var_ref(2, true, Some(1), &ptr_i32)),
    );
    let idx_write = binary_expr("assign", &i32_ty(), "prvalue", deref_q, int_lit("0", 32, true));
    let sub = json!({
        "kind": "array_subscript", "base": l2r(&ptr_i32, var_ref(1, true, Some(0), &ptr_i32)),
        "idx": idx_write, "ty": i32_ty(), "value_category": "lvalue"
    });
    let f_inc = fn_def(
        "unseq_inc",
        vec![("p", ptr_i32.clone(), pass_ptr.clone()), ("q", ptr_i32, pass_ptr.clone())],
        &i32_ty(),
        vec![json!({"kind": "return", "expr": unary_expr("post_inc", &i32_ty(), "prvalue", sub)})],
    );
    assert_err_kind(false, vec![], vec![f_inc], "UnsequencedSideEffects", "increment/decrement");

    // Mismatched unary `-`, comparison, shift, and non-zero DerivedToBase fail.
    let bad_minus = unary_expr("minus", &int_ty(64, true), "prvalue", int_lit("1", 32, true));
    let f_minus = ret_fn("bad_minus", cast_expr("integral_cast", &i32_ty(), "prvalue", bad_minus));
    assert_err_kind(false, vec![], vec![f_minus], "Malformed", "unary operator");

    let bad_cmp =
        binary_expr("lt", &i32_ty(), "prvalue", int_lit("1", 32, true), int_lit("2", 32, false));
    assert_err_kind(false, vec![], vec![ret_fn("bad_cmp", bad_cmp)], "Malformed", "comparison");

    let bad_shl = binary_expr(
        "shl",
        &int_ty(64, true),
        "prvalue",
        int_lit("1", 32, true),
        int_lit("2", 32, true),
    );
    let f_shl = ret_fn("bad_shl", cast_expr("integral_cast", &i32_ty(), "prvalue", bad_shl));
    assert_err_kind(false, vec![], vec![f_shl], "Malformed", "shift");

    let d_ptr = ptr_ty(&rec_ty("D"), false);
    let d2b = json!({
        "kind": "cast", "cast_kind": "derived_to_base", "base_offset_bytes": 8,
        "sub": l2r(&d_ptr, var_ref(1, true, Some(0), &d_ptr)),
        "ty": ptr_ty(&rec_ty("B"), false), "value_category": "prvalue"
    });
    let f_d2b = fn_def(
        "nonzero_d2b",
        vec![("p", d_ptr, pass_ptr)],
        &void_ty(),
        vec![json!({"kind": "expr_stmt", "expr": d2b}), json!({"kind": "return"})],
    );
    assert_err_kind(
        true,
        vec![record_def("B"), record_def("D")],
        vec![f_d2b],
        "UnsupportedConstruct",
        "non-zero offset",
    );
}
