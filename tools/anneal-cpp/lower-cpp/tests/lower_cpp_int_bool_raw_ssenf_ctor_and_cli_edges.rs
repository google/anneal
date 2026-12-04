// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Integration tests for `anneal_lower_cpp` covering `int_to_bool` lowering,
//! raw JSON schema rejections, SSENF escaped-local and pre-increment lvalue
//! writes, undeclared callees, member field names, constructors, reference
//! bindings, variadic calls, and CLI `-o` sidecars.

use std::{env, fs, path::PathBuf, process::Command};

use anneal_lower_cpp::{lower_bundle_json_to_lean, EmitOptions, LowerError};
use serde_json::{json, Value};

fn int_ty() -> Value {
    json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false})
}
fn bool_ty() -> Value {
    json!({"kind": "bool"})
}
fn void_ty() -> Value {
    json!({"kind": "void"})
}
fn ptr_ty(pointee: &Value) -> Value {
    json!({
        "kind": "ptr", "pointee": pointee, "is_const": false,
        "is_restrict": false, "may_alias": false
    })
}
fn rec_ty(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}
fn int_lit(val: i64) -> Value {
    json!({
        "kind": "int_lit", "value_str": val.to_string(), "bits": 32,
        "signed": true, "ty": int_ty(), "value_category": "prvalue"
    })
}
fn var_ref(id: u32, ty: &Value) -> Value {
    json!({
        "kind": "var_ref", "var_id": id, "is_param": false,
        "ty": ty, "value_category": "lvalue"
    })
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
fn call_expr(sym: &str, args: Vec<Value>, param_is_ref: Value) -> Value {
    json!({
        "kind": "call", "callee_symbol": sym, "is_indirect": false,
        "args": args, "param_is_ref": param_is_ref, "ty": void_ty(),
        "value_category": "prvalue"
    })
}
fn ctor_expr(sym: &str, args: Vec<Value>, refs: &[bool], trivial: bool, copy: bool) -> Value {
    json!({
        "kind": "construct", "ctor_symbol": sym, "record_id": "S", "args": args,
        "param_is_ref": refs, "is_trivial": trivial, "is_copy_or_move": copy,
        "is_default": false, "zero_init": false, "is_const": false,
        "construction_kind": "complete", "ty": rec_ty("S"), "value_category": "prvalue"
    })
}
fn decl_stmt(id: u32, name: &str, ty: &Value, init: Option<Value>) -> Value {
    let mut s = json!({
        "kind": "decl_stmt", "var_id": id, "name": name,
        "ty": ty, "is_const": false, "is_ref": false
    });
    if let Some(val) = init {
        s["init"] = val;
    }
    s
}
fn expr_stmt(expr: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": expr})
}
fn ret_stmt(expr: Value) -> Value {
    json!({"kind": "return", "expr": expr})
}
fn fn_def(sym: &str, ret: &Value, stmts: Vec<Value>) -> Value {
    let rp = match ret["kind"].as_str() {
        Some("void") => json!({"kind": "ignore"}),
        Some("bool") => json!({"kind": "extend_int", "bits": 1}),
        _ => json!({"kind": "direct_int", "bits": 32}),
    };
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true, "is_definition": true,
        "is_variadic": false, "return_ty": ret, "params": [],
        "abi_witness": {"cc": "c", "param_passing": [], "return_passing": rp},
        "body_stmt": {"kind": "compound", "stmts": stmts}
    })
}
fn ext_fn(sym: &str, params: Vec<Value>, pass: Vec<Value>, variadic: bool, kind: &str) -> Value {
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true,
        "is_definition": false, "is_variadic": variadic, "method_kind": kind,
        "return_ty": void_ty(), "params": params,
        "abi_witness": {"cc": "c", "param_passing": pass, "return_passing": {"kind": "ignore"}}
    })
}
fn bundle_json(cxx: bool, recs: Vec<Value>, fns: Vec<Value>) -> String {
    let std = if cxx { "c++20" } else { "c11" };
    serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "tu_main_file": "edges.cpp",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": cxx, "lang_standard": std
        },
        "records": recs, "functions": fns
    }))
    .expect("serialize bundle")
}
fn lower_lean(cxx: bool, recs: Vec<Value>, fns: Vec<Value>) -> Result<String, LowerError> {
    lower_bundle_json_to_lean(&bundle_json(cxx, recs, fns), &EmitOptions::default())
}
fn assert_err(cxx: bool, recs: Vec<Value>, fns: Vec<Value>, needle: &str) {
    let msg = lower_lean(cxx, recs, fns).expect_err(needle).to_string();
    assert!(msg.contains(needle), "expected `{needle}`, got `{msg}`");
}

#[test]
fn int_to_bool_assign_and_raw_schema_rejections() {
    // Implicit `int -> bool` conversion lowers and renders `CppExpr.intToBool`.
    let assign_b = binary_expr(
        "assign",
        &bool_ty(),
        "lvalue",
        var_ref(1, &bool_ty()),
        cast_expr("int_to_bool", &bool_ty(), "prvalue", int_lit(1)),
    );
    let f = fn_def(
        "to_bool",
        &bool_ty(),
        vec![
            decl_stmt(1, "b", &bool_ty(), None),
            expr_stmt(assign_b),
            ret_stmt(l2r(&bool_ty(), var_ref(1, &bool_ty()))),
        ],
    );
    let lean = lower_lean(true, vec![], vec![f]).expect("int_to_bool must lower");
    assert!(lean.contains("(CppExpr.intToBool "), "missing CppExpr.intToBool in:\n{lean}");

    // Non-object root JSON fails schema check with `expected object`.
    let non_obj = lower_bundle_json_to_lean("123", &EmitOptions::default())
        .expect_err("non-object bundle must fail");
    assert!(non_obj.to_string().contains("expected object"), "unexpected error: {non_obj}");

    // `param_is_ref` rejects non-boolean elements and non-array values.
    for (param_is_ref, needle) in [
        (json!(["yes"]), "`param_is_ref` must hold booleans"),
        (json!(123), "field `param_is_ref` must be an array"),
    ] {
        let f = fn_def("caller", &void_ty(), vec![expr_stmt(call_expr("f", vec![], param_is_ref))]);
        assert_err(true, vec![], vec![f], needle);
    }

    // `is_definition: true` with `body_stmt: null` fails schema validation.
    let mut bad_def = fn_def("bad_def", &void_ty(), vec![]);
    bad_def["body_stmt"] = Value::Null;
    assert_err(false, vec![], vec![bad_def], "is_definition disagrees with body_stmt presence");
}

#[test]
fn ssenf_mem_escaped_write_and_preinc_lvalue_writes() {
    // `*p = (x = 2)` where `p = &x` rejects unsequenced store to escaped `x`.
    let p_ty = ptr_ty(&int_ty());
    let addr_x = unary_expr("addr_of", &p_ty, "prvalue", var_ref(1, &int_ty()));
    let deref_p = unary_expr("deref", &int_ty(), "lvalue", l2r(&p_ty, var_ref(2, &p_ty)));
    let x_write = l2r(
        &int_ty(),
        binary_expr("assign", &int_ty(), "lvalue", var_ref(1, &int_ty()), int_lit(2)),
    );
    let store_conflict = binary_expr("assign", &int_ty(), "lvalue", deref_p, x_write);
    let esc_fn = fn_def(
        "esc_mem",
        &int_ty(),
        vec![
            decl_stmt(1, "x", &int_ty(), Some(int_lit(0))),
            decl_stmt(2, "p", &p_ty, Some(addr_x)),
            expr_stmt(store_conflict),
            ret_stmt(int_lit(0)),
        ],
    );
    let err = lower_lean(true, vec![], vec![esc_fn]).expect_err("escaped write must conflict");
    assert!(matches!(err, LowerError::UnsequencedSideEffects { .. }), "got {err}");

    // `(++x = 1) + x` rejects unsequenced pre-increment lvalue modification.
    let preinc_x = unary_expr("pre_inc", &int_ty(), "lvalue", var_ref(1, &int_ty()));
    let assign_preinc =
        l2r(&int_ty(), binary_expr("assign", &int_ty(), "lvalue", preinc_x, int_lit(1)));
    let race_sum = binary_expr(
        "add",
        &int_ty(),
        "prvalue",
        assign_preinc,
        l2r(&int_ty(), var_ref(1, &int_ty())),
    );
    let preinc_fn = fn_def(
        "preinc_race",
        &int_ty(),
        vec![decl_stmt(1, "x", &int_ty(), Some(int_lit(0))), ret_stmt(race_sum)],
    );
    let preinc_err =
        lower_lean(true, vec![], vec![preinc_fn]).expect_err("pre-inc lvalue race must fail");
    assert!(matches!(preinc_err, LowerError::UnsequencedSideEffects { .. }), "got {preinc_err}");
}

#[test]
fn lower_undeclared_callee_field_name_and_ctor_edges() {
    let f_undecl = fn_def(
        "call_missing",
        &void_ty(),
        vec![expr_stmt(call_expr("undeclared_callee", vec![], json!([])))],
    );
    assert_err(
        false,
        vec![],
        vec![f_undecl],
        "callee `undeclared_callee` is not declared in the bundle",
    );

    let s_rec = json!({
        "id": "S", "is_union": false, "size_bytes": 4, "align_bytes": 4,
        "fields": [{"name": "a", "offset_bits": 0, "ty": int_ty(), "is_const": false}]
    });
    let bad_member = l2r(
        &int_ty(),
        json!({
            "kind": "member", "base": var_ref(1, &rec_ty("S")), "record_id": "S",
            "field_idx": 0, "field_name": "wrong", "is_arrow": false,
            "is_bitfield": false, "ty": int_ty(), "value_category": "lvalue"
        }),
    );
    let f_member = fn_def(
        "bad_field",
        &int_ty(),
        vec![decl_stmt(1, "s", &rec_ty("S"), None), ret_stmt(bad_member)],
    );
    assert_err(false, vec![s_rec.clone()], vec![f_member], "field #0 is `a`, not `wrong`");

    // Trivial copy constructor lowers to `CppStmt.assign` from source var.
    let copy_ctor = ctor_expr("S_copy", vec![var_ref(1, &rec_ty("S"))], &[true], true, true);
    let f_copy = fn_def(
        "copy_s",
        &void_ty(),
        vec![
            decl_stmt(1, "src", &rec_ty("S"), None),
            decl_stmt(2, "dst", &rec_ty("S"), Some(copy_ctor)),
        ],
    );
    let copy_lean =
        lower_lean(true, vec![s_rec.clone()], vec![f_copy]).expect("trivial copy must lower");
    assert!(copy_lean.contains("CppStmt.assign { base := 2, projs := [] } (CppTy.record \"S\")"));

    // Non-copy trivial constructor with arguments and ctor lacking `this` fail.
    let bad_triv = ctor_expr("S_triv_arg", vec![int_lit(1)], &[false], true, false);
    let f_triv =
        fn_def("bad_triv", &void_ty(), vec![decl_stmt(1, "d", &rec_ty("S"), Some(bad_triv))]);
    assert_err(
        true,
        vec![s_rec.clone()],
        vec![f_triv],
        "trivial constructor `S_triv_arg` with arguments",
    );

    let no_this = ext_fn("S_no_this", vec![], vec![], false, "ctor");
    let bad_nontriv = ctor_expr("S_no_this", vec![], &[], false, false);
    let f_no_this =
        fn_def("bad_nontriv", &void_ty(), vec![decl_stmt(1, "d", &rec_ty("S"), Some(bad_nontriv))]);
    assert_err(true, vec![s_rec], vec![f_no_this, no_this], "without `this`");
}

#[test]
fn lower_bitfield_ref_binding_and_variadic_call_rejections() {
    let bf_rec = json!({
        "id": "BF", "is_union": false, "size_bytes": 4, "align_bytes": 4,
        "fields": [{
            "name": "bits", "offset_bits": 0, "bit_width": 4,
            "ty": int_ty(), "is_const": false
        }]
    });
    let ref_callee = ext_fn(
        "take_ref",
        vec![json!({"name": "r", "ty": ptr_ty(&int_ty()), "is_const": false})],
        vec![json!({"kind": "direct_ptr"})],
        false,
        "free",
    );
    let bf_arg = json!({
        "kind": "member", "base": var_ref(1, &rec_ty("BF")), "record_id": "BF",
        "field_idx": 0, "field_name": "bits", "is_arrow": false,
        "is_bitfield": true, "ty": int_ty(), "value_category": "lvalue"
    });
    let f_bf = fn_def(
        "bind_bf",
        &void_ty(),
        vec![
            decl_stmt(1, "b", &rec_ty("BF"), None),
            expr_stmt(call_expr("take_ref", vec![bf_arg], json!([true]))),
        ],
    );
    assert_err(true, vec![bf_rec], vec![f_bf, ref_callee.clone()], "bound directly to a bit-field");

    // Reference parameter bound to mismatched pointee type fails closed.
    let f_mismatch = fn_def(
        "bind_mismatch",
        &void_ty(),
        vec![
            decl_stmt(1, "flag", &bool_ty(), None),
            expr_stmt(call_expr("take_ref", vec![var_ref(1, &bool_ty())], json!([true]))),
        ],
    );
    assert_err(true, vec![], vec![f_mismatch, ref_callee.clone()], "reference argument bound to");

    // Non-variadic call with wrong argument count fails closed.
    let f_arity = fn_def(
        "wrong_arity",
        &void_ty(),
        vec![expr_stmt(call_expr("take_ref", vec![], json!([])))],
    );
    assert_err(true, vec![], vec![f_arity, ref_callee], "with 0 arguments, expected 1");

    // Variadic function call fails closed.
    let var_callee = ext_fn(
        "logf",
        vec![json!({"name": "x", "ty": int_ty(), "is_const": false})],
        vec![json!({"kind": "direct_int", "bits": 32})],
        true,
        "free",
    );
    let f_var = fn_def(
        "call_var",
        &void_ty(),
        vec![expr_stmt(call_expr("logf", vec![int_lit(7)], json!([false])))],
    );
    assert_err(false, vec![], vec![f_var, var_callee], "call to variadic function");
}

#[test]
fn cli_output_writes_sha256_sidecar_and_usage_errors() {
    struct TempDir(PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    let dir = TempDir(env::temp_dir().join(format!("anneal-lower-cpp-cli-{}", std::process::id())));
    fs::create_dir_all(&dir.0).expect("create temp dir");
    let bundle_path = dir.0.join("bundle.json");
    let out_lean = dir.0.join("out.lean");
    let out_sha = dir.0.join("out.lean.sha256");

    let f = fn_def("id_zero", &int_ty(), vec![ret_stmt(int_lit(0))]);
    fs::write(&bundle_path, bundle_json(false, vec![], vec![f])).expect("write bundle");

    let bin = env!("CARGO_BIN_EXE_anneal-lower-cpp");
    let ok = Command::new(bin)
        .args(["-o"])
        .arg(&out_lean)
        .arg(&bundle_path)
        .output()
        .expect("run anneal-lower-cpp -o");
    assert!(ok.status.success(), "CLI -o failed: {}", String::from_utf8_lossy(&ok.stderr));

    let lean_text = fs::read_to_string(&out_lean).expect("read out.lean");
    let sha_text = fs::read_to_string(&out_sha).expect("read out.lean.sha256");
    let expected_sha =
        anneal_lower_common::digest::sha256sum_line(lean_text.as_bytes(), "out.lean");
    assert_eq!(sha_text, expected_sha);

    let bad = Command::new(bin).arg("--no-such-flag").output().expect("run bad flag");
    assert_eq!(bad.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad.stderr).contains("unexpected argument `--no-such-flag`"));
}
