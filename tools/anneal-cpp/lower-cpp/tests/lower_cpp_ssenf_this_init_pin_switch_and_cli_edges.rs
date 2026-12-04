// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_lower_cpp`: SSENF escaped-var store vs
//! memory-write checks, `MaterializeTemporary` write collection, ctor `this`
//! observation in subscript/call/construct/`for`-body positions,
//! `init_may_leave_uninit` wrappers and conditionals, `pin_place` index
//! pinning, lvalue `Unsupported` and `Noop` unwrap bounds, prvalue `InitList`
//! calls, repeated `global_load`, `switch` case-after-decl, void discards,
//! condition compound literals, and CLI write errors.

#![forbid(unsafe_code)]

use std::{collections::HashSet, process::Command};

use anneal_lower_cpp::{
    ir::{Program, Proj, Stmt, Terminator},
    lower_bundle_json,
    raw::parse_expr,
    ssenf::collect_written_vars_expr,
    LowerError, Options,
};
use serde_json::{json, Value};

fn i32_t() -> Value {
    json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false})
}
fn bool_t() -> Value {
    json!({"kind": "bool"})
}
fn void_t() -> Value {
    json!({"kind": "void"})
}
fn ptr_t(p: &Value) -> Value {
    json!({"kind": "ptr", "pointee": p, "is_const": false,
           "is_restrict": false, "may_alias": false})
}
fn rec_t(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}
fn int_lit(v: i64) -> Value {
    json!({"kind": "int_lit", "value_str": v.to_string(), "bits": 32, "signed": true,
           "ty": i32_t(), "value_category": "prvalue"})
}
fn var_ref(id: u32, ty: &Value) -> Value {
    json!({"kind": "var_ref", "var_id": id, "is_param": false,
           "ty": ty, "value_category": "lvalue"})
}
fn decl(id: u32, name: &str, ty: Value, is_const: bool, init: Option<Value>) -> Value {
    let mut s = json!({"kind": "decl_stmt", "var_id": id, "name": name, "ty": ty,
                       "is_const": is_const, "is_ref": false});
    if let Some(i) = init {
        s["init"] = i;
    }
    s
}
fn expr_s(expr: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": expr})
}
fn addr_of(ty: Value, sub: Value) -> Value {
    json!({"kind": "unary_op", "op": "addr_of", "ty": ty, "value_category": "prvalue", "sub": sub})
}
fn cast(k: &str, ty: Value, sub: Value, cat: &str) -> Value {
    json!({"kind": "cast", "cast_kind": k, "ty": ty, "value_category": cat, "sub": sub})
}
fn lval_rval(ty: Value, sub: Value) -> Value {
    cast("lvalue_to_rvalue", ty, sub, "prvalue")
}
fn val_init(ty: Value) -> Value {
    json!({"kind": "implicit_value_init", "ty": ty, "value_category": "prvalue"})
}
fn bin(op: &str, lhs: Value, rhs: Value, ty: Value, cat: &str) -> Value {
    json!({"kind": "binary_op", "op": op, "lhs": lhs, "rhs": rhs, "ty": ty, "value_category": cat})
}
fn init_list(inits: Vec<Value>, ty: Value) -> Value {
    json!({"kind": "init_list", "inits": inits, "is_const": false,
           "ty": ty, "value_category": "prvalue"})
}
fn call_j(sym: &str, args: Vec<Value>, ty: Value) -> Value {
    let refs = vec![false; args.len()];
    json!({"kind": "call", "callee_symbol": sym, "is_indirect": false,
           "args": args, "param_is_ref": refs, "ty": ty, "value_category": "prvalue"})
}
fn field(name: &str, off: u64, ty: Value) -> Value {
    json!({"name": name, "offset_bits": off, "is_const": false, "ty": ty})
}
fn rec_def(id: &str, name: &str, sz: u64, align: u64, fields: Vec<Value>) -> Value {
    json!({"id": id, "name": name, "is_union": false, "size_bytes": sz,
           "align_bytes": align, "is_trivially_copyable": true, "fields": fields})
}
fn param(name: &str, ty: Value, is_this: bool) -> Value {
    json!({"name": name, "ty": ty, "is_const": false, "is_this": is_this})
}
fn fn_item(sym: &str, ret: &Value, params: &[Value], ppass: &[Value], stmts: &[Value]) -> Value {
    let rp = if ret["kind"] == "void" { "ignore" } else { "direct_int" };
    let rpass = if rp == "ignore" { json!({"kind": rp}) } else { json!({"kind": rp, "bits": 32}) };
    json!({"symbol": sym, "unmangled_name": sym, "is_extern_c": true, "is_definition": true,
           "is_variadic": false, "return_ty": ret, "params": params,
           "abi_witness": {"cc": "c", "param_passing": ppass, "return_passing": rpass},
           "body_stmt": {"kind": "compound", "stmts": stmts}})
}
fn ctor_fn(sym: &str, name: &str, params: &[Value], ppass: &[Value], stmts: &[Value]) -> Value {
    json!({"symbol": sym, "unmangled_name": name, "is_extern_c": true, "is_definition": true,
           "is_variadic": false, "method_kind": "ctor", "is_trivial": false, "return_ty": void_t(),
           "params": params, "abi_witness": {"cc": "c", "param_passing": ppass,
           "return_passing": {"kind": "ignore"}}, "ctor_inits": [],
           "body_stmt": {"kind": "compound", "stmts": stmts}})
}
fn fn0(sym: &str, ret: &Value, stmts: &[Value]) -> Value {
    fn_item(sym, ret, &[], &[], stmts)
}
fn bundle_with(cxx: bool, recs: &[Value], fns: &[Value]) -> String {
    let std = if cxx { "c++20" } else { "c11" };
    serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "tu_main_file": "edge.cpp", "records": recs, "functions": fns,
        "lang_policy": {"pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
                        "signed_overflow": "iso_ub", "fast_math": false,
                        "exceptions_enabled": false, "little_endian": true,
                        "is_cplusplus": cxx, "lang_standard": std}
    }))
    .expect("serialize bundle")
}
fn lower(cxx: bool, recs: &[Value], fns: &[Value]) -> Result<Program, LowerError> {
    lower_bundle_json(&bundle_with(cxx, recs, fns), &Options::default())
}
fn chk(cxx: bool, recs: &[Value], fns: &[Value], kind: &str, needle: &str) {
    let msg = match (kind, lower(cxx, recs, fns)) {
        ("unsup", Err(LowerError::UnsupportedConstruct { detail }))
        | ("malformed", Err(LowerError::Malformed { detail }))
        | ("unseq", Err(LowerError::UnsequencedSideEffects { detail })) => detail,
        (k, other) => panic!("expected {k} `{needle}`, got {other:?}"),
    };
    assert!(msg.contains(needle), "missing `{needle}` in `{msg}`");
}

#[test]
fn ssenf_escaped_var_store_and_materialize_temp_write_edges() {
    let ptr_i = ptr_t(&i32_t());
    let deref_p = json!({"kind": "unary_op", "op": "deref", "ty": i32_t(),
                         "value_category": "lvalue",
                         "sub": lval_rval(ptr_i.clone(), var_ref(2, &ptr_i))});
    let rhs_s = bin("assign", deref_p, int_lit(1), i32_t(), "prvalue");
    let unseq = fn0(
        "f",
        &void_t(),
        &[
            decl(1, "x", i32_t(), false, Some(int_lit(0))),
            decl(2, "p", ptr_i.clone(), false, Some(addr_of(ptr_i, var_ref(1, &i32_t())))),
            expr_s(bin("assign", var_ref(1, &i32_t()), rhs_s, i32_t(), "prvalue")),
        ],
    );
    chk(false, &[], &[unseq], "unseq", "unsequenced with a memory write");

    let mat_lhs = json!({"kind": "materialize_temporary", "is_const": false, "ty": i32_t(),
                         "value_category": "lvalue", "sub": var_ref(42, &i32_t())});
    let mat_e = bin("assign", mat_lhs.clone(), int_lit(1), i32_t(), "lvalue");
    let mat_assign = parse_expr(&mat_e).expect("parse mat assign");
    let mut written = HashSet::new();
    collect_written_vars_expr(&mat_assign, &mut written);
    assert!(written.contains(&42), "expected var 42 in written set: {written:?}");

    let mut static_decl = decl(42, "k", i32_t(), true, Some(int_lit(0)));
    static_decl["is_static_const"] = json!(true);
    let g = fn0("g", &void_t(), &[static_decl, expr_s(mat_e)]);
    chk(true, &[], &[g], "unsup", "is modified");
}

#[test]
fn ctor_this_observation_in_subscript_call_construct_and_for_body() {
    let (s_ty, p_ty) = (rec_t("struct.S"), rec_t("struct.P"));
    let (ptr_s, ptr_i) = (ptr_t(&s_ty), ptr_t(&i32_t()));
    let this_p = json!({"kind": "cxx_this", "ty": ptr_s, "value_category": "prvalue"});
    let this_x = json!({"kind": "member", "base": this_p, "record_id": "struct.S", "field_idx": 0,
                        "field_name": "x", "is_arrow": true, "is_bitfield": false,
                        "ty": i32_t(), "value_category": "lvalue"});
    let addr_x = addr_of(ptr_i.clone(), this_x.clone());
    let recs = [
        rec_def("struct.S", "S", 4, 4, vec![field("x", 0, i32_t())]),
        rec_def("struct.P", "P", 8, 8, vec![field("p", 0, ptr_i.clone())]),
    ];
    let use_s = fn0(
        "use_s",
        &void_t(),
        &[
            decl(1, "s", s_ty.clone(), false, None),
            expr_s(lval_rval(s_ty.clone(), var_ref(1, &s_ty))),
        ],
    );
    let p_arg = param("p", ptr_i.clone(), false);
    let take_ptr = fn_item(
        "take_ptr",
        &void_t(),
        std::slice::from_ref(&p_arg),
        &[json!({"kind": "direct_ptr"})],
        &[],
    );
    let p_param = json!({"kind": "var_ref", "var_id": 2, "is_param": true, "param_idx": 1,
                         "ty": ptr_i, "value_category": "lvalue"});
    let ne_null = bin(
        "ne",
        addr_x.clone(),
        json!({"kind": "nullptr_lit", "ty": {"kind": "nullptr_t"}, "value_category": "prvalue"}),
        bool_t(),
        "prvalue",
    );
    let sub_idx = json!({"kind": "conditional", "cond": ne_null, "then_expr": int_lit(0),
                         "else_expr": int_lit(1), "ty": i32_t(), "value_category": "prvalue"});
    let sub_this = expr_s(lval_rval(
        i32_t(),
        json!({
            "kind": "array_subscript", "base": lval_rval(ptr_i.clone(), p_param),
            "idx": sub_idx, "ty": i32_t(), "value_category": "lvalue"
        }),
    ));
    let call_obs = expr_s(call_j("take_ptr", vec![addr_x.clone()], void_t()));
    let construct_obs = expr_s(json!({
        "kind": "construct", "record_id": "struct.P", "ctor_symbol": "_ZN1PC2EPi",
        "args": [addr_x.clone()], "param_is_ref": [false], "is_trivial": true,
        "construction_kind": "complete", "is_const": false, "ty": p_ty, "value_category": "prvalue"
    }));
    let for_obs = json!({"kind": "for", "body": expr_s(addr_x)});
    let for_ok = json!({"kind": "for", "body": expr_s(lval_rval(i32_t(), this_x))});
    let c_params = [param("this", ptr_s, true), p_arg];
    let c_pass = [json!({"kind": "direct_ptr"}), json!({"kind": "direct_ptr"})];
    for stmt in [sub_this, call_obs, construct_obs, for_obs] {
        let ctor = ctor_fn("_ZN1SC2Ev", "S", &c_params, &c_pass, &[stmt]);
        chk(
            true,
            &recs,
            &[use_s.clone(), take_ptr.clone(), ctor],
            "unsup",
            "address-dependent constructor",
        );
    }
    let ok_ctor = ctor_fn("_ZN1SC2Ev", "S", &c_params, &c_pass, &[for_ok]);
    lower(true, &recs, &[use_s, take_ptr, ok_ctor])
        .expect("for-body value read of `this->x` must lower cleanly");
}

#[test]
fn init_may_leave_uninit_wrappers_conditional_and_rvalue_temp() {
    let (in_ty, out_ty) = (rec_t("struct.Inner"), rec_t("struct.Outer"));
    let f_out = vec![field("in", 0, in_ty.clone()), field("b", 32, i32_t())];
    let recs = [
        rec_def("struct.Inner", "Inner", 4, 4, vec![field("a", 0, i32_t())]),
        rec_def("struct.Outer", "Outer", 8, 4, f_out),
    ];
    let in_p = [param("this", ptr_t(&in_ty), true)];
    let in_ctor = ctor_fn("_ZN5InnerC2Ev", "Inner", &in_p, &[json!({"kind": "direct_ptr"})], &[]);
    let ctor_e = json!({
        "kind": "construct", "record_id": "struct.Inner", "ctor_symbol": "_ZN5InnerC2Ev",
        "args": [], "param_is_ref": [], "is_trivial": true, "is_default": true, "zero_init": false,
        "construction_kind": "complete", "is_const": false, "ty": in_ty, "value_category": "prvalue"
    });
    let wrapped = json!({"kind": "expr_with_cleanups", "ty": in_ty, "value_category": "prvalue",
                         "sub": ctor_e});
    let t_lit = json!({"kind": "bool_lit", "value": true, "ty": bool_t(),
                       "value_category": "prvalue"});
    let cond = json!({"kind": "conditional", "cond": t_lit, "ty": in_ty,
                      "value_category": "prvalue", "then_expr": ctor_e,
                      "else_expr": val_init(in_ty.clone())});
    let mk_fn = |sym: &str, f0: Value| {
        let il = init_list(vec![f0, val_init(i32_t())], out_ty.clone());
        fn0(sym, &void_t(), &[decl(1, "o", out_ty.clone(), false, Some(il))])
    };
    let xp = [param("x", in_ty.clone(), false)];
    let take_in =
        fn_item("take_in", &void_t(), &xp, &[json!({"kind": "direct_int", "bits": 32})], &[]);
    let prval_arg = init_list(vec![int_lit(7)], in_ty.clone());
    let call_prval =
        fn0("call_prval", &void_t(), &[expr_s(call_j("take_in", vec![prval_arg], void_t()))]);
    let fns = [
        in_ctor,
        take_in,
        mk_fn("f_wrap", wrapped),
        mk_fn("f_cond", cond),
        mk_fn("f_zero", val_init(in_ty)),
        call_prval,
    ];
    let prog = lower(true, &recs, &fns).expect("lower init_list and prvalue call arg");
    let has_outer_zero = |sym: &str| {
        prog.bodies.iter().find(|b| b.identity == sym).unwrap().blocks.iter().any(|blk| {
            blk.stmts
                .iter()
                .any(|st| matches!(st, Stmt::ZeroInit(p, _) if p.base == 1 && p.projs.is_empty()))
        })
    };
    assert!(!has_outer_zero("f_wrap"), "wrapper Construct must suppress Outer ZeroInit");
    assert!(!has_outer_zero("f_cond"), "conditional Construct arm must suppress Outer ZeroInit");
    assert!(has_outer_zero("f_zero"), "all-implicit dense Outer must emit ZeroInit");
}

#[test]
fn pin_place_index_lval_unsupported_noop_and_global_load_reuse() {
    let a_ty = json!({"kind": "array", "elem": i32_t(), "len": 2});
    let decay = cast("array_to_pointer_decay", ptr_t(&i32_t()), var_ref(1, &a_ty), "prvalue");
    let arr_sub = json!({"kind": "array_subscript", "base": decay, "ty": i32_t(),
                         "value_category": "lvalue",
                         "idx": lval_rval(i32_t(), var_ref(2, &i32_t()))});
    let idx_assign = fn0(
        "idx_pin",
        &void_t(),
        &[
            decl(1, "a", a_ty, false, None),
            decl(2, "i", i32_t(), false, Some(int_lit(0))),
            expr_s(lval_rval(i32_t(), bin("assign", arr_sub, int_lit(5), i32_t(), "lvalue"))),
        ],
    );
    let gref =
        json!({"kind": "global_ref", "symbol": "g", "ty": i32_t(), "value_category": "lvalue"});
    let two_g = fn0(
        "two_g",
        &i32_t(),
        &[json!({"kind": "return", "expr": bin("add",
        lval_rval(i32_t(), gref.clone()), lval_rval(i32_t(), gref), i32_t(), "prvalue")})],
    );
    let prog = lower(true, &[], &[idx_assign, two_g]).expect("lower idx_pin and two_g");
    let pin_body = prog.bodies.iter().find(|b| b.identity == "idx_pin").unwrap();
    assert!(
        pin_body.blocks.iter().any(|blk| blk.stmts.iter().any(|st| matches!(st,
        Stmt::Assign(p, _, _) if matches!(p.projs.as_slice(), [Proj::Index(_, i)] if *i > 2)))),
        "expected Proj::Index index local to be pinned into a fresh temporary (> 2)"
    );
    let g_body = prog.bodies.iter().find(|b| b.identity == "two_g").unwrap();
    let g_calls = g_body
        .blocks
        .iter()
        .filter(|b| matches!(&b.term, Terminator::Call(s, ..) if s == "anneal.global_load.g"))
        .count();
    assert_eq!(g_calls, 2, "expected two global_load calls for repeated scalar global read");

    let ptr_i = ptr_t(&i32_t());
    let u1_e = json!({"kind": "unsupported_expr", "desc": "custom lval unsup", "ty": i32_t(),
                      "value_category": "lvalue"});
    let u1 = fn0("u1", &void_t(), &[expr_s(addr_of(ptr_i.clone(), u1_e))]);
    let u2_e = addr_of(ptr_i, bin("add", int_lit(1), int_lit(2), i32_t(), "lvalue"));
    let u2 = fn0("u2", &void_t(), &[expr_s(u2_e)]);
    let noop_r = lval_rval(i32_t(), cast("noop", i32_t(), var_ref(1, &i32_t()), "prvalue"));
    let u3 =
        fn0("u3", &void_t(), &[decl(1, "x", i32_t(), false, Some(int_lit(0))), expr_s(noop_r)]);
    for (f, n) in [(u1, "custom lval unsup"), (u2, "lvalue form"), (u3, "lvalue form")] {
        chk(false, &[], &[f], "unsup", n);
    }
}

#[test]
fn switch_case_after_decl_void_discard_cond_cl_and_cli_write_error() {
    let sw_body = json!({"kind": "compound", "stmts": [
        decl(1, "x", i32_t(), false, Some(int_lit(0))),
        {"kind": "case", "value_str": "1", "sub": {"kind": "break"}}
    ]});
    let sw =
        fn0("sw", &void_t(), &[json!({"kind": "switch", "cond": int_lit(1), "body": sw_body})]);
    let void_null = json!({"kind": "nullptr_lit", "ty": void_t(), "value_category": "prvalue"});
    let vd = fn0("vd", &void_t(), &[expr_s(void_null)]);
    chk(false, &[], &[sw], "unsup", "label after a declaration");
    chk(false, &[], &[vd], "malformed", "discarded void expression");

    let a_ty = rec_t("struct.A");
    let a_rec = rec_def("struct.A", "A", 4, 4, vec![field("x", 0, i32_t())]);
    let cl = json!({"kind": "compound_literal", "is_file_scope": false, "is_const": false,
                    "ty": a_ty, "value_category": "lvalue",
                    "init": init_list(vec![int_lit(1)], a_ty.clone())});
    let cl_x = json!({"kind": "member", "record_id": "struct.A", "field_idx": 0, "field_name": "x",
                      "is_arrow": false, "is_bitfield": false, "ty": i32_t(),
                      "value_category": "lvalue", "base": cl});
    let if_s = json!({"kind": "if", "cond": lval_rval(i32_t(), cl_x),
                      "then_branch": {"kind": "null_stmt"}});
    chk(
        false,
        &[a_rec],
        &[fn0("ccl", &void_t(), &[if_s])],
        "unsup",
        "compound literal in a condition",
    );

    let dir = std::env::temp_dir().join(format!("anneal_lower_cpp_cli_err_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let in_p = dir.join("b.json");
    std::fs::write(&in_p, bundle_with(false, &[], &[fn0("ok", &void_t(), &[])])).expect("write");
    let out = Command::new(env!("CARGO_BIN_EXE_anneal-lower-cpp"))
        .args([in_p.to_str().unwrap(), "-o", dir.join("no/o.lean").to_str().unwrap()])
        .output()
        .expect("run anneal-lower-cpp");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out.status.code(), Some(1), "expected exit code 1");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("cannot write"), "missing `cannot write` in stderr: {err}");
}
