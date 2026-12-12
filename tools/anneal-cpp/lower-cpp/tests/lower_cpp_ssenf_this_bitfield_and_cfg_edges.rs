// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `raw` schema bounds, `ssenf` `ExprWithCleanups`
//! write collection, `this`-observation propagation in conditionals,
//! `InitList`, and `for` loops, bit-field and reference-member checks,
//! record value initialization/returning, and `noop` / `nullptr` lowering
//! edges.

#![forbid(unsafe_code)]

use std::collections::HashSet;

use anneal_lower_cpp::{
    ir::{Program, Stmt},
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
fn ref_t(p: &Value) -> Value {
    json!({"kind": "ref", "pointee": p, "is_const": false, "is_rvalue": false, "may_alias": false})
}
fn rec_t(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}
fn int_lit(v: i64) -> Value {
    json!({"kind": "int_lit", "value_str": v.to_string(), "bits": 32, "signed": true,
           "ty": i32_t(), "value_category": "prvalue"})
}
fn bool_lit(v: bool) -> Value {
    json!({"kind": "bool_lit", "value": v, "ty": bool_t(), "value_category": "prvalue"})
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
fn ret_s(expr: Value) -> Value {
    json!({"kind": "return", "expr": expr})
}
fn addr_of(ty: Value, sub: Value) -> Value {
    json!({"kind": "unary_op", "op": "addr_of", "ty": ty, "value_category": "prvalue", "sub": sub})
}
fn simple_rec(id: &str, name: &str, fname: &str, fty: Value) -> Value {
    json!({"id": id, "name": name, "is_union": false, "size_bytes": 8, "align_bytes": 8,
           "is_trivially_copyable": true,
           "fields": [{"name": fname, "offset_bits": 0, "is_const": false, "ty": fty}]})
}
fn call_v(sym: &str, args: Vec<Value>, refs: Vec<bool>, ty: Value) -> Value {
    json!({"kind": "call", "callee_symbol": sym, "is_indirect": false, "args": args,
           "param_is_ref": refs, "ty": ty, "value_category": "prvalue"})
}
fn fn_item(sym: &str, ret: &Value, params: &[Value], ppass: &[Value], stmts: &[Value]) -> Value {
    let rpass = match ret["kind"].as_str() {
        Some("void") => json!({"kind": "ignore"}),
        Some("ptr") => json!({"kind": "direct_ptr"}),
        Some("record") => json!({"kind": "indirect"}),
        _ => json!({"kind": "direct_int", "bits": 32}),
    };
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true,
        "is_definition": true, "is_variadic": false, "return_ty": ret, "params": params,
        "abi_witness": {"cc": "c", "param_passing": ppass, "return_passing": rpass},
        "body_stmt": {"kind": "compound", "stmts": stmts}
    })
}
fn val_init(ty: Value) -> Value {
    json!({"kind": "implicit_value_init", "ty": ty, "value_category": "prvalue"})
}
fn fn0(sym: &str, ret: &Value, stmts: &[Value]) -> Value {
    fn_item(sym, ret, &[], &[], stmts)
}
fn bundle_with(cxx: bool, recs: &[Value], fns: &[Value]) -> String {
    let std = if cxx { "c++20" } else { "c11" };
    serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "tu_main_file": "edge.cpp",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": cxx, "lang_standard": std
        },
        "records": recs, "functions": fns
    }))
    .expect("serialize bundle")
}
fn lower(cxx: bool, recs: &[Value], fns: &[Value]) -> Result<Program, LowerError> {
    lower_bundle_json(&bundle_with(cxx, recs, fns), &Options::default())
}
fn assert_malformed(res: Result<Program, LowerError>, label: &str, needle: &str) {
    match res {
        Err(LowerError::Malformed { detail }) => {
            assert!(detail.contains(needle), "{label}: missing `{needle}` in `{detail}`");
        }
        other => panic!("{label}: expected Malformed, got {other:?}"),
    }
}
fn assert_unsup(res: Result<Program, LowerError>, needle: &str) {
    match res {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains(needle), "missing `{needle}` in `{detail}`");
        }
        other => panic!("expected UnsupportedConstruct `{needle}`, got {other:?}"),
    }
}

#[test]
fn raw_schema_u32_overflow_and_non_array_records_errors() {
    let bad_records = bundle_with(false, &[], &[]).replace("\"records\":[]", "\"records\":{}");
    let huge_var_id = fn0(
        "f",
        &void_t(),
        &[json!({"kind": "decl_stmt", "var_id": u64::from(u32::MAX) + 1, "name": "x",
                 "ty": i32_t(), "is_const": false, "is_ref": false})],
    );
    for (bundle, needle) in [
        (bad_records, "must be an array"),
        (bundle_with(false, &[], &[huge_var_id]), "exceeds u32"),
    ] {
        match lower_bundle_json(&bundle, &Options::default()) {
            Err(LowerError::Schema { detail }) => {
                assert!(detail.contains(needle), "missing `{needle}` in `{detail}`");
            }
            other => panic!("expected Schema `{needle}`, got {other:?}"),
        }
    }
}

#[test]
fn ssenf_collect_written_vars_unwraps_expr_with_cleanups() {
    let clean_lhs = json!({"kind": "expr_with_cleanups", "ty": i32_t(),
                           "value_category": "lvalue", "sub": var_ref(42, &i32_t())});
    let assign_expr = parse_expr(&json!({
        "kind": "binary_op", "op": "assign", "lhs": clean_lhs.clone(),
        "rhs": int_lit(1), "ty": i32_t(), "value_category": "prvalue"
    }))
    .expect("parse ExprWithCleanups assign");
    let mut written = HashSet::new();
    collect_written_vars_expr(&assign_expr, &mut written);
    assert!(written.contains(&42), "expected var 42 in written set: {written:?}");

    let mut static_decl = decl(42, "k", i32_t(), true, Some(int_lit(0)));
    static_decl["is_static_const"] = json!(true);
    let static_mod = fn0(
        "f",
        &void_t(),
        &[
            static_decl,
            expr_s(json!({"kind": "binary_op", "op": "assign", "lhs": clean_lhs,
                          "rhs": int_lit(1), "ty": i32_t(), "value_category": "prvalue"})),
        ],
    );
    assert_unsup(lower(true, &[], &[static_mod]), "is modified");
}

#[test]
fn ctor_this_observation_in_lval_cond_init_list_and_for_loop() {
    let s_ty = rec_t("struct.S");
    let ptr_s = ptr_t(&s_ty);
    let ptr_i = ptr_t(&i32_t());
    let this_p = json!({"kind": "cxx_this", "ty": ptr_s, "value_category": "prvalue"});
    let s_rec = simple_rec("struct.S", "S", "x", i32_t());
    let p_rec = simple_rec("struct.P", "P", "r", ref_t(&i32_t()));
    let this_x = json!({"kind": "member", "base": this_p, "record_id": "struct.S", "field_idx": 0,
                        "field_name": "x", "is_arrow": true, "is_bitfield": false,
                        "ty": i32_t(), "value_category": "lvalue"});
    let addr_this_x = addr_of(ptr_i, this_x.clone());
    let use_s = fn0(
        "use_s",
        &void_t(),
        &[
            decl(1, "s", s_ty.clone(), false, None),
            expr_s(json!({"kind": "cast", "cast_kind": "lvalue_to_rvalue", "ty": s_ty,
                          "value_category": "prvalue", "sub": var_ref(1, &s_ty)})),
        ],
    );
    let cond_else_this = expr_s(json!({
        "kind": "conditional", "cond": bool_lit(true), "ty": i32_t(), "value_category": "lvalue",
        "then_expr": {"kind": "materialize_temporary", "is_const": false, "ty": i32_t(),
                      "value_category": "lvalue", "sub": int_lit(0)},
        "else_expr": this_x
    }));
    let init_list_obs = expr_s(json!({
        "kind": "init_list", "inits": [this_x], "is_const": false,
        "ty": rec_t("struct.P"), "value_category": "prvalue"
    }));
    let for_cond_obs = json!({
        "kind": "for",
        "cond": {"kind": "binary_op", "op": "ne", "lhs": addr_this_x,
                 "rhs": {"kind": "nullptr_lit", "ty": {"kind": "nullptr_t"},
                         "value_category": "prvalue"},
                 "ty": bool_t(), "value_category": "prvalue"},
        "body": {"kind": "null_stmt"}
    });
    let for_inc_obs = json!({"kind": "for", "inc": addr_this_x, "body": {"kind": "null_stmt"}});
    let read_this_x = expr_s(json!({
        "kind": "cast", "cast_kind": "lvalue_to_rvalue", "ty": i32_t(),
        "value_category": "prvalue", "sub": this_x
    }));
    let mk_ctor = |stmt: Value| {
        json!({
            "symbol": "_ZN1SC2Ev", "unmangled_name": "S", "is_extern_c": true,
            "is_definition": true, "is_variadic": false, "method_kind": "ctor",
            "is_trivial": false, "return_ty": void_t(),
            "params": [{"name": "this", "ty": ptr_s, "is_const": false, "is_this": true}],
            "abi_witness": {"cc": "c", "param_passing": [{"kind": "direct_ptr"}],
                            "return_passing": {"kind": "ignore"}},
            "ctor_inits": [], "body_stmt": {"kind": "compound", "stmts": [stmt]}
        })
    };

    for body_stmt in [cond_else_this, init_list_obs, for_cond_obs, for_inc_obs] {
        assert_unsup(
            lower(true, &[s_rec.clone(), p_rec.clone()], &[use_s.clone(), mk_ctor(body_stmt)]),
            "address-dependent constructor",
        );
    }
    lower(true, &[s_rec, p_rec], &[use_s, mk_ctor(read_this_x)])
        .expect("direct `this->x` value read must not mark ctor address-dependent");
}

#[test]
fn bitfield_ref_cast_missing_field_and_cond_lval_type_errors() {
    let s_rec = json!({
        "id": "struct.BF", "name": "BF", "is_union": false, "size_bytes": 16,
        "align_bytes": 8, "is_trivially_copyable": true,
        "fields": [
            {"name": "b", "offset_bits": 0, "bit_width": 3, "is_const": false, "ty": i32_t()},
            {"name": "r", "offset_bits": 64, "is_const": false, "ty": ref_t(&i32_t())}
        ]
    });
    let s_ty = rec_t("struct.BF");
    let mem = |idx: u32, name: &str, is_bf: bool| {
        json!({"kind": "member", "base": var_ref(1, &s_ty), "record_id": "struct.BF",
               "field_idx": idx, "field_name": name, "is_arrow": false,
               "is_bitfield": is_bf, "ty": i32_t(), "value_category": "lvalue"})
    };
    let cases = [
        (
            "move bitfield",
            addr_of(
                ptr_t(&i32_t()),
                json!({"kind": "call", "callee_symbol": "_ZSt4moveIRi", "is_indirect": false,
                       "is_builtin": true, "returns_ref": true, "args": [mem(0, "b", true)],
                       "param_is_ref": [true], "ty": i32_t(), "value_category": "lvalue"}),
            ),
            "bound directly to a bit-field",
        ),
        ("ref member bitfield", mem(1, "r", true), "marked as bit-field"),
        ("missing bitfield", mem(0, "wrong", true), "has no bit-field `wrong`"),
        (
            "cond lval mismatch",
            addr_of(
                ptr_t(&i32_t()),
                json!({"kind": "conditional", "cond": bool_lit(true), "ty": i32_t(),
                       "value_category": "lvalue", "then_expr": var_ref(2, &bool_t()),
                       "else_expr": var_ref(3, &i32_t())}),
            ),
            "conditional lvalue arm",
        ),
    ];

    for (label, expr, needle) in cases {
        let f = fn0(
            "f",
            &void_t(),
            &[
                decl(1, "s", s_ty.clone(), false, None),
                decl(2, "flag", bool_t(), false, None),
                decl(3, "n", i32_t(), false, None),
                expr_s(expr),
            ],
        );
        assert_malformed(lower(true, std::slice::from_ref(&s_rec), &[f]), label, needle);
    }
}

#[test]
fn record_value_init_construct_rvalue_and_return_init_into() {
    let (a_rec, b_rec) =
        (simple_rec("struct.A", "A", "x", i32_t()), simple_rec("struct.B", "B", "y", i32_t()));
    let (a_ty, b_ty) = (rec_t("struct.A"), rec_t("struct.B"));
    let take_a = fn_item(
        "take_a",
        &void_t(),
        &[json!({"name": "a", "ty": a_ty, "is_const": false, "is_this": false})],
        &[json!({"kind": "direct_int", "bits": 32})],
        &[],
    );
    let a_ctor = json!({
        "symbol": "_ZN1AC2Ev", "unmangled_name": "A", "is_extern_c": true,
        "is_definition": true, "is_variadic": false, "method_kind": "ctor",
        "is_trivial": true, "return_ty": void_t(),
        "params": [{"name": "this", "ty": ptr_t(&a_ty), "is_const": false, "is_this": true}],
        "abi_witness": {"cc": "c", "param_passing": [{"kind": "direct_ptr"}],
                        "return_passing": {"kind": "ignore"}},
        "body_stmt": {"kind": "compound", "stmts": []}
    });
    let use_rvals = fn0(
        "use_rvals",
        &a_ty,
        &[
            expr_s(call_v("take_a", vec![val_init(a_ty.clone())], vec![false], void_t())),
            expr_s(call_v(
                "take_a",
                vec![json!({"kind": "construct", "record_id": "struct.A",
                            "ctor_symbol": "_ZN1AC2Ev", "args": [], "param_is_ref": [],
                            "is_trivial": true, "construction_kind": "complete",
                            "is_const": false, "ty": a_ty, "value_category": "prvalue"})],
                vec![false],
                void_t(),
            )),
            ret_s(json!({"kind": "init_list", "inits": [int_lit(9)], "is_const": false,
                         "ty": a_ty, "value_category": "prvalue"})),
        ],
    );
    let prog = lower(true, &[a_rec.clone(), b_rec.clone()], &[take_a.clone(), a_ctor, use_rvals])
        .expect("lower record rvalues and return init_list");
    let ret_body = prog.bodies.iter().find(|b| b.identity == "use_rvals").expect("use_rvals");
    assert!(
        ret_body.blocks.iter().any(|blk| {
            blk.stmts
                .iter()
                .any(|st| matches!(st, Stmt::Assign(p, ..) if p.base == 0 && !p.projs.is_empty()))
        }),
        "expected in-place _0 field initialization in return init_list"
    );

    let bad_nullptr = fn0(
        "f",
        &ptr_t(&i32_t()),
        &[ret_s(
            json!({"kind": "nullptr_lit", "ty": ptr_t(&i32_t()), "value_category": "prvalue"}),
        )],
    );
    let bad_noop = fn0(
        "f",
        &void_t(),
        &[expr_s(call_v(
            "take_a",
            vec![json!({"kind": "cast", "cast_kind": "noop", "is_const": true, "ty": a_ty,
                        "value_category": "prvalue", "sub": val_init(b_ty)})],
            vec![false],
            void_t(),
        ))],
    );
    for (label, f, needle) in [
        ("nullptr non-nullptr_t", bad_nullptr, "not `std::nullptr_t`"),
        ("const noop cast mismatch", bad_noop, "noop cast"),
    ] {
        assert_malformed(
            lower(true, &[a_rec.clone(), b_rec.clone()], &[take_a.clone(), f]),
            label,
            needle,
        );
    }

    let arr_val_init = fn0(
        "f",
        &void_t(),
        &[expr_s(val_init(json!({"kind": "array", "elem": i32_t(), "len": 2})))],
    );
    assert_unsup(lower(true, &[], &[arr_val_init]), "value-initialization of");
}
