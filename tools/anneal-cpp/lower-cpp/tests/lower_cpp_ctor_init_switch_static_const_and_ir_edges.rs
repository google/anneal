// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `raw::get_opt_str`, `has_address_dependent_ctor`,
//! `Program::lean` flags, `Expr::lean` literals, `bound_dtor` unwrapping,
//! array shape equality, compound `div_assign`/`shl_assign`, `switch`
//! `Label` recursion, `const` constructor temporary propagation,
//! `hoist_static_const` validation, and reference-initializer checks.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{BinOp, Expr, LocalDecl, Stmt, Terminator, Ty},
    lower_bundle_json, lower_bundle_json_to_lean, EmitOptions, LowerError, Options,
};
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
fn arr_ty(elem: &Value, len: u64) -> Value {
    json!({"kind": "array", "elem": elem, "len": len})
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
fn bool_lit(val: bool) -> Value {
    json!({"kind": "bool_lit", "value": val, "ty": bool_ty(), "value_category": "prvalue"})
}
fn var_ref(id: u32, ty: &Value) -> Value {
    json!({
        "kind": "var_ref", "var_id": id, "is_param": false,
        "ty": ty, "value_category": "lvalue"
    })
}
fn cast_node(kind: &str, ty: &Value, vcat: &str, is_const: bool, sub: Value) -> Value {
    json!({
        "kind": "cast", "cast_kind": kind, "ty": ty,
        "value_category": vcat, "is_const": is_const, "sub": sub
    })
}
fn init_list(ty: &Value, inits: &[Value], is_const: bool) -> Value {
    json!({
        "kind": "init_list", "ty": ty, "value_category": "prvalue",
        "is_const": is_const, "inits": inits
    })
}
fn decl_stmt(id: u32, ty: &Value, is_ref: bool, init: Option<Value>) -> Value {
    let mut s = json!({
        "kind": "decl_stmt", "var_id": id, "name": format!("v{id}"),
        "ty": ty, "is_const": false, "is_ref": is_ref
    });
    if let Some(e) = init {
        s["init"] = e;
    }
    s
}
fn static_const_decl(id: u32, ty: &Value, init: Option<Value>) -> Value {
    let mut s = json!({
        "kind": "decl_stmt", "var_id": id, "name": format!("k{id}"),
        "ty": ty, "is_const": true, "is_ref": false, "is_static_const": true
    });
    if let Some(e) = init {
        s["init"] = e;
    }
    s
}

fn fn_item(sym: &str, ret: &Value, params: &[Value], ppass: &[Value], stmts: &[Value]) -> Value {
    let rpass = match ret["kind"].as_str() {
        Some("void") => json!({"kind": "ignore"}),
        Some("bool") => json!({"kind": "direct_int", "bits": 1}),
        Some("ptr") => json!({"kind": "direct_ptr"}),
        _ => json!({"kind": "direct_int", "bits": 32}),
    };
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true,
        "is_definition": true, "is_variadic": false, "return_ty": ret,
        "params": params,
        "abi_witness": {"cc": "c", "param_passing": ppass, "return_passing": rpass},
        "body_stmt": {"kind": "compound", "stmts": stmts}
    })
}

fn fn0(sym: &str, ret: &Value, stmts: &[Value]) -> Value {
    fn_item(sym, ret, &[], &[], stmts)
}

fn ret0() -> Value {
    json!({"kind": "return", "expr": int_lit(0)})
}

fn bundle_json(char_signed: bool, strict_alias: bool, recs: &[Value], fns: &[Value]) -> String {
    serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "tu_main_file": "edge.cpp",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": char_signed,
            "strict_aliasing": strict_alias, "signed_overflow": "iso_ub",
            "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": true, "lang_standard": "c++20"
        },
        "records": recs, "functions": fns
    }))
    .expect("serialize bundle")
}

fn record_s(trivial: bool, addr_dep: bool) -> Value {
    json!({
        "id": "S", "is_union": false, "size_bytes": 4, "align_bytes": 4,
        "fields": [{"name": "x", "ty": int_ty(), "offset_bits": 0, "is_const": false}],
        "is_trivially_copyable": trivial,
        "has_address_dependent_ctor": addr_dep, "dtor_symbol": null
    })
}

fn lower_ok(recs: &[Value], fns: &[Value]) -> anneal_lower_cpp::ir::Program {
    lower_bundle_json(&bundle_json(true, true, recs, fns), &Options::default()).expect("lower")
}

fn expect_err(txt: &str) -> LowerError {
    lower_bundle_json(txt, &Options::default()).expect_err("expected error")
}

#[test]
fn get_opt_str_rejects_non_string_optional_field() {
    let mut bad_fn = fn0("f", &void_ty(), &[]);
    bad_fn["method_kind"] = json!(123);
    match expect_err(&bundle_json(true, true, &[], &[bad_fn])) {
        LowerError::Schema { detail } => {
            assert!(detail.contains("field `method_kind` must be a string or null"), "{detail}");
        }
        other => panic!("expected Schema error, got {other:?}"),
    }
}

#[test]
fn has_address_dependent_ctor_blocks_by_value_copy() {
    let rty = rec_ty("S");
    let ret_val = cast_node("lvalue_to_rvalue", &rty, "prvalue", false, var_ref(1, &rty));
    let f = fn0(
        "copy_addr_dep",
        &int_ty(),
        &[decl_stmt(1, &rty, false, None), decl_stmt(2, &rty, false, Some(ret_val)), ret0()],
    );
    match expect_err(&bundle_json(true, true, &[record_s(true, true)], &[f])) {
        LowerError::UnsupportedConstruct { detail } => {
            assert!(detail.contains("has an address-dependent constructor"), "{detail}");
        }
        other => panic!("expected UnsupportedConstruct, got {other:?}"),
    }
}

#[test]
fn lean_emit_preserves_policy_flags_bool_and_nullptr_pointee() {
    let f_bools = fn_item(
        "ret_bools",
        &bool_ty(),
        &[json!({"name": "flag", "ty": bool_ty(), "is_const": false, "is_this": false})],
        &[json!({"kind": "direct_int", "bits": 1})],
        &[json!({"kind": "return", "expr": bool_lit(true)})],
    );
    let nullptr_lit = json!({
        "kind": "nullptr_lit", "ty": {"kind": "nullptr_t"}, "value_category": "prvalue"
    });
    let f_null = fn_item(
        "ret_null",
        &ptr_ty(&int_ty()),
        &[],
        &[],
        &[json!({
            "kind": "return",
            "expr": cast_node("null_to_pointer", &ptr_ty(&int_ty()), "prvalue", false, nullptr_lit)
        })],
    );
    let txt = bundle_json(false, false, &[], &[f_bools, f_null]);
    let lean = lower_bundle_json_to_lean(&txt, &EmitOptions::default()).expect("emit lean");
    assert!(lean.contains("charIsSigned := false"), "{lean}");
    assert!(lean.contains("strictAliasing := false"), "{lean}");
    assert!(lean.contains("(CppExpr.constBool true)"), "{lean}");
    assert!(!lean.contains("(CppExpr.constBool false)"), "{lean}");
    let ptr_i32 =
        "(CppTy.ptr (CppTy.int CppIntWidth.w32 Signedness.signed false) false false false)";
    assert!(lean.contains(&format!("(CppExpr.nullPtr {ptr_i32})")), "{lean}");
}

#[test]
fn bound_dtor_unwraps_paren_and_expr_with_cleanups() {
    let rty = rec_ty("S");
    let dtor_sym = "_ZN1SD1Ev";
    let dtor_fn = fn_item(
        dtor_sym,
        &void_ty(),
        &[json!({"name": "this", "ty": ptr_ty(&rty), "is_const": false, "is_this": true})],
        &[json!({"kind": "direct_ptr"})],
        &[],
    );
    let bind = json!({
        "kind": "bind_temporary", "dtor_symbol": dtor_sym, "ty": rty,
        "value_category": "prvalue", "is_const": false,
        "sub": init_list(&rty, &[int_lit(7)], false)
    });
    let clean = json!({
        "kind": "expr_with_cleanups", "ty": rty, "value_category": "prvalue",
        "sub": {"kind": "paren", "ty": rty, "value_category": "prvalue", "sub": bind}
    });
    let mat = json!({
        "kind": "materialize_temporary", "ty": rty, "value_category": "xvalue",
        "is_const": false, "lifetime_extended": false, "dtor_symbol": null, "sub": clean
    });
    let mbr = json!({
        "kind": "member", "base": mat, "record_id": "S", "field_idx": 0,
        "field_name": "x", "is_arrow": false, "is_bitfield": false,
        "ty": int_ty(), "value_category": "xvalue"
    });
    let caller = fn0(
        "use_temp",
        &int_ty(),
        &[
            json!({
                "kind": "expr_stmt",
                "expr": {
                    "kind": "expr_with_cleanups", "ty": int_ty(), "value_category": "prvalue",
                    "sub": cast_node("lvalue_to_rvalue", &int_ty(), "prvalue", false, mbr)
                }
            }),
            ret0(),
        ],
    );
    let prog = lower_ok(&[record_s(false, false)], &[dtor_fn, caller]);
    let has_dtor_call = prog.bodies.iter().filter(|b| b.identity == "use_temp").any(|b| {
        b.blocks.iter().any(|blk| matches!(&blk.term, Terminator::Call(sym, ..) if sym == dtor_sym))
    });
    assert!(has_dtor_call, "expected bound_dtor cleanup call to {dtor_sym}");
}

#[test]
fn same_type_modulo_ptr_quals_handles_array_shapes_and_quals() {
    let run_arr = |lhs: &Value, rhs: &Value| {
        let noop = cast_node("noop", lhs, "lvalue", false, var_ref(1, lhs));
        let l2r = cast_node("lvalue_to_rvalue", rhs, "prvalue", false, noop);
        let f = fn0(
            "arr_cast",
            &int_ty(),
            &[decl_stmt(1, lhs, false, None), decl_stmt(2, rhs, false, Some(l2r)), ret0()],
        );
        lower_bundle_json(&bundle_json(true, true, &[], &[f]), &Options::default())
    };
    let mut c_int_ptr = ptr_ty(&int_ty());
    c_int_ptr["is_const"] = json!(true);
    let ok_lhs = ptr_ty(&arr_ty(&c_int_ptr, 2));
    let ok_rhs = ptr_ty(&arr_ty(&ptr_ty(&int_ty()), 2));
    assert!(run_arr(&ok_lhs, &ok_rhs).is_ok(), "nested ptr qual array noop should pass");

    let lhs_ty = ptr_ty(&arr_ty(&int_ty(), 2));
    for (rhs_ty, needle) in [
        (ptr_ty(&arr_ty(&int_ty(), 3)), ", 3)"),
        (ptr_ty(&arr_ty(&bool_ty(), 2)), "to Ptr(Array(Bool"),
    ] {
        match run_arr(&lhs_ty, &rhs_ty).expect_err("mismatched array noop") {
            LowerError::Malformed { detail } => assert!(
                detail.contains("no-op lvalue cast from")
                    && detail.contains("to Ptr(Array(")
                    && detail.contains(needle),
                "{detail}"
            ),
            other => panic!("expected Malformed, got {other:?}"),
        }
    }
}

#[test]
fn compound_assign_div_and_shl_and_switch_label_recursion() {
    let lhs = || var_ref(1, &int_ty());
    let mk_compound = |op: &str, rhs: Value| {
        json!({
            "kind": "expr_stmt",
            "expr": {
                "kind": "binary_op", "op": op, "lhs": lhs(), "rhs": rhs,
                "compute_lhs_ty": int_ty(), "compute_result_ty": int_ty(),
                "ty": int_ty(), "value_category": "lvalue"
            }
        })
    };
    let case1 = json!({"kind": "case", "value_str": "1", "sub": {"kind": "break"}});
    let sw = json!({
        "kind": "switch",
        "cond": cast_node("lvalue_to_rvalue", &int_ty(), "prvalue", false, lhs()),
        "body": {
            "kind": "compound",
            "stmts": [
                {"kind": "label", "label": "inside", "sub": case1},
                {"kind": "default", "sub": {"kind": "break"}}
            ]
        }
    });
    let f = fn0(
        "arith_and_switch",
        &int_ty(),
        &[
            decl_stmt(1, &int_ty(), false, Some(int_lit(8))),
            mk_compound("div_assign", int_lit(2)),
            mk_compound("shl_assign", int_lit(1)),
            sw,
            ret0(),
        ],
    );
    let prog = lower_ok(&[], &[f]);
    let mut ops = Vec::new();
    let mut has_case_one = false;
    for b in &prog.bodies[0].blocks {
        for s in &b.stmts {
            if let Stmt::Assign(_, _, Expr::Binary(op, ..)) = s {
                ops.push(*op);
            }
        }
        if let Terminator::Branch(Expr::Binary(BinOp::Eq, _, _, rhs), _, _) = &b.term {
            if matches!(rhs.as_ref(), Expr::ConstInt(_, _, _, 1)) {
                has_case_one = true;
            }
        }
    }
    assert_eq!(ops, vec![BinOp::Div, BinOp::Shl]);
    assert!(has_case_one, "expected case 1 branch from label-wrapped case");
}

#[test]
fn const_ctor_conversion_and_temp_value_preserve_const() {
    let rty = rec_ty("S");
    let ctor_conv = cast_node(
        "constructor_conversion",
        &rty,
        "prvalue",
        true,
        init_list(&rty, &[int_lit(5)], false),
    );
    let assign_stmt = json!({
        "kind": "expr_stmt",
        "expr": {
            "kind": "binary_op", "op": "assign", "lhs": var_ref(1, &rty),
            "rhs": ctor_conv, "ty": rty, "value_category": "lvalue"
        }
    });
    let f =
        fn0("const_ctor_temp", &int_ty(), &[decl_stmt(1, &rty, false, None), assign_stmt, ret0()]);
    let prog = lower_ok(&[record_s(true, false)], &[f]);
    let rec_temps: Vec<&LocalDecl> =
        prog.bodies[0].locals.iter().filter(|l| l.ty == Ty::Record("S".to_owned())).collect();
    assert_eq!(rec_temps.len(), 2, "expected var plus const temporary");
    assert!(rec_temps.iter().any(|l| l.is_const), "expected const temporary");
}

#[test]
fn hoist_static_const_and_ref_decl_guards() {
    for (stmts, needle) in [
        (vec![static_const_decl(1, &void_ty(), Some(int_lit(0)))], "of void type"),
        (
            vec![
                static_const_decl(7, &int_ty(), Some(int_lit(1))),
                static_const_decl(7, &int_ty(), Some(int_lit(2))),
            ],
            "local #7 declared twice",
        ),
        (vec![decl_stmt(3, &ptr_ty(&int_ty()), true, None)], "reference `v3` without initializer"),
    ] {
        match expect_err(&bundle_json(true, true, &[], &[fn0("bad", &void_ty(), &stmts)])) {
            LowerError::Malformed { detail } => assert!(detail.contains(needle), "{detail}"),
            other => panic!("expected Malformed, got {other:?}"),
        }
    }
}
