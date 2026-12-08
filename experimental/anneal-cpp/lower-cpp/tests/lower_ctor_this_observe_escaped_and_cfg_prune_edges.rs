// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for constructor `this`-observation propagation,
//! `collect_escaped_stmt`, `collect_static_consts`, and `finish`/`prune` CFG
//! cleanup and diagnostics in `anneal_lower_cpp`.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{Program, Terminator},
    lower_bundle_json, LowerError, Options,
};
use serde_json::{json, Value};

#[derive(Clone, Copy, Debug)]
enum Expect {
    Unsupported,
    Malformed,
    Unsequenced,
}

fn int_ty() -> Value {
    json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false})
}
fn void_ty() -> Value {
    json!({"kind": "void"})
}
fn null_stmt() -> Value {
    json!({"kind": "null_stmt"})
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
    json!({"kind": "bool_lit", "value": val, "ty": {"kind": "bool"}, "value_category": "prvalue"})
}
fn local_ref(id: u32, ty: &Value) -> Value {
    json!({
        "kind": "var_ref", "var_id": id, "is_param": false,
        "ty": ty, "value_category": "lvalue"
    })
}
fn this_expr(rec_p: &Value) -> Value {
    json!({"kind": "cxx_this", "ty": rec_p, "value_category": "prvalue"})
}
fn unary_expr(op: &str, ty: &Value, vcat: &str, sub: Value) -> Value {
    json!({"kind": "unary_op", "op": op, "sub": sub, "ty": ty, "value_category": vcat})
}
fn bin_op(op: &str, lhs: Value, rhs: Value, ty: &Value) -> Value {
    json!({
        "kind": "binary_op", "op": op, "lhs": lhs, "rhs": rhs,
        "ty": ty, "value_category": "prvalue"
    })
}
fn member_expr(base: Value, ty: &Value, rec: &str, idx: u32, name: &str, arrow: bool) -> Value {
    json!({
        "kind": "member", "base": base, "record_id": rec, "field_idx": idx,
        "field_name": name, "is_arrow": arrow, "is_bitfield": false,
        "ty": ty, "value_category": "lvalue"
    })
}
fn cast_expr(kind: &str, ty: &Value, vcat: &str, sub: Value) -> Value {
    json!({"kind": "cast", "cast_kind": kind, "sub": sub, "ty": ty, "value_category": vcat})
}
fn l2r_expr(ty: &Value, sub: Value) -> Value {
    cast_expr("lvalue_to_rvalue", ty, "prvalue", sub)
}
fn call_fn(
    sym: &str,
    ind: bool,
    obj: Option<(Value, bool)>,
    args: &[Value],
    refs: &[bool],
) -> Value {
    let mut call = json!({
        "kind": "call", "callee_symbol": sym, "is_indirect": ind,
        "args": args, "param_is_ref": refs, "ty": void_ty(), "value_category": "prvalue"
    });
    if let Some((implicit_obj, is_ptr)) = obj {
        call["implicit_object"] = implicit_obj;
        call["implicit_object_is_ptr"] = json!(is_ptr);
    }
    call
}
fn decl_stmt(id: u32, ty: &Value, init: Option<Value>) -> Value {
    let mut stmt = json!({
        "kind": "decl_stmt", "var_id": id, "name": format!("v{id}"),
        "ty": ty, "is_const": false, "is_ref": false
    });
    if let Some(val) = init {
        stmt["init"] = val;
    }
    stmt
}
fn expr_stmt(expr: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": expr})
}
fn ret_stmt(expr: Value) -> Value {
    json!({"kind": "return", "expr": expr})
}
fn fn_def(sym: &str, ret: &Value, stmts: &[Value]) -> Value {
    let rp = if ret["kind"] == "void" {
        json!({"kind": "ignore"})
    } else {
        json!({"kind": "direct_int", "bits": 32})
    };
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true, "is_definition": true,
        "is_variadic": false, "return_ty": ret, "params": [],
        "abi_witness": {"cc": "c", "param_passing": [], "return_passing": rp},
        "body_stmt": {"kind": "compound", "stmts": stmts}
    })
}
fn ctor_def(sub_p: &Value, trivial: bool, inits: &[Value], stmts: &[Value]) -> Value {
    json!({
        "symbol": "_ZN1SC2Ev", "unmangled_name": "S", "is_extern_c": true,
        "is_definition": true, "is_variadic": false, "method_kind": "ctor",
        "is_trivial": trivial, "return_ty": void_ty(),
        "params": [{"name": "this", "ty": sub_p, "is_const": false, "is_this": true}],
        "abi_witness": {
            "cc": "c", "param_passing": [{"kind": "direct_ptr"}],
            "return_passing": {"kind": "ignore"}
        },
        "ctor_inits": inits, "body_stmt": {"kind": "compound", "stmts": stmts}
    })
}
fn run_lower(cxx: bool, recs: &[Value], fns: &[Value]) -> Result<Program, LowerError> {
    let std = if cxx { "c++20" } else { "c11" };
    let bundle = json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "tu_main_file": "edge.cpp",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": cxx, "lang_standard": std
        },
        "records": recs, "functions": fns
    });
    let text = serde_json::to_string(&bundle).expect("serialize bundle");
    lower_bundle_json(&text, &Options::default())
}
fn lower_ok(cxx: bool, recs: &[Value], fns: &[Value]) -> Program {
    run_lower(cxx, recs, fns).unwrap_or_else(|e| panic!("expected Ok: {e:?}"))
}
fn lower_err(cxx: bool, recs: &[Value], fns: &[Value], expected: Expect, needle: &str) {
    let err = run_lower(cxx, recs, fns).expect_err("expected error");
    let detail = match (&err, expected) {
        (LowerError::UnsupportedConstruct { detail }, Expect::Unsupported) => detail,
        (LowerError::Malformed { detail }, Expect::Malformed) => detail,
        (LowerError::UnsequencedSideEffects { detail }, Expect::Unsequenced) => detail,
        _ => panic!("expected {expected:?}, got {err:?} (wanted `{needle}`)"),
    };
    assert!(detail.contains(needle), "missing `{needle}` in `{detail}`");
}
fn check_void_err(cxx: bool, recs: &[Value], stmts: &[Value], expected: Expect, needle: &str) {
    lower_err(cxx, recs, &[fn_def("f", &void_ty(), stmts)], expected, needle);
}

#[test]
fn ctor_this_observation_positive_and_negative_cases() {
    let i32_t = int_ty();
    let arr2 = arr_ty(&i32_t, 2);
    let rec_s = rec_ty("struct.S");
    let ptr_s = ptr_ty(&rec_s);
    let ptr_i32 = ptr_ty(&i32_t);
    let this_p = this_expr(&ptr_s);
    let ref_s = json!({
        "kind": "ref", "pointee": rec_s, "is_const": false, "is_rvalue": false, "may_alias": false
    });
    let s_rec = json!({
        "id": "struct.S", "name": "S", "is_union": false, "size_bytes": 16,
        "align_bytes": 4, "is_trivially_copyable": true,
        "bases": [{"record_id": "struct.B"}],
        "fields": [
            {"name": "x", "offset_bits": 0, "is_const": false, "ty": i32_t},
            {"name": "arr", "offset_bits": 32, "is_const": false, "ty": arr2},
            {"name": "r", "offset_bits": 96, "is_const": false, "ty": ref_s}
        ]
    });
    let b_rec = json!({
        "id": "struct.B", "name": "B", "is_union": false, "size_bytes": 4,
        "align_bytes": 4, "is_trivially_copyable": true, "fields": []
    });
    let use_s = fn_def(
        "use_s",
        &void_ty(),
        &[decl_stmt(1, &rec_s, None), expr_stmt(l2r_expr(&rec_s, local_ref(1, &rec_s)))],
    );
    let recs = [s_rec, b_rec];

    // Negative: `this->x`, `this->arr[0]`, and `is_trivial` remain copyable.
    let mem_x = member_expr(this_p.clone(), &i32_t, "struct.S", 0, "x", true);
    let mem_arr = member_expr(this_p.clone(), &arr2, "struct.S", 1, "arr", true);
    let decay_arr = cast_expr("array_to_pointer_decay", &ptr_i32, "prvalue", mem_arr);
    let arr_at = |idx: Value| {
        json!({
            "kind": "array_subscript", "base": decay_arr.clone(),
            "idx": idx, "ty": i32_t, "value_category": "lvalue"
        })
    };
    for ok_ctor in [
        ctor_def(&ptr_s, false, &[], &[expr_stmt(l2r_expr(&i32_t, mem_x.clone()))]),
        ctor_def(&ptr_s, false, &[], &[expr_stmt(l2r_expr(&i32_t, arr_at(int_lit(0))))]),
        ctor_def(&ptr_s, true, &[], &[expr_stmt(this_p.clone())]),
    ] {
        lower_ok(true, &recs, &[use_s.clone(), ok_ctor]);
    }

    // Positive: observing `this` blocks copying `struct.S` by value.
    let use_x_ref = call_fn("use_s", false, None, std::slice::from_ref(&mem_x), &[true]);
    let rec_b = rec_ty("struct.B");
    let mut ref_decl = decl_stmt(9, &i32_t, Some(mem_x.clone()));
    ref_decl["is_ref"] = json!(true);
    let ctors = [
        unary_expr("addr_of", &ptr_i32, "prvalue", mem_x.clone()),
        decay_arr.clone(),
        arr_at(use_x_ref.clone()),
        json!({
            "kind": "cast", "cast_kind": "derived_to_base", "base_offset_bytes": 0,
            "sub": mem_x.clone(), "ty": rec_b, "value_category": "lvalue"
        }),
        json!({
            "kind": "init_list", "inits": [], "array_filler": this_p,
            "is_const": false, "ty": arr_ty(&ptr_s, 1), "value_category": "prvalue"
        }),
        call_fn("use_s", true, None, std::slice::from_ref(&mem_x), &[false]),
        call_fn("use_s", false, Some((mem_x.clone(), false)), &[], &[]),
        call_fn("use_s", false, Some((this_p.clone(), true)), &[], &[]),
        use_x_ref.clone(),
        json!({
            "kind": "construct", "record_id": "struct.B", "ctor_symbol": "_ZN1BC2Ev",
            "args": [mem_x.clone()], "param_is_ref": [true], "is_trivial": true,
            "is_const": false, "ty": rec_b, "value_category": "prvalue"
        }),
    ]
    .into_iter()
    .map(expr_stmt)
    .chain([
        ref_decl,
        json!({
            "kind": "if", "cond": bool_lit(true), "then_branch": null_stmt(),
            "else_branch": expr_stmt(this_p.clone())
        }),
        json!({"kind": "for", "init": expr_stmt(this_p.clone()), "body": null_stmt()}),
        json!({
            "kind": "switch", "cond": int_lit(1),
            "body": {"kind": "case", "value_str": "1", "sub": expr_stmt(this_p.clone())}
        }),
        json!({"kind": "while", "cond": bool_lit(false), "body": expr_stmt(this_p)}),
    ])
    .map(|st| ctor_def(&ptr_s, false, &[], &[st]))
    .chain(
        [
            json!({
                "kind": "field", "record_id": "struct.S", "field_idx": 2,
                "field_name": "r", "init": mem_x.clone()
            }),
            json!({"kind": "base", "record_id": "struct.B", "offset_bytes": 0, "init": use_x_ref}),
            json!({
                "kind": "base", "record_id": "struct.B", "offset_bytes": 4,
                "init": {"kind": "implicit_value_init", "ty": rec_b, "value_category": "prvalue"}
            }),
            json!({"kind": "other", "desc": "delegating"}),
        ]
        .map(|ci| ctor_def(&ptr_s, false, &[ci], &[])),
    );
    let msg = "address-dependent constructor";
    for ctor in ctors {
        lower_err(true, &recs, &[use_s.clone(), ctor], Expect::Unsupported, msg);
    }
}

#[test]
fn escaped_vars_and_static_const_collection_edges() {
    let i32_t = int_ty();
    let ptr_i32 = ptr_ty(&i32_t);
    let addr_x = unary_expr("addr_of", &ptr_i32, "prvalue", local_ref(1, &i32_t));
    let set_p = bin_op("assign", local_ref(2, &ptr_i32), addr_x, &ptr_i32);
    let comma_z = bin_op("comma", set_p.clone(), int_lit(0), &i32_t);
    let asg_x = bin_op("assign", local_ref(1, &i32_t), int_lit(1), &i32_t);
    let ptr_r = l2r_expr(&ptr_i32, local_ref(2, &ptr_i32));
    let deref_p = l2r_expr(&i32_t, unary_expr("deref", &i32_t, "lvalue", ptr_r));
    let race = bin_op("add", asg_x, deref_p, &i32_t);
    let d1 = decl_stmt(1, &i32_t, Some(int_lit(0)));
    let d2 = decl_stmt(2, &ptr_i32, None);
    let i32_fn = |stmts: &[Value]| fn_def("f", &i32_t, stmts);
    for ctrl in [
        json!({"kind": "for", "cond": comma_z.clone(), "body": null_stmt()}),
        json!({"kind": "for", "inc": set_p.clone(), "body": null_stmt()}),
        json!({"kind": "while", "cond": comma_z.clone(), "body": null_stmt()}),
        json!({"kind": "switch", "cond": comma_z, "body": null_stmt()}),
        json!({
            "kind": "switch", "cond": int_lit(0),
            "body": {"kind": "case", "value_str": "0", "sub": expr_stmt(set_p)}
        }),
    ] {
        let f = i32_fn(&[d1.clone(), d2.clone(), ctrl, ret_stmt(race.clone())]);
        lower_err(false, &[], &[f], Expect::Unsequenced, "writes memory");
    }
    // Static-const collection across control flow and constant expressions.
    let cond_init = json!({
        "kind": "conditional", "cond": bool_lit(true),
        "then_expr": bin_op("add", int_lit(3), int_lit(4), &i32_t),
        "else_expr": int_lit(0), "ty": i32_t, "value_category": "prvalue"
    });
    let mk_sc = |id: u32, val: Value| {
        json!({
            "kind": "decl_stmt", "var_id": id, "name": format!("s{id}"),
            "ty": i32_t, "is_const": true, "is_static_const": true, "init": val
        })
    };
    let read_v = |id| l2r_expr(&i32_t, local_ref(id, &i32_t));
    let for_sc = json!({
        "kind": "for", "init": mk_sc(5, cond_init),
        "cond": bool_lit(false), "body": null_stmt()
    });
    let if_sc = json!({
        "kind": "if", "cond": bool_lit(false),
        "then_branch": null_stmt(), "else_branch": mk_sc(6, int_lit(1))
    });
    let wh_sc = json!({"kind": "while", "cond": bool_lit(false), "body": mk_sc(7, int_lit(2))});
    let sum = bin_op("add", read_v(5), bin_op("add", read_v(6), read_v(7), &i32_t), &i32_t);
    lower_ok(false, &[], &[i32_fn(&[for_sc, if_sc, wh_sc, ret_stmt(sum)])]);
}

#[test]
fn finish_goto_case_and_cfg_prune_edges() {
    let i32_t = int_ty();
    let goto_s = |lbl: &str| json!({"kind": "goto", "label": lbl});
    let lbl_s = |lbl: &str| json!({"kind": "label", "label": lbl, "sub": null_stmt()});
    // Non-void fall-off emits Terminator::Unreachable.
    let p_fall = lower_ok(false, &[], &[fn_def("f", &i32_t, &[])]);
    assert!(matches!(p_fall.bodies[0].blocks.last().expect("bb").term, Terminator::Unreachable));
    // Goto diagnostics, duplicate label, dtor-live goto, and bare case.
    check_void_err(false, &[], &[goto_s("missing")], Expect::Malformed, "without a matching label");
    let g_across = [goto_s("t"), decl_stmt(1, &i32_t, None), lbl_s("t")];
    check_void_err(false, &[], &g_across, Expect::Unsupported, "`goto t` across a declaration");
    check_void_err(false, &[], &[lbl_s("d"), lbl_s("d")], Expect::Malformed, "defined twice");
    let d_rec = json!({
        "id": "struct.D", "name": "D", "is_union": false, "size_bytes": 4,
        "align_bytes": 4, "dtor_symbol": "_ZN1DD1Ev", "fields": []
    });
    let mut dtor_v = decl_stmt(1, &rec_ty("struct.D"), None);
    dtor_v["dtor_symbol"] = json!("_ZN1DD1Ev");
    let dtor_g = [dtor_v, goto_s("out"), lbl_s("out")];
    check_void_err(true, &[d_rec], &dtor_g, Expect::Unsupported, "non-trivial destructor is live");
    let bare_case = json!({"kind": "case", "value_str": "1", "sub": null_stmt()});
    check_void_err(false, &[], &[bare_case], Expect::Malformed, "case label outside a switch");
    // `prune` keeps Call/Branch edges, drops dead block, and remaps targets.
    let callee = fn_def("g", &void_ty(), &[]);
    let call_g = expr_stmt(call_fn("g", false, None, &[], &[]));
    let r = |n| ret_stmt(int_lit(n));
    let else_b = json!({"kind": "compound", "stmts": [call_g, r(2)]});
    let branch_s = json!({
        "kind": "if", "cond": bool_lit(true), "then_branch": r(1), "else_branch": else_b
    });
    let body_s = [goto_s("live"), r(99), lbl_s("live"), branch_s];
    let prog = lower_ok(false, &[], &[fn_def("f", &i32_t, &body_s), callee]);
    let blocks = &prog.bodies[0].blocks;
    assert_eq!(blocks.len(), 6);
    assert_eq!(blocks[0].term, Terminator::Goto(1));
    assert_eq!(blocks[1].term, Terminator::Goto(2));
    assert!(matches!(blocks[2].term, Terminator::Branch(..)));
    for blk in blocks {
        match &blk.term {
            Terminator::Goto(t) => assert!(*t < blocks.len()),
            Terminator::Branch(_, t, f) => {
                assert_eq!(blocks[*t].term, Terminator::Ret);
                assert!(matches!(blocks[*f].term, Terminator::Call(..)));
            }
            Terminator::Call(_, _, _, next) => assert_eq!(blocks[*next].term, Terminator::Ret),
            Terminator::Ret | Terminator::Unreachable => {}
        }
    }
}
