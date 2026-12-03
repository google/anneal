// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_lower_cpp::lower_bundle_json` error guards:
//! condition temporaries, self-referential/array initializers, constructor
//! and bit-field checks, lvalue/place/cast rejections, compound assignment,
//! and `switch`/`break` errors.

#![forbid(unsafe_code)]

use std::slice;

use anneal_lower_cpp::{lower_bundle_json, LowerError, Options};
use serde_json::{json, Value};

#[derive(Clone, Copy, Debug)]
enum Expect {
    Unsupported,
    Malformed,
}
use Expect::{Malformed, Unsupported};

fn int_ty(bits: u32, signed: bool) -> Value {
    json!({"kind": "int", "bits": bits, "signed": signed, "is_char_like": false})
}
fn bool_ty() -> Value {
    json!({"kind": "bool"})
}
fn void_ty() -> Value {
    json!({"kind": "void"})
}
fn nullptr_ty() -> Value {
    json!({"kind": "nullptr_t"})
}
fn ignore_abi() -> Value {
    json!({"kind": "ignore"})
}
fn direct_int32_abi() -> Value {
    json!({"kind": "direct_int", "bits": 32})
}
fn direct_ptr_abi() -> Value {
    json!({"kind": "direct_ptr"})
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
fn int_lit(bits: u32, val: i64) -> Value {
    json!({
        "kind": "int_lit", "value_str": val.to_string(), "bits": bits,
        "signed": true, "ty": int_ty(bits, true), "value_category": "prvalue"
    })
}
fn bool_lit(val: bool) -> Value {
    json!({"kind": "bool_lit", "value": val, "ty": bool_ty(), "value_category": "prvalue"})
}
fn var_ref(id: u32, is_param: bool, param_idx: Option<u32>, ty: &Value, vcat: &str) -> Value {
    let mut node = json!({
        "kind": "var_ref", "var_id": id, "is_param": is_param, "ty": ty, "value_category": vcat
    });
    if let Some(idx) = param_idx {
        node["param_idx"] = json!(idx);
    }
    node
}
fn local_ref(id: u32, ty: &Value) -> Value {
    var_ref(id, false, None, ty, "lvalue")
}
fn decl_stmt(id: u32, ty: &Value, init: Option<Value>) -> Value {
    let mut stmt = json!({
        "kind": "decl_stmt", "var_id": id, "name": format!("v{id}"), "ty": ty, "is_const": false
    });
    if let Some(val) = init {
        stmt["init"] = val;
    }
    stmt
}
fn ret_stmt(expr: Value) -> Value {
    json!({"kind": "return", "expr": expr})
}
fn expr_stmt(expr: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": expr})
}
fn deref_expr(ty: Value, sub: Value) -> Value {
    json!({"kind": "unary_op", "op": "deref", "sub": sub, "ty": ty, "value_category": "lvalue"})
}
fn cast_expr(kind: &str, ty: &Value, vcat: &str, sub: Value) -> Value {
    json!({"kind": "cast", "cast_kind": kind, "sub": sub, "ty": ty, "value_category": vcat})
}
fn l2r_expr(ty: &Value, sub: Value) -> Value {
    cast_expr("lvalue_to_rvalue", ty, "prvalue", sub)
}
fn member_expr(base: Value, ty: &Value, rec: &str, idx: u32, name: &str, bf: bool) -> Value {
    json!({
        "kind": "member", "base": base, "record_id": rec, "field_idx": idx,
        "field_name": name, "is_arrow": false, "is_bitfield": bf,
        "ty": ty, "value_category": "lvalue"
    })
}
fn bin_op(op: &str, lhs: Value, rhs: Value, ty: &Value) -> Value {
    json!({
        "kind": "binary_op", "op": op, "lhs": lhs, "rhs": rhs,
        "ty": ty, "value_category": "prvalue"
    })
}
fn compound_assign(op: &str, cl: &Value, cr: &Value, rhs: Value) -> Value {
    expr_stmt(json!({
        "kind": "binary_op", "op": op, "lhs": local_ref(1, cl), "rhs": rhs,
        "compute_lhs_ty": cl, "compute_result_ty": cr, "ty": cl, "value_category": "prvalue"
    }))
}
fn init_list(ty: &Value, inits: &[Value], filler: Option<Value>) -> Value {
    let mut node = json!({
        "kind": "init_list", "inits": inits, "is_const": false,
        "ty": ty, "value_category": "prvalue"
    });
    if let Some(fill) = filler {
        node["array_filler"] = fill;
    }
    node
}
fn if_stmt(cond: Value) -> Value {
    json!({"kind": "if", "cond": cond, "then_branch": null_stmt()})
}
fn switch_stmt(cond: Value, stmts: &[Value]) -> Value {
    json!({"kind": "switch", "cond": cond, "body": {"kind": "compound", "stmts": stmts}})
}
fn record_def(name: &str, size: u64, fields: &[Value]) -> Value {
    json!({
        "id": format!("struct.{name}"), "name": name, "is_union": false,
        "size_bytes": size, "align_bytes": 4, "fields": fields
    })
}
fn field_decl(name: &str, off: u64, bit_width: Option<u64>, ty: &Value) -> Value {
    json!({
        "name": name, "offset_bits": off, "bit_width": bit_width, "is_const": false, "ty": ty
    })
}
fn fn_def(
    sym: &str,
    ret: Value,
    rp: Value,
    pars: &[Value],
    pass: &[Value],
    stmts: &[Value],
) -> Value {
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true, "is_definition": true,
        "is_variadic": false, "return_ty": ret, "params": pars,
        "abi_witness": {"cc": "c", "param_passing": pass, "return_passing": rp},
        "body_stmt": {"kind": "compound", "stmts": stmts}
    })
}
fn simple_fn(sym: &str, ret: Value, rp: Value, stmts: &[Value]) -> Value {
    fn_def(sym, ret, rp, &[], &[], stmts)
}
fn ctor_def(sub_ptr: &Value, ctor_inits: &[Value]) -> Value {
    json!({
        "symbol": "_ZN3SubC2Ev", "unmangled_name": "Sub", "is_extern_c": true,
        "is_definition": true, "is_variadic": false, "method_kind": "ctor",
        "return_ty": void_ty(),
        "params": [{"name": "this", "ty": sub_ptr, "is_const": false, "is_this": true}],
        "abi_witness": {
            "cc": "c", "param_passing": [direct_ptr_abi()], "return_passing": ignore_abi()
        },
        "ctor_inits": ctor_inits, "body_stmt": {"kind": "compound", "stmts": []}
    })
}
fn check_bundle(cxx: bool, recs: &[Value], fns: &[Value], expected: Expect, needle: &str) {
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
    let json_text = serde_json::to_string(&bundle).expect("serialize bundle");
    let err = lower_bundle_json(&json_text, &Options::default()).expect_err("expected error");
    let detail = match (&err, expected) {
        (LowerError::UnsupportedConstruct { detail }, Unsupported) => detail,
        (LowerError::Malformed { detail }, Malformed) => detail,
        _ => panic!("expected {expected:?}, got {err:?} (wanted `{needle}`)"),
    };
    assert!(detail.contains(needle), "missing `{needle}` in `{detail}`");
}
fn check_fn(cxx: bool, recs: &[Value], stmts: &[Value], expected: Expect, needle: &str) {
    check_bundle(cxx, recs, &[simple_fn("f", void_ty(), ignore_abi(), stmts)], expected, needle);
}
fn check_var(cxx: bool, recs: &[Value], ty: &Value, stmt: Value, expected: Expect, needle: &str) {
    check_fn(cxx, recs, &[decl_stmt(1, ty, None), stmt], expected, needle);
}

#[test]
fn condition_temps_initializers_ctor_and_bitfield_errors() {
    let (i32_t, u8_t) = (int_ty(32, true), int_ty(8, false));
    let tmp = json!({
        "kind": "materialize_temporary", "sub": int_lit(32, 1),
        "is_const": false, "lifetime_extended": false, "ty": i32_t, "value_category": "lvalue"
    });
    let if_tmp = if_stmt(l2r_expr(&i32_t, tmp));
    check_fn(true, &[], &[if_tmp], Unsupported, "C++ temporary in a condition");

    // Self-referential partial initializers on padded & bit-field records.
    let p_i32 = ptr_ty(&i32_t);
    let (pad_t, bfd_t, bf_t) = (rec_ty("struct.Pad"), rec_ty("struct.BFD"), rec_ty("struct.BF"));
    let rec_pad =
        record_def("Pad", 8, &[field_decl("a", 0, None, &u8_t), field_decl("b", 32, None, &i32_t)]);
    let bf_a = field_decl("a", 0, Some(16), &i32_t);
    let bf_b = field_decl("b", 16, Some(16), &i32_t);
    let rec_bfd = record_def("BFD", 4, &[bf_a.clone(), bf_b.clone()]);
    let rec_bf = record_def("BF", 16, &[bf_a, bf_b, field_decl("p", 0, Some(64), &p_i32)]);
    let imp_i32 = json!({"kind": "implicit_value_init", "ty": i32_t, "value_category": "prvalue"});
    let imp_u8 = json!({"kind": "implicit_value_init", "ty": u8_t, "value_category": "prvalue"});

    let pad_m = member_expr(local_ref(1, &pad_t), &i32_t, "struct.Pad", 1, "b", false);
    let self_pad = init_list(&pad_t, &[imp_u8, l2r_expr(&i32_t, pad_m)], None);
    let pad_decl = decl_stmt(1, &pad_t, Some(self_pad));
    check_fn(false, &[rec_pad], &[pad_decl], Unsupported, "on padded record");

    let bf_m = member_expr(local_ref(1, &bfd_t), &i32_t, "struct.BFD", 0, "a", true);
    let self_bf = init_list(&bfd_t, &[imp_i32, l2r_expr(&i32_t, bf_m)], None);
    let bf_decl = decl_stmt(1, &bfd_t, Some(self_bf));
    check_fn(false, &[rec_bfd], &[bf_decl], Unsupported, "on bit-field record");

    // Array initializer excess elements and non-ImplicitValueInit filler.
    let arr2 = arr_ty(&i32_t, 2);
    let l1 = int_lit(32, 1);
    let excess = init_list(&arr2, &[l1.clone(), l1.clone(), l1.clone()], None);
    let ex_decl = decl_stmt(1, &arr2, Some(excess));
    check_fn(false, &[], &[ex_decl], Malformed, "3 initializers for an array of 2");
    let bad_filler = init_list(&arr2, slice::from_ref(&l1), Some(l1.clone()));
    let fill_decl = decl_stmt(1, &arr2, Some(bad_filler));
    check_fn(false, &[], &[fill_decl], Unsupported, "other than value-initialization");

    // C++ constructor base non-zero offset and unsupported ctor_init.
    let sub_rec = json!({
        "id": "struct.Sub", "name": "Sub", "is_union": false, "size_bytes": 8,
        "align_bytes": 4, "bases": [{"record_id": "struct.Base"}], "fields": []
    });
    let recs = [sub_rec, record_def("Base", 4, &[])];
    let sub_p = ptr_ty(&rec_ty("struct.Sub"));
    let base_init = json!({
        "kind": "base", "record_id": "struct.Base", "offset_bytes": 4,
        "init": {
            "kind": "construct", "record_id": "struct.Base", "ctor_symbol": "_ZN4BaseC2Ev",
            "args": [], "param_is_ref": [], "is_trivial": true, "is_const": false,
            "ty": rec_ty("struct.Base"), "value_category": "prvalue"
        }
    });
    let ctor_b = ctor_def(&sub_p, &[base_init]);
    check_bundle(true, &recs, &[ctor_b], Unsupported, "base `struct.Base` at a non-zero offset");
    let ctor_u = ctor_def(&sub_p, &[json!({"kind": "other", "desc": "delegating"})]);
    check_bundle(true, &recs, &[ctor_u], Unsupported, "constructor initializer: delegating");

    // Non-integer bit-field rejection in `field_place`.
    let bf_pm = member_expr(local_ref(1, &bf_t), &p_i32, "struct.BF", 2, "p", true);
    let bf_read = expr_stmt(l2r_expr(&p_i32, bf_pm));
    check_var(false, &[rec_bf], &bf_t, bf_read, Unsupported, "non-integer bit-field `struct.BF.p`");
}

#[test]
fn place_deref_var_ref_lvalue_and_subscript_errors() {
    let i32_t = int_ty(32, true);
    let (void_t, bool_t) = (void_ty(), bool_ty());
    let (void_p, i32_p) = (ptr_ty(&void_t), ptr_ty(&i32_t));
    let deref_vp = expr_stmt(deref_expr(void_t, l2r_expr(&void_p, local_ref(1, &void_p))));
    check_var(false, &[], &void_p, deref_vp, Unsupported, "non-object pointer");

    let bad_param = ret_stmt(l2r_expr(&i32_t, var_ref(99, true, Some(5), &i32_t, "lvalue")));
    check_fn(false, &[], &[bad_param], Malformed, "parameter reference #99 without valid index");
    let pars = [
        json!({"name": "a", "ty": i32_t, "is_const": false}),
        json!({"name": "b", "ty": i32_t, "is_const": false}),
    ];
    let p0 = expr_stmt(var_ref(50, true, Some(0), &i32_t, "lvalue"));
    let p1 = expr_stmt(var_ref(50, true, Some(1), &i32_t, "lvalue"));
    let pass = [direct_int32_abi(), direct_int32_abi()];
    let f_dup = fn_def("f", void_ty(), ignore_abi(), &pars, &pass, &[p0, p1]);
    check_bundle(false, &[], &[f_dup], Malformed, "variable #50 maps to two parameters");
    let und = ret_stmt(l2r_expr(&i32_t, local_ref(777, &i32_t)));
    check_fn(false, &[], &[und], Malformed, "undeclared local #777");

    let udc =
        expr_stmt(cast_expr("user_defined_conversion", &i32_t, "lvalue", local_ref(1, &bool_t)));
    check_var(true, &[], &bool_t, udc, Malformed, "user-defined reference conversion");

    let callee_void = simple_fn("ret_void", void_ty(), ignore_abi(), &[]);
    let call_ref = json!({
        "kind": "call", "callee_symbol": "ret_void", "args": [], "param_is_ref": [],
        "is_indirect": false, "returns_ref": true, "ty": i32_t, "value_category": "lvalue"
    });
    let caller = simple_fn("f", void_ty(), ignore_abi(), &[expr_stmt(l2r_expr(&i32_t, call_ref))]);
    let ref_msg = "reference-returning call without a result";
    check_bundle(true, &[], &[callee_void, caller], Malformed, ref_msg);

    let rec_bf = record_def("BF", 4, &[field_decl("a", 0, Some(16), &i32_t)]);
    let bf_t = rec_ty("struct.BF");
    let bfm = member_expr(local_ref(1, &bf_t), &i32_t, "struct.BF", 0, "a", true);
    let cond_lv = json!({
        "kind": "conditional", "cond": bool_lit(true), "then_expr": bfm,
        "else_expr": bfm, "ty": i32_t, "value_category": "lvalue"
    });
    let clv_s = expr_stmt(l2r_expr(&i32_t, cond_lv));
    check_var(
        true,
        &[rec_bf],
        &bf_t,
        clv_s,
        Unsupported,
        "conditional lvalue selecting a bit-field",
    );

    let sub = json!({
        "kind": "array_subscript", "base": local_ref(1, &i32_p),
        "idx": bool_lit(true), "ty": i32_t, "value_category": "lvalue"
    });
    check_var(false, &[], &i32_p, expr_stmt(sub), Unsupported, "array index of type Bool");
    let file_cl = json!({
        "kind": "compound_literal", "init": int_lit(32, 1), "is_const": false,
        "is_file_scope": true, "ty": i32_t, "value_category": "lvalue"
    });
    check_fn(false, &[], &[expr_stmt(file_cl)], Unsupported, "file-scope compound literal");
    let bad_cat = expr_stmt(var_ref(1, false, None, &i32_t, "prvalue"));
    check_fn(false, &[], &[bad_cat], Malformed, "lvalue node with prvalue category");
}

#[test]
fn rvalue_cast_compound_assign_and_switch_errors() {
    let (i32_t, i8_t) = (int_ty(32, true), int_ty(8, true));
    let (i32_p, i8_p) = (ptr_ty(&i32_t), ptr_ty(&i8_t));
    let (l1, l2) = (int_lit(32, 1), int_lit(32, 2));

    let cmp = bin_op("eq", l1.clone(), l2.clone(), &i32_p);
    let f_cmp = simple_fn("f", i32_p.clone(), direct_ptr_abi(), &[ret_stmt(cmp)]);
    check_bundle(false, &[], &[f_cmp], Malformed, "neither an integer nor bool");
    let ptr_add = bin_op("add", l2r_expr(&i32_p, local_ref(1, &i32_p)), l1.clone(), &i8_p);
    let f_ptr =
        simple_fn("f", i8_p, direct_ptr_abi(), &[decl_stmt(1, &i32_p, None), ret_stmt(ptr_add)]);
    check_bundle(false, &[], &[f_ptr], Malformed, "pointer arithmetic");

    let np_t = nullptr_ty();
    let np_lit = json!({"kind": "nullptr_lit", "ty": np_t, "value_category": "lvalue"});
    let np_s = expr_stmt(l2r_expr(&np_t, np_lit));
    check_fn(true, &[], &[np_s], Unsupported, "read of a `std::nullptr_t` that is not a variable");
    let arr2 = arr_ty(&i32_t, 2);
    let arr_r = expr_stmt(l2r_expr(&i32_t, local_ref(1, &arr2)));
    check_var(false, &[], &arr2, arr_r, Malformed, "lvalue-to-rvalue of Array");

    let n2p = expr_stmt(cast_expr("null_to_pointer", &i32_t, "prvalue", int_lit(32, 0)));
    check_fn(false, &[], &[n2p], Malformed, "null-to-pointer cast to non-pointer");
    let tv = ret_stmt(cast_expr("to_void", &void_ty(), "prvalue", l1.clone()));
    let f_void = simple_fn("f", i32_t.clone(), direct_int32_abi(), &[tv]);
    check_bundle(false, &[], &[f_void], Malformed, "cast to void used as a value");

    let rec_s = record_def("S", 4, &[field_decl("x", 0, None, &i32_t)]);
    let s_t = rec_ty("struct.S");
    let if_rec = if_stmt(l2r_expr(&s_t, local_ref(1, &s_t)));
    check_var(false, &[rec_s], &s_t, if_rec, Unsupported, "condition of type Record");

    let void_p = ptr_ty(&void_ty());
    let ca_vp = compound_assign("add_assign", &void_p, &void_p, l1.clone());
    check_var(false, &[], &void_p, ca_vp, Unsupported, "compound assignment on `void *`");
    let ca_mul = compound_assign("mul_assign", &i32_p, &i32_p, l2);
    check_var(false, &[], &i32_p, ca_mul, Unsupported, "pointer compound assignment Mul");
    let ca_cmp = compound_assign("add_assign", &i32_t, &i8_t, l1.clone());
    check_var(false, &[], &i32_t, ca_cmp, Unsupported, "compound assignment computing");
    let ca_shl = compound_assign("shl_assign", &i32_t, &i32_t, bool_lit(true));
    check_var(false, &[], &i32_t, ca_shl, Malformed, "shift count is not an integer");

    let def_case = json!({"kind": "default", "sub": null_stmt()});
    let sw_dup = switch_stmt(l1, &[def_case.clone(), def_case]);
    check_fn(false, &[], &[sw_dup], Malformed, "switch with two default labels");
    let oob_case = json!({"kind": "case", "value_str": "200", "sub": null_stmt()});
    let sw_oob = switch_stmt(int_lit(8, 1), &[oob_case]);
    check_fn(false, &[], &[sw_oob], Malformed, "case value 200 does not fit");
    let brk = json!({"kind": "break"});
    check_fn(false, &[], &[brk], Malformed, "`break` outside a loop or switch");
}
