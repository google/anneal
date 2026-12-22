// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_lower_cpp` destructor/temporary guards,
//! initializer lists and bit-fields, lvalue/prvalue cast invariants, and
//! `switch`/`goto` control-flow rejections.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{lower_bundle_json, LowerError, Options};
use serde_json::{json, Value};

fn merge(base: Value, extra: Value) -> Value {
    let mut obj = base.as_object().cloned().expect("json object");
    if let Some(m) = extra.as_object() {
        obj.extend(m.iter().map(|(k, v)| (k.clone(), v.clone())));
    }
    Value::Object(obj)
}

fn ty_kind(kind: &str) -> Value {
    json!({"kind": kind})
}
fn ty_int(bits: u64, signed: bool) -> Value {
    json!({"kind": "int", "bits": bits, "signed": signed, "is_char_like": false})
}
fn ty_i32() -> Value {
    ty_int(32, true)
}
fn ty_u32() -> Value {
    ty_int(32, false)
}
fn ty_ptr(pt: Value) -> Value {
    let fl = json!({"is_const": false, "is_restrict": false, "may_alias": false});
    merge(json!({"kind": "ptr", "pointee": pt}), fl)
}
fn ty_ref(pt: Value) -> Value {
    json!({"kind": "ref", "pointee": pt, "is_const": false, "is_rvalue": false})
}
fn ty_arr(elem: Value, len: u64) -> Value {
    json!({"kind": "array", "elem": elem, "len": len})
}
fn ty_rec(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}

fn passing_for(ty: &Value) -> Value {
    match ty["kind"].as_str().expect("kind") {
        "bool" => json!({"kind": "extend_int", "bits": 8}),
        "int" => json!({"kind": "direct_int", "bits": ty["bits"]}),
        "ptr" | "ref" | "nullptr_t" => json!({"kind": "direct_ptr"}),
        _ => json!({"kind": "ignore"}),
    }
}

fn expr_val(kind: &str, ty: Value, cat: &str, extra: Value) -> Value {
    merge(json!({"kind": kind, "ty": ty, "value_category": cat}), extra)
}
fn int_lit(v: i64, bits: u64, signed: bool) -> Value {
    let ex = json!({"value_str": v.to_string(), "bits": bits, "signed": signed});
    expr_val("int_lit", ty_int(bits, signed), "prvalue", ex)
}
fn i32_lit(v: i64) -> Value {
    int_lit(v, 32, true)
}
fn imp_init(ty: Value) -> Value {
    expr_val("implicit_value_init", ty, "prvalue", json!({}))
}
fn local_var(id: u32, ty: Value) -> Value {
    let ex = json!({"var_id": id, "is_param": false, "param_idx": null});
    expr_val("var_ref", ty, "lvalue", ex)
}
fn cast(ck: &str, sub: Value, ty: Value, cat: &str) -> Value {
    expr_val("cast", ty, cat, json!({"cast_kind": ck, "sub": sub}))
}
fn call_vfn(ty: Value, cat: &str, returns_ref: bool) -> Value {
    let ex = json!({"callee_symbol": "vfn", "args": [], "is_indirect": false});
    expr_val("call", ty, cat, merge(ex, json!({"returns_ref": returns_ref})))
}
fn addr_of(ty: Value, sub: Value) -> Value {
    expr_val("unary_op", ty_ptr(ty), "prvalue", json!({"op": "addr_of", "sub": sub}))
}
fn cond_expr(ty: Value, cat: &str, c: Value, t: Value, e: Value) -> Value {
    expr_val("conditional", ty, cat, json!({"cond": c, "then_expr": t, "else_expr": e}))
}
fn init_list(ty: Value, inits: &[Value], filler: Value) -> Value {
    let ex = json!({"inits": inits, "is_const": false, "array_filler": filler});
    expr_val("init_list", ty, "prvalue", ex)
}
fn comp_lit(ty: Value, cat: &str, init: Value, fs: bool) -> Value {
    let ex = json!({"init": init, "is_file_scope": fs, "is_const": false});
    expr_val("compound_literal", ty, cat, ex)
}
fn mat_temp(ty: Value, sub: Value, is_const: bool, ext: bool, dtor: Option<&str>) -> Value {
    let ex = json!({"sub": sub, "is_const": is_const, "lifetime_extended": ext});
    expr_val("materialize_temporary", ty, "lvalue", merge(ex, json!({"dtor_symbol": dtor})))
}

fn decl_var(id: u32, ty: Value, init: Value, extra: Value) -> Value {
    let head = json!({"kind": "decl_stmt", "var_id": id, "name": "v", "ty": ty});
    merge(head, merge(json!({"init": init, "is_const": false}), extra))
}
fn plain_decl(id: u32, ty: Value, init: Value) -> Value {
    decl_var(id, ty, init, json!({}))
}
fn ref_decl(id: u32, pt: Value, init: Value) -> Value {
    decl_var(id, ty_ref(pt), init, json!({"is_ref": true}))
}
fn compound(stmts: &[Value]) -> Value {
    json!({"kind": "compound", "stmts": stmts})
}
fn ret_stmt(expr: Value) -> Value {
    json!({"kind": "return", "expr": expr})
}
fn field_spec(name: &str, off: u64, bw: Option<u64>, ty: Value) -> Value {
    let ex = json!({"offset_bits": off, "bit_width": bw, "is_const": false});
    merge(json!({"name": name, "ty": ty}), ex)
}
fn rec_spec(id: &str, sz: u64, fields: &[Value], extra: Value) -> Value {
    let head = json!({"id": id, "is_union": false, "size_bytes": sz, "align_bytes": 4});
    merge(head, merge(json!({"fields": fields}), extra))
}
fn fn_spec(sym: &str, ret: Value, params: &[Value], body: Value, extra: Value) -> Value {
    let pp: Vec<Value> = params.iter().map(|p| passing_for(&p["ty"])).collect();
    let abi = json!({"cc": "c", "return_passing": passing_for(&ret), "param_passing": pp});
    let base = json!({"symbol": sym, "unmangled_name": sym, "is_definition": true,
        "return_ty": ret, "params": params, "abi_witness": abi, "body_stmt": body});
    merge(base, extra)
}

fn std_records() -> Vec<Value> {
    let fx = &[field_spec("x", 0, None, ty_i32())];
    let bf = &[field_spec("a", 0, Some(16), ty_u32()), field_spec("b", 16, Some(16), ty_u32())];
    let pad = &[field_spec("a", 0, None, ty_i32()), field_spec("b", 64, None, ty_i32())];
    let dtor_ex = json!({"dtor_symbol": "_ZN7DtorRecD1Ev", "is_trivially_copyable": false});
    vec![
        rec_spec("TrivRec", 4, fx, json!({})),
        rec_spec("MutRec", 4, fx, json!({"has_mutable": true})),
        rec_spec("DtorRec", 4, fx, dtor_ex),
        rec_spec("PadRec", 16, pad, json!({})),
        rec_spec("BfRec", 4, bf, json!({})),
    ]
}

fn this_param(rec_id: &str) -> Value {
    json!({"name": "this", "ty": ty_ptr(ty_rec(rec_id)), "is_const": false, "is_this": true})
}

fn lower_with(is_cxx: bool, entry: Value) -> Result<(), LowerError> {
    let std = if is_cxx { "c++20" } else { "c11" };
    let policy = json!({"is_cplusplus": is_cxx, "lang_standard": std, "pointer_width_bits": 64,
        "char_is_signed": true, "strict_aliasing": true, "signed_overflow": "iso_ub",
        "exceptions_enabled": false, "fast_math": false, "little_endian": true});
    let mut fns = vec![entry];
    if is_cxx {
        let dtor_ex = json!({"method_kind": "dtor"});
        let dt = fn_spec(
            "_ZN7DtorRecD1Ev",
            ty_kind("void"),
            &[this_param("DtorRec")],
            compound(&[]),
            dtor_ex,
        );
        fns.extend([dt, fn_spec("vfn", ty_kind("void"), &[], compound(&[]), json!({}))]);
    }
    let bundle = json!({"schema_version": 1, "tu_main_file": "test.cc",
        "target_triple": "x86_64-unknown-linux-gnu", "lang_policy": policy,
        "records": std_records(), "functions": fns});
    lower_bundle_json(&bundle.to_string(), &Options::default()).map(|_| ())
}

fn lower_stmts(stmts: &[Value]) -> Result<(), LowerError> {
    let mut body = stmts.to_vec();
    body.push(ret_stmt(i32_lit(0)));
    lower_with(true, fn_spec("f", ty_i32(), &[], compound(&body), json!({})))
}

#[track_caller]
fn check_malf(res: Result<(), LowerError>, needle: &str) {
    match res {
        Err(LowerError::Malformed { detail }) => {
            assert!(detail.contains(needle), "expected {needle:?}, got {detail:?}");
        }
        other => panic!("expected Malformed({needle:?}), got {other:?}"),
    }
}

#[track_caller]
fn check_unsp(res: Result<(), LowerError>, needle: &str) {
    match res {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains(needle), "expected {needle:?}, got {detail:?}");
        }
        other => panic!("expected UnsupportedConstruct({needle:?}), got {other:?}"),
    }
}

fn malf_stmts(stmts: &[Value], needle: &str) {
    check_malf(lower_stmts(stmts), needle);
}
fn unsp_stmts(stmts: &[Value], needle: &str) {
    check_unsp(lower_stmts(stmts), needle);
}
fn malf_decl(ty: Value, init: Value, needle: &str) {
    malf_stmts(&[plain_decl(1, ty, init)], needle);
}
fn unsp_decl(ty: Value, init: Value, needle: &str) {
    unsp_stmts(&[plain_decl(1, ty, init)], needle);
}
fn malf_ret(expr: Value, needle: &str) {
    let f = fn_spec("f", ty_i32(), &[], compound(&[ret_stmt(expr)]), json!({}));
    check_malf(lower_with(true, f), needle);
}
fn unsp_ret(expr: Value, needle: &str) {
    let f = fn_spec("f", ty_i32(), &[], compound(&[ret_stmt(expr)]), json!({}));
    check_unsp(lower_with(true, f), needle);
}

#[test]
fn destructor_and_materialize_temporary_guards() {
    let dsym = Some("_ZN7DtorRecD1Ev");
    let (t_ty, d_ty, m_ty) = (ty_rec("TrivRec"), ty_rec("DtorRec"), ty_rec("MutRec"));
    let (tsub, dsub) = (imp_init(t_ty.clone()), imp_init(d_ty.clone()));

    // Positive non-const lifetime-extended temporary lowers cleanly.
    let ok_tmp = mat_temp(t_ty.clone(), tsub.clone(), false, true, None);
    lower_stmts(&[ref_decl(1, t_ty.clone(), ok_tmp)]).expect("trivial temp must lower");

    // Array element dtor, free `this`, and const temporary guards.
    let arr_ty = ty_arr(d_ty.clone(), 2);
    let arr_il = init_list(arr_ty.clone(), &[], json!(null));
    let arr_tmp = mat_temp(arr_ty.clone(), arr_il, false, false, None);
    unsp_stmts(&[ref_decl(1, arr_ty, arr_tmp)], "array of non-trivially-destructible class");

    let free_this = expr_val("cxx_this", ty_ptr(t_ty.clone()), "prvalue", json!({}));
    malf_stmts(&[json!({"kind": "expr_stmt", "expr": free_this})], "non-static member function");

    let mut_tmp = mat_temp(m_ty.clone(), imp_init(m_ty.clone()), true, false, None);
    unsp_stmts(&[ref_decl(1, m_ty, mut_tmp)], "const temporary has a `mutable` subobject");
    let const_dtor = mat_temp(d_ty.clone(), dsub.clone(), true, false, dsym);
    unsp_stmts(
        &[ref_decl(1, d_ty.clone(), const_dtor)],
        "const temporary has a non-trivial destructor",
    );

    // Conditionally evaluated lifetime-extended and dtor temporaries.
    let cond_case = |temp: Value, ty: Value, needle: &str| {
        let base_decl = plain_decl(2, ty.clone(), imp_init(ty.clone()));
        let lval = cond_expr(ty.clone(), "lvalue", i32_lit(1), temp, local_var(2, ty.clone()));
        unsp_stmts(&[base_decl, ref_decl(1, ty, lval)], needle);
    };
    let (ce, cd) = (
        mat_temp(t_ty.clone(), tsub, false, true, None),
        mat_temp(d_ty.clone(), dsub, false, false, dsym),
    );
    cond_case(ce, t_ty, "conditionally evaluated lifetime-extended C++ temporary");
    cond_case(cd, d_ty, "conditionally evaluated C++ temporary with a destructor");
}

#[test]
fn initializer_lists_bitfields_and_ctor_inits() {
    let u32_1 = int_lit(1, 32, false);
    let (bf_ty, pad_ty) = (ty_rec("BfRec"), ty_rec("PadRec"));
    let ok_il = init_list(bf_ty.clone(), &[u32_1.clone(), u32_1.clone()], json!(null));
    lower_stmts(&[plain_decl(1, bf_ty.clone(), ok_il)]).expect("bit-field init lowers");

    // Self-referential partial initializers on padded and bit-field records.
    let mem_ex = json!({"base": local_var(1, pad_ty.clone()), "is_arrow": false,
        "field_name": "a", "record_id": "PadRec", "field_idx": 0});
    let mem_a = expr_val("member", ty_i32(), "lvalue", mem_ex);
    let read_a = cast("lvalue_to_rvalue", mem_a, ty_i32(), "prvalue");
    let pad_il = init_list(ty_rec("PadRec"), &[read_a, imp_init(ty_i32())], json!(null));
    unsp_decl(pad_ty, pad_il, "padded record");

    let addr_bf = addr_of(bf_ty.clone(), local_var(1, bf_ty.clone()));
    let as_bool = cast("ptr_to_bool", addr_bf, ty_kind("bool"), "prvalue");
    let as_u32 = cast("bool_to_int", as_bool, ty_u32(), "prvalue");
    let bf_il = init_list(bf_ty.clone(), &[as_u32, imp_init(ty_u32())], json!(null));
    unsp_decl(bf_ty.clone(), bf_il, "bit-field record");

    // Bit-field type mismatch in InitList, RawCtorInit::Field, and Base offset.
    let bad_bf = init_list(bf_ty.clone(), &[i32_lit(1), u32_1], json!(null));
    malf_decl(bf_ty, bad_bf, "bit-field initializer");

    let ctor_with = |ci: Value| {
        let ex = json!({"method_kind": "ctor", "ctor_inits": [ci]});
        fn_spec("c", ty_kind("void"), &[this_param("BfRec")], compound(&[]), ex)
    };
    let bf_ci = json!({"kind": "field", "record_id": "BfRec", "field_idx": 0, "init": i32_lit(1)});
    check_malf(lower_with(true, ctor_with(bf_ci)), "bit-field initializer");
    let triv_imp = imp_init(ty_rec("TrivRec"));
    let base_ex = json!({"kind": "base", "record_id": "TrivRec", "offset_bytes": 4});
    check_unsp(
        lower_with(true, ctor_with(merge(base_ex, json!({"init": triv_imp})))),
        "base `TrivRec` at a non-zero offset",
    );

    // Short array InitList: non-ImplicitValueInit filler vs missing filler.
    let arr_ty = ty_arr(ty_i32(), 3);
    unsp_decl(
        arr_ty.clone(),
        init_list(arr_ty.clone(), &[i32_lit(1)], i32_lit(0)),
        "array filler other than value-initialization",
    );
    malf_decl(arr_ty.clone(), init_list(arr_ty, &[i32_lit(1)], json!(null)), "without a filler");
}

#[test]
fn lvalue_prvalue_cast_and_expr_invariants() {
    let x_decl = plain_decl(1, ty_i32(), i32_lit(7));
    let x_lval = local_var(1, ty_i32());

    // UserDefinedConversion lvalue: i32->i32 lowers, i32->bool fails.
    let udc_ok = cast("user_defined_conversion", x_lval.clone(), ty_i32(), "lvalue");
    let udc_r = cast("lvalue_to_rvalue", udc_ok, ty_i32(), "prvalue");
    let udc_fn =
        fn_spec("f", ty_i32(), &[], compound(&[x_decl.clone(), ret_stmt(udc_r)]), json!({}));
    lower_with(true, udc_fn).expect("UserDefinedConversion lvalue must lower");
    let udc_bad = cast("user_defined_conversion", x_lval.clone(), ty_kind("bool"), "lvalue");
    malf_stmts(&[x_decl.clone(), ref_decl(2, ty_kind("bool"), udc_bad)], "user-defined reference");

    // DerivedToBase non-zero offset, void ref call, void conditional lvalue.
    let d2b = merge(
        cast("derived_to_base", x_lval.clone(), ty_rec("TrivRec"), "lvalue"),
        json!({"base_offset_bytes": 4}),
    );
    unsp_stmts(&[x_decl.clone(), ref_decl(2, ty_rec("TrivRec"), d2b)], "at a non-zero offset");
    malf_stmts(&[ref_decl(2, ty_i32(), call_vfn(ty_i32(), "lvalue", true))], "without a result");
    let void_cl = cond_expr(ty_kind("void"), "lvalue", i32_lit(1), i32_lit(1), i32_lit(2));
    malf_stmts(&[ref_decl(2, ty_kind("void"), void_cl)], "void conditional lvalue");

    // CompoundLiteral: file-scope, inside condition, and non-trivial dtor.
    let cl_ty = ty_arr(ty_i32(), 1);
    let cl_il = init_list(cl_ty.clone(), &[i32_lit(1)], json!(null));
    let cl_fs = comp_lit(cl_ty.clone(), "lvalue", cl_il.clone(), true);
    let c_body =
        [plain_decl(1, ty_ptr(cl_ty.clone()), addr_of(cl_ty.clone(), cl_fs)), ret_stmt(i32_lit(0))];
    let c_fn = fn_spec("f", ty_i32(), &[], compound(&c_body), json!({}));
    check_unsp(lower_with(false, c_fn), "file-scope");
    let cl_cond = comp_lit(cl_ty.clone(), "lvalue", cl_il, false);
    let sw_p = cast("ptr_to_bool", addr_of(cl_ty, cl_cond), ty_kind("bool"), "prvalue");
    let sw_c = cast("bool_to_int", sw_p, ty_i32(), "prvalue");
    let sw_stmt = json!({"kind": "switch", "cond": sw_c, "body": compound(&[])});
    unsp_stmts(&[sw_stmt], "compound literal in a condition");
    let d_ty = ty_rec("DtorRec");
    let cl_dtor = comp_lit(d_ty.clone(), "lvalue", imp_init(d_ty.clone()), false);
    unsp_decl(
        ty_ptr(d_ty.clone()),
        addr_of(d_ty, cl_dtor),
        "compound literal with a non-trivial destructor",
    );

    // Prvalue error invariants.
    let lval_ret = fn_spec("f", ty_i32(), &[], compound(&[x_decl, ret_stmt(x_lval)]), json!({}));
    check_malf(lower_with(true, lval_ret), "without lvalue-to-rvalue");
    let sz_ex = |ty: Value, bytes: u64| {
        expr_val("sizeof_or_alignof", ty, "prvalue", json!({"value_bytes": bytes}))
    };
    malf_decl(ty_kind("bool"), sz_ex(ty_kind("bool"), 1), "sizeof/alignof");
    malf_decl(ty_int(8, true), sz_ex(ty_int(8, true), 300), "sizeof/alignof");
    let bad_null = expr_val("nullptr_lit", ty_ptr(ty_i32()), "prvalue", json!({}));
    malf_decl(ty_ptr(ty_i32()), bad_null, "std::nullptr_t");

    let np_val = expr_val("nullptr_lit", ty_kind("nullptr_t"), "prvalue", json!({}));
    let deref_pv = expr_val("unary_op", ty_i32(), "prvalue", json!({"op": "deref", "sub": np_val}));
    malf_ret(deref_pv, "dereference used as a prvalue");
    let void_c = cond_expr(ty_kind("void"), "prvalue", i32_lit(1), i32_lit(1), i32_lit(2));
    malf_ret(void_c, "void conditional used as a value");
    malf_ret(call_vfn(ty_i32(), "prvalue", false), "void call used as a value");
    unsp_ret(init_list(ty_i32(), &[], json!(null)), "initializer list used as a value");
    unsp_ret(comp_lit(ty_i32(), "prvalue", i32_lit(0), false), "compound literal used as a value");
    unsp_ret(imp_init(ty_kind("void")), "value-initialization of");
}

#[test]
fn control_flow_switch_and_goto_errors() {
    let case_s =
        |v: i64, sub: Value| json!({"kind": "case", "value_str": v.to_string(), "sub": sub});
    let def_s = |sub: Value| json!({"kind": "default", "sub": sub});
    let null_s = || json!({"kind": "null_stmt"});
    let sw =
        |stmts: &[Value]| json!({"kind": "switch", "cond": i32_lit(1), "body": compound(stmts)});

    // Two `default:` labels, out-of-order `case`, and stray `break`/`continue`.
    malf_stmts(&[sw(&[def_s(null_s()), def_s(null_s())])], "two default labels");
    let for_case = merge(
        json!({"kind": "for", "cond": null, "inc": null}),
        json!({"init": case_s(1, null_s()), "body": null_s()}),
    );
    malf_stmts(&[sw(&[for_case])], "visited out of order");
    malf_stmts(&[json!({"kind": "break"})], "outside a loop or switch");
    malf_stmts(&[sw(&[json!({"kind": "continue"})])], "`continue` outside a loop");

    // `goto` past live destructor and `case` after declaration in `switch`.
    let d_ty = ty_rec("DtorRec");
    let live_dtor =
        decl_var(1, d_ty.clone(), imp_init(d_ty), json!({"dtor_symbol": "_ZN7DtorRecD1Ev"}));
    let goto_done = json!({"kind": "goto", "label": "done"});
    let label_done = json!({"kind": "label", "label": "done", "sub": ret_stmt(i32_lit(0))});
    unsp_stmts(&[live_dtor, goto_done, label_done], "non-trivial destructor is live");
    let sw_decl = sw(&[plain_decl(1, ty_i32(), i32_lit(0)), case_s(1, null_s())]);
    unsp_stmts(&[sw_decl], "after a declaration in its `switch`");
}
