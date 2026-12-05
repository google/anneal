// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_lower_cpp`: `std::addressof` and non-builtin
//! call edges, global no-op casts, `this`-observation prvalues, in-place init
//! escaping, nested scope IDs, aliased init-list calls, union array guards,
//! `local_of`, prvalue compound literals, discard and dtor epilogue checks,
//! ABI flags, and SSENF glvalue/lvalue/write/construct rules.

#![forbid(unsafe_code)]

use std::{collections::HashSet, slice::from_ref};

use anneal_lower_cpp::{
    ir::{Body, Expr, Program, Proj, Stmt, Terminator, Ty},
    lower_bundle_json,
    raw::{parse_expr, RawExpr},
    ssenf::{collect_escaped, collect_glvalue_root_vars, collect_written_vars_expr, Ssenf},
    LowerError, Options,
};
use serde_json::{json, Value};

fn j_int(bits: u64, signed: bool) -> Value {
    json!({"kind": "int", "bits": bits, "signed": signed, "is_char_like": false})
}
fn j_ptr(pt: &Value, is_const: bool) -> Value {
    json!({"kind": "ptr", "pointee": pt, "is_const": is_const,
           "is_restrict": false, "may_alias": false})
}
fn j_rec(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}
fn j_lit(val: &str, ty: &Value) -> Value {
    json!({"kind": "int_lit", "value_str": val, "bits": 32,
           "signed": true, "ty": ty, "value_category": "prvalue"})
}
fn j_var(id: u32, pidx: Option<u32>, ty: &Value) -> Value {
    json!({"kind": "var_ref", "var_id": id, "is_param": pidx.is_some(),
           "param_idx": pidx, "ty": ty, "value_category": "lvalue"})
}
fn j_cast(kind: &str, ty: &Value, cat: &str, sub: Value) -> Value {
    json!({"kind": "cast", "cast_kind": kind, "ty": ty, "value_category": cat, "sub": sub})
}
fn j_l2r(ty: &Value, sub: Value) -> Value {
    j_cast("lvalue_to_rvalue", ty, "prvalue", sub)
}
fn j_un(op: &str, ty: &Value, cat: &str, sub: Value) -> Value {
    json!({"kind": "unary_op", "op": op, "ty": ty, "value_category": cat, "sub": sub})
}
fn j_bin(op: &str, ty: &Value, cat: &str, lhs: Value, rhs: Value) -> Value {
    json!({"kind": "binary_op", "op": op, "lhs": lhs, "rhs": rhs,
           "ty": ty, "value_category": cat})
}
fn j_cond(cond: Value, th: Value, el: Value, ty: &Value, cat: &str) -> Value {
    json!({"kind": "conditional", "cond": cond, "then_expr": th,
           "else_expr": el, "ty": ty, "value_category": cat})
}
fn j_mem(base: Value, rec: &str, idx: u32, name: &str, ty: &Value, arrow: bool) -> Value {
    json!({"kind": "member", "base": base, "record_id": rec, "field_idx": idx,
           "field_name": name, "is_arrow": arrow, "ty": ty, "value_category": "lvalue"})
}
fn j_ctor(id: &str, triv: bool, copy: bool, args: Vec<Value>) -> Value {
    json!({"kind": "construct", "record_id": id, "ctor_symbol": format!("{id}::{id}"),
           "param_is_ref": vec![false; args.len()], "args": args, "is_trivial": triv,
           "is_copy_or_move": copy, "is_default": triv, "zero_init": triv, "is_const": false,
           "construction_kind": "complete", "ty": j_rec(id), "value_category": "prvalue"})
}
fn j_il(inits: Vec<Value>, has_union: bool, ty: &Value) -> Value {
    let uf = if has_union { json!(0) } else { Value::Null };
    json!({"kind": "init_list", "inits": inits, "is_const": false,
           "union_field_idx": uf, "ty": ty, "value_category": "prvalue"})
}
fn j_call(sym: &str, ty: &Value) -> Value {
    json!({"kind": "call", "callee_symbol": sym, "is_indirect": false,
           "args": [], "param_is_ref": [], "ty": ty, "value_category": "prvalue"})
}
fn j_es(e: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": e})
}
fn j_rs(e: Value) -> Value {
    json!({"kind": "return", "expr": e})
}
fn j_dv(id: u32, ty: &Value, init: Option<Value>) -> Value {
    json!({"kind": "decl_stmt", "var_id": id, "name": format!("v{id}"),
           "ty": ty, "is_const": false, "is_ref": false, "init": init})
}
fn j_rec_def(id: &str, size: u64, fields: Vec<Value>, has_mut: bool) -> Value {
    json!({"id": id, "is_union": false, "size_bytes": size, "align_bytes": size.clamp(1, 8),
           "is_trivially_copyable": true, "has_mutable": has_mut, "fields": fields})
}
fn j_fld(name: &str, offset_bits: u64, ty: &Value) -> Value {
    json!({"name": name, "offset_bits": offset_bits, "ty": ty, "is_const": false})
}
fn j_param(name: &str, ty: &Value, is_this: bool) -> Value {
    json!({"name": name, "ty": ty, "is_const": false, "is_this": is_this})
}
fn j_pass(ty: &Value) -> Value {
    match ty["kind"].as_str() {
        Some("void") => json!({"kind": "ignore"}),
        Some("bool") => json!({"kind": "direct_int", "bits": 1}),
        Some("int") => json!({"kind": "direct_int", "bits": ty["bits"]}),
        _ => json!({"kind": "direct_ptr"}),
    }
}
fn j_mfn(sym: &str, ret: &Value, ps: &[Value], body: Option<&[Value]>, kind: &str) -> Value {
    let pp: Vec<Value> = ps.iter().map(|p| j_pass(&p["ty"])).collect();
    json!({"symbol": sym, "unmangled_name": sym, "is_extern_c": false, "method_kind": kind,
           "is_definition": body.is_some(), "is_variadic": false, "return_ty": ret, "params": ps,
           "abi_witness": {"cc": "c", "param_passing": pp, "return_passing": j_pass(ret)},
           "body_stmt": body.map(|s| json!({"kind": "compound", "stmts": s}))})
}
fn j_fn(sym: &str, ret: &Value, ps: &[Value], body: Option<&[Value]>) -> Value {
    j_mfn(sym, ret, ps, body, "free")
}
fn j_ta(ty: &Value, obj: Value, arg: Value, rref: bool, cat: &str) -> Value {
    json!({"kind": "call", "callee_symbol": "S::op=", "args": [arg], "is_indirect": false,
           "implicit_object": obj, "param_is_ref": [true], "returns_ref": rref,
           "trivial_assign": true, "ty": ty, "value_category": cat})
}
fn lower_js(cxx: bool, recs: &[Value], fns: &[Value]) -> Result<Program, LowerError> {
    let std = if cxx { "c++20" } else { "c11" };
    let txt = serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu", "tu_main_file": "e.cpp",
        "records": recs, "functions": fns,
        "lang_policy": {"pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
                        "signed_overflow": "iso_ub", "fast_math": false,
                        "exceptions_enabled": false, "little_endian": true,
                        "is_cplusplus": cxx, "lang_standard": std}
    }))
    .expect("serialize");
    lower_bundle_json(&txt, &Options::default())
}
fn body_of<'a>(prog: &'a Program, name: &str) -> &'a Body {
    prog.bodies.iter().find(|b| b.identity == name).expect("missing body")
}
fn pe(v: Value) -> RawExpr {
    parse_expr(&v).expect("parse expr")
}
fn chk(cxx: bool, recs: &[Value], fns: &[Value], kind: &str, needle: &str) {
    let msg = match (kind, lower_js(cxx, recs, fns)) {
        ("unsup", Err(LowerError::UnsupportedConstruct { detail }))
        | ("mal", Err(LowerError::Malformed { detail }))
        | ("unseq", Err(LowerError::UnsequencedSideEffects { detail })) => detail,
        (exp, other) => panic!("expected {exp} `{needle}`, got {other:?}"),
    };
    assert!(msg.contains(needle), "missing `{needle}` in `{msg}`");
}

#[test]
fn test_builtin_addressof_trivial_assign_and_global_cast_edges() {
    let (i32_j, u32_j, void_j) = (j_int(32, true), j_int(32, false), json!({"kind": "void"}));
    let (pm, pc) = (j_ptr(&i32_j, false), j_ptr(&i32_j, true));
    let x = j_var(1, Some(0), &i32_j);
    let bcall = |sym: &str, rref| {
        json!({"kind": "call", "callee_symbol": sym, "is_indirect": false, "is_builtin": true,
               "args": [x], "param_is_ref": [true], "returns_ref": rref, "ty": pm,
               "value_category": if rref { "lvalue" } else { "prvalue" }})
    };
    let fx = |r: &Value, s| j_fn("f", r, &[j_param("x", &i32_j, false)], Some(&[s]));
    let addrof = bcall("_ZSt9addressofIiEPT_RS0_", false);
    let ok = lower_js(true, &[], &[fx(&pm, j_rs(addrof))]).unwrap();
    assert!(!body_of(&ok, "f").blocks.iter().any(|b| matches!(b.term, Terminator::Call(..))));
    let (cb, bad_other) = ("compiler builtin", fx(&void_j, j_es(bcall("__builtin_other", false))));
    let bad_addrof = fx(&void_j, j_es(bcall("_ZSt9addressofIiEPT_RS0_", true)));
    chk(true, &[], &[bad_other], "unsup", cb);
    chk(true, &[], &[bad_addrof], "unsup", cb);

    let s_t = j_rec("S");
    let rs = j_rec_def("S", 4, vec![j_fld("v", 0, &i32_j)], false);
    let sp = j_ptr(&s_t, false);
    let ps = [j_param("a", &s_t, false), j_param("b", &s_t, false)];
    let ta = |rref| {
        let e = j_ta(&sp, j_var(10, Some(0), &s_t), j_var(11, Some(1), &s_t), rref, "prvalue");
        j_fn("f", &sp, &ps, Some(&[j_rs(e)]))
    };
    chk(true, from_ref(&rs), &[ta(false)], "mal", "void call used as a value");
    assert!(lower_js(true, &[rs], &[ta(true)]).is_ok());

    let gl = |s, t| json!({"kind": "global_ref", "symbol": s, "ty": t, "value_category": "lvalue"});
    let fret = |sym, r, e| j_fn(sym, r, &[], Some(&[j_rs(e)]));
    chk(true, &[], &[fret("f", &pc, j_l2r(&pc, gl("gp", &pm)))], "mal", "global load");
    let g_same = j_l2r(&i32_j, j_cast("noop", &i32_j, "lvalue", gl("gi", &i32_j)));
    let g_qual = j_l2r(&pc, j_cast("noop", &pc, "lvalue", gl("gp", &pm)));
    let gf =
        [fret("ga", &i32_j, g_same.clone()), fret("gb", &i32_j, g_same), fret("gq", &pc, g_qual)];
    let gp = lower_js(true, &[], &gf).unwrap();
    let (sa, sq) =
        (body_of(&gp, "ga").blocks[1].stmts.last(), body_of(&gp, "gq").blocks[1].stmts.last());
    assert!(matches!(sa, Some(Stmt::Assign(_, Ty::I32, Expr::ReadPlace(..)))));
    assert!(matches!(sq, Some(Stmt::Assign(_, _, Expr::PtrCast(..)))));
    let g1 = fret("g1", &i32_j, j_l2r(&i32_j, gl("gi", &i32_j)));
    let g2 = fret("g2", &u32_j, j_l2r(&u32_j, gl("gi", &u32_j)));
    chk(true, &[], &[g1, g2], "mal", "read at two types");
}

#[test]
fn test_this_observation_in_place_init_and_dtor_epilogue_edges() {
    let (i32_j, bool_j, void_j) =
        (j_int(32, true), json!({"kind": "bool"}), json!({"kind": "void"}));
    let (bp, dp) = (j_ptr(&j_rec("Base"), false), j_ptr(&j_rec("Drv"), false));
    let base_r = j_rec_def("Base", 4, vec![j_fld("a", 0, &i32_j)], false);
    let drv_r = j_rec_def("Drv", 4, vec![j_fld("a", 0, &i32_j)], false);
    let hold_r = j_rec_def("Hold", 16, vec![j_fld("dp", 0, &dp), j_fld("x", 64, &i32_j)], false);
    let h_ptr = j_ptr(&j_rec("Hold"), false);
    let this_h = json!({"kind": "cxx_this", "ty": h_ptr, "value_category": "prvalue"});
    let r_dp = j_l2r(&dp, j_mem(this_h.clone(), "Hold", 0, "dp", &dp, true));
    let r_x = j_l2r(&i32_j, j_mem(this_h, "Hold", 1, "x", &i32_j, true));
    let dtb = json!({"kind": "cast", "cast_kind": "derived_to_base", "base_offset_bytes": 0,
                     "ty": bp, "value_category": "prvalue", "sub": r_dp});
    let fl = j_l2r(&bool_j, j_var(2, Some(1), &bool_j));
    let cnd = j_cond(fl, r_x, j_lit("0", &i32_j), &i32_j, "prvalue");
    let hp = [j_param("this", &h_ptr, true), j_param("fl", &bool_j, false)];
    let hb = [j_dv(10, &bp, Some(dtb)), j_dv(11, &i32_j, Some(cnd))];
    let hc = j_mfn("Hold::Hold", &void_j, &hp, Some(&hb), "ctor");
    let ch = j_fn("copy_h", &void_j, &[j_param("h", &j_rec("Hold"), false)], Some(&[]));
    assert!(lower_js(true, &[base_r, drv_r, hold_r], &[hc, ch]).is_ok());

    let esc_r = j_rec_def("Esc", 4, vec![j_fld("x", 0, &i32_j)], false);
    let ep = j_ptr(&j_rec("Esc"), false);
    let this_e = json!({"kind": "cxx_this", "ty": ep, "value_category": "prvalue"});
    let addr_e = j_un("addr_of", &ep, "prvalue", j_un("deref", &j_rec("Esc"), "lvalue", this_e));
    let bt = json!({"kind": "bool_lit", "value": true, "ty": bool_j, "value_category": "prvalue"});
    let if_e = json!({"kind": "if", "cond": bt, "then_branch": j_es(addr_e)});
    let ec = j_mfn("Esc::Esc", &void_j, &[j_param("this", &ep, true)], Some(&[if_e]), "ctor");
    let ce = j_fn("copy_e", &void_j, &[j_param("e", &j_rec("Esc"), false)], Some(&[]));
    chk(true, &[esc_r], &[ec, ce], "unsup", "address-dependent constructor");

    let tr_t = j_rec("Triv");
    let triv_r = j_rec_def("Triv", 4, vec![j_fld("x", 0, &i32_j)], false);
    let tp = j_ptr(&tr_t, false);
    let t_ctor = j_mfn("Triv::Triv", &void_j, &[j_param("this", &tp, true)], Some(&[]), "ctor");
    let helper = j_fn("helper", &i32_j, &[], None);
    let t_x = j_l2r(&i32_j, j_mem(j_var(10, None, &tr_t), "Triv", 0, "x", &i32_j, false));
    let race = j_bin("add", &i32_j, "prvalue", j_call("helper", &i32_j), t_x);
    let tc_nt = j_ctor("Triv", false, false, vec![]);
    let paren_c = json!({"kind": "paren", "sub": tc_nt, "ty": tr_t, "value_category": "prvalue"});
    let f_in =
        |init| j_fn("f", &i32_j, &[], Some(&[j_dv(10, &tr_t, Some(init)), j_rs(race.clone())]));
    chk(true, from_ref(&triv_r), &[f_in(paren_c), t_ctor.clone(), helper.clone()], "unseq", "call");
    let cl_lv = json!({"kind": "compound_literal", "is_file_scope": false, "is_const": false,
                       "init": tc_nt, "ty": tr_t, "value_category": "lvalue"});
    let comma_c = j_bin("comma", &tr_t, "prvalue", cl_lv, j_ctor("Triv", true, false, vec![]));
    let ok_cl = lower_js(true, from_ref(&triv_r), &[f_in(comma_c), t_ctor, helper]).unwrap();
    assert!(body_of(&ok_cl, "f").sig.abi_cxx);
    let c_prog = lower_js(false, &[], &[j_fn("cfn", &void_j, &[], Some(&[]))]).unwrap();
    assert!(!body_of(&c_prog, "cfn").sig.abi_cxx);
    let wrap_r = j_rec_def("Wrap", 4, vec![j_fld("f", 0, &tr_t)], false);
    let sub_dtor = j_mfn("Triv::~Triv", &void_j, &[j_param("this", &tp, true)], Some(&[]), "dtor");
    let mk_dtor = |sym, r| {
        let wp = j_param("this", &j_ptr(&j_rec("Wrap"), false), true);
        let mut f = j_mfn(sym, r, &[wp], Some(&[]), "dtor");
        let md = json!([{"record_id": "Wrap", "field_idx": 0, "dtor_symbol": "Triv::~Triv"}]);
        f["member_dtors"] = md;
        f
    };
    let dfns = [sub_dtor, mk_dtor("d_nv", &i32_j), mk_dtor("d_v", &void_j)];
    let dp = lower_js(true, &[triv_r, wrap_r], &dfns).unwrap();
    let has_dt = |n| body_of(&dp, n).blocks.iter().any(|b| matches!(b.term, Terminator::Call(..)));
    assert!(!has_dt("d_nv") && has_dt("d_v"));
}

#[test]
fn test_scopes_aliased_init_local_of_compound_lit_and_discard_edges() {
    let (i32_j, i64_j, void_j) = (j_int(32, true), j_int(64, true), json!({"kind": "void"}));
    let fv = |st: &[Value]| j_fn("f", &void_j, &[], Some(st));
    let lbl = json!({"kind": "label", "label": "done", "sub": {"kind": "null_stmt"}});
    let gt = json!({"kind": "goto", "label": "done"});
    let b1 = json!({"kind": "compound", "stmts": [j_dv(10, &i32_j, None), gt]});
    let b2 = json!({"kind": "compound", "stmts": [lbl]});
    assert!(lower_js(false, &[], &[fv(&[b1, b2])]).is_ok());
    chk(false, &[], &[fv(&[gt, j_dv(10, &i32_j, None), lbl])], "unsup", "across a declaration");

    let pad_t = j_rec("Pad");
    let pad_r = j_rec_def("Pad", 16, vec![j_fld("a", 0, &i32_j), j_fld("b", 64, &i64_j)], false);
    let helper = j_fn("helper", &i32_j, &[], None);
    let imp64 = json!({"kind": "implicit_value_init", "ty": i64_j, "value_category": "prvalue"});
    let pad_a = j_un("addr_of", &j_ptr(&pad_t, false), "prvalue", j_var(10, None, &pad_t));
    let pad_fn = |i0| {
        let il = j_il(vec![i0, imp64.clone()], false, &pad_t);
        fv(&[j_dv(10, &pad_t, Some(il)), j_es(pad_a.clone())])
    };
    assert!(lower_js(false, from_ref(&pad_r), &[pad_fn(j_lit("1", &i32_j))]).is_ok());
    let hc = j_call("helper", &i32_j);
    let c2 = j_bin("comma", &i32_j, "prvalue", hc.clone(), hc);
    chk(false, &[pad_r], &[pad_fn(c2), helper], "unsup", "self-referential partial");

    let arr2 = json!({"kind": "array", "elem": i32_j, "len": 2});
    let elts = vec![j_lit("1", &i32_j), j_lit("2", &i32_j)];
    let afn = |hu| fv(&[j_dv(10, &arr2, Some(j_il(elts.clone(), hu, &arr2)))]);
    chk(false, &[], &[afn(true)], "unsup", "initializer list for Array");
    assert!(lower_js(false, &[], &[afn(false)]).is_ok());

    let (idx_r, idx_t) = (j_rec_def("Idx", 4, vec![j_fld("idx", 0, &i32_j)], false), j_rec("Idx"));
    let p32 = j_ptr(&i32_j, false);
    let dec = j_cast("array_to_pointer_decay", &p32, "prvalue", j_var(10, None, &arr2));
    let ps =
        [j_param("d0", &i32_j, false), j_param("d1", &i32_j, false), j_param("i", &i32_j, false)];
    let mk_loc = |sym, idx| {
        let sub = json!({"kind": "array_subscript", "base": dec, "idx": j_l2r(&i32_j, idx),
                         "ty": i32_j, "value_category": "lvalue"});
        let bd = [j_dv(10, &arr2, None), j_dv(11, &idx_t, None), j_rs(j_l2r(&i32_j, sub))];
        j_fn(sym, &i32_j, &ps, Some(&bd))
    };
    let idx_m = j_mem(j_var(11, None, &idx_t), "Idx", 0, "idx", &i32_j, false);
    let lf = [mk_loc("p", j_var(3, Some(2), &i32_j)), mk_loc("f", idx_m)];
    let lp = lower_js(false, &[idx_r], &lf).unwrap();
    let idx_of = |b: &Body| {
        b.blocks[0].stmts.iter().find_map(|st| {
            let Stmt::Assign(_, _, Expr::ReadPlace(pl, _)) = st else { return None };
            pl.projs.last().and_then(|pr| if let Proj::Index(_, l) = pr { Some(*l) } else { None })
        })
    };
    assert_eq!(idx_of(body_of(&lp, "p")), Some(3));
    let (fb, f_idx) = (body_of(&lp, "f"), idx_of(body_of(&lp, "f")).unwrap());
    assert!(f_idx != 5 && fb.locals[f_idx].ty == Ty::I32);

    let clf = |cat| {
        let cl = json!({"kind": "compound_literal", "is_file_scope": false, "is_const": false,
                        "init": j_lit("7", &i32_j), "ty": i32_j, "value_category": cat});
        j_fn("f", &i32_j, &[], Some(&[j_rs(j_l2r(&i32_j, cl))]))
    };
    chk(false, &[], &[clf("prvalue")], "unsup", "lvalue form");
    assert!(lower_js(false, &[], &[clf("lvalue")]).is_ok());

    let s_t = j_rec("S");
    let rs = j_rec_def("S", 4, vec![j_fld("x", 0, &i32_j)], false);
    let rsm = j_rec_def("SMut", 4, vec![j_fld("x", 0, &i32_j)], true);
    let c_disc = j_cast("noop", &s_t, "prvalue", j_il(vec![j_lit("1", &i32_j)], false, &s_t));
    chk(false, from_ref(&rs), &[fv(&[j_es(c_disc)])], "unsup", "initializer list used as a value");
    let lval_d = j_es(j_cast("noop", &s_t, "lvalue", j_var(10, Some(0), &s_t)));
    let prim_d = j_es(j_cast("noop", &i32_j, "prvalue", j_lit("1", &i32_j)));
    let const_noop = |id: &str| {
        let ctor = j_ctor(id, true, false, vec![]);
        j_es(json!({"kind": "cast", "cast_kind": "noop", "ty": j_rec(id),
                    "is_const": true, "value_category": "prvalue", "sub": ctor}))
    };
    let dl = j_fn("dl", &void_j, &[j_param("s", &s_t, false)], Some(&[lval_d, prim_d]));
    let dp =
        lower_js(true, &[rs], &[dl, j_fn("dc", &void_j, &[], Some(&[const_noop("S")]))]).unwrap();
    let mut dl_st = body_of(&dp, "dl").blocks.iter().flat_map(|b| &b.stmts);
    assert!(!dl_st.any(|s| matches!(s, Stmt::StorageLive(_))));
    assert!(body_of(&dp, "dc").locals.iter().any(|l| l.is_const));
    chk(true, &[rsm], &[fv(&[const_noop("SMut")])], "unsup", "`mutable` subobject");
}

#[test]
fn test_ssenf_escape_glvalue_root_written_and_eval_edges() {
    let i32_j = j_int(32, true);
    let (v1, v2, l0) = (j_var(1, None, &i32_j), j_var(2, None, &i32_j), j_lit("0", &i32_j));
    let bl = json!({"kind": "bool_lit", "value": true,
                    "ty": {"kind": "bool"}, "value_category": "prvalue"});
    let asg = |l, r| pe(j_bin("assign", &i32_j, "prvalue", l, r));
    let chk_set = |pr: Value, lv: Value, col: fn(&RawExpr, &mut HashSet<u32>), exp: &[u32]| {
        let mut out = HashSet::new();
        col(&pe(pr), &mut out);
        assert!(out.is_empty());
        col(&pe(lv), &mut out);
        assert_eq!(out, exp.iter().copied().collect::<HashSet<_>>());
    };
    let cnd = |c| j_cond(bl.clone(), v1.clone(), v2.clone(), &i32_j, c);
    chk_set(cnd("prvalue"), cnd("lvalue"), collect_escaped, &[1, 2]);
    let noop_v1 = |c: &str| j_cast("noop", &i32_j, c, v1.clone());
    let wr_e = |v| j_bin("assign", &i32_j, "prvalue", v, l0.clone());
    let grv = collect_glvalue_root_vars;
    let chk_r = |f: &dyn Fn(&str) -> Value| chk_set(f("prvalue"), f("lvalue"), grv, &[1]);
    chk_r(&noop_v1);
    chk_r(&|c| j_bin("assign", &i32_j, c, v1.clone(), l0.clone()));
    chk_r(&|c| j_bin("comma", &i32_j, c, l0.clone(), v1.clone()));
    chk_r(&|c| j_un("pre_inc", &i32_j, c, v1.clone()));
    chk_r(&|c| j_ta(&i32_j, v1.clone(), l0.clone(), c == "lvalue", c));
    let empty = HashSet::new();
    let ssenf = Ssenf::new(&empty);
    let inner_w = j_bin("assign", &i32_j, "prvalue", v1.clone(), j_lit("5", &i32_j));
    let fp = ssenf.check_full_expr(&asg(noop_v1("prvalue"), inner_w.clone())).unwrap();
    assert_eq!(fp.mem_writes, 1);
    let err = ssenf.check_full_expr(&asg(noop_v1("lvalue"), inner_w)).unwrap_err();
    let LowerError::UnsequencedSideEffects { detail } = err else { panic!("wrong err {err:?}") };
    assert!(detail.contains("#1"));
    let wve = collect_written_vars_expr;
    let chk_w =
        |f: &dyn Fn(&str) -> Value, e| chk_set(wr_e(f("prvalue")), wr_e(f("lvalue")), wve, e);
    chk_w(&noop_v1, &[1]);
    chk_w(&|c| j_bin("comma", &i32_j, c, l0.clone(), v1.clone()), &[1]);
    chk_w(&|c| j_cond(bl.clone(), v1.clone(), v2.clone(), &i32_j, c), &[1, 2]);
    let fp_of = |e| ssenf.check_full_expr(&pe(e)).unwrap();
    assert!(!fp_of(j_ctor("S", true, false, vec![j_l2r(&i32_j, v1.clone())])).mem_reads);
    assert!(fp_of(j_ctor("S", false, true, vec![v1.clone()])).reads.is_empty());
    assert!(fp_of(j_ctor("S", true, true, vec![v1])).reads.contains(&1));
}
