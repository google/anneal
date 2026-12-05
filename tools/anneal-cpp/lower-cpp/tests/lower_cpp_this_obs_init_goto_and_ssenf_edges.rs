// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_lower_cpp`: ABI record gating, ctor `this`
//! observation, init aliasing and array fills, place guards, `cond_depth`,
//! `Noop` pointer casts, `Paren` branches, 64-bit unsigned bitfields, trivial
//! assign, `discard`, `goto`/labeled decls, `lean_str`, and SSENF evaluation.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{BinOp, Expr, Program, Sign, Stmt, Width},
    lower_bundle_json, lower_bundle_json_to_lean, EmitOptions, LowerError, Options,
};
use serde_json::{json, Value};

#[derive(Clone, Copy, Debug)]
enum Exp {
    Unsup,
    Malf,
    Abi,
}

const RECS_JSON: &str = "[\
{\"id\":\"struct.B\",\"name\":\"B\",\"is_union\":false,\"size_bytes\":4,\"align_bytes\":4,\
\"is_trivially_copyable\":true,\"bases\":[],\"fields\":[]},\
{\"id\":\"struct.S\",\"name\":\"S\",\"is_union\":false,\"size_bytes\":16,\"align_bytes\":8,\
\"is_trivially_copyable\":true,\"bases\":[{\"record_id\":\"struct.B\"}],\"fields\":[\
{\"name\":\"x\",\"offset_bits\":0,\"is_const\":false,\
\"ty\":{\"kind\":\"int\",\"bits\":32,\"signed\":true,\"is_char_like\":false}},\
{\"name\":\"r\",\"offset_bits\":64,\"is_const\":false,\
\"ty\":{\"kind\":\"ref\",\"is_const\":false,\"is_rvalue\":false,\"may_alias\":false,\
\"pointee\":{\"kind\":\"int\",\"bits\":32,\"signed\":true,\"is_char_like\":false}}}]},\
{\"id\":\"struct.Pad\",\"name\":\"Pad\",\"is_union\":false,\"size_bytes\":8,\"align_bytes\":4,\
\"is_trivially_copyable\":true,\"fields\":[\
{\"name\":\"a\",\"offset_bits\":0,\"is_const\":false,\
\"ty\":{\"kind\":\"int\",\"bits\":8,\"signed\":true,\"is_char_like\":true}},\
{\"name\":\"b\",\"offset_bits\":32,\"is_const\":false,\
\"ty\":{\"kind\":\"int\",\"bits\":32,\"signed\":true,\"is_char_like\":false}}]},\
{\"id\":\"struct.PWrap\",\"name\":\"PWrap\",\"is_union\":false,\"size_bytes\":8,\"align_bytes\":4,\
\"is_trivially_copyable\":true,\"fields\":[{\"name\":\"p\",\"offset_bits\":0,\"is_const\":false,\
\"ty\":{\"kind\":\"record\",\"id\":\"struct.Pad\"}}]},\
{\"id\":\"struct.Bf\",\"name\":\"Bf\",\"is_union\":false,\"size_bytes\":8,\"align_bytes\":8,\
\"is_trivially_copyable\":true,\"fields\":[\
{\"name\":\"bf\",\"offset_bits\":0,\"is_const\":false,\"bit_width\":64,\
\"ty\":{\"kind\":\"int\",\"bits\":64,\"signed\":false,\"is_char_like\":false}}]}\
]";

fn ty(k: &str) -> Value {
    json!({"kind": k})
}
fn rec(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}
fn int_t(b: u8, s: bool, c: bool) -> Value {
    json!({"kind": "int", "bits": b, "signed": s, "is_char_like": c})
}
fn it() -> Value {
    int_t(32, true, false)
}
fn di(b: u8) -> Value {
    json!({"kind": "direct_int", "bits": b})
}
fn pt(p: &Value) -> Value {
    json!({"kind": "ptr", "pointee": p, "is_const": false, "is_restrict": false,
           "may_alias": false})
}
fn i32l(v: i64) -> Value {
    json!({"kind": "int_lit", "value_str": v.to_string(), "bits": 32, "signed": true, "ty": it(),
           "value_category": "prvalue"})
}
fn imp(t: &Value) -> Value {
    json!({"kind": "implicit_value_init", "ty": t, "value_category": "prvalue"})
}
fn vr(id: u32, p: Option<u32>, t: &Value) -> Value {
    json!({"kind": "var_ref", "var_id": id, "is_param": p.is_some(), "param_idx": p, "ty": t,
           "value_category": "lvalue"})
}
fn mem(b: Value, r: &str, i: u32, n: &str, t: &Value, arrw: bool) -> Value {
    json!({"kind": "member", "base": b, "record_id": r, "field_idx": i, "field_name": n,
           "is_arrow": arrw, "is_bitfield": false, "ty": t, "value_category": "lvalue"})
}
fn cast(k: &str, s: Value, t: &Value, vc: &str) -> Value {
    json!({"kind": "cast", "cast_kind": k, "sub": s, "ty": t, "value_category": vc})
}
fn l2r(t: &Value, s: Value) -> Value {
    cast("lvalue_to_rvalue", s, t, "prvalue")
}
fn bin(op: &str, l: Value, r: Value, t: &Value, vc: &str) -> Value {
    json!({"kind": "binary_op", "op": op, "lhs": l, "rhs": r, "ty": t, "value_category": vc})
}
fn un(op: &str, s: Value, t: &Value, vc: &str) -> Value {
    json!({"kind": "unary_op", "op": op, "sub": s, "ty": t, "value_category": vc})
}
fn addr(id: u32, t: &Value) -> Value {
    un("addr_of", vr(id, None, t), &pt(t), "prvalue")
}
fn cl(v: i64, vc: &str) -> Value {
    json!({"kind": "compound_literal", "init": i32l(v), "is_file_scope": false, "is_const": false,
           "ty": it(), "value_category": vc})
}
fn il(inits: Vec<Value>, filler: Option<Value>, t: &Value) -> Value {
    json!({"kind": "init_list", "inits": inits, "array_filler": filler, "is_const": false,
           "ty": t, "value_category": "prvalue"})
}
fn dc(id: u32, t: &Value, init: Option<Value>) -> Value {
    json!({"kind": "decl_stmt", "var_id": id, "name": format!("v{id}"), "ty": t, "init": init,
           "is_const": false, "is_ref": false})
}
fn es(e: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": e})
}
fn call(s: &str, t: &Value, ob: Option<(Value, bool)>, a: &[Value], r: &[bool]) -> Value {
    let mut c = json!({"kind": "call", "callee_symbol": s, "is_indirect": false, "args": a,
                       "param_is_ref": r, "ty": t, "value_category": "prvalue"});
    if let Some((o, ip)) = ob {
        (c["implicit_object"], c["implicit_object_is_ptr"]) = (o, json!(ip));
    }
    c
}
type P<'a> = &'a [(Value, Value, bool)];
fn fn_w(y: &str, r: Value, ps: P<'_>, rp: Value, ci: Option<&[Value]>, s: &[Value]) -> Value {
    let p: Vec<Value> = ps.iter().enumerate().map(|(i, (t, _, th))| {
        json!({"name": format!("p{i}"), "ty": t, "is_const": false, "is_this": th})
    }).collect();
    let pp: Vec<Value> = ps.iter().map(|(_, x, _)| x.clone()).collect();
    let mut f = json!({"symbol": y, "unmangled_name": y, "is_extern_c": true, "is_definition": true,
        "is_variadic": false, "return_ty": r, "params": p,
        "abi_witness": {"cc": "c", "param_passing": pp, "return_passing": rp},
        "body_stmt": {"kind": "compound", "stmts": s}});
    if let Some(inits) = ci {
        (f["method_kind"], f["is_trivial"], f["ctor_inits"]) =
            (json!("ctor"), json!(false), json!(inits));
    }
    f
}
fn vf(sym: &str, s: &[Value]) -> Value {
    fn_w(sym, ty("void"), &[], ty("ignore"), None, s)
}
fn bdl(cxx: bool, fns: &[Value]) -> String {
    let recs: Value = serde_json::from_str(RECS_JSON).unwrap();
    let std = if cxx { "c++20" } else { "c11" };
    let lp = json!({"pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
        "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
        "little_endian": true, "is_cplusplus": cxx, "lang_standard": std});
    json!({"schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "tu_main_file": "e.cpp", "records": recs, "functions": fns, "lang_policy": lp})
    .to_string()
}
fn ok(cxx: bool, f: &[Value]) -> Program {
    lower_bundle_json(&bdl(cxx, f), &Options::default()).unwrap_or_else(|e| panic!("ok: {e:?}"))
}
fn err(cxx: bool, f: &[Value], exp: Exp, needle: &str) {
    let e = lower_bundle_json(&bdl(cxx, f), &Options::default()).expect_err("err");
    let d = match (&e, exp) {
        (LowerError::UnsupportedConstruct { detail }, Exp::Unsup) => detail,
        (LowerError::Malformed { detail }, Exp::Malf) => detail,
        (LowerError::AbiMismatch { detail }, Exp::Abi) => detail,
        _ => panic!("wanted {exp:?} `{needle}`, got {e:?}"),
    };
    assert!(d.contains(needle), "missing `{needle}` in `{d}`");
}
fn err1(cxx: bool, s: &[Value], e: Exp, n: &str) {
    err(cxx, &[vf("f", s)], e, n);
}

#[test]
fn abi_record_passing_and_ctor_this_observation_edges() {
    let (vt, bt, it) = (ty("void"), ty("bool"), it());
    let (rs, rb) = (rec("struct.S"), rec("struct.B"));
    let ri = json!({"kind": "ref", "pointee": it, "is_const": false, "is_rvalue": false,
        "may_alias": false});
    let (ps, pi, ign, dp) = (pt(&rs), pt(&it), ty("ignore"), ty("direct_ptr"));
    let bp = fn_w("bp", vt.clone(), &[(rs.clone(), ign.clone(), false)], ign.clone(), None, &[]);
    let br = fn_w("br", rs.clone(), &[], ign.clone(), None, &[dc(1, &rs, None)]);
    let xp = fn_w("xp", vt.clone(), &[(it.clone(), ign.clone(), false)], ign.clone(), None, &[]);
    let xr = fn_w("xr", it.clone(), &[], ign.clone(), None, &[]);
    for (cxx, f, e, n) in [
        (false, bp.clone(), Exp::Unsup, "by-value aggregate"),
        (false, br.clone(), Exp::Unsup, "by-value aggregate"),
        (true, xp, Exp::Abi, "classified as"),
        (true, xr, Exp::Abi, "classified as"),
    ] {
        err(cxx, &[f], e, n);
    }

    let use_s = vf("use_s", &[dc(1, &rs, None), es(l2r(&rs, vr(1, None, &rs)))]);
    let hlp = fn_w("hlp", it.clone(), &[(pi, dp.clone(), false)], di(32), None, &[]);
    let m_hlp = fn_w("m_hlp", it.clone(), &[(ps.clone(), dp.clone(), false)], di(32), None, &[]);
    let idr = json!({"kind": "return", "expr": l2r(&ps, vr(10, Some(0), &ps))});
    let idp = fn_w("idp", ps.clone(), &[(ps.clone(), dp.clone(), false)], dp.clone(), None, &[idr]);
    let tp = json!({"kind": "cxx_this", "ty": ps, "value_category": "prvalue"});
    let (ls, lps, li) = (vr(20, None, &rs), vr(21, None, &ps), vr(22, None, &it));
    let np =
        json!({"kind": "nullptr_lit", "ty": {"kind": "nullptr_t"}, "value_category": "prvalue"});
    let cst_b = json!({"kind": "construct", "record_id": "struct.B", "ctor_symbol": "_ZN1BC2ERi",
        "args": [li.clone()], "param_is_ref": [true], "is_trivial": false,
        "construction_kind": "complete", "is_const": false, "ty": rb, "value_category": "prvalue"});
    let b_ps = [(pt(&rb), dp.clone(), true), (ri.clone(), dp.clone(), false)];
    let bc = fn_w("_ZN1BC2ERi", vt.clone(), &b_ps, ign.clone(), Some(&[]), &[]);
    let mut rd = dc(23, &ri, Some(li.clone()));
    rd["is_ref"] = json!(true);
    let ok_s = [
        dc(22, &it, Some(i32l(3))),
        dc(21, &ps, Some(cast("null_to_pointer", np, &ps, "prvalue"))),
        rd,
        dc(20, &rs, Some(il(vec![i32l(1), li.clone()], None, &rs))),
        es(call("m_hlp", &vt, Some((ls, false)), &[], &[])),
        es(call("m_hlp", &vt, Some((l2r(&ps, lps), true)), &[], &[])),
        es(call("hlp", &vt, None, &[li], &[true])),
        es(cst_b),
    ];
    let f_ci = json!({"kind": "field", "record_id": "struct.S", "field_idx": 1, "field_name": "r",
        "init": vr(19, Some(1), &it)});
    let b_ci =
        json!({"kind": "base", "record_id": "struct.B", "offset_bytes": 0, "init": imp(&rb)});
    let s_ps = [(ps.clone(), dp.clone(), true), (it.clone(), di(32), false)];
    let mk_s =
        |ci: &[Value], s: &[Value]| fn_w("_ZN1SC2Ei", vt.clone(), &s_ps, ign.clone(), Some(ci), s);
    let cis = [f_ci, b_ci];
    ok(true, &[bp, br, use_s.clone(), hlp, m_hlp, bc, mk_s(&cis, &ok_s)]);

    let mut ic = call("hlp", &vt, None, &[i32l(0)], &[false]);
    ic["is_indirect"] = json!(true);
    let ind_s = [es(ic)];
    err(true, &[use_s.clone(), mk_s(&[], &ind_s)], Exp::Unsup, "indirect call");

    let arrw_c = call("idp", &ps, None, std::slice::from_ref(&tp), &[false]);
    let arrw = mem(arrw_c, "struct.S", 0, "x", &it, true);
    let bt_l = json!({"kind": "bool_lit", "value": true, "ty": bt, "value_category": "prvalue"});
    let cnd = json!({"kind": "conditional", "cond": bt_l,
        "then_expr": mem(tp, "struct.S", 0, "x", &it, true), "else_expr": vr(22, None, &it),
        "ty": it, "value_category": "lvalue"});
    for bad in [arrw, cnd] {
        let bs = [dc(22, &it, Some(i32l(1))), es(bad)];
        err(true, &[use_s.clone(), idp.clone(), mk_s(&[], &bs)], Exp::Unsup, "address-dependent");
    }
}

#[test]
fn init_into_aliasing_array_and_place_edges() {
    let (it, i8t, pr, rs, rb) =
        (it(), int_t(8, true, true), rec("struct.Pad"), rec("struct.S"), rec("struct.B"));
    let i8l = json!({"kind": "int_lit", "value_str": "1", "bits": 8, "signed": true, "ty": i8t,
        "value_category": "prvalue"});
    let p_a = l2r(&i8t, mem(vr(10, Some(1), &pr), "struct.Pad", 0, "a", &i8t, false));
    let ci = [json!({"kind": "field", "record_id": "struct.PWrap", "field_idx": 0,
        "field_name": "p", "init": il(vec![p_a, imp(&it)], None, &pr)})];
    let pw_p = [(pt(&rec("struct.PWrap")), ty("direct_ptr"), true), (pr.clone(), di(64), false)];
    let c_pw = fn_w("_ZN5PWrapC2E3Pad", ty("void"), &pw_p, ty("ignore"), Some(&ci), &[]);
    let udc = cast("user_defined_conversion", vr(1, None, &it), &it, "lvalue");
    let u_s = [dc(1, &it, Some(i32l(1))), dc(2, &it, Some(l2r(&it, udc.clone())))];
    ok(true, &[c_pw, vf("u", &u_s)]);

    let a2 = json!({"kind": "array", "elem": it, "len": 2});
    let a3 = json!({"kind": "array", "elem": it, "len": 3});
    let pd = |id, e| dc(id, &pr, Some(il(vec![e, imp(&it)], None, &pr)));
    let gi_r = json!({"kind": "return", "expr": i32l(1)});
    let gi = fn_w("gi", it.clone(), &[], di(32), None, &[gi_r]);
    let s_c = [
        dc(1, &it, Some(cl(7, "prvalue"))),
        pd(2, i8l.clone()),
        dc(3, &pt(&pr), Some(addr(2, &pr))),
        dc(4, &a3, Some(il(vec![i32l(9)], Some(imp(&it)), &a3))),
    ];
    let nd = il(vec![call("gi", &it, None, &[], &[]), imp(&it)], None, &a2);
    let f_nd = vf("f2", &[dc(1, &a2, Some(nd)), dc(2, &pt(&a2), Some(addr(1, &a2)))]);
    let p_all = ok(false, &[gi, vf("f", &s_c), f_nd]);
    let zc = |i: usize| -> usize {
        p_all.bodies[i]
            .blocks
            .iter()
            .map(|b| b.stmts.iter().filter(|s| matches!(s, Stmt::ZeroInit(..))).count())
            .sum()
    };
    assert_eq!((zc(1), zc(2)), (2, 1));

    let g8_r = json!({"kind": "return", "expr": i8l.clone()});
    let g8 = fn_w("g", i8t.clone(), &[(i8t.clone(), di(8), false)], di(8), None, &[g8_r]);
    let cg = |a| call("g", &i8t, None, &[a], &[false]);
    let al_s = [pd(1, cg(cg(i8l))), dc(2, &pt(&pr), Some(addr(1, &pr)))];
    err(false, &[g8, vf("f", &al_s)], Exp::Unsup, "self-referential partial initializer");
    err1(false, &[dc(1, &it, Some(cl(7, "lvalue")))], Exp::Malf, "lvalue used as a value");
    let mut d2b = cast("derived_to_base", vr(1, None, &rs), &rb, "prvalue");
    d2b["base_offset_bytes"] = json!(0);
    let asg = l2r(&it, bin("assign", vr(1, None, &it), i32l(2), &it, "lvalue"));
    for (cxx, stmts) in [
        (false, vec![dc(1, &it, Some(i32l(1))), es(l2r(&it, udc))]),
        (true, vec![dc(1, &rs, None), es(un("addr_of", d2b, &pt(&rb), "prvalue"))]),
        (false, vec![dc(1, &it, Some(i32l(1))), es(asg)]),
    ] {
        err1(cxx, &stmts, Exp::Unsup, "lvalue");
    }
}

#[test]
fn cond_depth_cast_branch_bitfield_goto_lean_and_ssenf_edges() {
    let (vt, bt, it, ut, sbf) =
        (ty("void"), ty("bool"), it(), int_t(64, false, false), rec("struct.Bf"));
    let (a2, rs) = (json!({"kind": "array", "elem": it, "len": 2}), rec("struct.S"));
    let bl = |b| json!({"kind": "bool_lit", "value": b, "ty": bt, "value_category": "prvalue"});
    let cnd = |c, t, e| {
        json!({"kind": "conditional", "cond": c, "then_expr": t, "else_expr": e,
        "ty": it, "value_category": "prvalue"})
    };

    let nst = cnd(bl(true), cnd(bl(false), i32l(1), i32l(2)), i32l(3));
    let ne0 = |id, i| bin("ne", l2r(&it, vr(id, Some(i), &it)), i32l(0), &bt, "prvalue");
    let pc = json!({"kind": "paren", "sub": bin("log_and", ne0(1, 0), ne0(2, 1), &bt, "prvalue"),
        "ty": bt, "value_category": "prvalue"});
    let if_p = json!({"kind": "if", "cond": pc, "then_branch": {"kind": "return", "expr": i32l(1)},
        "else_branch": {"kind": "return", "expr": i32l(0)}});
    let br_p = [(it.clone(), di(32), false), (it.clone(), di(32), false)];
    let f_br = fn_w("f_br", it.clone(), &br_p, di(32), None, &[if_p]);
    let mut bfm = mem(vr(1, None, &sbf), "struct.Bf", 0, "bf", &ut, false);
    bfm["is_bitfield"] = json!(true);
    let f_bf = vf("f_bf", &[dc(1, &sbf, None), es(un("post_inc", bfm, &ut, "prvalue"))]);
    let cmpd = |s: Vec<Value>| json!({"kind": "compound", "stmts": s});
    let g_l = json!({"kind": "goto", "label": "l"});
    let lbl = |l, s| json!({"kind": "label", "label": l, "sub": s});
    let ta = dc(2, &pt(&it), Some(addr(1, &it)));
    let gt_s = [
        dc(1, &it, Some(nst)),
        dc(2, &it, Some(l2r(&it, cl(5, "lvalue")))),
        g_l.clone(),
        cmpd(vec![lbl("l", ty("null_stmt"))]),
    ];
    let f_lb = vf("f\u{0080}", &[lbl("top", dc(1, &it, Some(i32l(1)))), ta.clone()]);
    let if_c = |c| json!({"kind": "if", "cond": c, "then_branch": {"kind": "null_stmt"}});
    let eq9 = |e, t: &Value| bin("eq", e, l2r(t, vr(9, None, t)), &bt, "prvalue");
    let full = |e| es(bin("log_and", e, bl(true), &bt, "prvalue"));
    let drf = un("deref", l2r(&pt(&it), vr(2, None, &pt(&it))), &it, "lvalue");
    let dcy = cast("array_to_pointer_decay", vr(3, None, &a2), &pt(&it), "prvalue");
    let gr = json!({"kind": "global_ref", "symbol": "g", "ty": it, "value_category": "lvalue"});
    let ss_s = [
        dc(9, &it, Some(i32l(0))),
        dc(2, &pt(&it), None),
        dc(3, &a2, None),
        full(eq9(l2r(&it, cl(1, "lvalue")), &it)),
        if_c(eq9(l2r(&it, drf), &it)),
        if_c(bin("eq", dcy, l2r(&pt(&it), vr(2, None, &pt(&it))), &bt, "prvalue")),
        if_c(l2r(&it, gr)),
    ];
    let p_c = ok(false, &[f_br, f_bf, vf("f_gt", &gt_s), f_lb, vf("f_ss", &ss_s)]);
    assert_eq!(p_c.bodies[0].locals.len(), 3, "Paren LogAnd avoids bool temp");
    let w64 = |s: &Stmt| {
        matches!(s, Stmt::Assign(_, _, Expr::Binary(BinOp::Add, _, _, r))
        if matches!(r.as_ref(), Expr::ConstInt(Width::W64, Sign::Unsigned, false, 1)))
    };
    assert!(p_c.bodies[1].blocks.iter().flat_map(|b| &b.stmts).any(w64));
    assert!(p_c.bodies.iter().any(|b| b.identity == "anneal.global_load.g"));
    let ln =
        lower_bundle_json_to_lean(&bdl(false, &[vf("f\u{0080}", &[])]), &EmitOptions::default());
    let ln = ln.unwrap();
    assert!(ln.contains("\\u0080") && !ln.contains("\\x80"), "lean:\n{ln}");

    let b_o = Some((vr(1, None, &pt(&sbf)), true));
    let mut bta = call("_ZN2BfaSERKS_", &pt(&sbf), b_o, &[vr(2, None, &sbf)], &[true]);
    (bta["returns_ref"], bta["trivial_assign"]) = (json!(true), json!(true));
    let mat = json!({"kind": "materialize_temporary", "sub": i32l(1), "lifetime_extended": false,
        "is_const": false, "ty": it, "value_category": "lvalue"});
    let c_arg = json!({"kind": "construct", "record_id": "struct.S", "ctor_symbol": "_ZN1SC2EOS_",
        "args": [imp(&rs)], "param_is_ref": [false], "is_trivial": false, "is_copy_or_move": true,
        "construction_kind": "complete", "is_const": false, "ty": rs, "value_category": "prvalue"});
    let cpf_p = [(pt(&rs), ty("direct_ptr"), true), (rs.clone(), di(32), false)];
    let cpf = fn_w("_ZN1SC2EOS_", vt, &cpf_p, ty("ignore"), None, &[]);
    let f_np = vf("f_np", &[es(cast("noop", imp(&sbf), &sbf, "prvalue"))]);
    let xx_s = [dc(9, &it, Some(i32l(0))), full(eq9(l2r(&it, mat), &it)), dc(1, &rs, Some(c_arg))];
    ok(true, &[cpf, f_np, vf("f_xx", &xx_s)]);

    let bta_s = [dc(1, &pt(&sbf), None), dc(2, &sbf, None), es(bta)];
    err1(true, &bta_s, Exp::Malf, "without an object");
    let cc = cnd(bl(true), l2r(&it, cl(5, "lvalue")), i32l(0));
    for (s, nd) in [
        (vec![dc(1, &it, Some(cc))], "conditionally"),
        (vec![es(cast("noop", i32l(0), &pt(&it), "prvalue"))], "cast from"),
        (vec![es(cl(1, "prvalue"))], "compound literal used as a value"),
        (vec![g_l, cmpd(vec![dc(1, &it, None), lbl("l", ty("null_stmt"))])], "past a declaration"),
        (vec![cmpd(vec![dc(1, &it, Some(i32l(1))), ta])], "nested scope"),
    ] {
        err1(false, &s, Exp::Unsup, nd);
    }
}
