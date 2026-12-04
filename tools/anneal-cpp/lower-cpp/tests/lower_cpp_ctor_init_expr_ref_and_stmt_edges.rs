// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_lower_cpp`: compound-assign and lvalue
//! conditional SSENF escapes, base ctor init escapes, `Construct` kind
//! checks, `bound_dtor` and `expr_is_const` conversion unwrapping, `mutable`
//! array locals, `return` `this`-observation, in-place init and dtor-local
//! escapes, loop-nested `switch` labels, unsorted `dense_bits` fields,
//! parenthesized array decay, C++ prvalue compound literals, short-circuit
//! `cond_depth`, bit-field `++` pinning, C11 void returns, and `goto` cleanup.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{BinOp, Expr, Program, Proj, Stmt, Terminator, Ty},
    lower_bundle_json,
    raw::parse_expr,
    ssenf::collect_glvalue_root_vars,
    LowerError, Options,
};
use serde_json::{json, Value};

fn it() -> Value {
    json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false})
}
fn k(kind: &str) -> Value {
    json!({"kind": kind})
}
fn pt(p: &Value) -> Value {
    json!({"kind": "ptr", "pointee": p, "is_const": false,
           "is_restrict": false, "may_alias": false})
}
fn rt(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}
fn lit(v: i64) -> Value {
    json!({"kind": "int_lit", "value_str": v.to_string(), "bits": 32,
           "signed": true, "ty": it(), "value_category": "prvalue"})
}
fn bl(v: bool) -> Value {
    json!({"kind": "bool_lit", "value": v, "ty": k("bool"), "value_category": "prvalue"})
}
fn vr(id: u32, ty: &Value) -> Value {
    json!({"kind": "var_ref", "var_id": id, "is_param": false,
           "ty": ty, "value_category": "lvalue"})
}
fn pr(id: u32, idx: u32, ty: &Value) -> Value {
    json!({"kind": "var_ref", "var_id": id, "is_param": true,
           "param_idx": idx, "ty": ty, "value_category": "lvalue"})
}
fn cast(kind: &str, ty: &Value, cat: &str, sub: Value) -> Value {
    json!({"kind": "cast", "cast_kind": kind, "ty": ty, "value_category": cat, "sub": sub})
}
fn l2r(ty: &Value, sub: Value) -> Value {
    cast("lvalue_to_rvalue", ty, "prvalue", sub)
}
fn bin(op: &str, ty: &Value, cat: &str, lhs: Value, rhs: Value) -> Value {
    json!({"kind": "binary_op", "op": op, "lhs": lhs, "rhs": rhs, "ty": ty, "value_category": cat})
}
fn add(l: Value, r: Value) -> Value {
    bin("add", &it(), "prvalue", l, r)
}
fn mbr(base: Value, rec: &str, name: &str, arrow: bool, bf: bool) -> Value {
    json!({"kind": "member", "base": base, "record_id": rec, "field_idx": 0,
           "field_name": name, "is_arrow": arrow, "is_bitfield": bf,
           "ty": it(), "value_category": "lvalue"})
}
fn mx(base: Value, rec: &str) -> Value {
    l2r(&it(), mbr(base, rec, "x", false, false))
}
fn call(sym: &str, args: Vec<Value>, ty: &Value, is_c: bool) -> Value {
    json!({"kind": "call", "callee_symbol": sym, "is_indirect": false, "args": args,
           "param_is_ref": vec![false; args.len()], "ty": ty, "is_const": is_c,
           "value_category": "prvalue"})
}
fn mat(ty: &Value, sub: Value) -> Value {
    json!({"kind": "materialize_temporary", "ty": ty, "value_category": "xvalue",
           "is_const": false, "lifetime_extended": false, "dtor_symbol": null, "sub": sub})
}
fn cl(ty: &Value, cat: &str, init: Value) -> Value {
    json!({"kind": "compound_literal", "is_file_scope": false, "is_const": false,
           "ty": ty, "value_category": cat, "init": init})
}
fn dv(id: u32, ty: &Value, init: Option<Value>) -> Value {
    json!({"kind": "decl_stmt", "var_id": id, "name": format!("v{id}"),
           "ty": ty, "is_const": false, "is_ref": false, "init": init})
}
fn es(e: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": e})
}
fn rs(e: Value) -> Value {
    json!({"kind": "return", "expr": e})
}
fn vi(ty: &Value) -> Value {
    json!({"kind": "implicit_value_init", "ty": ty, "value_category": "prvalue"})
}
fn il(ty: &Value, inits: Vec<Value>, filler: Option<Value>) -> Value {
    json!({"kind": "init_list", "inits": inits, "is_const": false,
           "ty": ty, "value_category": "prvalue", "array_filler": filler})
}
fn ctor_e(sym: &str, rec: &str, triv: bool, kind: Option<&str>) -> Value {
    json!({"kind": "construct", "record_id": rec, "ctor_symbol": sym, "args": [],
           "param_is_ref": [], "is_trivial": triv, "is_default": triv, "is_const": false,
           "ty": rt(rec), "value_category": "prvalue", "construction_kind": kind})
}
fn rec_s(id: &str, triv: bool, has_mut: bool) -> Value {
    json!({"id": id, "is_union": false, "size_bytes": 4, "align_bytes": 4,
           "is_trivially_copyable": triv, "has_mutable": has_mut,
           "fields": [{"name": "x", "offset_bits": 0, "ty": it(), "is_const": false}]})
}
fn pm(name: &str, ty: Value, this: bool) -> Value {
    json!({"name": name, "ty": ty, "is_const": false, "is_this": this})
}
fn pass_of(ty: &Value) -> Value {
    match ty["kind"].as_str() {
        Some("void") => json!({"kind": "ignore"}),
        Some("ptr") => json!({"kind": "direct_ptr"}),
        _ => json!({"kind": "direct_int", "bits": 32}),
    }
}
fn fn_i(sym: &str, ret: &Value, p: &[Value], body: Option<&[Value]>) -> Value {
    let pp: Vec<Value> = p.iter().map(|a| pass_of(&a["ty"])).collect();
    json!({"symbol": sym, "unmangled_name": sym, "is_extern_c": true,
           "is_definition": body.is_some(), "is_variadic": false, "return_ty": ret, "params": p,
           "abi_witness": {"cc": "c", "param_passing": pp, "return_passing": pass_of(ret)},
           "body_stmt": body.map(|s| json!({"kind": "compound", "stmts": s}))})
}
fn fn0(sym: &str, ret: &Value, stmts: &[Value]) -> Value {
    fn_i(sym, ret, &[], Some(stmts))
}
fn low(cxx: bool, recs: &[Value], fns: &[Value]) -> Result<Program, LowerError> {
    let std = if cxx { "c++20" } else { "c11" };
    let txt = serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu", "tu_main_file": "e.cpp",
        "records": recs, "functions": fns,
        "lang_policy": {"pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
                        "signed_overflow": "iso_ub", "fast_math": false,
                        "exceptions_enabled": false, "little_endian": true,
                        "is_cplusplus": cxx, "lang_standard": std}
    }))
    .expect("serialize bundle");
    lower_bundle_json(&txt, &Options::default())
}
fn ok(cxx: bool, r: &[Value], f: &[Value]) -> Program {
    low(cxx, r, f).expect("lower ok")
}
fn chk(cxx: bool, r: &[Value], f: &[Value], kind: &str, needle: &str) {
    let msg = match (kind, low(cxx, r, f)) {
        ("unseq", Err(LowerError::UnsequencedSideEffects { detail }))
        | ("unsup", Err(LowerError::UnsupportedConstruct { detail }))
        | ("malformed", Err(LowerError::Malformed { detail })) => detail,
        (x, other) => panic!("expected {x} `{needle}`, got {other:?}"),
    };
    assert!(msg.contains(needle), "missing `{needle}` in `{msg}`");
}
fn uq(cxx: bool, r: &[Value], f: &[Value]) {
    chk(cxx, r, f, "unseq", "reads memory");
}
fn any_st(p: &Program, f: impl Fn(&Stmt) -> bool) -> bool {
    p.bodies[0].blocks.iter().any(|b| b.stmts.iter().any(&f))
}

#[test]
fn ssenf_compound_assign_lval_cond_and_base_ctor_init_escape_edges() {
    let (h, pi, vt) = (fn_i("h", &it(), &[], None), pt(&it()), k("void"));
    let mut ca = bin("add_assign", &it(), "lvalue", vr(1, &it()), call("h", vec![], &it(), false));
    (ca["compute_lhs_ty"], ca["compute_result_ty"]) = (it(), it());
    let addr1 = json!({"kind": "unary_op", "op": "addr_of", "ty": pi,
                       "value_category": "prvalue", "sub": vr(1, &it())});
    let (d1, d2) = (dv(1, &it(), Some(lit(0))), dv(2, &pi, Some(addr1)));
    uq(false, &[], &[fn0("e", &vt, &[d1.clone(), d2, es(ca.clone())]), h.clone()]);
    ok(false, &[], &[fn0("o", &vt, &[d1, es(ca)]), h.clone()]);

    let c_ref = json!({"kind": "conditional", "cond": bl(true), "ty": it(),
                       "value_category": "lvalue", "then_expr": vr(1, &it()),
                       "else_expr": vr(2, &it())});
    let mut c_pr = c_ref.clone();
    c_pr["value_category"] = json!("prvalue");
    let (mut roots, mut pr_roots) =
        (std::collections::HashSet::new(), std::collections::HashSet::new());
    collect_glvalue_root_vars(&parse_expr(&c_ref).expect("parse"), &mut roots);
    collect_glvalue_root_vars(&parse_expr(&c_pr).expect("parse"), &mut pr_roots);
    assert!(roots.contains(&1) && roots.contains(&2) && pr_roots.is_empty());

    let (br, dt) = (rec_s("B", true, false), rt("D"));
    let dr = json!({"id": "D", "is_union": false, "size_bytes": 4, "align_bytes": 4,
                    "is_trivially_copyable": true, "fields": [], "bases": [{"record_id": "B"}]});
    let (tp, xr) = (fn_i("tp", &it(), &[pm("p", pi.clone(), false)], None), pr(2, 1, &it()));
    let mk_d = |el: Value| {
        let ci = json!({"kind": "base", "record_id": "B", "offset_bytes": 0,
                        "init": il(&rt("B"), vec![el], None)});
        let b = es(add(l2r(&it(), xr.clone()), call("h", vec![], &it(), false)));
        let ps = &[pm("this", pt(&dt), true), pm("x", it(), false)];
        let mut f = fn_i("_ZN1DC2Ei", &vt, ps, Some(&[b]));
        (f["method_kind"], f["ctor_inits"]) = (json!("ctor"), json!([ci]));
        f
    };
    let ax = json!({"kind": "unary_op", "op": "addr_of", "ty": pi,
                    "value_category": "prvalue", "sub": xr.clone()});
    let recs = [br, dr];
    uq(true, &recs, &[mk_d(call("tp", vec![ax], &it(), false)), h.clone(), tp.clone()]);
    ok(true, &recs, &[mk_d(l2r(&it(), xr.clone())), h, tp]);
}

#[test]
fn ctor_kind_bound_dtor_udc_const_and_mutable_array_edges() {
    let (st, sr, vt) = (rt("S"), [rec_s("S", true, false)], k("void"));
    for ck in [Some("base"), None] {
        let f = fn0("c", &vt, &[dv(1, &st, Some(ctor_e("_ZN1SC2Ev", "S", true, ck)))]);
        chk(true, &sr, &[f], "unsup", "array element, base, or delegation");
    }
    let ok_c = ctor_e("_ZN1SC2Ev", "S", true, Some("complete"));
    ok(true, &sr, &[fn0("c", &vt, &[dv(1, &st, Some(ok_c))])]);

    let ds = "_ZN1SD1Ev";
    let (df, i_l) =
        (fn_i(ds, &vt, &[pm("this", pt(&st), true)], None), il(&st, vec![lit(3)], None));
    let bnd = json!({"kind": "bind_temporary", "dtor_symbol": ds, "ty": st,
                     "value_category": "prvalue", "is_const": false, "sub": i_l});
    let mk_m = |s: Value| {
        fn0("m", &it(), &[rs(mx(mat(&st, cast("constructor_conversion", &st, "prvalue", s)), "S"))])
    };
    let has_c = |p: &Program| {
        p.bodies[0].blocks.iter().any(|b| matches!(&b.term, Terminator::Call(s, ..) if s == ds))
    };
    let sr_nt = [rec_s("S", false, false)];
    assert!(has_c(&ok(true, &sr_nt, &[mk_m(bnd), df.clone()])));
    assert!(!has_c(&ok(true, &sr_nt, &[mk_m(i_l), df])));

    let (ht, hr, mk_h) = (rt("HM"), [rec_s("HM", true, true)], fn_i("mk", &rt("HM"), &[], None));
    let udc = |c: bool| {
        let cv = cast("user_defined_conversion", &ht, "prvalue", call("mk", vec![], &ht, c));
        fn0("u", &vt, &[es(mbr(mat(&ht, cv), "HM", "x", false, false))])
    };
    chk(true, &hr, &[udc(true), mk_h.clone()], "unsup", "mutable");
    ok(true, &hr, &[udc(false), mk_h]);

    let ah = json!({"kind": "array", "elem": ht, "len": 2});
    let mut dc = dv(1, &ah, None);
    dc["is_const"] = json!(true);
    chk(true, &hr, &[fn0("a", &vt, &[dc])], "unsup", "mutable");
    ok(true, &hr, &[fn0("a", &vt, &[dv(1, &ah, None)])]);

    let tp = json!({"kind": "cxx_this", "ty": pt(&st), "value_category": "prvalue"});
    let cp = fn0("cp", &vt, &[dv(1, &st, None), es(l2r(&st, vr(1, &st)))]);
    let mk_s = |e: Value| {
        let b = [rs(cast("to_void", &vt, "prvalue", e))];
        let mut f = fn_i("_ZN1SC2Ev", &vt, &[pm("this", pt(&st), true)], Some(&b));
        f["method_kind"] = json!("ctor");
        f
    };
    chk(true, &sr, &[cp.clone(), mk_s(tp.clone())], "unsup", "address-dependent constructor");
    ok(true, &sr, &[cp, mk_s(l2r(&it(), mbr(tp, "S", "x", true, false)))]);
}

#[test]
fn init_in_place_escape_and_decl_dtor_edges() {
    let (st, sr, vt) = (rt("S"), [rec_s("S", true, false)], k("void"));
    let h = fn_i("h", &it(), &[], None);
    let cf = fn_i("_ZN1SC2Ev", &vt, &[pm("this", pt(&st), true)], None);
    let df = fn_i("_ZN1SD1Ev", &vt, &[pm("this", pt(&st), true)], None);
    let nt = ctor_e("_ZN1SC2Ev", "S", false, Some("complete"));
    let tr = ctor_e("_ZN1SC2Ev", "S", true, Some("complete"));
    let add_h = |e: Value| es(add(e, call("h", vec![], &it(), false)));
    let u_s = add_h(mx(vr(1, &st), "S"));
    let run = |i: Value| fn0("f", &vt, &[dv(1, &st, Some(i)), u_s.clone()]);
    let cond = |c: Value| {
        json!({"kind": "conditional", "cond": bin("comma", &k("bool"), "prvalue", c, bl(true)),
               "then_expr": vi(&st), "else_expr": vi(&st), "ty": st, "value_category": "prvalue"})
    };
    let cm = |x: Value| bin("comma", &st, "prvalue", x, vi(&st));
    for (bad, good) in [
        (cl(&st, "prvalue", nt.clone()), cl(&st, "prvalue", tr.clone())),
        (cm(nt.clone()), cm(tr.clone())),
        (cond(nt.clone()), cond(tr)),
    ] {
        uq(true, &sr, &[run(bad), h.clone(), cf.clone()]);
        ok(true, &sr, &[run(good), h.clone(), cf.clone()]);
    }

    let arr_t = json!({"kind": "array", "elem": st, "len": 1});
    let a0 = json!({"kind": "array_subscript", "idx": lit(0), "ty": st, "value_category": "lvalue",
                    "base": cast("array_to_pointer_decay", &pt(&st), "prvalue", vr(1, &arr_t))});
    let u_a = add_h(mx(a0, "S"));
    let mk_a = |fl: Value| {
        fn0("fa", &vt, &[dv(1, &arr_t, Some(il(&arr_t, vec![vi(&st)], Some(fl)))), u_a.clone()])
    };
    uq(true, &sr, &[mk_a(nt), h.clone(), cf.clone()]);
    ok(true, &sr, &[mk_a(vi(&st)), h.clone(), cf]);

    let mut d = dv(1, &st, None);
    d["dtor_symbol"] = json!("_ZN1SD1Ev");
    uq(
        true,
        &[rec_s("S", false, false)],
        &[fn0("fd", &vt, &[d, u_s.clone()]), h.clone(), df.clone()],
    );
    ok(true, &sr, &[fn0("fd", &vt, &[dv(1, &st, None), u_s]), h, df]);
}

#[test]
fn switch_loop_case_dense_fields_paren_decay_and_cxx_compound_lit_edges() {
    let vt = k("void");
    let cs = json!({"kind": "case", "value_str": "0", "sub": {"kind": "break"}});
    let lp = json!({"kind": "while", "cond": bl(false), "body": cs});
    let p_sw =
        ok(false, &[], &[fn0("sw", &vt, &[json!({"kind": "switch", "cond": lit(0), "body": lp})])]);
    assert!(p_sw.bodies[0].blocks.iter().any(|b| matches!(
        &b.term,
        Terminator::Branch(Expr::Binary(BinOp::Eq, _, _, r), ..)
            if matches!(r.as_ref(), Expr::ConstInt(_, _, _, 0))
    )));

    let flds = json!([{"name": "hi", "offset_bits": 32, "ty": it(), "is_const": false},
                      {"name": "lo", "offset_bits": 0, "ty": it(), "is_const": false}]);
    let unsort = json!({"id": "P", "is_union": false, "size_bytes": 8, "align_bytes": 4,
                        "is_trivially_copyable": true, "fields": flds});
    let pi = il(&rt("P"), vec![lit(1), vi(&it())], None);
    let p_dn = ok(false, &[unsort], &[fn0("pd", &vt, &[dv(1, &rt("P"), Some(pi))])]);
    assert!(any_st(&p_dn, |s| matches!(
        s, Stmt::ZeroInit(p, Ty::Record(r)) if p.base == 1 && p.projs.is_empty() && r == "P"
    )));

    let arr_t = json!({"kind": "array", "elem": it(), "len": 2});
    let pd = json!({"kind": "paren", "ty": pt(&it()), "value_category": "prvalue",
                    "sub": cast("array_to_pointer_decay", &pt(&it()), "prvalue", vr(1, &arr_t))});
    let sub = json!({"kind": "array_subscript", "base": pd, "idx": l2r(&it(), vr(2, &it())),
                     "ty": it(), "value_category": "lvalue"});
    let s = [dv(1, &arr_t, None), dv(2, &it(), Some(lit(0))), rs(l2r(&it(), sub))];
    let p_ix = ok(false, &[], &[fn0("ix", &it(), &s)]);
    let has_ix = any_st(&p_ix, |st| {
        matches!(
            st,
            Stmt::Assign(_, _, Expr::ReadPlace(p, _))
                if matches!(p.projs.as_slice(), [Proj::Index(Ty::I32, _)])
        )
    });
    assert!(has_ix && !any_st(&p_ix, |st| format!("{st:?}").contains("PtrAdd")));

    let st = rt("S");
    let (cl_r, cl_i) =
        (cl(&st, "prvalue", il(&st, vec![lit(42)], None)), cl(&it(), "prvalue", lit(42)));
    let as_cl =
        fn0("cl", &vt, &[dv(1, &st, None), es(bin("assign", &st, "lvalue", vr(1, &st), cl_r))]);
    ok(true, &[rec_s("S", true, false)], &[as_cl]);
    chk(false, &[], &[fn0("cl", &it(), &[rs(cl_i)])], "unsup", "compound literal used as a value");
}

#[test]
fn short_circuit_cond_depth_bitfield_incdec_void_return_and_goto_dead_order() {
    const CC: &str = "conditionally evaluated compound literal";
    let (st, sr, vt) = (rt("S"), [rec_s("S", true, false)], k("void"));
    let (cl_x, pa) =
        (mx(cl(&st, "lvalue", il(&st, vec![lit(1)], None)), "S"), l2r(&it(), pr(1, 0, &it())));
    let cl_nz = bin("ne", &it(), "prvalue", cl_x.clone(), lit(0));
    let b_op = |op: &str, l: Value, r: Value| bin(op, &it(), "prvalue", l, r);
    let f1 = |r: &Value, b: Value| fn_i("f", r, &[pm("a", it(), false)], Some(&[b]));
    for op in ["log_and", "log_or"] {
        chk(false, &sr, &[f1(&it(), rs(b_op(op, pa.clone(), cl_nz.clone())))], "unsup", CC);
        ok(false, &sr, &[f1(&it(), rs(b_op(op, cl_nz.clone(), pa.clone())))]);
    }
    chk(false, &sr, &[f1(&vt, es(b_op("log_and", pa.clone(), cl_x.clone())))], "unsup", CC);
    ok(false, &sr, &[f1(&vt, es(b_op("log_and", cl_x, pa)))]);

    let bf_r = json!({"id": "BF", "is_union": false, "size_bytes": 4, "align_bytes": 4,
                      "is_trivially_copyable": true, "fields": [{"name": "bf", "offset_bits": 0,
                      "bit_width": 4, "ty": it(), "is_const": false}]});
    let bf_p = pt(&rt("BF"));
    let inc = json!({"kind": "unary_op", "op": "pre_inc", "ty": it(), "value_category": "prvalue",
                     "sub": mbr(l2r(&bf_p, pr(1, 0, &bf_p)), "BF", "bf", true, true)});
    let p_bf = ok(false, &[bf_r], &[fn_i("inc", &it(), &[pm("s", bf_p, false)], Some(&[rs(inc)]))]);
    assert!(any_st(&p_bf, |s| matches!(
        s,
        Stmt::Assign(p, ..) if p.base > 1 && matches!(p.projs.last(), Some(Proj::Bitfield(..)))
    )));

    let tv = cast("to_void", &vt, "prvalue", lit(1));
    ok(false, &[], &[fn0("vr", &vt, &[rs(tv.clone())])]);
    chk(false, &[], &[fn0("ir", &it(), &[rs(tv)])], "malformed", "cast to void used as a value");

    let inn = json!({"kind": "compound", "stmts": [
        dv(1, &it(), Some(lit(1))), dv(2, &it(), Some(lit(2))), {"kind": "goto", "label": "out"}
    ]});
    let lbl = json!({"kind": "label", "label": "out", "sub": {"kind": "return"}});
    let p_gt = ok(false, &[], &[fn0("gt", &vt, &[inn, lbl])]);
    assert!(p_gt.bodies[0].blocks.iter().any(|b| {
        matches!(b.term, Terminator::Goto(_))
            && b.stmts == vec![Stmt::StorageDead(2), Stmt::StorageDead(1)]
    }));
}
