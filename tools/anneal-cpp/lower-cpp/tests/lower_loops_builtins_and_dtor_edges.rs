// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_lower_cpp` covering loop scoping, `discard()`,
//! builtin/member/variadic calls, declarations, destructors, and `finish()`.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{Body, Expr, Stmt, Terminator},
    lower_bundle_json, LowerError, Options,
};
use serde_json::{json, Value};

fn ty(k: &str) -> Value {
    match k {
        "v" => json!({"kind": "void"}),
        "b" => json!({"kind": "bool"}),
        "i" => json!({"kind": "int", "bits": 32, "signed": true}),
        id => json!({"kind": "record", "id": id}),
    }
}
fn ptr(p: Value) -> Value {
    json!({"kind": "ptr", "pointee": p, "is_const": false,
        "is_restrict": false, "may_alias": false})
}
fn rty(p: Value) -> Value {
    json!({"kind": "ref", "pointee": p, "is_const": false, "is_rvalue": false})
}
fn pass(t: &Value) -> Value {
    match t["kind"].as_str().unwrap_or("") {
        "void" => json!({"kind": "ignore"}),
        "bool" => json!({"kind": "extend_int", "bits": 1}),
        "int" => json!({"kind": "direct_int", "bits": t["bits"]}),
        "ptr" | "ref" => json!({"kind": "direct_ptr"}),
        _ => json!({"kind": "direct_int", "bits": 64}),
    }
}
fn lit(v: i64) -> Value {
    json!({"kind": "int_lit", "ty": ty("i"), "value_category": "prvalue",
        "value_str": v.to_string(), "bits": 32, "signed": true})
}
fn ve(id: u32, is_p: bool, idx: Option<u32>, lval: bool, t: Value) -> Value {
    let vc = if lval { "lvalue" } else { "prvalue" };
    json!({"kind": "var_ref", "ty": t, "value_category": vc,
        "var_id": id, "is_param": is_p, "param_idx": idx})
}
fn rval(sub: Value) -> Value {
    let t = sub["ty"].clone();
    json!({"kind": "cast", "ty": t, "value_category": "prvalue",
        "cast_kind": "lvalue_to_rvalue", "sub": sub})
}
fn bin(t: Value, op: &str, l: Value, r: Value) -> Value {
    json!({"kind": "binary_op", "ty": t, "value_category": "prvalue", "op": op, "lhs": l, "rhs": r})
}
fn par(n: &str, t: Value, this: bool) -> Value {
    json!({"name": n, "ty": t, "is_const": false, "is_this": this})
}
fn fn_j(sym: &str, ret: Value, ps: Vec<Value>, body: Option<Value>, ex: Value) -> Value {
    let pp: Vec<Value> = ps.iter().map(|p| pass(&p["ty"])).collect();
    let mut f = json!({"symbol": sym, "unmangled_name": sym, "is_definition": body.is_some(),
        "return_ty": ret, "params": ps,
        "abi_witness": {"cc": "c", "return_passing": pass(&ret), "param_passing": pp}});
    let m = f.as_object_mut().unwrap();
    if let Some(b) = body {
        m.insert("body_stmt".into(), b);
    }
    if let Some(s) = ex.as_object() {
        s.iter().for_each(|(k, v)| {
            m.insert(k.clone(), v.clone());
        });
    }
    f
}
fn run_b(cxx: bool, recs: Value, fns: Value) -> Result<anneal_lower_cpp::ir::Program, LowerError> {
    let std = if cxx { "c++20" } else { "c11" };
    let txt = json!({"schema_version": 1, "tu_main_file": "t.cpp",
        "target_triple": "x86_64-unknown-linux-gnu", "records": recs, "functions": fns,
        "lang_policy": {"is_cplusplus": cxx, "lang_standard": std, "pointer_width_bits": 64,
            "char_is_signed": true, "strict_aliasing": true, "signed_overflow": "iso_ub",
            "exceptions_enabled": false, "fast_math": false, "little_endian": true}})
    .to_string();
    lower_bundle_json(&txt, &Options::default())
}
fn check_err(cxx: bool, recs: Value, fns: Value, tag: &str, ek: &str, needle: &str) {
    let err = run_b(cxx, recs, fns).unwrap_err();
    assert_eq!(err.kind_name(), ek, "{tag}: {err:?}");
    assert!(err.to_string().contains(needle), "{tag}: missing `{needle}` in `{err}`");
}
fn decl(id: u32, name: &str, t: Value, init: Option<Value>, is_ref: bool) -> Value {
    json!({"kind": "decl_stmt", "var_id": id, "name": name, "ty": t,
        "init": init, "is_const": false, "is_ref": is_ref})
}
fn es(ex: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": ex})
}
fn cmpd(stmts: Vec<Value>) -> Value {
    json!({"kind": "compound", "stmts": stmts})
}
fn fld(name: &str, t: Value, bw: Value) -> Value {
    json!([{"name": name, "offset_bits": 0, "bit_width": bw, "ty": t, "is_const": false}])
}
fn rec(id: &str, u: bool, dtor: Option<&str>, flds: Value, bases: Value) -> Value {
    json!({"id": id, "is_union": u, "size_bytes": 4, "align_bytes": 4,
        "fields": flds, "bases": bases, "is_trivially_copyable": true, "dtor_symbol": dtor})
}
fn call(t: Value, vc: &str, sym: Option<&str>, args: Vec<Value>, ex: Value) -> Value {
    let mut c = json!({"kind": "call", "ty": t, "value_category": vc,
        "callee_symbol": sym, "is_indirect": false, "args": args});
    if let (Some(d), Some(s)) = (c.as_object_mut(), ex.as_object()) {
        s.iter().for_each(|(k, v)| {
            d.insert(k.clone(), v.clone());
        });
    }
    c
}
fn has_call(b: &Body, sym: &str) -> bool {
    b.blocks.iter().any(|blk| matches!(&blk.term, Terminator::Call(s, ..) if s == sym))
}
fn rec_r() -> Value {
    rec("R", false, Some("dtor_r"), fld("x", ty("i"), json!(null)), json!([]))
}

#[test]
fn while_do_while_for_and_scoped_stmt_cfg_edges() {
    let flag = || rval(ve(1, true, Some(0), true, ty("b")));
    let r_init = json!({"kind": "init_list", "ty": ty("R"),
        "value_category": "prvalue", "is_const": false, "inits": [lit(7)]});
    let tmp = json!({"kind": "bind_temporary", "ty": ty("R"),
        "value_category": "prvalue", "is_const": false, "dtor_symbol": "dtor_r", "sub": r_init});
    let bc = || {
        json!({"kind": "if", "cond": flag(),
            "then_branch": {"kind": "continue"}, "else_branch": {"kind": "break"}})
    };
    let body = cmpd(vec![
        // Non-compound `while` body creates/destroys `w` per iteration.
        json!({"kind": "while", "cond": flag(),
            "body": decl(10, "w", ty("i"), Some(lit(1)), false)}),
        // `do_while`: `continue` targets `cond` block, not `body` entry.
        json!({"kind": "do_while", "cond": flag(),
            "body": cmpd(vec![decl(11, "dw", ty("i"), None, false), bc()])}),
        // `for` with `init`, `cond: None`, and temp-creating `inc`.
        json!({"kind": "for", "init": decl(12, "i", ty("i"), Some(lit(0)), false),
            "cond": null, "inc": tmp, "body": cmpd(vec![bc()])}),
        json!({"kind": "return", "expr": lit(0)}),
    ]);
    let fns = json!([
        fn_j("loops", ty("i"), vec![par("flag", ty("b"), false)], Some(body), json!({})),
        fn_j("dtor_r", ty("v"), vec![par("self", ptr(ty("R")), true)], None, json!({})),
    ]);
    let prog = run_b(true, json!([rec_r()]), fns).expect("loop CFG bundle lowers");
    let b = &prog.bodies[0];
    assert!(has_call(b, "dtor_r"), "for-inc temporary must emit dtor_r call");
    for nm in ["w", "dw", "i"] {
        let id = b.locals.iter().position(|l| l.debug_name == nm).expect(nm);
        assert!(b.blocks.iter().any(|blk| blk.stmts.contains(&Stmt::StorageDead(id))), "{nm}");
    }
    let w_id = b.locals.iter().position(|l| l.debug_name == "w").expect("w");
    assert!(b.blocks.iter().any(|blk| matches!(blk.term, Terminator::Goto(t)
        if blk.stmts.contains(&Stmt::StorageDead(w_id))
            && matches!(b.blocks[t].term, Terminator::Branch(..)))));
    let dw_id = b.locals.iter().position(|l| l.debug_name == "dw").expect("dw");
    assert!(b.blocks.iter().any(|blk| matches!(blk.term, Terminator::Goto(t)
        if blk.stmts.contains(&Stmt::StorageDead(dw_id))
            && matches!(b.blocks[t].term, Terminator::Branch(..))
            && b.blocks[t].stmts.is_empty())));
}

#[test]
fn discard_expr_edges_void_temps_and_control_flow() {
    let r_init = json!({"kind": "init_list", "ty": ty("R"),
        "value_category": "prvalue", "is_const": false, "inits": [lit(9)]});
    let vi = json!({"kind": "implicit_value_init", "ty": ty("v"), "value_category": "prvalue"});
    let vp = json!({"kind": "paren", "ty": ty("v"), "value_category": "prvalue", "sub": vi});
    let v_nop = json!({"kind": "cast", "ty": ty("v"), "value_category": "prvalue",
        "cast_kind": "to_void", "sub": vp});
    let flag = || rval(ve(2, true, Some(1), true, ty("b")));
    let cond = json!({"kind": "conditional", "ty": ty("i"), "value_category": "prvalue",
        "cond": flag(), "then_expr": lit(1), "else_expr": lit(2)});
    let cf_disc = bin(
        ty("i"),
        "comma",
        ve(1, true, Some(0), true, ty("i")),
        bin(ty("b"), "log_and", flag(), bin(ty("b"), "log_or", flag(), cond)),
    );
    let clit = json!({"kind": "compound_literal", "ty": ty("R"), "value_category": "prvalue",
        "is_const": false, "is_file_scope": false, "init": r_init});
    let clit2 = clit.clone();
    let ccast = json!({"kind": "cast", "ty": ty("R"), "value_category": "prvalue",
        "cast_kind": "constructor_conversion", "sub": clit});
    let cl_tmp = json!({"kind": "expr_with_cleanups", "ty": ty("R"),
        "value_category": "prvalue", "sub": ccast});
    let ret_v = json!({"kind": "return", "expr": v_nop.clone()});
    let ok_fns = json!([
        fn_j(
            "disc_ok",
            ty("v"),
            vec![par("a", ty("i"), false), par("c", ty("b"), false)],
            Some(cmpd(vec![es(v_nop), es(cf_disc), es(clit2), es(cl_tmp), ret_v])),
            json!({}),
        ),
        fn_j("dtor_r", ty("v"), vec![par("self", ptr(ty("R")), true)], None, json!({})),
    ]);
    let prog = run_b(true, json!([rec_r()]), ok_fns).expect("discard positive cases lower");
    let dtors = prog.bodies[0]
        .blocks
        .iter()
        .filter(|b| matches!(&b.term, Terminator::Call(s, ..) if s == "dtor_r"))
        .count();
    assert_eq!(dtors, 2, "both discarded CompoundLiteral and ConstructorConversion emit dtor_r");
    let rets = prog.bodies[0].blocks.iter().filter(|b| matches!(b.term, Terminator::Ret)).count();
    assert_eq!(rets, 1, "explicit void return finishes with single Ret");

    let bad_e = json!({"kind": "global_ref", "ty": ty("v"),
        "value_category": "prvalue", "symbol": "gv"});
    let bad_fn = fn_j("bad_v", ty("v"), vec![], Some(cmpd(vec![es(bad_e)])), json!({}));
    check_err(
        true,
        json!([]),
        json!([bad_fn]),
        "void_disc",
        "Malformed",
        "discarded void expression without effects",
    );
}

#[test]
fn call_and_call_args_builtins_and_rejections() {
    let rec_s = rec("S", false, None, fld("bf", ty("i"), json!(4)), json!([]));
    let x = || ve(1, true, Some(0), true, ty("i"));
    let s = || ve(2, true, Some(1), true, ty("S"));
    let neg_sz = json!({"kind": "unary_op", "ty": ty("i"), "value_category": "prvalue",
        "op": "minus", "sub": {"kind": "sizeof_or_alignof", "ty": ty("i"),
            "value_category": "prvalue", "value_bytes": 4}});
    let triv_x = json!({"implicit_object": x(), "trivial_assign": true, "returns_ref": true});
    let triv = call(ty("i"), "lvalue", Some("op_assign"), vec![x()], triv_x);
    let bi_r = json!({"is_builtin": true, "param_is_ref": [true]});
    let mv_x = json!({"is_builtin": true, "param_is_ref": [true], "returns_ref": true});
    let bi = json!({"is_builtin": true});
    let sp_rv = rval(ve(3, true, Some(2), true, ptr(ty("S"))));
    let m_ex = json!({"implicit_object": sp_rv, "implicit_object_is_ptr": true});
    let mptr = call(ty("v"), "prvalue", Some("mem_m"), vec![], m_ex);
    let aof1 = call(ptr(ty("i")), "prvalue", Some("_ZSt9addressofIiE"), vec![x()], bi_r.clone());
    let aof2 = call(ptr(ty("i")), "prvalue", Some("_ZNSt3__111__addressofIiEE"), vec![x()], bi_r);
    let ok_body = cmpd(vec![
        decl(10, "rx", rty(ty("i")), Some(triv), true),
        es(call(ty("i"), "prvalue", Some("__builtin_expect"), vec![lit(1), neg_sz], bi.clone())),
        decl(11, "px", ptr(ty("i")), Some(aof1), false),
        es(aof2),
        es(call(ty("i"), "xvalue", Some("_ZSt4moveIiE"), vec![x()], mv_x.clone())),
        es(mptr),
    ]);
    let ps =
        vec![par("x", ty("i"), false), par("s", ty("S"), false), par("sp", ptr(ty("S")), false)];
    let ok_fn = fn_j("ok", ty("v"), ps.clone(), Some(ok_body), json!({}));
    let mem_ext = fn_j("mem_m", ty("v"), vec![par("this", ptr(ty("S")), true)], None, json!({}));
    let prog =
        run_b(true, json!([rec_s.clone()]), json!([ok_fn, mem_ext])).expect("call positives lower");
    let addrs = prog.bodies[0]
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter(|st| matches!(st, Stmt::Assign(_, _, Expr::AddrOf(..))))
        .count();
    assert_eq!(addrs, 5, "trivial_assign, addressof x2, and move must emit 5 AddrOf assigns");
    assert!(has_call(&prog.bodies[0], "mem_m"));

    let bf = json!({"kind": "member", "ty": ty("i"), "value_category": "lvalue", "base": s(),
        "is_arrow": false, "field_name": "bf",
        "record_id": "S", "field_idx": 0, "is_bitfield": true});
    let chk = |tag: &str, ce: Value, ek: &str, needle: &str| {
        let fns = json!([
            fn_j("entry", ty("v"), ps.clone(), Some(cmpd(vec![es(ce)])), json!({})),
            fn_j("var_fn", ty("v"), vec![], None, json!({"is_variadic": true})),
            fn_j("zero_fn", ty("v"), vec![], None, json!({})),
        ]);
        check_err(true, json!([rec_s.clone()]), fns, tag, ek, needle);
    };
    let ind = call(ty("v"), "prvalue", None, vec![], json!({"is_indirect": true}));
    let vrt = call(ty("v"), "prvalue", Some("vf"), vec![], json!({"is_virtual": true}));
    let trv = call(ty("v"), "prvalue", Some("ta"), vec![x()], json!({"trivial_assign": true}));
    let bex_bad =
        call(ty("i"), "prvalue", Some("__builtin_expect"), vec![lit(1), rval(x())], bi.clone());
    let mv_bf = call(ty("i"), "xvalue", Some("_ZSt4moveIiE"), vec![bf], mv_x);
    let trap = call(ty("v"), "prvalue", Some("__builtin_trap"), vec![], bi);
    let vari = call(ty("v"), "prvalue", Some("var_fn"), vec![], json!({}));
    let arity = call(ty("v"), "prvalue", Some("zero_fn"), vec![lit(1)], json!({}));
    let no_th = call(ty("v"), "prvalue", Some("zero_fn"), vec![], json!({"implicit_object": s()}));
    chk("indirect", ind, "UnsupportedConstruct", "indirect call through a function pointer");
    chk("virtual", vrt, "UnsupportedConstruct", "virtual call to `vf`");
    chk("triv_obj", trv, "Malformed", "trivial assignment `ta` without an object");
    chk("bexp_bad", bex_bad, "UnsupportedConstruct", "compiler builtin `__builtin_expect`");
    chk("move_bf", mv_bf, "Malformed", "bound directly to a bit-field");
    chk("trap", trap, "UnsupportedConstruct", "compiler builtin `__builtin_trap`");
    chk("variadic", vari, "UnsupportedConstruct", "call to variadic function `var_fn`");
    chk("arity", arity, "Malformed", "call to `zero_fn` with 1 arguments, expected 0");
    chk("no_this", no_th, "Malformed", "member call to `zero_fn` without `this`");
}

#[test]
fn decl_dtor_subobjects_return_and_finish_edges() {
    let f_rec = rec("F", false, Some("dtor_f"), json!([]), json!([]));
    let b_rec = rec("B", false, Some("dtor_b"), json!([]), json!([]));
    let ff = fld("f", ty("F"), json!(null));
    let u_rec = rec("U", true, Some("dtor_u"), ff.clone(), json!([]));
    let d_rec = rec("D", false, Some("dtor_d"), ff, json!([{"record_id": "B"}]));
    let dtor_x = json!({"method_kind": "dtor",
        "base_dtors": [{"record_id": "B", "offset_bytes": 0, "dtor_symbol": "dtor_b"}],
        "member_dtors": [{"record_id": "D", "field_idx": 0, "dtor_symbol": "dtor_f"}]});
    let ret_ref = cmpd(vec![
        decl(9, "f", ty("F"), None, false),
        json!({"kind": "return", "expr": ve(1, true, Some(0), true, ty("i"))}),
    ]);
    let dtor_b_x = json!({"method_kind": "dtor",
        "base_dtors": [{"record_id": "B", "offset_bytes": 0, "dtor_symbol": "dtor_b"}]});
    let d_this = vec![par("this", ptr(ty("D")), true)];
    let r_null = Some(cmpd(vec![json!({"kind": "return", "expr": null})]));
    let emp = cmpd(vec![]);
    let no_ex = json!({});
    let fns = json!([
        fn_j("dtor_d", ty("v"), d_this.clone(), r_null, dtor_x),
        fn_j("ret_ref", rty(ty("i")), vec![par("x", ty("i"), false)], Some(ret_ref), no_ex.clone()),
        fn_j("falloff_i32", ty("i"), vec![], Some(emp.clone()), no_ex.clone()),
        fn_j("dtor_fall", ty("v"), d_this, Some(emp.clone()), dtor_b_x),
        fn_j("dtor_b", ty("v"), vec![par("self", ptr(ty("B")), true)], None, no_ex.clone()),
        fn_j("dtor_f", ty("v"), vec![par("self", ptr(ty("F")), true)], None, no_ex.clone()),
    ]);
    let prog = run_b(true, json!([f_rec.clone(), b_rec.clone(), d_rec]), fns)
        .expect("dtor epilogue, ref return, and falloff lower");
    assert!(has_call(&prog.bodies[0], "dtor_b") && has_call(&prog.bodies[0], "dtor_f"));
    assert!(has_call(&prog.bodies[1], "dtor_f"));
    assert!(prog.bodies[2].blocks.iter().any(|b| matches!(b.term, Terminator::Unreachable)));
    assert!(has_call(&prog.bodies[3], "dtor_b"));

    let mut m_rec = rec("M", false, None, json!([]), json!([]));
    m_rec.as_object_mut().unwrap().insert("has_mutable".into(), json!(true));
    let addr_e = json!({"kind": "unary_op", "ty": ptr(ty("i")),
        "value_category": "prvalue", "op": "addr_of", "sub": ve(50, false, None, true, ty("i"))});
    let nested = cmpd(vec![cmpd(vec![
        decl(50, "x", ty("i"), Some(lit(1)), false),
        decl(51, "p", ptr(ty("i")), Some(addr_e), false),
    ])]);
    let chk = |tag: &str, cxx: bool, stmt: Value, extra: Value, ek: &str, needle: &str| {
        let is_dtor = extra.get("method_kind").and_then(Value::as_str) == Some("dtor");
        let ps = if is_dtor { vec![par("this", ptr(ty("U")), true)] } else { vec![] };
        let body = if stmt["kind"] == "compound" { stmt } else { cmpd(vec![stmt]) };
        let fns = json!([
            fn_j("t", ty("v"), ps, Some(body), extra),
            fn_j("dtor_f", ty("v"), vec![par("self", ptr(ty("F")), true)], None, no_ex.clone()),
            fn_j("dtor_b", ty("v"), vec![par("self", ptr(ty("B")), true)], None, no_ex.clone()),
        ]);
        let recs = json!([f_rec.clone(), b_rec.clone(), u_rec.clone(), m_rec.clone()]);
        check_err(cxx, recs, fns, tag, ek, needle);
    };
    let mut c_mut = decl(2, "m", ty("M"), None, false);
    c_mut["is_const"] = json!(true);
    let mut c_dtor = decl(3, "fd", ty("F"), None, false);
    c_dtor["is_const"] = json!(true);
    let mut nrvo = decl(4, "nr", ty("F"), None, false);
    nrvo["is_nrvo"] = json!(true);
    let u_dtor = json!({"method_kind": "dtor",
        "member_dtors": [{"record_id": "U", "field_idx": 0, "dtor_symbol": "dtor_f"}]});
    let b_nz = json!({"method_kind": "dtor",
        "base_dtors": [{"record_id": "B", "offset_bytes": 8, "dtor_symbol": "dtor_b"}]});
    let b_vr = json!({"method_kind": "dtor",
        "base_dtors": [{"record_id": "B", "offset_bytes": null, "dtor_symbol": "dtor_b"}]});
    let dup = cmpd(vec![decl(7, "a", ty("i"), None, false), decl(7, "b", ty("i"), None, false)]);
    let v_loc = decl(1, "v", ty("v"), None, false);
    let u_ref = decl(8, "r", rty(ty("i")), None, true);
    let c_meth = json!({"method_kind": "method"});
    chk("void_loc", true, v_loc.clone(), no_ex.clone(), "Malformed", "of void type");
    chk("c_void_loc", false, v_loc, no_ex.clone(), "Malformed", "of void type");
    chk("const_mut", true, c_mut, no_ex.clone(), "UnsupportedConstruct", "`mutable` subobject");
    chk("const_dtor", true, c_dtor, no_ex.clone(), "UnsupportedConstruct", "non-trivial");
    chk("nrvo_dtor", true, nrvo, no_ex.clone(), "UnsupportedConstruct", "named-return-value");
    chk("dup_id", true, dup, no_ex.clone(), "Malformed", "declared twice");
    chk("uninit_ref", true, u_ref, no_ex.clone(), "Malformed", "without initializer");
    chk("c_nested_addr", false, nested, no_ex.clone(), "UnsupportedConstruct", "nested scope");
    chk("c_cxx_method", false, emp.clone(), c_meth, "Malformed", "C++ member function");
    chk("union_dtor", true, emp.clone(), u_dtor, "Malformed", "implicit member destructor");
    chk("base_nonzero", true, emp.clone(), b_nz, "UnsupportedConstruct", "non-zero or virtual");
    chk("base_virtual", true, emp, b_vr, "UnsupportedConstruct", "non-zero or virtual");
}
