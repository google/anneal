// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_lower_cpp` covering C/C++ scalar ABI
//! checks, signed integer literal bounds, `is_constant_init`, `cond_depth`
//! balance, `CompoundLiteral` and `Construct` partial-init zeroing, `place`
//! lvalue guards, `u32++` vs `void*++`, discarded comma/logic/rvalue
//! statements, SSENF `Footprint::union`, and `Program::lean` chunk/list
//! formatting.

#![forbid(unsafe_code)]

use std::slice;

use anneal_lower_cpp::{
    ir::{BinOp, Block, EmitMeta, Expr, LocalDecl, Program, Sign, Stmt, Terminator, Ty, Width},
    lower_bundle_json, EmitOptions, LowerError, Options,
};
use serde_json::{json, Value};

fn int_ty(bits: u64, signed: bool) -> Value {
    json!({"kind": "int", "bits": bits, "signed": signed, "is_char_like": false})
}
fn i32_t() -> Value {
    int_ty(32, true)
}
fn ty_k(kind: &str) -> Value {
    json!({"kind": kind})
}
fn ptr_t(p: &Value) -> Value {
    json!({
        "kind": "ptr", "pointee": p, "is_const": false,
        "is_restrict": false, "may_alias": false
    })
}
fn rec_t(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}
fn ilit(val: &str, bits: u64, signed: bool) -> Value {
    json!({
        "kind": "int_lit", "value_str": val, "bits": bits, "signed": signed,
        "ty": int_ty(bits, signed), "value_category": "prvalue"
    })
}
fn i32_l(v: i64) -> Value {
    ilit(&v.to_string(), 32, true)
}
fn blit(v: bool) -> Value {
    json!({"kind": "bool_lit", "value": v, "ty": ty_k("bool"), "value_category": "prvalue"})
}
fn vref(id: u32, ty: &Value, p_idx: Option<u32>) -> Value {
    json!({
        "kind": "var_ref", "var_id": id, "is_param": p_idx.is_some(),
        "param_idx": p_idx, "ty": ty, "value_category": "lvalue"
    })
}
fn un(op: &str, ty: &Value, vc: &str, sub: Value) -> Value {
    json!({"kind": "unary_op", "op": op, "ty": ty, "value_category": vc, "sub": sub})
}
fn bin(op: &str, ty: &Value, vc: &str, l: Value, r: Value) -> Value {
    json!({"kind": "binary_op", "op": op, "ty": ty, "value_category": vc, "lhs": l, "rhs": r})
}
fn cond(ty: &Value, vc: &str, c: Value, t: Value, e: Value) -> Value {
    json!({
        "kind": "conditional", "ty": ty, "value_category": vc,
        "cond": c, "then_expr": t, "else_expr": e
    })
}
fn l2r(ty: &Value, sub: Value) -> Value {
    json!({
        "kind": "cast", "cast_kind": "lvalue_to_rvalue", "ty": ty,
        "value_category": "prvalue", "is_const": false, "sub": sub
    })
}
fn ilist(ty: &Value, inits: &[Value]) -> Value {
    json!({
        "kind": "init_list", "ty": ty, "value_category": "prvalue",
        "is_const": false, "inits": inits
    })
}
fn mtemp(id: &str, dtor: Option<&str>, sub: Value) -> Value {
    json!({
        "kind": "materialize_temporary", "ty": rec_t(id), "value_category": "xvalue",
        "is_const": false, "lifetime_extended": false, "dtor_symbol": dtor, "sub": sub
    })
}
fn cleanups(ty: &Value, vc: &str, sub: Value) -> Value {
    json!({"kind": "expr_with_cleanups", "ty": ty, "value_category": vc, "sub": sub})
}
fn decl(id: u32, ty: &Value, sc: bool, init: Option<Value>) -> Value {
    let mut s = json!({
        "kind": "decl_stmt", "var_id": id, "name": format!("v{id}"), "ty": ty,
        "is_const": sc, "is_ref": false, "is_static_const": sc
    });
    if let Some(e) = init {
        s["init"] = e;
    }
    s
}
fn di(id: u32, ty: &Value, init: Value) -> Value {
    decl(id, ty, false, Some(init))
}
fn d0(id: u32) -> Value {
    di(id, &i32_t(), i32_l(0))
}
fn estmt(expr: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": expr})
}
fn ret_s(expr: Value) -> Value {
    json!({"kind": "return", "expr": expr})
}
fn pass_for(ty: &Value) -> Value {
    match ty["kind"].as_str() {
        Some("void") => json!({"kind": "ignore"}),
        Some("ptr") => json!({"kind": "direct_ptr"}),
        _ => json!({"kind": "direct_int", "bits": ty["bits"].as_u64().unwrap_or(1)}),
    }
}
fn fn_raw(sym: &str, ret: &Value, params: &[(&str, Value)], stmts: Option<&[Value]>) -> Value {
    let ps: Vec<Value> = params
        .iter()
        .map(|(n, t)| json!({"name": n, "ty": t, "is_const": false, "is_this": false}))
        .collect();
    let ppass: Vec<Value> = params.iter().map(|(_, t)| pass_for(t)).collect();
    let mut f = json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true,
        "is_definition": stmts.is_some(), "is_variadic": false, "return_ty": ret, "params": ps,
        "abi_witness": {"cc": "c", "param_passing": ppass, "return_passing": pass_for(ret)}
    });
    if let Some(s) = stmts {
        f["body_stmt"] = json!({"kind": "compound", "stmts": s});
    }
    f
}
fn fv(sym: &str, stmts: &[Value]) -> Value {
    fn_raw(sym, &ty_k("void"), &[], Some(stmts))
}
fn f1(sym: &str, ret: &Value, pty: Value, stmts: &[Value]) -> Value {
    fn_raw(sym, ret, &[("p", pty)], Some(stmts))
}
fn rec(id: &str, sz: u64, copy: bool, dtor: Option<&str>, fields: &[Value]) -> Value {
    json!({
        "id": id, "is_union": false, "size_bytes": sz, "align_bytes": 4,
        "fields": fields, "is_trivially_copyable": copy,
        "has_address_dependent_ctor": false, "dtor_symbol": dtor
    })
}
fn fld(name: &str, ty: Value, offset_bits: u64) -> Value {
    json!({"name": name, "ty": ty, "offset_bits": offset_bits, "is_const": false})
}
fn sd_pair() -> (Value, Value) {
    let r = rec("SD", 4, false, Some("SD::drop"), &[fld("x", i32_t(), 0)]);
    let d = fn_raw("SD::drop", &ty_k("void"), &[("this", ptr_t(&rec_t("SD")))], None);
    (r, d)
}
fn all_stmts(p: &Program) -> impl Iterator<Item = &Stmt> {
    p.bodies[0].blocks.iter().flat_map(|b| &b.stmts)
}
fn zero_inits(recs: &[Value], fns: &[Value]) -> usize {
    all_stmts(&lower(true, recs, fns).unwrap()).filter(|s| matches!(s, Stmt::ZeroInit(..))).count()
}
fn lower(cxx: bool, recs: &[Value], fns: &[Value]) -> Result<Program, LowerError> {
    let txt = serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu", "tu_main_file": "e.cpp",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": cxx,
            "lang_standard": if cxx { "c++20" } else { "c11" }
        },
        "records": recs, "functions": fns
    }))
    .unwrap();
    lower_bundle_json(&txt, &Options::default())
}

#[test]
fn abi_int_bounds_and_constant_init_edges() {
    let (it, bt) = (i32_t(), ty_k("bool"));
    let p_ref = vref(1, &it, Some(0));
    let c_ok = f1("c_id", &it, it.clone(), &[ret_s(l2r(&it, p_ref.clone()))]);
    assert!(lower(false, &[], &[c_ok]).is_ok(), "valid C scalar ABI must pass");
    let i8_t = int_ty(8, true);
    let f127 = fn_raw("f127", &i8_t, &[], Some(&[ret_s(ilit("127", 8, true))]));
    let f128 = fn_raw("f128", &i8_t, &[], Some(&[ret_s(ilit("128", 8, true))]));
    assert!(lower(false, &[], &[f127]).is_ok(), "127 fits signed i8");
    assert!(lower(false, &[], &[f128]).is_err(), "128 overflows signed i8");
    // `is_constant_init` accepts `Paren(Conditional)` and rejects non-const
    // `cond`, `then_expr`, or `else_expr`.
    let inner_c = cond(&it, "prvalue", blit(true), i32_l(1), i32_l(2));
    let ok_c = json!({"kind": "paren", "ty": it, "value_category": "prvalue", "sub": inner_c});
    let f_st = f1("st_ok", &it, it.clone(), &[decl(2, &it, true, Some(ok_c)), ret_s(i32_l(0))]);
    assert!(lower(true, &[], &[f_st]).is_ok(), "Paren(Conditional) must be const");
    let (di_e, db) = (l2r(&it, p_ref), l2r(&bt, vref(1, &bt, Some(0))));
    let bad = [
        (bt, cond(&it, "prvalue", db, i32_l(1), i32_l(2))),
        (it.clone(), cond(&it, "prvalue", blit(true), di_e.clone(), i32_l(2))),
        (it.clone(), cond(&it, "prvalue", blit(true), i32_l(1), di_e)),
    ];
    for (idx, (pty, init)) in bad.into_iter().enumerate() {
        let fb = f1("st_bad", &it, pty, &[decl(2, &it, true, Some(init)), ret_s(i32_l(0))]);
        assert!(lower(true, &[], &[fb]).is_err(), "non-const branch #{idx} must fail");
    }
}

#[test]
fn init_into_cond_depth_compound_lit_and_uninit_edges() {
    let (it, st, sdt, ot) = (i32_t(), rec_t("S"), rec_t("SD"), rec_t("Outer"));
    let mut fbf = fld("bf", it.clone(), 0);
    fbf["bit_width"] = json!(32);
    let s_triv = rec("S", 4, true, None, &[fld("x", it.clone(), 0)]);
    let (s_dtor, drop_fn) = sd_pair();
    let s_nc = rec("SNC", 4, false, None, &[fld("x", it.clone(), 0)]);
    let outer = rec("Outer", 8, true, None, &[fbf, fld("s", st.clone(), 32)]);
    let pair = rec("Pair", 8, true, None, &[fld("x", it.clone(), 0), fld("y", it.clone(), 32)]);
    let ctor = |triv: bool, copy, def, zero, args: &[Value]| {
        json!({
            "kind": "construct", "ctor_symbol": "S::ctor", "record_id": "S", "args": args,
            "param_is_ref": vec![!triv; args.len()], "is_trivial": triv,
            "is_copy_or_move": copy, "is_default": def, "zero_init": zero,
            "is_array_construct": false, "construction_kind": "complete",
            "ty": st, "value_category": "prvalue", "is_const": false
        })
    };
    let clit = |id, vc, init| {
        json!({
            "kind": "compound_literal", "ty": rec_t(id), "value_category": vc,
            "is_const": false, "is_file_scope": false, "init": init
        })
    };
    // Non-conditional temp after a branch keeps `StorageLive` in `cur`,
    // and balanced `cond_depth` after conditional record init allows dtor.
    let s1 = ilist(&st, &[i32_l(1)]);
    let c_int = cond(&it, "prvalue", blit(true), i32_l(1), i32_l(2));
    let br_ex =
        cleanups(&it, "prvalue", bin("comma", &it, "prvalue", c_int, mtemp("S", None, s1.clone())));
    let p_br = lower(true, slice::from_ref(&s_triv), &[fv("br", &[estmt(br_ex)])]).unwrap();
    let lives = p_br.bodies[0].blocks[0].stmts.iter().filter(|s| matches!(s, Stmt::StorageLive(_)));
    assert_eq!(lives.count(), 0, "non-cond temp after branch must stay in cur block");
    let live_blocks: Vec<usize> = p_br.bodies[0]
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(i, b)| b.stmts.iter().map(move |s| (i, s)))
        .filter_map(|(i, s)| matches!(s, Stmt::StorageLive(_)).then_some(i))
        .collect();
    assert!(live_blocks.len() == 1 && live_blocks[0] != 0, "bad StorageLive: {live_blocks:?}");
    let cond_s = cond(&st, "prvalue", blit(true), s1, ilist(&st, &[i32_l(2)]));
    let mat_sd = cleanups(&sdt, "xvalue", mtemp("SD", Some("SD::drop"), ilist(&sdt, &[i32_l(3)])));
    let seq_fns = [fv("seq", &[di(1, &st, cond_s), estmt(mat_sd)]), drop_fn];
    assert!(lower(true, &[s_triv.clone(), s_dtor], &seq_fns).is_ok(), "cond_depth balanced");
    let cl_lv = l2r(&rec_t("SNC"), clit("SNC", "lvalue", ilist(&rec_t("SNC"), &[i32_l(5)])));
    let cl_err = lower(true, &[s_nc], &[fv("cl_lv", &[di(1, &rec_t("SNC"), cl_lv)])]).unwrap_err();
    assert!(
        matches!(
            &cl_err,
            LowerError::UnsupportedConstruct { detail }
                if detail.contains("by-value copy of record `SNC`")
        ),
        "expected non-copyable SNC error, got {cl_err:?}"
    );
    let cl_ok = l2r(&st, clit("S", "lvalue", ilist(&st, &[i32_l(5)])));
    let ok_cl = lower(true, slice::from_ref(&s_triv), &[fv("cl_ok", &[di(1, &st, cl_ok)])]);
    assert!(ok_cl.is_ok(), "trivially copyable lvalue CompoundLiteral must pass");
    let s_ctor = fn_raw("S::ctor", &ty_k("void"), &[("t", ptr_t(&st)), ("o", ptr_t(&st))], None);
    let out_recs = [s_triv, outer];
    let s_ref = vref(1, &st, None);
    let uninits = [
        clit("S", "prvalue", ctor(true, false, true, false, &[])),
        bin("comma", &st, "prvalue", i32_l(1), ctor(true, false, true, false, &[])),
        ctor(true, true, true, false, slice::from_ref(&s_ref)),
        ctor(false, true, false, false, slice::from_ref(&s_ref)),
    ];
    for (idx, sub) in uninits.into_iter().enumerate() {
        let f = fv("un", &[decl(1, &st, false, None), di(2, &ot, ilist(&ot, &[i32_l(1), sub]))]);
        assert_eq!(zero_inits(&out_recs, &[f, s_ctor.clone()]), 0, "uninit #{idx}");
    }
    let fulls =
        [(ctor(true, false, true, true, &[]), 2), (ctor(true, true, false, false, &[s_ref]), 1)];
    for (idx, (sub, want)) in fulls.into_iter().enumerate() {
        let f = fv("in", &[decl(1, &st, false, None), di(2, &ot, ilist(&ot, &[i32_l(1), sub]))]);
        assert_eq!(zero_inits(&out_recs, &[f]), want, "full #{idx}");
    }
    let impl_v = json!({"kind": "implicit_value_init", "ty": it, "value_category": "prvalue"});
    let f_p = fv("pair", &[di(1, &rec_t("Pair"), ilist(&rec_t("Pair"), &[i32_l(7), impl_v]))]);
    assert_eq!(zero_inits(&[pair], &[f_p]), 1, "dense !is_ref skips per-field ZeroInit");
}

#[test]
fn place_cond_depth_incdec_and_discard_edges() {
    let (it, bt, vt) = (i32_t(), ty_k("bool"), ty_k("void"));
    let (s_dtor, drop_fn) = sd_pair();
    let (rx, ry) = (|| vref(1, &it, None), || vref(2, &it, None));
    let places = |vc: &str| {
        let cmp = json!({
            "kind": "binary_op", "op": "add_assign", "ty": it, "value_category": vc,
            "compute_lhs_ty": it, "compute_result_ty": it, "lhs": rx(), "rhs": i32_l(1)
        });
        [
            cmp,
            bin("comma", &it, vc, rx(), ry()),
            un("pre_inc", &it, vc, rx()),
            cond(&it, vc, blit(true), rx(), ry()),
        ]
    };
    let addr_of = |e| estmt(un("addr_of", &ptr_t(&it), "prvalue", e));
    for (cxx, vc) in [(false, "lvalue"), (true, "prvalue")] {
        for (idx, lhs) in places(vc).into_iter().enumerate() {
            let f = fv("bad_p", &[d0(1), d0(2), addr_of(lhs)]);
            assert!(lower(cxx, &[], &[f]).is_err(), "cxx={cxx} vc={vc} #{idx}");
        }
    }
    let mut stmts = vec![d0(1), d0(2)];
    stmts.extend(places("lvalue").into_iter().map(addr_of));
    let emp = json!({"kind": "compound", "stmts": []});
    let if_n = |c| json!({"kind": "if", "cond": c, "then_branch": emp, "else_branch": null});
    stmts.push(if_n(bin("log_and", &bt, "prvalue", blit(true), blit(false))));
    stmts.push(if_n(bin("log_or", &bt, "prvalue", blit(false), blit(true))));
    let mt = mtemp("SD", Some("SD::drop"), ilist(&rec_t("SD"), &[i32_l(9)]));
    stmts.push(estmt(cleanups(&rec_t("SD"), "xvalue", mt)));
    lower(true, &[s_dtor], &[fv("cxx_pl", &stmts), drop_fn]).expect("cond_depth balanced");
    let u32_t = int_ty(32, false);
    let u_inc = estmt(un("post_inc", &u32_t, "prvalue", vref(1, &u32_t, None)));
    let p_u =
        lower(false, &[], &[fv("u_inc", &[di(1, &u32_t, ilit("0", 32, false)), u_inc])]).unwrap();
    let is_u32 = |t: &Ty| *t == Ty::Int(Width::W32, Sign::Unsigned, false);
    let ok = all_stmts(&p_u).any(|s| {
        matches!(s, Stmt::Assign(_, t, Expr::Binary(BinOp::Add, b, ..)) if is_u32(t) && is_u32(b))
    });
    assert!(ok, "u32++ must add as u32");
    let (ip, vp) = (ptr_t(&it), ptr_t(&vt));
    let ip_inc = estmt(un("post_inc", &ip, "prvalue", vref(1, &ip, Some(0))));
    assert!(lower(false, &[], &[f1("ip", &vt, ip, &[ip_inc])]).is_ok(), "int*++ must pass");
    let vp_inc = estmt(un("post_inc", &vp, "prvalue", vref(1, &vp, Some(0))));
    assert!(lower(false, &[], &[f1("vp", &vt, vp, &[vp_inc])]).is_err(), "void*++ fails closed");
}

#[test]
fn discard_ssenf_union_and_lean_program_edges() {
    let (it, bt, sdt) = (i32_t(), ty_k("bool"), rec_t("SD"));
    let (s_dtor, drop_fn) = sd_pair();
    let inc = |id| un("post_inc", &it, "prvalue", vref(id, &it, None));
    let noop_s = json!({
        "kind": "cast", "cast_kind": "noop", "ty": sdt,
        "value_category": "prvalue", "is_const": false, "sub": ilist(&sdt, &[i32_l(1)])
    });
    let stmts = vec![
        d0(1),
        d0(2),
        estmt(bin("comma", &it, "prvalue", inc(1), inc(2))),
        estmt(bin("log_and", &bt, "prvalue", blit(true), inc(1))),
        estmt(bin("log_or", &bt, "prvalue", blit(false), inc(2))),
        estmt(cleanups(&sdt, "prvalue", ilist(&sdt, &[i32_l(2)]))),
        estmt(cleanups(&sdt, "prvalue", noop_s)),
    ];
    let p_d = lower(true, &[s_dtor], &[fv("disc", &stmts), drop_fn]).unwrap();
    let is_drop = |b: &Block| matches!(&b.term, Terminator::Call(c, ..) if c == "SD::drop");
    let is_add = |s: &Stmt| matches!(s, Stmt::Assign(_, _, Expr::Binary(BinOp::Add, ..)));
    let drops = p_d.bodies[0].blocks.iter().filter(|b| is_drop(b)).count();
    let adds = all_stmts(&p_d).filter(|s| is_add(s)).count();
    assert_eq!((drops, adds), (2, 4), "comma/logic/rvalues lower all adds and dtors");
    let brs: Vec<_> = p_d.bodies[0]
        .blocks
        .iter()
        .filter_map(|b| if let Terminator::Branch(_, t, f) = b.term { Some((t, f)) } else { None })
        .collect();
    assert!(brs[0].0 < brs[0].1 && brs[1].0 > brs[1].1, "LogAnd true / LogOr false arm");
    let ext = fn_raw("ext", &it, &[], None);
    let ce = json!({
        "kind": "call", "callee_symbol": "ext", "args": [], "is_indirect": false,
        "param_is_ref": [], "ty": it, "value_category": "prvalue"
    });
    let deref =
        l2r(&it, un("deref", &it, "lvalue", l2r(&ptr_t(&it), vref(1, &ptr_t(&it), Some(0)))));
    let ib = |l, r| bin("add", &it, "prvalue", l, r);
    for (idx, (l_op, r_op)) in [(ce.clone(), deref.clone()), (deref, ce)].into_iter().enumerate() {
        let sum = ib(ib(l2r(&it, vref(2, &it, None)), l_op), r_op);
        let f_ss = f1("ss", &it, ptr_t(&it), &[di(2, &it, i32_l(1)), ret_s(sum)]);
        let err = lower(false, &[], &[f_ss, ext.clone()]).unwrap_err();
        assert!(matches!(err, LowerError::UnsequencedSideEffects { .. }), "SSENF #{idx}");
    }
    // `Program::lean`: record/field separators and `INLINE_LIMIT = 64`.
    let r1 = rec("R1", 8, true, None, &[fld("a", it.clone(), 0), fld("b", it.clone(), 32)]);
    let r2 = rec("R2", 4, true, None, &[fld("c", it, 0)]);
    let f_rec = fv("f", &[decl(1, &rec_t("R1"), false, None), decl(2, &rec_t("R2"), false, None)]);
    let base = lower(true, &[r1, r2], &[f_rec]).unwrap();
    let meta = EmitMeta {
        namespace: &EmitOptions::default().namespace,
        tu_main_file: "e.cpp",
        target_triple: "x86_64-unknown-linux-gnu",
        lang_standard: "c++20",
    };
    let emit = |nl, nb, nst| {
        let mut p = base.clone();
        let ld = LocalDecl { ty: Ty::I32, is_param: false, is_const: false, debug_name: "".into() };
        p.bodies[0].locals.resize(nl, ld);
        let st_l = vec![Stmt::StorageLive(0); nst];
        p.bodies[0].blocks = vec![Block { stmts: st_l, term: Terminator::Ret }];
        p.bodies[0].blocks.resize(nb, Block { stmts: Vec::new(), term: Terminator::Ret });
        p.lean(&meta)
    };
    let (l64, l65b) = (emit(64, 64, 64), emit(64, 65, 64));
    let (l65l, l65s) = (emit(65, 64, 64), emit(64, 64, 65));
    assert!(l64.contains("-- _0: ") && l64.contains("recordId := \"R1\""));
    assert!(l64.contains(",\n  { recordId := \"R2\"") && l64.contains(",\n      { name := \"b\""));
    assert!(!l64.contains("_locals_") && !l64.contains("_blocks_") && !l64.contains("_stmts_"));
    assert!(l65b.contains("_blocks_") && !l65b.contains("_locals_") && !l65b.contains("_stmts_"));
    assert!(l65l.contains("_locals_") && !l65l.contains("_blocks_") && l65s.contains("_stmts_"));
}
