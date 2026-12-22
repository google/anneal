// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for integer bounds and `lean_int`, `is_constant_init`,
//! `init_constructs_in_place`, `this_ty`, `init_into`, `construct_into`,
//! `can_aliased_read_occur`, `init_may_leave_uninit`, `init_list_into`,
//! `bind_ref_expr`, `var_local`, `place`, `nullptr_t` casts, shift RHS,
//! C++ builtins, ctor reference fields, and `anneal-lower-cpp` CLI edges.

#![forbid(unsafe_code)]

use std::{
    fs::{self, DirBuilder},
    os::unix::fs::DirBuilderExt,
    path::PathBuf,
    process::{self, Command},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_lower_common::digest::sha256sum_line;
use anneal_lower_cpp::{
    ir::{BinOp, Expr, Program, Sign, Stmt, Width},
    lower_bundle_json, lower_bundle_json_to_lean, Options,
};
use serde_json::{json, Value};

static SEQ: AtomicU64 = AtomicU64::new(0);
struct Td(PathBuf);
impl Drop for Td {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn td() -> Td {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!("al-{}-{n}", process::id()));
    DirBuilder::new().mode(0o700).create(&p).expect("mkdir");
    Td(p)
}
fn ok(b: Value) -> Program {
    lower_bundle_json(&b.to_string(), &Options::default()).expect("ok")
}
fn err(b: Value, kp: &str, needle: &str) {
    let e = lower_bundle_json(&b.to_string(), &Options::default()).unwrap_err();
    assert!(e.kind_name().starts_with(kp) && e.to_string().contains(needle), "got {e:?}");
}
fn ex(k: &str, ty: &str, lv: bool, mut o: Value) -> Value {
    let m = o.as_object_mut().unwrap();
    m.insert("kind".into(), k.into());
    m.insert("ty".into(), t(ty));
    m.insert("value_category".into(), ["prvalue", "lvalue"][lv as usize].into());
    o
}
macro_rules! j {
    (l $v:expr) => { j!(lit &$v.to_string(), "i32") };
    (r $e:expr) => { json!({"kind": "return", "expr": $e}) };
    (e $e:expr) => { json!({"kind": "expr_stmt", "expr": $e}) };
    (i $y:expr) => { ex("implicit_value_init", $y, false, json!({})) };
    (b $v:expr) => { ex("bool_lit", "b", false, json!({"value": $v})) };
    (l2r $e:expr, $y:expr) => { j!(cast "lvalue_to_rvalue", $e, $y, false) };
    (lit $v:expr, $y:expr) => {{
        let (sg, b) = (matches!($y, "i32" | "i128"), if $y.ends_with("128") { 128 } else { 32 });
        ex("int_lit", $y, false, json!({"value_str": $v, "bits": b, "signed": sg})) }};
    (vr $i:expr, $p:expr, $y:expr) => {{
        let p: Option<u32> = ($p as i32).try_into().ok();
        ex("var_ref", $y, true, json!({"var_id": $i, "is_param": p.is_some(), "param_idx": p})) }};
    (cast $k:tt,$s:expr,$y:tt,$v:tt)=>{ex("cast",$y,$v,json!({"cast_kind":$k,"sub":$s}))};
    (uo $o:tt, $s:expr, $y:tt, $v:tt) => { ex("unary_op", $y, $v, json!({"op": $o, "sub": $s})) };
    (bin $o:expr, $l:expr, $r:expr, $y:expr, $lv:expr) => { ex("binary_op", $y, $lv,
        json!({"op": $o, "lhs": $l, "rhs": $r})) };
    (mem $b:expr, $r:expr, $i:expr, $n:expr, $y:expr) => { ex("member", $y, true, json!({
        "base": $b, "record_id": $r, "field_idx": $i, "field_name": $n,
        "is_arrow": false, "is_bitfield": false})) };
    (il $i:expr, $y:tt) => { ex("init_list", $y, false, json!({"inits": $i, "is_const": false})) };
    (ilf $ins:expr, $f:expr, $y:expr) => { ex("init_list", $y, false,
        json!({"inits": $ins, "array_filler": $f, "is_const": false})) };
    (dcl $id:expr, $y:expr, $n:expr) => { json!({"kind": "decl_stmt", "var_id": $id,
        "name": format!("v{}", $id), "ty": t($y), "init": $n, "is_const": false}) };
    (c $s:expr, $y:expr) => { ex("call", $y, false, json!({"callee_symbol": $s,
        "is_indirect": false, "args": [], "param_is_ref": []})) };
    (ctor $s:expr, $r:expr, $tr:expr, $z:expr) => { ex("construct", $r, false, json!({
        "ctor_symbol": $s, "record_id": $r, "args": [], "param_is_ref": [], "is_trivial": $tr,
        "is_default": true, "zero_init": $z, "construction_kind": "complete",
        "is_const": false})) };
    (cd $a:expr, $b:expr, $y:expr, $lv:expr) => { ex("conditional", $y, $lv,
        json!({"cond": j!(b true), "then_expr": $a, "else_expr": $b})) };
    (fb $c:expr, $r:expr, $p:expr, $s:expr) => { bndl($c, json!([fd("f", $r, $p, Some($s))])) };
}
fn t(s: &str) -> Value {
    if let Some(p) = s.strip_prefix('*') {
        return json!({"kind": "ptr", "pointee": t(p),
            "is_const": false, "is_restrict": false, "may_alias": false});
    }
    if let Some(p) = s.strip_prefix('&') {
        return json!({"kind": "ref", "pointee": t(p), "is_const": false, "is_rvalue": false});
    }
    let i = |b, sg| json!({"kind": "int", "bits": b, "signed": sg, "is_char_like": false});
    let a = |e, n| json!({"kind": "array", "elem": t(e), "len": n});
    match s {
        "v" => json!({"kind": "void"}),
        "b" => json!({"kind": "bool"}),
        "np" => json!({"kind": "nullptr_t"}),
        "i8" => i(8, true),
        "i32" | "u32" => i(32, s == "i32"),
        "i64" => i(64, true),
        "i128" | "u128" => i(128, s == "i128"),
        "a2i" => a("i32", 2),
        "a1S" => a("S", 1),
        "a2S" => a("a1S", 2),
        id => json!({"kind": "record", "id": id}),
    }
}
fn fd(sym: &str, rt: &str, ps: &[(&str, &str)], s: Option<Vec<Value>>) -> Value {
    let p = |ty: &str| match ty {
        "v" => json!({"kind": "ignore"}),
        "i64" => json!({"kind": "direct_int", "bits": 64}),
        "i32" | "u32" => json!({"kind": "direct_int", "bits": 32}),
        "i128" | "u128" => json!({"kind": "direct_int", "bits": 128}),
        _ => json!({"kind": "direct_ptr"}),
    };
    let p_js: Vec<Value> = ps
        .iter()
        .map(|(n, ty)| json!({"name": n, "ty": t(ty), "is_const": false, "is_this": *n == "this"}))
        .collect();
    let pp: Vec<Value> = ps.iter().map(|(_, ty)| p(ty)).collect();
    let body = s.map(|st| json!({"kind": "compound", "stmts": st}));
    json!({"symbol": sym, "unmangled_name": sym, "is_definition": body.is_some(),
        "return_ty": t(rt), "params": p_js, "body_stmt": body,
        "abi_witness": {"cc": "c", "return_passing": p(rt), "param_passing": pp}})
}
fn bndl(cxx: bool, fns: Value) -> Value {
    let f = |n: &str, o: u64, b: Option<u64>, ty| {
        json!({"name": n, "offset_bits": o,
            "bit_width": b, "ty": t(ty), "is_const": false})
    };
    let r = |id, sz, u, m, fs: Vec<Value>| {
        json!({"id": id, "is_union": u, "has_mutable": m,
            "size_bytes": sz, "align_bytes": 4, "fields": fs})
    };
    let fa = vec![f("a", 0, None, "i32")];
    let bf = vec![f("a", 0, Some(4), "i32"), f("", 4, Some(4), "i32"), f("b", 32, None, "i32")];
    let wr = vec![f("r", 0, None, "&i32"), f("v", 64, None, "i32")];
    let pad = vec![f("a", 0, None, "i32"), f("b", 32, None, "i8")];
    let rs = json!([
        r("S", 4, false, false, fa.clone()),
        r("Other", 4, false, false, fa.clone()),
        r("Pad", 8, false, false, pad),
        r("Outer", 8, false, false, vec![f("p", 0, None, "Pad")]),
        r("Bf", 8, false, false, bf),
        r("WithRef", 16, false, false, wr),
        r("U", 4, true, false, fa.clone()),
        r("Mut", 4, false, true, fa)
    ]);
    let std = if cxx { "c++20" } else { "c11" };
    json!({"schema_version": 1, "tu_main_file": "t.cc",
        "target_triple": "x86_64-unknown-linux-gnu", "records": rs, "functions": fns,
        "lang_policy": {"is_cplusplus": cxx, "lang_standard": std, "pointer_width_bits": 64,
            "char_is_signed": true, "strict_aliasing": false, "signed_overflow": "iso_ub",
            "exceptions_enabled": false, "fast_math": false, "little_endian": true}})
}

#[test]
fn int_fits_128_and_unsigned_bounds_and_lean_int_rendering() {
    let f = |s, v, ty| fd(s, ty, &[], Some(vec![j!(r j!(lit v, ty))]));
    let m = "-170141183460469231731687303715884105728";
    let fns: Value = [f("n", "-1", "i128"), f("m", m, "i128")]
        .into_iter()
        .chain([f("u", "42", "u128"), f("z", "0", "u32"), f("x", "4294967295", "u32")])
        .collect();
    let b = bndl(false, fns);
    let bs = ok(b.clone()).bodies;
    let s = |i: usize| &bs[i].blocks[0].stmts[0];
    assert!(matches!(s(0), Stmt::Assign(_, _, Expr::ConstInt(Width::W128, Sign::Signed, _, -1))));
    assert!(matches!(s(2), Stmt::Assign(_, _, Expr::ConstInt(Width::W128, Sign::Unsigned, _, 42))));
    let lean = lower_bundle_json_to_lean(&b.to_string(), &Default::default()).expect("lean");
    let mn = "(Int.negSucc 170141183460469231731687303715884105727)";
    for x in ["(Int.negSucc 0)", mn, "(Int.ofNat 0)", "(Int.ofNat 42)"] {
        assert!(lean.contains(x));
    }
    for (v, ty) in [("-1", "u128"), ("-1", "u32"), ("4294967296", "u32")] {
        let msg = format!("integer literal {v} does not fit");
        err(bndl(false, json!([f("b", v, ty)])), "Mal", &msg);
    }
}

#[test]
fn is_constant_init_init_in_place_this_ty_init_into_and_zero_init() {
    let fn_s = |init, ty| {
        j!(fb false, "v", &[("x", "i32")], vec![json!({
        "kind": "decl_stmt", "var_id": 10, "name": "k", "ty": t(ty),
        "init": init, "is_const": true, "is_static_const": true})])
    };
    let pr = j!(l2r j!(vr 1, 0, "i32"), "i32");
    for (init, ty) in [
        (j!(cast "integral_cast", j!(vr 1, 0, "i32"), "i32", false), "i32"),
        (j!(cast "noop", j!(l 1), "i32", true), "i32"),
        (j!(il vec![pr.clone()], "a2i"), "a2i"),
        (j!(ilf vec![j!(l 1)], pr, "a2i"), "a2i"),
    ] {
        err(fn_s(init, ty), "Unsup", "without a constant initializer");
    }
    ok(fn_s(j!(cast "integral_cast", j!(l 1), "i64", false), "i64"));
    ok(fn_s(j!(ilf vec![j!(l 1)], j!(i "i32"), "a2i"), "a2i"));
    let (nt, tr) = (j!(ctor "S_c", "S", false, false), j!(ctor "S_t", "S", true, false));
    let rd = j!(l2r j!(mem j!(vr 10, -1, "S"), "S", 0, "a", "i32"), "i32");
    let use_s = j!(bin "add", rd, j!(c "fx", "i32"), "i32", false);
    let go = |init| {
        let g = fd("g", "v", &[], Some(vec![j!(dcl 10, "S", init), j!(e use_s.clone())]));
        bndl(true, json!([g, fd("S_c", "v", &[("this", "*S")], None), fd("fx", "i32", &[], None)]))
    };
    let cm = |e: Value, ty, lv| j!(bin "comma", j!(l 1), e, ty, lv);
    for bad in [
        cm(nt.clone(), "S", false),
        j!(cd nt.clone(), tr.clone(), "S", false),
        j!(cd tr.clone(), nt, "S", false),
    ] {
        err(go(bad), "Unseq", "memory");
    }
    ok(go(cm(tr.clone(), "S", false)));
    ok(go(j!(cd tr.clone(), tr, "S", false)));
    let cx = json!({"kind": "cxx_this", "ty": t("i32"), "value_category": "prvalue"});
    err(j!(fb true, "i32", &[("x", "i32")], vec![j!(r cx)]), "Mal", "`this` outside");
    let (il_s, il_a) = (j!(il vec![j!(l 1)], "S"), j!(il vec![j!(l 1), j!(l 2)], "a2i"));
    let mut il_tr = j!(il vec![j!(l 1)], "i32");
    il_tr["is_transparent"] = json!(true);
    let run = |cxx, ty, init| j!(fb cxx, "v", &[], vec![j!(dcl 10, ty, init)]);
    let (bi, lv) = ("initializer list used as a value", "lvalue used as a value");
    for (cxx, ty, init, k, msg) in [
        (true, "S", j!(cast "noop", il_s.clone(), "S", true), "Mal", lv),
        (true, "a2i", j!(cast "noop", il_a.clone(), "a2i", false), "Unsup", bi),
        (false, "S", cm(il_s.clone(), "S", false), "Unsup", bi),
        (true, "S", cm(il_s.clone(), "S", true), "Mal", lv),
        (true, "i32", cm(il_tr.clone(), "i32", false), "Unsup", bi),
        (false, "S", j!(cd il_s.clone(), il_s.clone(), "S", false), "Unsup", bi),
        (true, "S", j!(cd il_s.clone(), il_s.clone(), "S", true), "Mal", lv),
        (true, "i32", j!(cd il_tr.clone(), il_tr, "i32", false), "Unsup", bi),
    ] {
        err(run(cxx, ty, init), k, msg);
    }
    ok(run(true, "S", j!(cast "noop", il_s, "S", false)));
    ok(run(true, "a2i", cm(il_a.clone(), "a2i", false)));
    ok(run(true, "a2i", j!(cd il_a.clone(), il_a, "a2i", false)));
    let hz = |z| {
        let b = &ok(run(true, "S", j!(ctor "S_t", "S", true, z))).bodies[0];
        b.blocks[0].stmts.iter().any(|s| matches!(s, Stmt::ZeroInit(..)))
    };
    assert!(!hz(false) && hz(true));
}

#[test]
fn aliased_read_init_may_leave_uninit_and_init_list_edges() {
    let f = |s| fd("f", "v", &[("x", "i32"), ("p", "*i32")], Some(s));
    let mk = |s| bndl(true, json!([f(s), fd("h", "i32", &[], None)]));
    let pil = |e| j!(il vec![e, j!(i "i8")], "Pad");
    let p_call = pil(j!(c "h", "i32"));
    let p_mem =
        pil(j!(l2r j!(uo "deref", j!(l2r j!(vr 2, 1, "*i32"), "*i32"), "i32", true), "i32"));
    let p_self = pil(j!(l2r j!(mem j!(vr 10, -1, "Pad"), "Pad", 0, "a", "i32"), "i32"));
    let d10 = |t, e| j!(dcl 10, t, e);
    ok(mk(vec![d10("Pad", pil(j!(l2r j!(vr 1, 0, "i32"), "i32")))]));
    ok(mk(vec![d10("Pad", p_call.clone())]));
    let a_s = j!(mem j!(vr 10, -1, "Pad"), "Pad", 0, "a", "i32");
    let addr = j!(dcl 11, "*i32", j!(uo "addr_of", a_s, "*i32", false));
    for s in [
        vec![d10("Pad", p_self)],
        vec![d10("Pad", p_mem), addr.clone()],
        vec![d10("Pad", p_call.clone()), addr],
        vec![d10("Outer", j!(il vec![p_call], "Outer"))],
    ] {
        err(mk(s), "Unsup", "self-referential partial initializer on padded record");
    }
    let o_il =
        j!(ilf vec![j!(il vec![j!(ctor "S_t", "S", true, false)], "a1S")], j!(i "a1S"), "a2S");
    let stmts = &ok(mk(vec![d10("a2S", o_il)])).bodies[0].blocks[0].stmts;
    assert!(!stmts.iter().any(|s| matches!(s, Stmt::ZeroInit(pl, _) if pl.projs.is_empty())));
    err(mk(vec![d10("U", j!(il vec![j!(l 1)], "U"))]), "Unsup", "initializer list for union");
    ok(mk(vec![d10("Bf", j!(il vec![j!(l 1), j!(l 2)], "Bf"))]));
    let bf_e = |v, m| err(mk(vec![d10("Bf", j!(il v, "Bf"))]), "Mal", m);
    bf_e(vec![j!(l 1)], "has 1 elements for 2 members");
    bf_e(vec![j!(l 1), j!(l 2), j!(l 3)], "has 3 elements");
}

#[test]
fn ref_bind_var_local_place_cast_shift_builtin_and_ctor_ref_field_edges() {
    let x = j!(vr 1, 0, "i32");
    let b_ref = |rty: &str, pty: &str| {
        let d = json!({"kind": "decl_stmt", "var_id": 10, "name": "r",
            "ty": t(rty), "init": j!(vr 1, 0, pty), "is_const": false, "is_ref": true});
        j!(fb true, "v", &[("p", pty)], vec![d])
    };
    err(b_ref("&i32", "i64"), "Mal", "bound to");
    ok(b_ref("&i64", "i64"));
    let vloc = |i| {
        let st = vec![j!(dcl 10, "i32", j!(l 0)), j!(r j!(l2r j!(vr 99, i, "i32"), "i32"))];
        j!(fb false, "i32", &[("p", "i32")], st)
    };
    err(vloc(1), "Mal", "without valid index");
    ok(vloc(0));
    let bm = j!(r j!(l2r j!(mem j!(vr 1, 0, "Other"), "S", 0, "a", "i32"), "i32"));
    err(j!(fb true, "i32", &[("x", "Other")], vec![bm]), "Mal", "`.a` on Record(\"Other\")");
    let clit = |rid, is_c| {
        let cl = json!({"kind": "compound_literal", "is_file_scope": false, "is_const": is_c,
            "init": j!(il vec![j!(l 1)], rid), "ty": t(rid), "value_category": "lvalue"});
        j!(fb true, "i32", &[], vec![j!(r j!(l2r j!(mem cl, rid, 0, "a", "i32"), "i32"))])
    };
    err(clit("Mut", true), "Unsup", "const compound literal has a `mutable` subobject");
    ok(clit("Mut", false));
    ok(clit("S", true));
    let np_b = |mid| {
        let c = j!(r j!(l2r j!(cast "noop", j!(vr 10, -1, "np"), mid, true), "np"));
        j!(fb true, "*v", &[], vec![j!(dcl 10, "np", json!(null)), c])
    };
    let np_s = &ok(np_b("np")).bodies[0].blocks[0].stmts[1];
    assert!(matches!(np_s, Stmt::Assign(_, _, Expr::NullPtr(_))));
    err(np_b("*v"), "Mal", "lvalue-to-rvalue of `std::nullptr_t`");
    let shl_b = |rhs| {
        let ca = json!({"kind": "binary_op", "op": "shl_assign", "lhs": x.clone(),
            "rhs": rhs, "compute_lhs_ty": t("i32"), "compute_result_ty": t("i32"),
            "ty": t("i32"), "value_category": "lvalue"});
        j!(fb false, "v", &[("x", "i32")], vec![j!(e ca)])
    };
    let ss = &ok(shl_b(j!(l 1))).bodies[0].blocks[0].stmts[0];
    assert!(matches!(ss, Stmt::Assign(_, _, Expr::Binary(BinOp::Shl, ..))));
    err(shl_b(j!(b true)), "Mal", "shift count is not an integer");
    let addrof = |cxx, args, refs| {
        let c = json!({"kind": "call", "callee_symbol": "_ZSt9addressofIiEPT_RS0_",
            "is_indirect": false, "is_builtin": true, "args": args, "param_is_ref": refs,
            "returns_ref": false, "ty": t("*i32"), "value_category": "prvalue"});
        j!(fb cxx, "v", &[("x", "i32")], vec![j!(e c)])
    };
    err(
        addrof(true, json!([x.clone(), j!(l 0)]), json!([true, false])),
        "Unsup",
        "compiler builtin",
    );
    err(addrof(false, json!([x.clone()]), json!([true])), "Unsup", "compiler builtin");
    ok(addrof(true, json!([x]), json!([true])));
    let wr_ctor = |idx, init, stmts| {
        let mut f = fd("C", "v", &[("this", "*WithRef"), ("x", "i32"), ("p", "*i32")], Some(stmts));
        f["method_kind"] = json!("ctor");
        f["ctor_inits"] = json!([{"kind": "field", "record_id": "WithRef",
            "field_idx": idx, "init": init}]);
        bndl(true, json!([f, fd("h", "i32", &[], None)]))
    };
    let add = j!(bin "add", j!(l2r j!(vr 2, 1, "i32"), "i32"), j!(c "h", "i32"), "i32", false);
    err(wr_ctor(0, j!(vr 2, 1, "i32"), vec![j!(e add)]), "Unseq", "memory");
    // Non-ref field 1 does not escape `x`, hitting `init_into`'s lvalue guard.
    let dp = j!(uo "deref", j!(l2r j!(vr 3, 2, "*i32"), "*i32"), "i32", true);
    let asg = |l, r| j!(bin "assign", l, r, "i32", true);
    err(
        wr_ctor(1, asg(j!(vr 2, 1, "i32"), asg(dp, j!(l 1))), vec![]),
        "Mal",
        "lvalue used as a value without lvalue-to-rvalue conversion",
    );
}

#[test]
fn cli_flags_output_digest_and_exit_codes() {
    let dir = td();
    let bin = env!("CARGO_BIN_EXE_anneal-lower-cpp");
    let run = |args: &[&str]| Command::new(bin).args(args).output().expect("spawn");
    let s = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    let (bp, op) = (dir.0.join("b.json"), dir.0.join("out.lean"));
    let fns = json!([fd("fn_a", "v", &[], Some(vec![])), fd("fn_b", "v", &[], Some(vec![]))]);
    fs::write(&bp, bndl(false, fns).to_string()).expect("b");
    let (bs, os) = (bp.to_str().unwrap(), op.to_str().unwrap());
    let h = run(&["--help"]);
    assert!(h.status.success() && s(&h.stdout).contains("usage: anneal-lower-cpp"));
    for (args, needle) in [
        (&[][..], "usage: anneal-lower-cpp"),
        (&["--entry"][..], "missing value for --entry"),
        (&["--bogus", bs][..], "unexpected argument `--bogus`"),
        (&[bs, bs][..], "unexpected argument"),
        (&["/nonexistent/anneal_missing.json"][..], "cannot read"),
    ] {
        let out = run(args);
        assert!(out.status.code() == Some(1) && s(&out.stderr).contains(needle), "{args:?}");
    }
    let bad = run(&["--namespace", "1bad", bs]);
    assert!(
        bad.status.code() == Some(2) && s(&bad.stderr).contains("is not a valid Lean namespace")
    );
    let ok_out = run(&["--entry", "fn_b", "--namespace", "Test.Ns", "-o", os, bs]);
    assert!(ok_out.status.success(), "{}", s(&ok_out.stderr));
    let lean = fs::read_to_string(&op).expect("lean");
    let sha = fs::read_to_string(format!("{os}.sha256")).expect("sha");
    assert!(lean.contains("namespace Test.Ns") && lean.contains("\"fn_b\""));
    assert!(!lean.contains("\"fn_a\""));
    assert_eq!(sha, sha256sum_line(lean.as_bytes(), "out.lean"));
    let sr = run(&[bs]);
    assert!(sr.status.success() && s(&sr.stdout).contains("namespace CapturedCpp"));
}
