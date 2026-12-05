// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `place`, `rvalue`, `arith`, `cast`, `assign`,
//! `compound_assign`, `incdec`, and `global_load` in `anneal-lower-cpp`.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{BinOp, Expr, Place, Program, Proj, Sign, Stmt, Terminator, Ty, UnOp, Width},
    lower_bundle_json, LowerError, Options,
};
use serde_json::{json, Value};

type ErrCase<'a> = (&'a str, Value, &'a str);

fn cpp_ty(s: &str) -> Value {
    if let Some(b) = s.strip_suffix('*') {
        let (c, inn) = b.strip_prefix("const ").map_or((false, b), |r| (true, r));
        return json!({ "kind": "ptr", "pointee": cpp_ty(inn),
            "is_const": c, "is_restrict": false, "may_alias": false });
    } else if let Some((e, n)) = s.strip_suffix(']').and_then(|x| x.rsplit_once('[')) {
        return json!({ "kind": "array", "elem": cpp_ty(e), "len": n.parse::<u64>().unwrap() });
    } else if let Some(b) = s.strip_prefix(['i', 'u']).and_then(|n| n.parse::<u64>().ok()) {
        return json!({ "kind": "int", "bits": b, "signed": s.starts_with('i') });
    } else if matches!(s, "bool" | "void" | "nullptr_t") {
        return json!({ "kind": s });
    }
    json!({ "kind": "record", "id": s })
}
fn patch(mut obj: Value, fields: &[(&str, Value)]) -> Value {
    fields.iter().for_each(|(k, v)| obj[k] = v.clone());
    obj
}
fn node(kind: &str, ty: &str, cat: &str) -> Value {
    json!({ "kind": kind, "ty": cpp_ty(ty), "value_category": cat })
}
fn int_lit_ty(val: i128, ty: &str, bits: u64, signed: bool) -> Value {
    json!({ "kind": "int_lit", "ty": cpp_ty(ty), "value_category": "prvalue",
        "value_str": val.to_string(), "bits": bits, "signed": signed })
}
fn int_lit(val: i64) -> Value {
    int_lit_ty(val as i128, "i32", 32, true)
}
fn bool_lit(val: bool) -> Value {
    patch(node("bool_lit", "bool", "prvalue"), &[("value", json!(val))])
}
fn var_ref(id: u32, ty: &str) -> Value {
    patch(node("var_ref", ty, "lvalue"), &[("var_id", json!(id)), ("is_param", json!(false))])
}
fn global_ref(sym: &str, ty: &str) -> Value {
    patch(node("global_ref", ty, "lvalue"), &[("symbol", json!(sym))])
}
fn cast(k: &str, t: &str, c: &str, s: Value) -> Value {
    patch(node("cast", t, c), &[("cast_kind", json!(k)), ("sub", s)])
}
fn read_lv(ty: &str, sub: Value) -> Value {
    cast("lvalue_to_rvalue", ty, "prvalue", sub)
}
fn bin_op(op: &str, ty: &str, lhs: Value, rhs: Value) -> Value {
    patch(node("binary_op", ty, "prvalue"), &[("op", json!(op)), ("lhs", lhs), ("rhs", rhs)])
}
fn comp_op(op: &str, ty: &str, l: Value, r: Value, a: &str, b: &str) -> Value {
    patch(bin_op(op, ty, l, r), &[("compute_lhs_ty", cpp_ty(a)), ("compute_result_ty", cpp_ty(b))])
}
fn unary(op: &str, ty: &str, sub: Value) -> Value {
    patch(node("unary_op", ty, "prvalue"), &[("op", json!(op)), ("sub", sub)])
}
fn cond_expr(cat: &str, ty: &str, c: Value, t: Value, e: Value) -> Value {
    patch(node("conditional", ty, cat), &[("cond", c), ("then_expr", t), ("else_expr", e)])
}
fn member_expr(base: Value, arr: bool, rec: &str, fld: &str, idx: u32, bf: bool) -> Value {
    json!({ "kind": "member", "ty": cpp_ty("i32"), "value_category": "lvalue", "base": base,
        "is_arrow": arr, "record_id": rec, "field_name": fld, "field_idx": idx, "is_bitfield": bf })
}
fn var_decl(id: u32, ty: &str, init: Option<Value>) -> Value {
    json!({ "kind": "decl_stmt", "var_id": id, "name": "v",
        "ty": cpp_ty(ty), "init": init, "is_const": false })
}
fn ds(specs: &[(u32, &str)]) -> Vec<Value> {
    specs.iter().map(|(id, ty)| var_decl(*id, ty, None)).collect()
}
fn expr_stmt(expr: Value) -> Value {
    json!({ "kind": "expr_stmt", "expr": expr })
}
fn ret_stmt(expr: Value) -> Value {
    json!({ "kind": "return", "expr": expr })
}
fn field_decl(name: &str, off: u64, bw: Option<u64>, ty: Value) -> Value {
    json!({ "name": name, "offset_bits": off, "bit_width": bw, "ty": ty, "is_const": false })
}
fn record_def(id: &str, sz: u64, align: u64, fields: Vec<Value>) -> Value {
    json!({ "id": id, "is_union": false, "size_bytes": sz, "align_bytes": align, "fields": fields })
}
fn run_lower(cxx: bool, recs: &[Value], stmts: Vec<Value>) -> Result<Program, LowerError> {
    let b = json!({ "schema_version": 1, "tu_main_file": "t.c", "records": recs,
        "target_triple": "x86_64-unknown-linux-gnu", "lang_policy": { "is_cplusplus": cxx,
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "lang_standard": if cxx { "c++20" } else { "c11" }, "signed_overflow": "iso_ub",
            "exceptions_enabled": false, "fast_math": false, "little_endian": true },
        "functions": [{ "symbol": "f", "unmangled_name": "f", "is_definition": true, "params": [],
            "return_ty": cpp_ty("i32"), "body_stmt": { "kind": "compound", "stmts": stmts },
            "abi_witness": { "cc": "c", "param_passing": [],
                "return_passing": { "kind": "direct_int", "bits": 32 } } }] });
    lower_bundle_json(&b.to_string(), &Options::default())
}
enum ErrCtx {
    Stmt,
    ExprStmt,
    AddLhs,
}
fn check_err(cxx: bool, recs: &[Value], ds: &[Value], ctx: ErrCtx, u: &[ErrCase], m: &[ErrCase]) {
    let (k1, k2) = ("UnsupportedConstruct", "Malformed");
    for (kind, (l, item, msg)) in u.iter().map(|c| (k1, c)).chain(m.iter().map(|c| (k2, c))) {
        let mut stmts = ds.to_vec();
        stmts.push(match &ctx {
            ErrCtx::Stmt => item.clone(),
            ErrCtx::ExprStmt => expr_stmt(item.clone()),
            ErrCtx::AddLhs => expr_stmt(bin_op("add", "i32", item.clone(), int_lit(0))),
        });
        let err = run_lower(cxx, recs, stmts).expect_err(l);
        assert!(err.kind_name() == kind && err.to_string().contains(msg), "{l}: {err}");
    }
}
fn has(ir: &Program, pred: impl Fn(&Place, &Expr) -> bool) -> bool {
    let bs = &ir.bodies[0].blocks;
    bs.iter().any(|b| b.stmts.iter().any(|s| matches!(s, Stmt::Assign(pl, _, e) if pred(pl, e))))
}

#[test]
fn place_lvalue_casts_subscripts_members_and_compound_literals() {
    let ref_i32 =
        json!({ "kind": "ref", "pointee": cpp_ty("i32"), "is_const": false, "is_rvalue": false });
    let rec1 = |id, nm| record_def(id, 4, 4, vec![field_decl(nm, 0, None, cpp_ty("i32"))]);
    let mut drv_r = record_def("Drv", 8, 4, vec![field_decl("y", 32, None, cpp_ty("i32"))]);
    drv_r["bases"] = json!([{ "record_id": "Base" }]);
    let s_f = vec![field_decl("bf", 0, Some(8), cpp_ty("i32")), field_decl("r", 64, None, ref_i32)];
    let mut_r = patch(rec1("Mut", "m"), &[("has_mutable", json!(true))]);
    let dt_ex = [("dtor_symbol", json!("~D")), ("is_trivially_copyable", json!(false))];
    let dt = patch(rec1("Dtor", "d"), &dt_ex);
    let recs = [rec1("Base", "x"), drv_r, record_def("S", 16, 8, s_f), mut_r, dt];
    let base_c = cast("derived_to_base", "Base", "lvalue", var_ref(11, "Drv"));
    let to_base = |off: u64| patch(base_c.clone(), &[("base_offset_bytes", json!(off))]);
    let as_lv = |n| patch(n, &[("value_category", json!("lvalue"))]);
    let assign_s = |l, r| expr_stmt(bin_op("assign", "i32", l, r));
    let rd32 = |s| read_lv("i32", s);
    let add32 = |l, r| bin_op("add", "i32", l, r);
    let var10 = || var_ref(10, "i32");
    let mem_s = |f, i, bf| member_expr(var_ref(14, "S"), false, "S", f, i, bf);
    let ix = |b, i| patch(node("array_subscript", "i32", "lvalue"), &[("base", b), ("idx", i)]);
    let noop_rd = read_lv("i32*", cast("noop", "const i32*", "lvalue", var_ref(12, "i32*")));
    let c_rhs = as_lv(bin_op("assign", "i32", var10(), int_lit(3)));
    let comma_lv = as_lv(bin_op("comma", "i32", int_lit(1), c_rhs));
    let cmp_lv = as_lv(comp_op("add_assign", "i32", var_ref(16, "i32"), int_lit(2), "i32", "i32"));
    let pre_lv = as_lv(unary("pre_inc", "i32", var_ref(15, "i32")));
    let decay = cast("array_to_pointer_decay", "i32*", "prvalue", var_ref(13, "i32[3]"));
    let nl = node("nullptr_lit", "nullptr_t", "prvalue");
    let udc_lv = cast("user_defined_conversion", "i32", "lvalue", var10());
    let mut v =
        ds(&[(10, "i32"), (11, "Drv"), (13, "i32[3]"), (14, "S"), (15, "i32"), (16, "i32")]);
    v.extend([
        var_decl(12, "i32*", Some(cast("null_to_pointer", "i32*", "prvalue", nl))),
        assign_s(member_expr(to_base(0), false, "Base", "x", 0, false), int_lit(4)),
        var_decl(17, "i32", Some(add32(rd32(cmp_lv), add32(rd32(pre_lv), rd32(comma_lv))))),
        var_decl(18, "i32", Some(rd32(mem_s("r", 1, false)))),
        assign_s(cond_expr("lvalue", "i32", bool_lit(true), var10(), udc_lv), int_lit(7)),
        assign_s(ix(decay, int_lit(1)), rd32(ix(noop_rd, int_lit(0)))),
        assign_s(ix(read_lv("i32*", var_ref(12, "i32*")), int_lit(1)), int_lit(8)),
        ret_stmt(int_lit(0)),
    ]);
    let ir = run_lower(true, &recs, v).expect("cxx place ops ok");
    let bx = |p: &Place| matches!(&p.projs[..], [Proj::Deref, Proj::Field(s, ..)] if s == "Base");
    let is_sr = |p: &Place| matches!(&p.projs[..], [Proj::Field(f, 1, _), Proj::Deref] if f == "S");
    let is_br = |t: &Terminator| matches!(t, Terminator::Branch(Expr::ConstBool(true), ..));
    let is_n0 = |o: &Expr| matches!(o, Expr::ConstInt(.., 0));
    assert!(has(&ir, |p, e| bx(p) && matches!(e, Expr::ConstInt(.., 4))));
    assert!(has(&ir, |p, e| matches!(&p.projs[..], [Proj::Index(Ty::I32, _)])
        && matches!(e, Expr::ReadPlace(r, _) if r.projs == [Proj::Deref])));
    assert!(ir.bodies[0].blocks.iter().any(|b| is_br(&b.term)));
    assert!(has(&ir, |p, e| p.projs == [Proj::Deref] && matches!(e, Expr::ConstInt(.., 7))));
    assert!(has(&ir, |_, e| matches!(e, Expr::PtrAdd(..))));
    assert!(!has(&ir, |_, e| matches!(e, Expr::PtrAdd(_, _, _, o) if is_n0(o))));
    assert!(has(&ir, |_, e| matches!(e, Expr::ReadPlace(r, _) if is_sr(r))));
    let decls = ds(&[(10, "i32"), (11, "Drv"), (12, "i32*"), (13, "void*"), (14, "S")]);
    let base_mem = |b, arr| rd32(member_expr(b, arr, "Base", "x", 0, false));
    let void_c = cond_expr("lvalue", "void", bool_lit(true), var10(), var10());
    let bf_cond = cond_expr("lvalue", "i32", bool_lit(true), mem_s("bf", 0, true), var10());
    let comp_rd = |c, fs, r, f| {
        let cl = json!({ "kind": "compound_literal", "ty": cpp_ty(r), "value_category": "lvalue",
            "is_const": c, "is_file_scope": fs, "init": { "kind": "init_list", "ty": cpp_ty(r),
                "is_const": false, "value_category": "prvalue", "inits": [int_lit(1)] } });
        rd32(member_expr(cl, false, r, f, 0, false))
    };
    let unsup_place = [
        ("nonzero_d2b_offset", base_mem(to_base(4), false), "non-zero offset"),
        ("bitfield_cond_lval", rd32(bf_cond), "selecting a bit-field"),
        ("sub_bool", rd32(ix(var_ref(12, "i32*"), bool_lit(true))), "index of type Bool"),
        ("sub_void", rd32(ix(var_ref(13, "void*"), int_lit(0))), "subscript of Ptr(Void"),
        ("addr_global", unary("addr_of", "i32*", global_ref("g", "i32")), "store to, global `g`"),
        ("cl_nontrivial_dtor", comp_rd(false, false, "Dtor", "d"), "non-trivial destructor"),
    ];
    let malf_place = [
        ("void_cond_lval", unary("addr_of", "void*", void_c), "void conditional lvalue"),
        ("arrow_non_ptr", base_mem(var10(), true), "`->x` on"),
        ("dot_non_record", base_mem(var10(), false), "`.x` on"),
        ("non_bf_marked_bf", rd32(mem_s("r", 1, true)), "marked as bit-field"),
        ("missing_bf_member", rd32(mem_s("missing", 0, true)), "bit-field `missing`"),
    ];
    check_err(true, &recs, &decls, ErrCtx::ExprStmt, &unsup_place, &malf_place);
    let mc = comp_rd(false, false, "Mut", "m");
    let cl = run_lower(false, &recs, vec![expr_stmt(mc.clone()), ret_stmt(int_lit(0))]).unwrap();
    let is_l = |s: &Stmt| matches!(s, Stmt::StorageLive(..));
    assert!(cl.bodies[0].blocks.iter().any(|b| b.stmts.iter().any(is_l)));
    let if_c = json!({ "kind": "if", "cond": mc.clone(), "then_branch": { "kind": "null_stmt" } });
    let arm_c = expr_stmt(cond_expr("prvalue", "i32", bool_lit(true), mc, int_lit(0)));
    let comp_c11 = [
        ("cl_file_scope", expr_stmt(comp_rd(false, true, "Mut", "m")), "file-scope compound"),
        ("cl_const_mutable", expr_stmt(comp_rd(true, false, "Mut", "m")), "`mutable` subobject"),
        ("cl_in_if_cond", if_c, "compound literal in a condition"),
        ("cl_in_ternary_arm", arm_c, "conditionally evaluated compound literal"),
    ];
    check_err(false, &recs, &[], ErrCtx::Stmt, &comp_c11, &[]);
}

#[test]
fn rvalue_unary_short_circuit_bit_cast_and_ptr_arith_edges() {
    let imp_init = |ty| node("implicit_value_init", ty, "prvalue");
    let read_ptr11 = || read_lv("i32*", var_ref(11, "i32*"));
    // Unary +/-/~/!, LogAnd/Or, ImplicitValueInit, BuiltinBitCast, ptr arith.
    let neg_not = unary("minus", "i32", unary("bit_not", "i32", int_lit(4)));
    let c_stmts = vec![
        var_decl(1, "i32", Some(unary("plus", "i32", neg_not))),
        var_decl(2, "i32", Some(unary("log_not", "i32", int_lit(0)))),
        var_decl(3, "i32", Some(bin_op("eq", "i32", int_lit(1), int_lit(1)))),
        ret_stmt(bin_op("log_and", "i32", int_lit(1), int_lit(2))),
    ];
    let c_ir = run_lower(false, &[], c_stmts).expect("c11 rvalue ops");
    assert!(has(&c_ir, |_, e| matches!(e, Expr::Unary(UnOp::Neg, ..))));
    let is_eq = |b: &Expr| matches!(b, Expr::Binary(BinOp::Eq, Ty::Bool, ..));
    let is_bti = |e: &Expr| matches!(e, Expr::BoolToInt(Width::W32, Sign::Signed, b) if is_eq(b));
    assert!(has(&c_ir, |_, e| is_bti(e)));
    let bs = &c_ir.bodies[0].blocks;
    let sc_ok = bs.iter().enumerate().any(|(i, b)| {
        b.stmts.iter().any(|s| {
            let Stmt::Assign(p, _, Expr::ConstInt(.., 1)) = s else { return false };
            let z = |t: &Stmt| matches!(t, Stmt::Assign(q, _, Expr::ConstInt(.., 0)) if q == p);
            p.projs.is_empty() && (0..bs.len()).any(|j| j != i && bs[j].stmts.iter().any(z))
        })
    });
    assert!(bs.iter().any(|b| matches!(b.term, Terminator::Branch(..))) && sc_ok);
    let bit_cast = |ft| {
        json!({ "kind": "builtin_bit_cast", "ty": cpp_ty("u32"),
        "sub": var_ref(10, "i32"), "value_category": "prvalue", "from_ty": cpp_ty(ft) })
    };
    let ptr_add = bin_op("add", "i32*", int_lit(2), read_ptr11());
    let cxx_or = bin_op("log_or", "bool", bool_lit(false), bool_lit(true));
    let cxx_not = unary("log_not", "bool", imp_init("bool"));
    let cxx_stmts = vec![
        var_decl(10, "i32", Some(imp_init("i32"))),
        var_decl(11, "i32*", Some(imp_init("i32*"))),
        var_decl(12, "u32", Some(bit_cast("i32"))),
        var_decl(13, "i32*", Some(bin_op("sub", "i32*", ptr_add, int_lit(1)))),
        var_decl(14, "bool", Some(bin_op("log_and", "bool", cxx_or, cxx_not))),
        var_decl(15, "bool", Some(bin_op("lt", "bool", read_ptr11(), read_ptr11()))),
        var_decl(16, "i64", Some(cast("integral_cast", "i64", "prvalue", int_lit(5)))),
        ret_stmt(bin_op("shl", "i32", int_lit(1), int_lit_ty(2, "u64", 64, false))),
    ];
    let x_ir = run_lower(true, &[], cxx_stmts).expect("cxx rvalue ops");
    let is_neg = |o: &Expr| matches!(o, Expr::Unary(UnOp::Neg, Ty::I64, _));
    assert!(has(&x_ir, |_, e| matches!(e, Expr::BitCast(Ty::I32, Ty::U32, _))));
    assert!(has(&x_ir, |_, e| matches!(e, Expr::Binary(BinOp::Lt, Ty::Bool, ..))));
    assert!(has(&x_ir, |_, e| matches!(e, Expr::PtrAdd(_, _, _, o) if is_neg(o))));
    assert!(has(&x_ir, |_, e| matches!(e, Expr::Binary(BinOp::Shl, ..))));
    let decls = ds(&[(10, "i32"), (11, "i32*"), (12, "void*")]);
    let sz_bool = patch(node("sizeof_or_alignof", "bool", "prvalue"), &[("value_bytes", json!(1))]);
    let bad_mt = json!({ "kind": "materialize_temporary", "ty": cpp_ty("i32"),
        "value_category": "prvalue", "is_const": false, "sub": int_lit(1) });
    let shl_bad = bin_op("shl", "i32", int_lit_ty(1, "i64", 64, true), int_lit(1));
    let vp_add = bin_op("add", "void*", read_lv("void*", var_ref(12, "void*")), int_lit(1));
    let void_c = cond_expr("prvalue", "void", bool_lit(true), int_lit(1), int_lit(2));
    let bad_np = patch(node("nullptr_lit", "nullptr_t", "prvalue"), &[("ty", cpp_ty("i32*"))]);
    let rval_malf = [
        ("bare_lvalue_rval", var_ref(10, "i32"), "without lvalue-to-rvalue"),
        ("int_lit_overflow", int_lit_ty(300, "i8", 8, true), "does not fit"),
        ("sizeof_non_int_ty", sz_bool, "sizeof/alignof of non-integer type"),
        ("deref_as_prvalue", unary("deref", "i32", read_ptr11()), "dereference used as a prvalue"),
        ("void_cond_prval", void_c, "void conditional used as a value"),
        ("nullptr_wrong_ty", bad_np, "not `std::nullptr_t`"),
        ("bit_cast_ty_mismatch", bit_cast("u32"), "bit_cast operand"),
        ("mat_tmp_prvalue", bad_mt, "materialized temporary with prvalue category"),
        ("shift_left_i64_i32", shl_bad, "shift: operand type"),
    ];
    let rp = read_ptr11();
    let rval_unsup = [
        ("unary_minus_bool", unary("minus", "bool", bool_lit(true)), "unary arithmetic on Bool"),
        ("imp_init_array", imp_init("i32[2]"), "value-initialization of Array"),
        ("ic_ptr", cast("integral_cast", "i32", "prvalue", rp.clone()), "integral cast from Ptr"),
        ("ptr_sub_difference", bin_op("sub", "i64", rp.clone(), rp), "pointer difference"),
        ("void_ptr_arith", vp_add, "arithmetic on `void *`"),
        ("int_minus_ptr", bin_op("sub", "i32*", int_lit(1), read_ptr11()), "pointer operator Sub"),
    ];
    let rval_c11 = [
        ("c11_log_not", unary("log_not", "i32*", int_lit(1)), "`!` result is not an integer"),
        ("c11_and_non_int", bin_op("log_and", "i32*", int_lit(1), int_lit(2)), "`&&`/`||` result"),
    ];
    check_err(true, &[], &decls, ErrCtx::AddLhs, &rval_unsup, &rval_malf);
    check_err(false, &[], &decls, ErrCtx::AddLhs, &[], &rval_c11);
}

#[test]
fn cast_l2r_assign_compound_incdec_and_global_load_edges() {
    let cmp_var = |op, id, ty, rhs| comp_op(op, ty, var_ref(id, ty), rhs, ty, ty);
    let f = |n, o, b, t| field_decl(n, o, Some(b), cpp_ty(t));
    let fs = vec![f("bf16", 0, 16, "i32"), f("ubf16", 16, 16, "u32"), f("ubf32", 32, 32, "u32")];
    let recs = [record_def("B", 8, 4, fs)];
    // L2R, PointerCast, bit-field assign pinning, comp_op, and incdec promos.
    let read_noop = |e| read_lv("const i32*", cast("noop", "const i32*", "lvalue", e));
    let bf16_mem = member_expr(read_lv("B*", var_ref(22, "B*")), true, "B", "bf16", 0, true);
    let ubf16_mem = member_expr(var_ref(12, "B"), false, "B", "ubf16", 1, true);
    let ubf32_mem = member_expr(var_ref(12, "B"), false, "B", "ubf32", 2, true);
    let i64_one = int_lit_ty(1, "i64", 64, true);
    let nl = node("nullptr_lit", "nullptr_t", "prvalue");
    let ptr_c = cast("bit_cast", "void*", "prvalue", read_lv("i32*", var_ref(11, "i32*")));
    let mut stmts = ds(&[(10, "nullptr_t"), (12, "B"), (20, "i16"), (22, "B*")]);
    stmts.extend([
        var_decl(21, "nullptr_t", Some(read_lv("nullptr_t", var_ref(10, "nullptr_t")))),
        var_decl(11, "i32*", Some(cast("null_to_pointer", "i32*", "prvalue", nl.clone()))),
        var_decl(13, "const i32*", Some(read_noop(global_ref("g_p", "i32*")))),
        var_decl(14, "const i32*", Some(read_noop(var_ref(11, "i32*")))),
        var_decl(15, "void*", Some(ptr_c)),
        var_decl(16, "i32", Some(bin_op("assign", "i32", bf16_mem.clone(), int_lit(3)))),
        expr_stmt(cmp_var("sub_assign", 11, "i32*", int_lit(1))),
        expr_stmt(cmp_var("add_assign", 11, "i32*", int_lit(1))),
        var_decl(17, "i32", Some(cmp_var("shl_assign", 16, "i32", i64_one.clone()))),
        var_decl(18, "i32", Some(unary("pre_dec", "i32", bf16_mem))),
        var_decl(19, "u32", Some(unary("post_dec", "u32", ubf16_mem))),
        expr_stmt(unary("pre_inc", "u32", ubf32_mem)),
        var_decl(23, "i32*", Some(unary("pre_dec", "i32*", var_ref(11, "i32*")))),
        expr_stmt(unary("post_inc", "i16", var_ref(20, "i16"))),
        ret_stmt(int_lit(0)),
    ]);
    let ir = run_lower(true, &recs, stmts).expect("cast/assign/compound/incdec ok");
    let ss: Vec<_> = ir.bodies[0].blocks.iter().flat_map(|b| &b.stmts).collect();
    let has_bf_pin = ss.iter().any(|s| {
        let Stmt::Assign(pl, Ty::I32, Expr::ConstInt(.., 3)) = s else { return false };
        let rp_ne = |e: &Expr| matches!(e, Expr::ReadPlace(x, _) if x.base != pl.base);
        let mv = |p: &Place, e: &Expr| p.projs.is_empty() && p.base == pl.base && rp_ne(e);
        let d_bf = matches!(&pl.projs[..], [Proj::Deref, Proj::Bitfield(..)]) && has(&ir, mv);
        d_bf && has(&ir, |_, e| matches!(e, Expr::ReadPlace(r, _) if r == pl))
    });
    let cb = |e: &Expr, tw, ts, op| {
        let Expr::IntCast(Width::W32, Sign::Signed, w, s, false, b) = e else { return false };
        (*w, *s) == (tw, ts) && matches!(&**b, Expr::Binary(o, Ty::I32, ..) if *o == op)
    };
    let (w16, w32, sg, ug) = (Width::W16, Width::W32, Sign::Signed, Sign::Unsigned);
    let ty16 = Ty::Int(w16, sg, false);
    let gl = |t: &Terminator| matches!(t, Terminator::Call(s, ..) if s == "anneal.global_load.g_p");
    let pc = |e: &Expr| matches!(e, Expr::PtrCast(_, x) if matches!(**x, Expr::ReadPlace(..)));
    let ubf = |p: &Place| matches!(p.projs.last(), Some(Proj::Bitfield(_, 1, _, 16, false)));
    let add16 = |s: &&Stmt| matches!(s, Stmt::Assign(_, _, e) if cb(e, w16, sg, BinOp::Add));
    let inc16 = |s: &&Stmt| matches!(s, Stmt::Assign(p, t, _) if p.projs.is_empty() && *t == ty16);
    let n1 = |o: &Expr| matches!(o, Expr::ConstInt(.., -1));
    assert!(ir.bodies[0].blocks.iter().any(|b| gl(&b.term)) && has_bf_pin);
    assert!(has(&ir, |_, e| pc(e)) && has(&ir, |p, e| ubf(p) && cb(e, w32, ug, BinOp::Sub)));
    assert!(ss.iter().any(|s| inc16(s) && add16(s)) && ss.iter().filter(|s| add16(s)).count() == 1);
    assert!(!has(&ir, |_, e| matches!(e, Expr::Binary(BinOp::Add, Ty::I32, ..))));
    assert!(has(&ir, |_, e| matches!(e, Expr::PtrAdd(_, _, _, o) if n1(o))));
    assert!(has(&ir, |_, e| matches!(e, Expr::Binary(BinOp::Add, Ty::U32, ..))));
    let mut decls = ds(&[(10, "i32"), (11, "i32*"), (12, "void*"), (13, "nullptr_t")]);
    decls.extend(ds(&[(14, "bool"), (15, "i32[2]")]));
    let dp = cast("null_to_pointer", "nullptr_t*", "prvalue", nl);
    let d_null = patch(unary("deref", "nullptr_t", dp), &[("value_category", json!("lvalue"))]);
    let cmp_mis = comp_op("add_assign", "i32", var_ref(10, "i32"), int_lit(1), "i32", "i64");
    let noop_mis = read_lv("u32", cast("noop", "i32", "lvalue", var_ref(10, "i32")));
    let arr_asg = bin_op("assign", "i32[2]", var_ref(15, "i32[2]"), var_ref(15, "i32[2]"));
    let bad_vc = comp_op("add_assign", "void*", var_ref(12, "void*"), int_lit(1), "i32*", "i32*");
    let cmp_bool = cmp_var("add_assign", 14, "bool", bool_lit(true));
    let mutate_unsup = [
        ("deref_non_var_l2r", read_lv("nullptr_t", d_null), "not a variable"),
        ("bit_cast_int", cast("bit_cast", "i64", "prvalue", int_lit(1)), "BitCast cast from"),
        ("assign_array", arr_asg, "assignment to Array"),
        ("compound_void_ptr", bad_vc, "on `void *`"),
        ("compound_mul_ptr", cmp_var("mul_assign", 11, "i32*", int_lit(1)), "pointer compound"),
        ("compound_res_ty", cmp_mis, "compound assignment computing"),
        ("compound_bool_lhs", cmp_bool, "compound assignment to Bool"),
        ("inc_bool", unary("post_inc", "bool", var_ref(14, "bool")), "increment/decrement of Bool"),
        ("nonscalar_glob", read_lv("B", global_ref("gb", "B")), "read of non-scalar global `gb`"),
    ];
    let mutate_malf = [
        ("l2r_nullptr_t", read_lv("i32*", var_ref(13, "nullptr_t")), "of `std::nullptr_t`"),
        ("noop_lval_mismatch", noop_mis, "no-op lvalue cast"),
        ("global_load_ty", read_lv("u32", global_ref("g", "i32")), "global load: operand type"),
        ("compound_shl_bool", cmp_var("shl_assign", 10, "i32", bool_lit(true)), "shift count"),
        ("compound_i64_rhs", cmp_var("add_assign", 10, "i32", i64_one), "compound assignment rhs"),
    ];
    check_err(true, &recs, &decls, ErrCtx::ExprStmt, &mutate_unsup, &mutate_malf);
    let g_rd = [expr_stmt(read_lv("i32", global_ref("g", "i32")))];
    let g_sec = [("global_g_conflict", read_lv("i64", global_ref("g", "i64")), "global `g` read")];
    check_err(true, &recs, &g_rd, ErrCtx::ExprStmt, &[], &g_sec);
}
