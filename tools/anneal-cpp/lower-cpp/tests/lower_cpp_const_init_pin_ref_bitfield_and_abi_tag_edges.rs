// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_lower_cpp`: `const` `Noop` prvalue casts,
//! `may_alias` on C++ references, constructor `InitList` `this`-observation,
//! dense bit-field partial initializers, `trivial` copy mismatches,
//! ABI-tag length overflow, `null_to_pointer` / `ptr_to_bool` / arrow casts,
//! non-copyable assignment, compound-assign types, `pin_place`, bit-field `++`,
//! and duplicate `var_id` declarations.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{BinOp, Expr, Program, Stmt, Ty},
    lower::lower_bundle,
    lower_bundle_json,
    raw::{parse_bundle, BinaryOp, RawExpr, RawExprKind, RawStmt},
    LowerError, Options,
};
use serde_json::{json, Value};

fn i32_ty() -> Value {
    json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false})
}
fn i64_ty() -> Value {
    json!({"kind": "int", "bits": 64, "signed": true, "is_char_like": false})
}
fn void_ty() -> Value {
    json!({"kind": "void"})
}
fn ptr_ty(pt: &Value) -> Value {
    json!({
        "kind": "ptr", "pointee": pt, "is_const": false,
        "is_restrict": false, "may_alias": false
    })
}
fn ref_ty(pt: &Value, ma: Option<Value>) -> Value {
    let mut t = json!({"kind": "ref", "pointee": pt, "is_const": false, "is_rvalue": false});
    if let Some(m) = ma {
        t["may_alias"] = m;
    }
    t
}
fn rec_ty(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}
fn ilit(val: i64, bits: u64, ty: Value) -> Value {
    json!({
        "kind": "int_lit", "value_str": val.to_string(), "bits": bits,
        "signed": true, "ty": ty, "value_category": "prvalue"
    })
}
fn i32_lit(v: i64) -> Value {
    ilit(v, 32, i32_ty())
}
fn vref(id: u32, ty: &Value, ip: bool, idx: Option<u32>) -> Value {
    json!({
        "kind": "var_ref", "var_id": id, "is_param": ip, "param_idx": idx,
        "ty": ty, "value_category": "lvalue"
    })
}
fn cast_n(kind: &str, ty: &Value, vc: &str, ic: bool, sub: Value) -> Value {
    json!({
        "kind": "cast", "cast_kind": kind, "ty": ty,
        "value_category": vc, "is_const": ic, "sub": sub
    })
}
fn lr(ty: &Value, sub: Value) -> Value {
    cast_n("lvalue_to_rvalue", ty, "prvalue", false, sub)
}
fn init_list(ty: &Value, inits: &[Value], ic: bool) -> Value {
    json!({
        "kind": "init_list", "ty": ty, "value_category": "prvalue",
        "is_const": ic, "inits": inits
    })
}
fn un(op: &str, ty: &Value, vc: &str, sub: Value) -> Value {
    json!({"kind": "unary_op", "op": op, "ty": ty, "value_category": vc, "sub": sub})
}
fn bin(op: &str, ty: &Value, vc: &str, lhs: Value, rhs: Value) -> Value {
    json!({"kind": "binary_op", "op": op, "ty": ty, "value_category": vc, "lhs": lhs, "rhs": rhs})
}
fn mem(base: Value, arrow: bool, rec: &str, idx: u32, name: &str, bf: bool, ty: &Value) -> Value {
    json!({
        "kind": "member", "is_arrow": arrow, "field_name": name, "record_id": rec,
        "field_idx": idx, "is_bitfield": bf, "ty": ty, "value_category": "lvalue", "base": base
    })
}
fn decl(id: u32, ty: &Value, init: Option<Value>) -> Value {
    let nm = format!("v{id}");
    let mut s = json!({"kind": "decl_stmt", "var_id": id, "name": nm, "ty": ty, "is_const": false});
    if let Some(e) = init {
        s["init"] = e;
    }
    s
}
fn estmt(expr: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": expr})
}
fn fn_item(sym: &str, ret: &Value, params: &[Value], ppass: &[Value], stmts: &[Value]) -> Value {
    let rpass = match ret["kind"].as_str() {
        Some("void") => json!({"kind": "ignore"}),
        Some("ptr") => json!({"kind": "direct_ptr"}),
        _ => json!({"kind": "direct_int", "bits": 32}),
    };
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true,
        "is_definition": true, "is_variadic": false, "return_ty": ret, "params": params,
        "abi_witness": {"cc": "c", "param_passing": ppass, "return_passing": rpass},
        "body_stmt": {"kind": "compound", "stmts": stmts}
    })
}
fn fn_void(sym: &str, stmts: &[Value]) -> Value {
    fn_item(sym, &void_ty(), &[], &[], stmts)
}
fn fn_p1(sym: &str, name: &str, pty: &Value, stmts: &[Value]) -> Value {
    let p = json!({"name": name, "ty": pty, "is_const": false});
    fn_item(sym, &void_ty(), &[p], &[json!({"kind": "direct_ptr"})], stmts)
}
fn rec(id: &str, sz: u64, fields: &[Value], trivial: bool) -> Value {
    json!({
        "id": id, "is_union": false, "size_bytes": sz, "align_bytes": 4,
        "fields": fields, "is_trivially_copyable": trivial
    })
}
fn fld(name: &str, ty: &Value, off: u64, bw: Option<u64>) -> Value {
    json!({"name": name, "ty": ty, "offset_bits": off, "bit_width": bw, "is_const": false})
}
fn b_json(cxx: bool, recs: &[Value], fns: &[Value]) -> String {
    serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "tu_main_file": "edge.cpp",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": cxx,
            "lang_standard": if cxx { "c++20" } else { "c11" }
        },
        "records": recs, "functions": fns
    }))
    .expect("serialize")
}
fn lower_ok(cxx: bool, recs: &[Value], fns: &[Value]) -> Program {
    lower_bundle_json(&b_json(cxx, recs, fns), &Options::default()).expect("lower ok")
}
fn expect_err(cxx: bool, recs: &[Value], fns: &[Value]) -> LowerError {
    lower_bundle_json(&b_json(cxx, recs, fns), &Options::default()).expect_err("expected err")
}

#[test]
fn const_noop_cast_and_ref_may_alias_edges() {
    let s_rec = rec("S", 4, &[fld("x", &i32_ty(), 0, None)], true);
    let r_ty = ref_ty(&i32_ty(), Some(json!(true)));
    let rhs = cast_n(
        "noop",
        &rec_ty("S"),
        "prvalue",
        true,
        init_list(&rec_ty("S"), &[i32_lit(7)], false),
    );
    let asg = bin("assign", &rec_ty("S"), "lvalue", vref(10, &rec_ty("S"), false, None), rhs);
    let f = fn_p1("f", "r", &r_ty, &[decl(10, &rec_ty("S"), None), estmt(asg)]);
    let prog = lower_ok(true, &[s_rec], &[f]);
    let b = &prog.bodies[0];
    assert!(matches!(b.locals[1].ty, Ty::Ptr(_, false, false, true)));
    assert!(b.locals.iter().any(|l| l.ty == Ty::Record("S".into()) && l.is_const));

    let bad_f = fn_p1("g", "r", &ref_ty(&i32_ty(), Some(json!("bad"))), &[]);
    assert!(matches!(expect_err(true, &[], &[bad_f]), LowerError::Schema { .. }));
}

#[test]
fn ctor_init_list_this_observation_and_dense_bitfield_uninit_edges() {
    let inner = rec("Inner", 8, &[fld("p", &ptr_ty(&i32_ty()), 0, None)], true);
    let outer = rec(
        "Outer",
        12,
        &[fld("inn", &rec_ty("Inner"), 0, None), fld("tag", &i32_ty(), 64, None)],
        true,
    );
    let this_p = ptr_ty(&rec_ty("Outer"));
    let this_param = json!({"name": "this", "ty": this_p, "is_const": false, "is_this": true});
    let this_e = json!({"kind": "cxx_this", "ty": this_p, "value_category": "prvalue"});
    let addr_tag = un(
        "addr_of",
        &ptr_ty(&i32_ty()),
        "prvalue",
        mem(this_e, true, "Outer", 1, "tag", false, &i32_ty()),
    );
    let mut ctor =
        fn_item("Outer_ctor", &void_ty(), &[this_param], &[json!({"kind": "direct_ptr"})], &[]);
    ctor["is_extern_c"] = json!(false);
    ctor["is_trivial"] = json!(false);
    ctor["method_kind"] = json!("ctor");
    let inn_init = init_list(&rec_ty("Inner"), &[addr_tag], false);
    ctor["ctor_inits"] = json!([
        {"kind": "field", "record_id": "Outer", "field_idx": 0, "init": inn_init},
        {"kind": "field", "record_id": "Outer", "field_idx": 1, "init": i32_lit(1)}
    ]);
    let p0 = cast_n("lvalue_to_rvalue", &this_p, "prvalue", false, vref(0, &this_p, true, Some(0)));
    let copy_fn = fn_p1(
        "copy_o",
        "s",
        &this_p,
        &[decl(10, &rec_ty("Outer"), Some(un("deref", &rec_ty("Outer"), "lvalue", p0)))],
    );
    let err = expect_err(true, &[inner, outer], &[ctor, copy_fn]);
    assert!(matches!(err, LowerError::UnsupportedConstruct { .. }), "got {err:?}");

    // Dense bit-field record with wrapped partial init must skip ZeroInit.
    let leaf = rec("Leaf", 4, &[fld("a", &i32_ty(), 0, None)], true);
    let packed = rec(
        "Packed",
        8,
        &[fld("bf", &i32_ty(), 0, Some(32)), fld("leaf", &rec_ty("Leaf"), 32, None)],
        true,
    );
    let l_ctor = json!({
        "kind": "construct", "ctor_symbol": "Leaf_def", "record_id": "Leaf",
        "args": [], "param_is_ref": [], "is_trivial": true, "is_default": true,
        "zero_init": false, "is_const": false, "construction_kind": "complete",
        "ty": rec_ty("Leaf"), "value_category": "prvalue"
    });
    let bt = json!({
        "kind": "bind_temporary", "dtor_symbol": "Leaf_d", "is_const": false,
        "ty": rec_ty("Leaf"), "value_category": "prvalue", "sub": l_ctor
    });
    let wrapped = [
        json!({"kind": "paren", "ty": rec_ty("Leaf"), "value_category": "prvalue", "sub": l_ctor}),
        bt,
        cast_n("constructor_conversion", &rec_ty("Leaf"), "prvalue", false, l_ctor),
    ];
    let pack = |i, w| {
        decl(i, &rec_ty("Packed"), Some(init_list(&rec_ty("Packed"), &[i32_lit(1), w], false)))
    };
    let stmts =
        [pack(20, wrapped[0].clone()), pack(21, wrapped[1].clone()), pack(22, wrapped[2].clone())];
    let prog = lower_ok(true, &[leaf, packed], &[fn_void("bf_init", &stmts)]);
    let bs = &prog.bodies[0].blocks;
    assert!(!bs.iter().any(|b| b.stmts.iter().any(|s| matches!(s, Stmt::ZeroInit(..)))));
}

#[test]
fn trivial_copy_abi_tag_null_ptr_casts_and_member_errors() {
    let s_rec = rec("S", 4, &[fld("x", &i32_ty(), 0, None)], true);
    let t_rec = rec("T", 4, &[fld("x", &i32_ty(), 0, None)], true);
    let ref_rec = rec("RefRec", 8, &[fld("r", &ref_ty(&i32_ty(), None), 0, None)], true);
    let recs = [s_rec, t_rec, ref_rec];

    // Mismatched trivial copy constructor source/dest records.
    let bad_cp = json!({
        "kind": "construct", "ctor_symbol": "S_cp", "record_id": "S",
        "args": [vref(10, &rec_ty("T"), false, None)], "param_is_ref": [true],
        "is_trivial": true, "is_copy_or_move": true, "is_const": false,
        "construction_kind": "complete", "ty": rec_ty("S"), "value_category": "prvalue"
    });
    let f1 = fn_void("f1", &[decl(10, &rec_ty("T"), None), decl(11, &rec_ty("S"), Some(bad_cp))]);
    assert!(matches!(expect_err(true, &recs, &[f1]), LowerError::Malformed { .. }));

    // ABI tag length overflowing `usize` must not match `std::move`.
    let tag_call = json!({
        "kind": "call", "callee_symbol": "_ZNSt3__14moveB18446744073709551615abI1SEEvT_",
        "args": [vref(10, &rec_ty("S"), false, None)], "is_indirect": false,
        "is_builtin": true, "param_is_ref": [true], "returns_ref": true,
        "ty": rec_ty("S"), "value_category": "lvalue"
    });
    let f2 = fn_void("f2", &[decl(10, &rec_ty("S"), None), estmt(tag_call)]);
    assert!(matches!(expect_err(true, &recs, &[f2]), LowerError::UnsupportedConstruct { .. }));

    // `NullToPointer` over undeclared `nullptr_t` variable.
    let np_sub = vref(999, &json!({"kind": "nullptr_t"}), false, None);
    let bad_np = cast_n("null_to_pointer", &ptr_ty(&i32_ty()), "prvalue", false, np_sub);
    let f3 =
        fn_item("f3", &ptr_ty(&i32_ty()), &[], &[], &[json!({"kind": "return", "expr": bad_np})]);
    assert!(matches!(expect_err(true, &recs, &[f3]), LowerError::Malformed { .. }));

    // `PtrToBool` targeting `int` instead of `bool`.
    let bad_pb = cast_n(
        "ptr_to_bool",
        &i32_ty(),
        "prvalue",
        false,
        lr(&ptr_ty(&i32_ty()), vref(0, &ptr_ty(&i32_ty()), true, Some(0))),
    );
    let f4 = fn_p1("f4", "p", &ptr_ty(&i32_ty()), &[estmt(bad_pb)]);
    assert!(matches!(
        expect_err(true, &recs, &[f4]),
        LowerError::Malformed { detail } if detail.contains("pointer-to-bool")
    ));

    // Arrow member on mismatched pointee record type.
    let pt_base = lr(&ptr_ty(&rec_ty("T")), vref(0, &ptr_ty(&rec_ty("T")), true, Some(0)));
    let f5 = fn_p1(
        "f5",
        "pt",
        &ptr_ty(&rec_ty("T")),
        &[estmt(mem(pt_base, true, "S", 0, "x", false, &i32_ty()))],
    );
    assert!(matches!(expect_err(true, &recs, &[f5]), LowerError::Malformed { .. }));

    // Reference member marked as bit-field.
    let rr_mem =
        mem(vref(10, &rec_ty("RefRec"), false, None), false, "RefRec", 0, "r", true, &i32_ty());
    let f6 = fn_void("f6", &[decl(10, &rec_ty("RefRec"), None), estmt(rr_mem)]);
    assert!(matches!(expect_err(true, &recs, &[f6]), LowerError::Malformed { .. }));
}

#[test]
fn non_copyable_assign_place_compound_none_and_dup_decl_errors() {
    let ntc = rec("Ntc", 4, &[fld("x", &i32_ty(), 0, None)], false);
    let asg = bin(
        "assign",
        &rec_ty("Ntc"),
        "lvalue",
        vref(10, &rec_ty("Ntc"), false, None),
        vref(11, &rec_ty("Ntc"), false, None),
    );
    let m = mem(asg, false, "Ntc", 0, "x", false, &i32_ty());
    let f_ntc = fn_void(
        "f_ntc",
        &[decl(10, &rec_ty("Ntc"), None), decl(11, &rec_ty("Ntc"), None), estmt(m)],
    );
    assert!(matches!(expect_err(true, &[ntc], &[f_ntc]), LowerError::UnsupportedConstruct { .. }));

    // Duplicate `var_id` in `Decl` must reject rather than overwrite.
    let f_dup = fn_void("f_dup", &[decl(10, &i32_ty(), None), decl(10, &i32_ty(), None)]);
    assert!(matches!(
        expect_err(false, &[], &[f_dup]),
        LowerError::Malformed { detail } if detail.contains("declared twice")
    ));

    // Direct `lower_bundle` check for compound assign missing `compute_tys`.
    let ca = json!({
        "kind": "binary_op", "op": "add_assign", "ty": i32_ty(), "value_category": "prvalue",
        "lhs": vref(10, &i32_ty(), false, None), "rhs": i32_lit(1),
        "compute_lhs_ty": i32_ty(), "compute_result_ty": i32_ty()
    });
    let f_ca = fn_void("f_ca", &[decl(10, &i32_ty(), Some(i32_lit(0))), estmt(ca)]);
    let mut bundle = parse_bundle(&b_json(true, &[], &[f_ca])).expect("parse");
    let Some(RawStmt::Compound(ref mut stmts)) = bundle.functions[0].body else {
        panic!("compound")
    };
    let RawStmt::Expr(RawExpr {
        kind: RawExprKind::Binary { op: BinaryOp::CompoundAssign(_), ref mut compute_tys, .. },
        ..
    }) = stmts[1]
    else {
        panic!("expr")
    };
    *compute_tys = None;
    let err = lower_bundle(&bundle, &Options::default()).expect_err("missing compute_tys");
    assert!(matches!(err, LowerError::Malformed { .. }), "got {err:?}");
}

#[test]
fn pin_place_ptr_array_deref_and_incdec_lvalue_bitfield() {
    let arr_ty = json!({"kind": "array", "elem": ptr_ty(&i32_ty()), "len": 2});
    let d_ty = ptr_ty(&ptr_ty(&i32_ty()));
    let decay =
        cast_n("array_to_pointer_decay", &d_ty, "prvalue", false, vref(10, &arr_ty, false, None));
    let sub = json!({
        "kind": "array_subscript", "ty": ptr_ty(&i32_ty()), "value_category": "lvalue",
        "base": decay, "idx": i32_lit(0)
    });
    let asg_arr = bin(
        "assign",
        &i32_ty(),
        "lvalue",
        un("deref", &i32_ty(), "lvalue", lr(&ptr_ty(&i32_ty()), sub)),
        i32_lit(42),
    );
    let addr_arr = un("addr_of", &ptr_ty(&i32_ty()), "prvalue", asg_arr);
    lower_ok(true, &[], &[fn_void("f_pin", &[decl(10, &arr_ty, None), estmt(addr_arr)])]);

    // Prefix `++` lvalue on 4-bit `i64` bit-field promotes via `I32`.
    let bf_rec = rec("BfRec", 8, &[fld("bf", &i64_ty(), 0, Some(4))], true);
    let bfm =
        mem(vref(10, &rec_ty("BfRec"), false, None), false, "BfRec", 0, "bf", true, &i64_ty());
    let inc_r = lr(&i64_ty(), un("pre_inc", &i64_ty(), "lvalue", bfm));
    let f_bf = fn_void("f_bf", &[decl(10, &rec_ty("BfRec"), None), estmt(inc_r)]);
    let prog = lower_ok(true, &[bf_rec], &[f_bf]);
    let has_i32_add = prog.bodies[0].blocks.iter().flat_map(|b| &b.stmts).any(|s| match s {
        Stmt::Assign(_, _, Expr::IntCast(_, _, _, _, _, r)) => {
            matches!(**r, Expr::Binary(BinOp::Add, Ty::I32, ..))
        }
        _ => false,
    });
    assert!(has_i32_add, "expected i32 promotion on 4-bit bit-field ++");
}
