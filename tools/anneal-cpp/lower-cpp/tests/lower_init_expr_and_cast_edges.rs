// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for initializer lists, `static const` hoisting, reference
//! binding, constructor initializers, casts, and branch lowering.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{BinOp, Expr, LocalDecl, Place, Program, Proj, Stmt, Terminator, Ty},
    lower_bundle_json, lower_bundle_json_to_lean, EmitOptions, LowerError, Options,
};
use serde_json::{json, Value};

const UNSUPPORTED: &str = "UnsupportedConstruct";
const MALFORMED: &str = "Malformed";

#[derive(Clone, Copy)]
struct DeclFlags {
    is_const: bool,
    is_ref: bool,
    is_static_const: bool,
}
impl DeclFlags {
    const PLAIN: Self = Self { is_const: false, is_ref: false, is_static_const: false };
    const REF: Self = Self { is_const: false, is_ref: true, is_static_const: false };
    const STATIC_MUT: Self = Self { is_const: false, is_ref: false, is_static_const: true };
    const STATIC_CONST: Self = Self { is_const: true, is_ref: false, is_static_const: true };
    const STATIC_REF: Self = Self { is_const: true, is_ref: true, is_static_const: true };
}

fn cpp_ty(kind: &str) -> Value {
    match kind {
        "i32" => json!({ "kind": "int", "bits": 32, "signed": true }),
        "i64" => json!({ "kind": "int", "bits": 64, "signed": true }),
        "i8" => json!({ "kind": "int", "bits": 8, "signed": true }),
        "bool" | "void" | "nullptr_t" => json!({ "kind": kind }),
        id => json!({ "kind": "record", "id": id }),
    }
}
fn ptr_ty(pointee: Value, is_const: bool) -> Value {
    json!({
        "kind": "ptr", "pointee": pointee, "is_const": is_const,
        "is_restrict": false, "may_alias": false
    })
}
fn ref_ty(pointee: Value, is_const: bool) -> Value {
    json!({ "kind": "ref", "pointee": pointee, "is_const": is_const, "is_rvalue": false })
}
fn arr_ty(elem: Value, len: u64) -> Value {
    json!({ "kind": "array", "elem": elem, "len": len })
}
fn int_lit(val: i64) -> Value {
    json!({
        "kind": "int_lit", "ty": cpp_ty("i32"), "value_category": "prvalue",
        "value_str": val.to_string(), "bits": 32, "signed": true
    })
}
fn bool_lit(val: bool) -> Value {
    json!({ "kind": "bool_lit", "ty": cpp_ty("bool"), "value_category": "prvalue", "value": val })
}
fn nullptr_lit() -> Value {
    json!({ "kind": "nullptr_lit", "ty": cpp_ty("nullptr_t"), "value_category": "prvalue" })
}
fn implicit_init(ty: Value) -> Value {
    json!({ "kind": "implicit_value_init", "ty": ty, "value_category": "prvalue" })
}
fn local_ref(id: u32, ty: Value) -> Value {
    json!({
        "kind": "var_ref", "ty": ty, "value_category": "lvalue", "var_id": id, "is_param": false
    })
}
fn member_expr(rec_id: &str, name: &str, is_bitfield: bool) -> Value {
    json!({
        "kind": "member", "ty": cpp_ty("i32"), "value_category": "lvalue",
        "base": local_ref(10, cpp_ty(rec_id)), "is_arrow": false,
        "field_name": name, "record_id": rec_id, "field_idx": 0, "is_bitfield": is_bitfield
    })
}
fn with_field(mut node: Value, key: &str, val: Value) -> Value {
    node[key] = val;
    node
}
fn cast_expr(kind: &str, ty: Value, sub: Value) -> Value {
    json!({ "kind": "cast", "ty": ty, "value_category": "prvalue", "cast_kind": kind, "sub": sub })
}
fn init_list(ty: Value, inits: Vec<Value>) -> Value {
    json!({
        "kind": "init_list", "ty": ty, "value_category": "prvalue",
        "is_const": false, "is_transparent": false, "inits": inits, "array_filler": Value::Null
    })
}
fn bin_expr(op: &str, ty: Value, lhs: Value, rhs: Value) -> Value {
    json!({
        "kind": "binary_op", "ty": ty, "value_category": "prvalue",
        "op": op, "lhs": lhs, "rhs": rhs
    })
}
fn una_expr(op: &str, ty: Value, sub: Value) -> Value {
    json!({ "kind": "unary_op", "ty": ty, "value_category": "prvalue", "op": op, "sub": sub })
}
fn decl_stmt(id: u32, name: &str, ty: Value, init: Option<Value>, fl: DeclFlags) -> Value {
    json!({
        "kind": "decl_stmt", "var_id": id, "name": name, "ty": ty, "init": init,
        "is_const": fl.is_const, "is_ref": fl.is_ref, "is_static_const": fl.is_static_const
    })
}
fn var_decl(id: u32, ty: Value, init: Value) -> Value {
    decl_stmt(id, "v", ty, Some(init), DeclFlags::PLAIN)
}
fn field_decl(name: &str, off: u64, bw: Option<u64>, ty: Value) -> Value {
    json!({ "name": name, "offset_bits": off, "bit_width": bw, "ty": ty, "is_const": false })
}
fn record_def(id: &str, sz: u64, al: u64, fields: Vec<Value>) -> Value {
    json!({ "id": id, "is_union": false, "size_bytes": sz, "align_bytes": al, "fields": fields })
}
fn bundle_json(recs: &[Value], funcs: Vec<Value>) -> String {
    json!({
        "schema_version": 1, "tu_main_file": "t.cc", "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": true, "lang_standard": "c++20", "pointer_width_bits": 64,
            "char_is_signed": true, "strict_aliasing": true, "signed_overflow": "iso_ub",
            "exceptions_enabled": false, "fast_math": false, "little_endian": true
        },
        "records": recs, "functions": funcs
    })
    .to_string()
}
fn fn_def(sym: &str, params: Vec<Value>, ret: Value, stmts: Vec<Value>) -> Value {
    let (rp, dp) = if params.is_empty() {
        (json!({ "kind": "direct_int", "bits": 32 }), vec![])
    } else {
        (json!({ "kind": "ignore" }), vec![json!({ "kind": "direct_ptr" }); params.len()])
    };
    let w = json!({ "cc": "c", "return_passing": rp, "param_passing": dp });
    json!({
        "symbol": sym, "unmangled_name": sym, "is_definition": true, "return_ty": ret,
        "params": params, "abi_witness": w, "body_stmt": { "kind": "compound", "stmts": stmts }
    })
}
fn run_fn(recs: &[Value], stmts: Vec<Value>) -> Result<Program, LowerError> {
    let f = fn_def("f", vec![], cpp_ty("i32"), stmts);
    lower_bundle_json(&bundle_json(recs, vec![f]), &Options::default())
}
fn lower_ok(recs: &[Value], stmts: Vec<Value>) -> Program {
    run_fn(recs, stmts).expect("lower ok")
}
fn assert_err(res: Result<Program, LowerError>, kind: &str, msg: &str) {
    let err = res.expect_err("expected failure");
    assert_eq!(err.kind_name(), kind, "{err}");
    assert!(err.to_string().contains(msg), "missing `{msg}` in `{err}`");
}
fn lower_err(recs: &[Value], stmts: Vec<Value>, kind: &str, msg: &str) {
    assert_err(run_fn(recs, stmts), kind, msg);
}
fn has_assign(stmts: &[Stmt], pred: impl Fn(&Place, &Expr) -> bool) -> bool {
    stmts.iter().any(|s| matches!(s, Stmt::Assign(pl, _, e) if pred(pl, e)))
}

#[test]
fn init_list_and_array_init_edges() {
    let i32t = || cpp_ty("i32");
    let ret0 = json!({ "kind": "return", "expr": int_lit(0) });
    let tr = with_field(init_list(i32t(), vec![int_lit(9)]), "is_transparent", json!(true));
    let p = lower_ok(&[], vec![var_decl(10, i32t(), tr), ret0.clone()]);
    assert!(has_assign(&p.bodies[0].blocks[0].stmts, |_, e| matches!(e, Expr::ConstInt(.., 9))));

    // Unnamed bit-field padding skipped; mismatch/union/filler/self-ref errors.
    let fd = |n, o, b| field_decl(n, o, b, i32t());
    let bf =
        record_def("PBf", 8, 4, vec![fd("a", 0, None), fd("", 32, Some(16)), fd("b", 48, Some(8))]);
    let pbf_2 = || init_list(cpp_ty("PBf"), vec![int_lit(1), int_lit(2)]);
    let pb_d = var_decl(10, cpp_ty("PBf"), pbf_2());
    let pb = lower_ok(std::slice::from_ref(&bf), vec![pb_d, ret0.clone()]);
    let pb_s = &pb.bodies[0].blocks[0].stmts;
    assert!(has_assign(pb_s, |pl, _| {
        matches!(pl.projs.last(), Some(Proj::Bitfield(r, 2, 48, 8, _)) if r == "PBf")
    }));
    assert!(!has_assign(pb_s, |pl, _| {
        matches!(pl.projs.last(), Some(Proj::Field(_, 1, _) | Proj::Bitfield(_, 1, ..)))
    }));

    let c_il = |t, v| init_list(cpp_ty(t), v);
    let uf = with_field(pbf_2(), "union_field_idx", json!(0));
    let rf = with_field(pbf_2(), "array_filler", implicit_init(i32t()));
    let u_rec = with_field(record_def("U", 4, 4, vec![fd("a", 0, None)]), "is_union", json!(true));
    let pf = vec![fd("a", 0, None), fd("b", 48, Some(8))];
    let df = vec![fd("a", 0, Some(16)), fd("b", 16, Some(16))];
    let recs = [bf, u_rec, record_def("Pad", 8, 4, pf), record_def("DBf", 4, 4, df)];
    let l2r = |r, f, b| cast_expr("lvalue_to_rvalue", i32t(), member_expr(r, f, b));
    let chk = |t, i, k, m| lower_err(&recs, vec![var_decl(10, cpp_ty(t), i)], k, m);
    let l2r_i = |r, f, b| c_il(r, vec![l2r(r, f, b), implicit_init(i32t())]);
    chk("PBf", c_il("PBf", vec![int_lit(1)]), MALFORMED, "elements for");
    chk("U", c_il("U", vec![int_lit(1)]), UNSUPPORTED, "initializer list for union");
    chk("PBf", uf, UNSUPPORTED, "union or array filler");
    chk("PBf", rf, UNSUPPORTED, "union or array filler");
    chk("Pad", l2r_i("Pad", "a", false), UNSUPPORTED, "padded record");
    chk("DBf", l2r_i("DBf", "a", true), UNSUPPORTED, "bit-field record");

    // Dense ZeroInit skips non-ref ImplicitValueInit while binding ref field.
    let dr_f = vec![
        field_decl("x", 0, None, cpp_ty("i64")),
        field_decl("r", 64, None, ref_ty(i32t(), false)),
    ];
    let dr_i = c_il("DR", vec![implicit_init(cpp_ty("i64")), local_ref(9, i32t())]);
    let dr_s =
        vec![var_decl(9, i32t(), int_lit(1)), var_decl(10, cpp_ty("DR"), dr_i), ret0.clone()];
    let p_dr = lower_ok(&[record_def("DR", 16, 8, dr_f)], dr_s);
    let stmts = &p_dr.bodies[0].blocks[0].stmts;
    assert!(stmts.iter().any(|s| matches!(s, Stmt::ZeroInit(_, Ty::Record(r)) if r == "DR")));
    assert!(!has_assign(stmts, |p, _| matches!(p.projs[..], [Proj::Field(_, 0, _)])));
    assert!(has_assign(stmts, |p, _| matches!(p.projs[..], [Proj::Field(_, 1, _)])));

    // Array short filler, non-implicit filler, missing filler, overlong error.
    let a3 = arr_ty(i32t(), 3);
    let a3_ok =
        with_field(init_list(a3.clone(), vec![int_lit(4)]), "array_filler", implicit_init(i32t()));
    let pa = lower_ok(&[], vec![var_decl(10, a3.clone(), a3_ok), ret0]);
    let pa_s = &pa.bodies[0].blocks[0].stmts;
    assert!(pa_s.iter().any(|s| matches!(s, Stmt::ZeroInit(_, Ty::Array(..)))));
    let a3_bad = with_field(init_list(a3.clone(), vec![int_lit(1)]), "array_filler", int_lit(2));
    let a2 = arr_ty(i32t(), 2);
    let achk = |t, i, k, m| lower_err(&[], vec![var_decl(10, t, i)], k, m);
    achk(a3.clone(), a3_bad, UNSUPPORTED, "value-initialization");
    achk(a3.clone(), init_list(a3, vec![int_lit(1)]), MALFORMED, "without a filler");
    let a2_over = init_list(a2.clone(), vec![int_lit(1), int_lit(2), int_lit(3)]);
    achk(a2, a2_over, MALFORMED, "for an array");
}

#[test]
fn static_const_hoisting_and_constant_init_edges() {
    let (i32t, bt) = (|| cpp_ty("i32"), || cpp_ty("bool"));
    let sz = json!({
        "kind": "sizeof_or_alignof", "ty": i32t(), "value_category": "prvalue", "value_bytes": 4
    });
    let neg_not = una_expr("minus", i32t(), una_expr("bit_not", i32t(), int_lit(1)));
    let b2i = cast_expr("bool_to_int", i32t(), cast_expr("int_to_bool", bt(), int_lit(2)));
    let cond_e = json!({
        "kind": "conditional", "ty": i32t(), "value_category": "prvalue",
        "cond": una_expr("log_not", bt(), bool_lit(false)),
        "then_expr": bin_expr("add", i32t(), sz, neg_not), "else_expr": b2i
    });
    let nested_v = init_list(arr_ty(i32t(), 2), vec![una_expr("plus", i32t(), int_lit(3))]);
    let nested = with_field(nested_v, "array_filler", implicit_init(i32t()));
    let p_null = cast_expr("null_to_pointer", ptr_ty(i32t(), false), nullptr_lit());
    let sd = |id, nm, t, i| decl_stmt(id, nm, t, Some(i), DeclFlags::STATIC_CONST);
    let sdi = |id, nm, i| sd(id, nm, i32t(), i);
    let dw_i = cast_expr("noop", i32t(), cast_expr("integral_cast", i32t(), int_lit(6)));
    let dw_b = json!({ "kind": "compound", "stmts": [sdi(6, "s_dw", dw_i), { "kind": "break" }] });
    let sw_b = json!({ "kind": "compound", "stmts": [
        { "kind": "case", "value_str": "0", "sub": sdi(7, "s_case", int_lit(7)) },
        { "kind": "default", "sub": sdi(8, "s_def", int_lit(8)) }
    ] });
    let (if_t, if_e) = (sdi(1, "s_if", cond_e), sd(2, "s_else", ptr_ty(i32t(), false), p_null));
    let (fi, fb) = (sdi(3, "s_for_i", int_lit(5)), sd(4, "s_for_b", arr_ty(i32t(), 2), nested));
    let (bf, wb) = (bool_lit(false), sdi(5, "sw", implicit_init(i32t())));
    let stmts = vec![
        json!({ "kind": "if", "cond": bool_lit(true), "then_branch": if_t, "else_branch": if_e }),
        json!({ "kind": "for", "init": fi, "cond": bf, "inc": Value::Null, "body": fb }),
        json!({ "kind": "while", "cond": bf, "body": wb }),
        json!({ "kind": "do_while", "cond": bf, "body": dw_b }),
        json!({ "kind": "switch", "cond": int_lit(0), "body": sw_b }),
        json!({ "kind": "label", "label": "lbl", "sub": sdi(9, "s_lbl", int_lit(9)) }),
        json!({ "kind": "return", "expr": int_lit(0) }),
    ];
    let text = bundle_json(&[], vec![fn_def("f", vec![], i32t(), stmts)]);
    let prog = lower_bundle_json(&text, &Options::default()).expect("hoist all");
    let exps = ["s_if", "s_else", "s_for_i", "s_for_b", "sw", "s_dw", "s_case", "s_def", "s_lbl"];
    assert!(exps.iter().all(|e| prog.bodies[0].locals.iter().any(|l| l.debug_name == *e)));
    let lean = lower_bundle_json_to_lean(&text, &EmitOptions::default()).expect("lean");
    assert!(lean.contains("namespace CapturedCpp"));

    let call_e = json!({
        "kind": "call", "ty": i32t(), "value_category": "prvalue",
        "callee_symbol": "f", "args": [], "is_indirect": false
    });
    let ca_e = json!({
        "kind": "binary_op", "ty": i32t(), "value_category": "lvalue", "op": "add_assign",
        "lhs": int_lit(0), "rhs": int_lit(1), "compute_lhs_ty": i32t(), "compute_result_ty": i32t()
    });
    let cchk = |i| lower_err(&[], vec![sdi(21, "sc", i)], UNSUPPORTED, "constant initializer");
    cchk(bin_expr("assign", i32t(), int_lit(0), int_lit(1)));
    cchk(bin_expr("comma", i32t(), int_lit(1), int_lit(2)));
    cchk(ca_e);
    cchk(call_e);
    cchk(cast_expr("lvalue_to_rvalue", i32t(), local_ref(20, i32t())));
    let sc_err =
        |fl, t, k, m| lower_err(&[], vec![decl_stmt(1, "s", t, Some(int_lit(1)), fl)], k, m);
    sc_err(DeclFlags::STATIC_MUT, i32t(), MALFORMED, "without is_const");
    sc_err(DeclFlags::STATIC_REF, ref_ty(i32t(), true), UNSUPPORTED, "static local ref");
    lower_err(&[], vec![sd(1, "v", cpp_ty("void"), int_lit(1))], MALFORMED, "of void type");
}

#[test]
fn bind_ref_and_ctor_init_edges() {
    let i32t = || cpp_ty("i32");
    let drv_f = vec![
        field_decl("bf", 32, Some(8), i32t()),
        field_decl("r", 64, None, ref_ty(i32t(), false)),
    ];
    let drv = with_field(record_def("Drv", 16, 8, drv_f), "base_ids", json!(["Base"]));
    let recs = [
        record_def("Base", 4, 4, vec![field_decl("x", 0, None, i32t())]),
        drv,
        record_def("Bf", 4, 4, vec![field_decl("b", 0, Some(8), i32t())]),
    ];
    let s_bf = var_decl(10, cpp_ty("Bf"), init_list(cpp_ty("Bf"), vec![int_lit(1)]));
    let ref_d = |e| decl_stmt(11, "r", ref_ty(i32t(), false), Some(e), DeclFlags::REF);
    lower_err(&recs, vec![s_bf, ref_d(member_expr("Bf", "b", true))], MALFORMED, "to a bit-field");
    let bt_d = var_decl(10, cpp_ty("bool"), bool_lit(true));
    lower_err(&recs, vec![bt_d, ref_d(local_ref(10, cpp_ty("bool")))], MALFORMED, "bound to Bool");

    let dt = ptr_ty(cpp_ty("Drv"), false);
    let this_p = json!({ "name": "this", "ty": dt, "is_const": false, "is_this": true });
    let arg_p = json!({ "name": "arg", "ty": ref_ty(i32t(), false), "is_const": false });
    let mut ctor =
        fn_def("DrvCtor", vec![this_p, arg_p], cpp_ty("void"), vec![json!({ "kind": "return" })]);
    let p_arg = json!({
        "kind": "var_ref", "ty": i32t(), "value_category": "lvalue", "var_id": 2,
        "is_param": true, "param_idx": 1, "is_ref_binding": true
    });
    let bi = init_list(cpp_ty("Base"), vec![int_lit(3)]);
    ctor["method_kind"] = json!("ctor");
    ctor["ctor_inits"] = json!([
        { "kind": "base", "record_id": "Base", "offset_bytes": 0, "init": bi },
        { "kind": "field", "record_id": "Drv", "field_idx": 0, "init": int_lit(5) },
        { "kind": "field", "record_id": "Drv", "field_idx": 1, "init": p_arg }
    ]);
    let run_c = |f: Value| lower_bundle_json(&bundle_json(&recs, vec![f]), &Options::default());
    let prog = run_c(ctor.clone()).expect("ctor");
    let cs = &prog.bodies[0].blocks[0].stmts;
    let bp = cs
        .iter()
        .find_map(|s| match s {
            Stmt::Assign(p, _, Expr::PtrCast(Ty::Ptr(t, ..), _)) => {
                (**t == Ty::Record("Base".into())).then_some(p.base)
            }
            _ => None,
        })
        .expect("base PtrCast");
    assert!(has_assign(cs, |pl, e| {
        pl.base == bp
            && matches!(e, Expr::ConstInt(.., 3))
            && matches!(&pl.projs[..], [Proj::Deref, Proj::Field(r, 0, _)] if r == "Base")
    }));
    assert!(has_assign(cs, |pl, e| {
        matches!(e, Expr::ConstInt(.., 5))
            && matches!(&pl.projs[..], [Proj::Deref, Proj::Bitfield(r, 0, 32, 8, _)] if r == "Drv")
    }));
    assert!(has_assign(cs, |pl, e| {
        matches!(e, Expr::AddrOf(..))
            && matches!(&pl.projs[..], [Proj::Deref, Proj::Field(r, 1, _)] if r == "Drv")
    }));
    ctor["ctor_inits"][0]["offset_bytes"] = json!(8);
    assert_err(run_c(ctor.clone()), UNSUPPORTED, "base `Base` at a non-zero offset");
    ctor["ctor_inits"] = json!([{ "kind": "mystery", "desc": "delegate" }]);
    assert_err(run_c(ctor), UNSUPPORTED, "constructor initializer: delegate");
}

#[test]
fn casts_cond_bool_and_short_circuit_branch_edges() {
    let (i32t, bt, base_t) = (|| cpp_ty("i32"), || cpp_ty("bool"), || cpp_ty("Base"));
    let ret = |e: Value| json!({ "kind": "return", "expr": e });
    let recs = [record_def("Base", 4, 4, vec![field_decl("x", 0, None, i32t())])];

    let arr2 = || arr_ty(i32t(), 2);
    let arr_d = decl_stmt(10, "arr", arr2(), None, DeclFlags::PLAIN);
    let dec = |id, pt| cast_expr("array_to_pointer_decay", ptr_ty(pt, true), local_ref(id, arr2()));
    let d2b = |off: u64, t, s| {
        with_field(cast_expr("derived_to_base", t, s), "base_offset_bytes", json!(off))
    };
    let p2b = |s| cast_expr("ptr_to_bool", bt(), s);
    let rchk = |e, k, m| lower_err(&recs, vec![ret(e)], k, m);
    rchk(cast_expr("null_to_pointer", i32t(), nullptr_lit()), MALFORMED, "non-pointer type");
    lower_err(&recs, vec![arr_d, ret(p2b(dec(10, cpp_ty("i8"))))], MALFORMED, "array decay of");
    rchk(p2b(int_lit(1)), MALFORMED, "pointer-to-bool cast on non-pointer");
    rchk(cast_expr("to_void", i32t(), int_lit(1)), MALFORMED, "cast to void");
    let d2b_off = d2b(4, ptr_ty(base_t(), false), nullptr_lit());
    rchk(d2b_off, UNSUPPORTED, "base subobject at a non-zero offset");
    rchk(d2b(0, i32t(), int_lit(1)), MALFORMED, "derived-to-base prvalue cast of a non-pointer");
    let uconv = cast_expr("user_defined_conversion", i32t(), bool_lit(true));
    rchk(uconv, MALFORMED, "conversion: operand type");

    // Const lifetime-extended record temporary and const array decay.
    let mat = json!({
        "kind": "materialize_temporary", "ty": base_t(), "value_category": "lvalue",
        "is_const": true, "lifetime_extended": true,
        "sub": cast_expr("constructor_conversion", base_t(), init_list(base_t(), vec![int_lit(4)]))
    });
    let (rf, pf) = (DeclFlags::REF, DeclFlags::PLAIN);
    let pc_stmts = vec![
        decl_stmt(10, "r", ref_ty(base_t(), true), Some(mat), rf),
        decl_stmt(11, "arr", arr2(), None, pf),
        decl_stmt(12, "p", ptr_ty(i32t(), true), Some(dec(11, i32t())), pf),
        ret(int_lit(0)),
    ];
    let pc = lower_ok(&recs, pc_stmts);
    let (locals, pc_s) = (&pc.bodies[0].locals, &pc.bodies[0].blocks[0].stmts);
    let is_cb = |l: &LocalDecl| l.is_const && l.ty == Ty::Record("Base".into());
    let tmp_idx = locals.iter().position(is_cb).expect("const temp");
    let r_idx = locals.iter().position(|l| l.debug_name == "r").expect("r local");
    let is_cptr = |t: &Ty| matches!(t, Ty::Ptr(_, true, ..));
    assert!(has_assign(pc_s, |pl, e| {
        pl.base == r_idx && matches!(e, Expr::AddrOf(t, _) if t.base == tmp_idx)
    }));
    assert!(has_assign(pc_s, |_, e| match e {
        Expr::PtrCast(t, x) => is_cptr(t) && matches!(&**x, Expr::AddrOf(_, p) if is_cptr(p)),
        _ => false,
    }));

    // cond_bool (direct cmp, ptr -> Ne NullPtr, record err) + LogNot/And/Or.
    let if_c = cast_expr("lvalue_to_rvalue", base_t(), local_ref(10, base_t()));
    let if_rec = json!({ "kind": "if", "cond": if_c, "then_branch": { "kind": "null_stmt" } });
    let bv = var_decl(10, base_t(), init_list(base_t(), vec![int_lit(1)]));
    lower_err(&recs, vec![bv, if_rec], UNSUPPORTED, "condition of type");

    let pt32 = ptr_ty(i32t(), false);
    let pc_e = cast_expr("lvalue_to_rvalue", pt32.clone(), local_ref(10, pt32.clone()));
    let or_e = bin_expr("log_or", bt(), pc_e, bin_expr("lt", i32t(), int_lit(1), int_lit(2)));
    let logic = una_expr("log_not", bt(), bin_expr("log_and", bt(), or_e, bool_lit(true)));
    let if_log = json!({
        "kind": "if", "cond": logic, "then_branch": ret(int_lit(1)), "else_branch": ret(int_lit(2))
    });
    let p_init = cast_expr("null_to_pointer", pt32.clone(), nullptr_lit());
    let pb = lower_ok(&recs, vec![var_decl(10, pt32, p_init), if_log]);
    let bs = &pb.bodies[0].blocks;
    assert!(bs.iter().any(|b| matches!(
        &b.term,
        Terminator::Branch(Expr::Binary(BinOp::Ne, Ty::Bool, _, r), _, _)
            if matches!(&**r, Expr::NullPtr(_))
    )));
    let (lt_t, lt_f) = bs
        .iter()
        .find_map(|b| match &b.term {
            Terminator::Branch(Expr::Binary(BinOp::Lt, Ty::Bool, ..), t, f) => Some((*t, *f)),
            _ => None,
        })
        .expect("lt");
    let has_i = |b: usize, n| {
        has_assign(&bs[b].stmts, |_, e| matches!(e, Expr::ConstInt(.., v) if *v == n))
    };
    assert!(matches!(&bs[lt_t].term, Terminator::Branch(Expr::ConstBool(true), e, t)
        if *e != *t && *t == lt_f && has_i(*e, 2) && has_i(*t, 1)));
}
