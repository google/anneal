// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-lower-cpp` policy checks, `lower_ty`, ABI
//! matching, SSENF memory conflicts, bundle errors, and `Program::lean`.

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, HashSet};

use anneal_lower_cpp::{
    ir::{
        AbiAlignTable, Block, Body, EmitMeta, FieldDecl, LangPolicy, LocalDecl, Program, RecordDef,
        Signature, SignedOverflowMode, Stmt, Terminator, Ty,
    },
    lower::{check_abi, check_policy, lower_bundle, lower_ty, Options},
    lower_bundle_json_to_lean,
    raw::{
        ArithOp, BinaryOp, CastKind, MethodKind, RawAbiWitness, RawBundle, RawExpr, RawExprKind,
        RawField, RawFunction, RawLangPolicy, RawParam, RawPassing, RawRecord, RawStmt, RawType,
        UnaryOp,
    },
    ssenf::Ssenf,
    EmitOptions, LowerError,
};

fn base_policy(cxx: bool) -> RawLangPolicy {
    RawLangPolicy {
        is_cplusplus: cxx,
        lang_standard: if cxx { "c++20" } else { "c11" }.into(),
        pointer_width_bits: 64,
        char_is_signed: true,
        strict_aliasing: true,
        signed_overflow: "iso_ub".into(),
        exceptions_enabled: false,
        fast_math: false,
        little_endian: true,
    }
}

fn int_ty(bits: u64, signed: bool) -> RawType {
    RawType::Int { bits, signed, is_char_like: false }
}

fn ptr_ty(pointee: RawType, is_restrict: bool) -> RawType {
    RawType::Ptr { pointee: Box::new(pointee), is_const: false, is_restrict, may_alias: false }
}

fn raw_expr(ty: RawType, is_lvalue: bool, kind: RawExprKind) -> RawExpr {
    RawExpr { ty, is_lvalue, is_const: false, kind }
}

fn raw_var(id: u32, ty: RawType) -> RawExpr {
    let kind =
        RawExprKind::VarRef { var_id: id, is_param: false, param_idx: None, is_ref_binding: false };
    raw_expr(ty, true, kind)
}

fn raw_bin(
    op: BinaryOp,
    lhs: RawExpr,
    rhs: RawExpr,
    ct: Option<(RawType, RawType)>,
    ty: RawType,
) -> RawExpr {
    let lv = op != BinaryOp::Sub;
    let kind = RawExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), compute_tys: ct };
    raw_expr(ty, lv, kind)
}

fn lit1(ty: RawType) -> RawExpr {
    raw_expr(ty, false, RawExprKind::IntLit { value: 1 })
}

fn raw_rec(id: &str, has_mutable: bool, is_polymorphic: bool, fields: Vec<RawField>) -> RawRecord {
    RawRecord {
        id: id.into(),
        is_union: false,
        size_bytes: 8,
        align_bytes: 4,
        fields,
        base_ids: vec![],
        is_polymorphic,
        dtor_symbol: None,
        is_trivially_copyable: !is_polymorphic,
        has_mutable,
        has_address_dependent_ctor: false,
    }
}

fn raw_fn(sym: &str, ret: RawType, ret_p: RawPassing, body: Option<RawStmt>) -> RawFunction {
    RawFunction {
        symbol: sym.into(),
        unmangled_name: sym.into(),
        is_definition: body.is_some(),
        is_variadic: false,
        return_ty: ret,
        params: vec![],
        abi_witness: RawAbiWitness { cc: "c".into(), return_passing: ret_p, param_passing: vec![] },
        body,
        is_extern_c: true,
        method_kind: MethodKind::Free,
        is_virtual: false,
        is_trivial: false,
        ctor_inits: vec![],
        subobject_dtors: vec![],
        presumed_file: None,
        qualified_name: None,
        template_args: None,
    }
}

fn mk_bundle(cxx: bool, records: Vec<RawRecord>, functions: Vec<RawFunction>) -> RawBundle {
    RawBundle {
        tu_main_file: "unit.cpp".into(),
        target_triple: "x86_64-unknown-linux-gnu".into(),
        lang_policy: base_policy(cxx),
        records,
        functions,
        jni_native_methods: vec![],
    }
}

fn assert_err<T: core::fmt::Debug>(label: &str, res: Result<T, LowerError>, k: &str, needle: &str) {
    let err = res.expect_err(label);
    assert_eq!(err.kind_name(), k, "{label}: wrong variant {err:?}");
    assert!(err.to_string().contains(needle), "{label}: missing {needle:?} in {err}");
}

#[test]
fn policy_ty_and_namespace_edges() {
    for triple in [
        "x86_64-unknown-linux-gnu",
        "aarch64-unknown-linux-gnu",
        "arm64-apple-darwin",
        "riscv64-unknown-linux-gnu",
        "loongarch64-unknown-linux-gnu",
    ] {
        let mut pol = base_policy(true);
        pol.lang_standard = "gnu++17".into();
        pol.signed_overflow = "wrapv".into();
        let ok = check_policy(&pol, triple).expect(triple);
        assert_eq!(ok.signed_overflow, SignedOverflowMode::Wrapv);
        assert_eq!(ok.int_aligns, AbiAlignTable::LP64_NATURAL);
    }

    let chk_pol =
        |label: &str, cxx: bool, triple: &str, needle: &str, edit: fn(&mut RawLangPolicy)| {
            let mut pol = base_policy(cxx);
            edit(&mut pol);
            assert_err(label, check_policy(&pol, triple), "UnsupportedLangPolicy", needle);
        };
    let x86 = "x86_64-pc-linux-gnu";
    chk_pol("c99", false, x86, "C dialect", |p| p.lang_standard = "c99".into());
    chk_pol("cpp14", true, x86, "C++ dialect", |p| p.lang_standard = "c++14".into());
    chk_pol("pw32", false, x86, "pointer width 32", |p| p.pointer_width_bits = 32);
    chk_pol("ovf", false, x86, "signed overflow", |p| p.signed_overflow = "trap".into());
    chk_pol("s390x", false, "s390x-unknown-linux-gnu", "unattested ABI integer alignments", |_| {});

    let mut used = BTreeSet::new();
    let void_ptr = Ty::Ptr(Box::new(Ty::Void), false, false, false);
    assert_eq!(lower_ty(&RawType::NullPtrT, &mut used).unwrap(), void_ptr);
    assert!(used.is_empty());
    let r_ptr = ptr_ty(int_ty(32, true), true);
    assert_err("i24", lower_ty(&int_ty(24, true), &mut used), "UnsupportedConstruct", "24-bit");
    assert_err("restrict", lower_ty(&r_ptr, &mut used), "UnsupportedConstruct", "`restrict`");
    let bad_ty = RawType::Unsupported { desc: "float".into() };
    assert_err("float", lower_ty(&bad_ty, &mut used), "UnsupportedConstruct", "type `float`");

    let min_json = r#"{"schema_version":1,"tu_main_file":"a.c",
        "target_triple":"x86_64-unknown-linux-gnu","lang_policy":{"is_cplusplus":false,
        "lang_standard":"c11","pointer_width_bits":64,"char_is_signed":true,"strict_aliasing":true,
        "signed_overflow":"iso_ub","exceptions_enabled":false,"fast_math":false,
        "little_endian":true},"records":[],"functions":[{"symbol":"f","unmangled_name":"f",
        "is_definition":true,"is_variadic":false,"return_ty":{"kind":"void"},"params":[],
        "abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},"param_passing":[]},
        "body_stmt":{"kind":"return","expr":null}}]}"#;
    let ok_opts = EmitOptions { namespace: "A_1.B_2".into(), ..EmitOptions::default() };
    assert!(lower_bundle_json_to_lean(min_json, &ok_opts).unwrap().contains("namespace A_1.B_2"));
    assert_err("json", lower_bundle_json_to_lean("{", &ok_opts), "Json", "EOF");
    assert_err("schema", lower_bundle_json_to_lean("{}", &ok_opts), "Schema", "schema_version");
    for bad_ns in ["", "A..B", "1bad", "Good.a-b"] {
        let opts = EmitOptions { namespace: bad_ns.into(), ..EmitOptions::default() };
        assert_err(bad_ns, lower_bundle_json_to_lean(min_json, &opts), "Malformed", "Lean");
    }
}

#[test]
fn abi_signature_convert_and_offset_edges() {
    let i32_t = int_ty(32, true);
    let mut f = raw_fn("g", i32_t.clone(), RawPassing::DirectInt { bits: 32 }, None);
    let empty = HashSet::new();
    let rec_p = [Ty::Record("S".into())];
    let abi_err = |lbl, f: &RawFunction, ps: &[Ty], cxx, k, msg| {
        assert_err(lbl, check_abi(f, ps, &Ty::I32, cxx, &empty), k, msg);
    };
    f.abi_witness.cc = "stdcall".into();
    abi_err("cc", &f, &[], false, "AbiMismatch", "calling conv");
    f.abi_witness.cc = "c".into();
    abi_err("crec", &f, &rec_p, false, "UnsupportedConstruct", "by-value aggregate");
    abi_err("plen", &f, &[Ty::I32], false, "AbiMismatch", "1 parameters but 0 ABI");
    f.abi_witness.return_passing = RawPassing::Ignore;
    abi_err("ret_ign", &f, &[], false, "AbiMismatch", "return type");

    // Bool ExtendInt/DirectInt(1) vs (8), and C++ record return/param bypass.
    f.abi_witness.param_passing = vec![RawPassing::ExtendInt { bits: 1 }];
    f.abi_witness.return_passing = RawPassing::DirectInt { bits: 1 };
    check_abi(&f, &[Ty::Bool], &Ty::Bool, false, &empty).expect("bool passing");
    f.abi_witness.return_passing = RawPassing::DirectInt { bits: 8 };
    let r_b8 = check_abi(&f, &[Ty::Bool], &Ty::Bool, false, &empty);
    assert_err("bool8", r_b8, "AbiMismatch", "return type");
    let mut f_rec = raw_fn("g", i32_t.clone(), RawPassing::Other { desc: "agg".into() }, None);
    check_abi(&f_rec, &[], &Ty::Record("S".into()), true, &empty).expect("cpp rec ret");
    f_rec.abi_witness.param_passing = vec![RawPassing::Other { desc: "agg".into() }];
    check_abi(&f_rec, &rec_p, &Ty::Record("S".into()), true, &empty).expect("cpp rec param");

    // Function guards: variadic, `convert` mismatch, and `negated_offset`.
    let unc = |lbl, fns, msg| {
        let res = lower_bundle(&mk_bundle(false, vec![], fns), &Options::default());
        assert_err(lbl, res, "UnsupportedConstruct", msg);
    };
    let mut var_f = raw_fn("var", RawType::Void, RawPassing::Ignore, Some(RawStmt::Return(None)));
    var_f.is_variadic = true;
    unc("var", vec![var_f], "variadic definition");

    let decl_x = |var_id: u32, name: &str, ty: RawType| RawStmt::Decl {
        var_id,
        name: name.into(),
        ty,
        init: None,
        is_const: false,
        is_ref: false,
        dtor_symbol: None,
        is_nrvo: false,
        is_static_const: false,
    };
    let p_i32 = ptr_ty(i32_t.clone(), false);
    let ca_op = BinaryOp::CompoundAssign(ArithOp::Add);
    let ca_ct = Some((p_i32.clone(), p_i32.clone()));
    let ca = raw_bin(ca_op, raw_var(1, i32_t.clone()), lit1(i32_t.clone()), ca_ct, i32_t.clone());
    let ca_b =
        RawStmt::Compound(vec![decl_x(1, "x", i32_t), RawStmt::Expr(ca), RawStmt::Return(None)]);
    let f_conv = raw_fn("fc", RawType::Void, RawPassing::Ignore, Some(ca_b));
    unc("conv", vec![f_conv], "implicit conversion");

    for (bits, signed) in [(64, false), (128, true)] {
        let p_rv = raw_expr(
            p_i32.clone(),
            false,
            RawExprKind::Cast {
                kind: CastKind::LvalueToRvalue,
                sub: Box::new(raw_var(1, p_i32.clone())),
            },
        );
        let sub = raw_bin(BinaryOp::Sub, p_rv, lit1(int_ty(bits, signed)), None, p_i32.clone());
        let body =
            RawStmt::Compound(vec![decl_x(1, "p", p_i32.clone()), RawStmt::Return(Some(sub))]);
        let f_neg = raw_fn("fn", p_i32.clone(), RawPassing::DirectPtr, Some(body));
        unc("neg_off", vec![f_neg], "pointer subtraction");
    }
}

#[test]
fn bundle_entry_and_ssenf_memory_edges() {
    let f_decl = raw_fn("decl", RawType::Void, RawPassing::Ignore, None);
    let f_def = raw_fn("entry", RawType::Void, RawPassing::Ignore, Some(RawStmt::Return(None)));
    let mal = |l, recs, fns, entry: Option<&str>, msg| {
        let opts = Options { entry: entry.map(str::to_owned) };
        assert_err(l, lower_bundle(&mk_bundle(false, recs, fns), &opts), "Malformed", msg);
    };
    mal("absent", vec![], vec![f_def.clone()], Some("absent"), "not in the bundle");
    mal("decl", vec![], vec![f_decl], Some("decl"), "missing or has no definition");
    mal("dup_f", vec![], vec![f_def.clone(), f_def], None, "duplicate function");

    let mut f_ptr = raw_fn("fp", RawType::Void, RawPassing::Ignore, Some(RawStmt::Return(None)));
    f_ptr.params = vec![RawParam {
        name: "p".into(),
        ty: ptr_ty(RawType::Record { id: "Missing".into() }, false),
        is_const: false,
        is_this: false,
        dtor_symbol: None,
    }];
    f_ptr.abi_witness.param_passing = vec![RawPassing::DirectPtr];
    mal("unk_rec", vec![], vec![f_ptr.clone()], None, "unknown record `Missing`");

    // Bad field behind `*P`: opaque if non-polymorphic, error if polymorphic.
    let bad_f = RawField {
        name: "x".into(),
        offset_bits: 0,
        bit_width: None,
        ty: RawType::Unsupported { desc: "badf".into() },
        is_const: false,
    };
    f_ptr.params[0].ty = ptr_ty(RawType::Record { id: "P".into() }, false);
    let opq_b =
        mk_bundle(true, vec![raw_rec("P", false, false, vec![bad_f.clone()])], vec![f_ptr.clone()]);
    assert!(lower_bundle(&opq_b, &Options::default()).unwrap().records.is_empty());
    let poly_b = mk_bundle(true, vec![raw_rec("P", false, true, vec![bad_f])], vec![f_ptr]);
    let res_p = lower_bundle(&poly_b, &Options::default());
    assert_err("poly_badf", res_p, "UnsupportedConstruct", "polymorphic record");

    // SSENF: `*p = (*q = 1)` (mem/mem) and `x = (*q = 1)` (escaped var/mem).
    let i32_t = int_ty(32, true);
    let p_t = ptr_ty(i32_t.clone(), false);
    let deref = |id| {
        let k = RawExprKind::Unary { op: UnaryOp::Deref, sub: Box::new(raw_var(id, p_t.clone())) };
        raw_expr(i32_t.clone(), true, k)
    };
    let inner_q = raw_bin(BinaryOp::Assign, deref(2), lit1(i32_t.clone()), None, i32_t.clone());
    let mem_mem = raw_bin(BinaryOp::Assign, deref(1), inner_q.clone(), None, i32_t.clone());
    let empty_s = HashSet::new();
    let esc_s = HashSet::from([3]);
    let r_mm = Ssenf::new(&empty_s).check_full_expr(&mem_mem);
    assert_err("mem_mem", r_mm, "UnsequencedSideEffects", "memory store is unsequenced");
    let var_esc = raw_bin(BinaryOp::Assign, raw_var(3, i32_t.clone()), inner_q, None, i32_t);
    let r_ve = Ssenf::new(&esc_s).check_full_expr(&var_esc);
    assert_err("var_esc", r_ve, "UnsequencedSideEffects", "address-taken variable #3");
}

#[test]
fn lean_program_compact_scc_wrapv_and_records_edges() {
    let policy = LangPolicy {
        pointer_width_bits: 64,
        char_is_signed: true,
        strict_aliasing: true,
        signed_overflow: SignedOverflowMode::Wrapv,
        exceptions_off: true,
        little_endian: true,
        int_aligns: AbiAlignTable::LP64_NATURAL,
    };
    let mk_fld = |name: &str, off, bw, ty, is_c| FieldDecl {
        name: name.into(),
        offset_bits: off,
        bit_width: bw,
        ty,
        is_const: is_c,
    };
    let rec = RecordDef {
        record_id: "R".into(),
        is_union: false,
        size_bytes: 8,
        align_bytes: 4,
        fields: vec![mk_fld("a", 0, None, Ty::I32, false), mk_fld("b", 32, Some(5), Ty::U32, true)],
    };
    let mk_loc = |ty| LocalDecl { ty, is_param: false, is_const: false, debug_name: "l".into() };
    let locs65: Vec<LocalDecl> = (0..66).map(|_| mk_loc(Ty::I32)).collect();
    let mut blks65 =
        vec![Block { stmts: vec![], term: Terminator::Call("b_stm".into(), vec![], None, 1) }];
    blks65.extend((1..65).map(|bb| Block { stmts: vec![], term: Terminator::Goto(bb + 1) }));
    blks65.push(Block { stmts: vec![], term: Terminator::Ret });

    let mk_body = |id: &str, locs, blks| Body {
        identity: id.into(),
        is_external: false,
        sig: Signature::c(vec![], Ty::Void),
        locals: locs,
        blocks: blks,
        entry_block: 0,
    };
    let b_loc = mk_body(
        "b_loc",
        locs65,
        vec![Block { stmts: vec![], term: Terminator::Call("b_blk".into(), vec![], None, 1) }],
    );
    let b_stm = mk_body(
        "b_stm",
        vec![],
        vec![Block { stmts: (1..66).map(Stmt::StorageLive).collect(), term: Terminator::Ret }],
    );
    let prog = Program {
        policy,
        is_partial: true,
        records: vec![rec],
        entry_def_id: 0,
        bodies: vec![b_loc, mk_body("b_blk", vec![], blks65), b_stm],
    };
    let lean = prog.lean(&EmitMeta {
        namespace: "TestMod",
        tu_main_file: "m.cpp",
        target_triple: "x86_64-unknown-linux-gnu",
        lang_standard: "c++20",
    });
    assert!(lean.contains("SignedOverflowMode.wrapv") && lean.contains("isPartial := true"));
    assert!(lean.contains("bitWidth := none") && lean.contains("bitWidth := (some 5)"));
    assert!(lean.contains("body_0_b_loc_locals_0") && !lean.contains("body_0_b_loc_blocks_0"));
    assert!(lean.contains("body_1_b_blk_blocks_0") && !lean.contains("body_1_b_blk_locals_0"));
    assert!(lean.contains("body_2_b_stm_bb0_stmts_0") && lean.contains("_root_.List.append"));
    let p1 = lean.find("def body_1_b_blk").unwrap();
    assert!(
        lean.find("def body_2_b_stm").unwrap() < p1 && p1 < lean.find("def body_0_b_loc").unwrap()
    );
    assert!(lean.contains("bodies := [body_0_b_loc, body_1_b_blk, body_2_b_stm]"));
}
