// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration edge tests for `anneal_mir_eval` covering panic counterexample
//! minimization, Rust reproducer formatting, memory encoding/validation, JSON
//! `u128` deserialization, `TraceLocation` serde, and boundary probing.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, BinOp, Block, Body, CallerMemory, ConstLit, CoreCallOp,
    EvalConfig, EvalProfile, FaultKind, IntTy, IntWidth, MemoryState, Mutability, Operand, Outcome,
    PanicStrategy, Place, ProbeConfig, Program, ProjectionElem, PtrVal, Rvalue, ScalarVal, Scope,
    Statement, TargetEndian, Terminator, TraceLocation, Ty, UbClass, UnwindAction, Val, decode_val,
    encode_val, eval_body_with_caller_mem, format_rust_panic_reproducer, has_escaping_rodata_ptr,
    memory::decode_uint, minimize_panic_counterexample, probe_body_with_policy, ref_valid_in_mem,
    trace_location,
};

const U8: IntTy = IntTy { width: IntWidth::I8, signed: false };
const I8: IntTy = IntTy { width: IntWidth::I8, signed: true };
const U16: IntTy = IntTy { width: IntWidth::I16, signed: false };
const I16: IntTy = IntTy { width: IntWidth::I16, signed: true };
const U128: IntTy = IntTy { width: IntWidth::I128, signed: false };
const USIZE: IntTy = IntTy { width: IntWidth::Isize, signed: false };
const ISIZE: IntTy = IntTy { width: IntWidth::Isize, signed: true };
const LE: TargetEndian = TargetEndian::Little;
const SH: Mutability = Mutability::Shared;

fn v2_cfg() -> EvalConfig {
    EvalConfig { profile: EvalProfile::ProfileV2, endian: LE, record_events: false }
}

fn prog(bodies: Vec<Body>) -> Program {
    let roots = bodies.iter().map(|b| b.identity.clone()).collect::<BTreeSet<_>>();
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    }
}

fn blk(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}

fn body(arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>, id: &str) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: id.into() }
}

fn abort_blk(target: u32) -> Block {
    let cond = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } };
    let unwind = UnwindAction::Continue;
    let term =
        Terminator::Assert { cond, expected: true, msg: AssertKind::BoundsCheck, target, unwind };
    blk(Vec::new(), term)
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn cp(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn use_p(local: u32, projection: Vec<ProjectionElem>) -> Rvalue {
    Rvalue::Use { operand: Operand::Copy { local, projection }, with_retag: false }
}

fn sc(
    st: Vec<Statement>,
    (cl, l): (u32, u32),
    op: BinOp,
    ty: Ty,
    v: u128,
    (t, f): (u32, u32),
) -> Block {
    let mut st = st;
    let right = Operand::Constant { ty, lit: ConstLit::Scalar { bits: v } };
    st.push(assign(cl, Rvalue::Binary { op, left: cp(l), right }));
    blk(st, Terminator::SwitchInt { operand: cp(cl), targets: vec![(1, t)], otherwise: f })
}

fn scalar(ity: IntTy, bits: u128) -> Val {
    Val::Scalar(ScalarVal::new(ity.width, ity.signed, bits))
}

fn p(aid: u64) -> PtrVal {
    PtrVal { alloc_id: Some(aid), offset_bytes: 0, width: IntWidth::Isize }
}

fn ptr_v(aid: u64) -> Val {
    Val::Ptr(p(aid))
}

fn sptr_v(aid: u64, len: u64) -> Val {
    Val::SlicePtr { ptr: p(aid), len }
}

fn ref_t(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}

fn sl_t(ity: IntTy) -> Ty {
    ref_t(SH, Ty::Slice { elem: Box::new(Ty::Int(ity)) })
}

fn init_bytes(bs: &[u8]) -> Vec<AllocByte> {
    bs.iter().map(|&b| AllocByte::Init { byte: b, prov: None }).collect()
}

fn alloc(alloc_id: u64, bs: &[u8]) -> Allocation {
    Allocation { alloc_id, align_log2: 3, mutability: SH, bytes: init_bytes(bs), live: true }
}

fn min_run(p: &Program, args: Vec<Val>, mem: CallerMemory) -> (Vec<Val>, CallerMemory) {
    let cfg = v2_cfg();
    let tr = eval_body_with_caller_mem(p, 0, &args, mem.clone(), 5000, &cfg);
    assert!(matches!(tr.outcome, Outcome::Aborted { .. }), "expected abort: {:?}", tr.outcome);
    let (a, m, _) = minimize_panic_counterexample(p, 0, args, mem, tr, 5000, &cfg);
    (a, m)
}

#[test]
fn shrink_budget_alloc_counts_int_and_range_option_edges() {
    let (su8, u_ty) = (sl_t(U8), Ty::Int(USIZE));
    let slen = |arg, dst, tgt| {
        let term = Terminator::CoreCall {
            op: CoreCallOp::SliceLen,
            args: vec![cp(arg)],
            dst: Place::local(dst),
            target: Some(tgt),
            unwind: UnwindAction::Continue,
        };
        blk(Vec::new(), term)
    };
    let ret = || blk(Vec::new(), Terminator::Ret);

    // 1. `(unused: u8, s: &[u8])`: shrink byte prefix inside longer alloc.
    let b_len = body(
        2,
        vec![Ty::Unit, Ty::Int(U8), su8.clone(), u_ty.clone(), Ty::Bool],
        vec![
            slen(2, 3, 1),
            sc(vec![], (4, 3), BinOp::Ge, u_ty.clone(), 2, (2, 3)),
            abort_blk(3),
            ret(),
        ],
        "demo::slice_prefix",
    );
    let (_, m1) = min_run(
        &prog(vec![b_len]),
        vec![scalar(U8, 0), sptr_v(1, 2)],
        CallerMemory { allocations: vec![alloc(1, &[5, 9, 7, 8])] },
    );
    assert_eq!(m1.allocations[0].bytes, init_bytes(&[0, 0, 7, 8]));

    // 2. Shared alloc inside `Val::Tuple` blocks slice byte zeroing.
    let tup_ty = Ty::Tuple { fields: vec![su8.clone(), Ty::Int(U8)] };
    let b_sh = body(2, vec![Ty::Unit, su8.clone(), tup_ty], vec![abort_blk(1), ret()], "demo::sh");
    let (_, m2) = min_run(
        &prog(vec![b_sh]),
        vec![sptr_v(1, 2), Val::Tuple(vec![sptr_v(1, 2), scalar(U8, 1)])],
        CallerMemory { allocations: vec![alloc(1, &[9, 9])] },
    );
    assert_eq!(m2.allocations[0].bytes, init_bytes(&[9, 9]));

    // 3. Budgeted `ShrinkCtx` (`MAX_SHRINK_EVALS = 256`) stops before byte 1.
    let cidx = ProjectionElem::ConstantIndex { offset: 0, min_length: 1, from_end: false };
    let rd0 = assign(4, use_p(1, vec![ProjectionElem::Deref, cidx]));
    let b_budget = body(
        1,
        vec![Ty::Unit, su8, u_ty.clone(), Ty::Bool, Ty::Int(U8)],
        vec![
            slen(1, 2, 1),
            sc(vec![], (3, 2), BinOp::Ge, u_ty.clone(), 260, (2, 4)),
            sc(vec![rd0], (3, 4), BinOp::Ne, Ty::Int(U8), 0, (3, 4)),
            abort_blk(4),
            ret(),
        ],
        "demo::budget",
    );
    let (_, m3) = min_run(
        &prog(vec![b_budget]),
        vec![sptr_v(1, 260)],
        CallerMemory { allocations: vec![alloc(1, &[1u8; 260])] },
    );
    assert_eq!(m3.allocations[0].bytes[1], AllocByte::Init { byte: 1, prov: None });

    // 4. Paired `u16` and `i16` shrink without starving the second parameter.
    let mk_pair = |ity: IntTy, op: BinOp, t1: u128, t2: u128| {
        body(
            2,
            vec![Ty::Unit, Ty::Int(ity), Ty::Int(ity), Ty::Bool],
            vec![
                sc(vec![], (3, 1), op, Ty::Int(ity), t1, (1, 3)),
                sc(vec![], (3, 2), op, Ty::Int(ity), t2, (2, 3)),
                abort_blk(3),
                ret(),
            ],
            "demo::pair",
        )
    };
    let (au, _) = min_run(
        &prog(vec![mk_pair(U16, BinOp::Ge, 7, 5)]),
        vec![scalar(U16, 100), scalar(U16, 100)],
        CallerMemory::default(),
    );
    assert_eq!(au, vec![scalar(U16, 7), scalar(U16, 5)]);
    let (n7, n5, n20) = ((-7i16) as u16 as u128, (-5i16) as u16 as u128, (-20i16) as u16 as u128);
    let (asg, _) = min_run(
        &prog(vec![mk_pair(I16, BinOp::Le, n7, n5)]),
        vec![scalar(I16, n20), scalar(I16, n20)],
        CallerMemory::default(),
    );
    assert_eq!(asg, vec![scalar(I16, n7), scalar(I16, n5)]);

    // 5. `RangeTo`, `RangeFrom`, and `Option<u8>` shrink cleanly before `tail`.
    let f0_u = vec![ProjectionElem::Field { field_idx: 0, ty: u_ty.clone() }];
    let opt_p = vec![
        ProjectionElem::Downcast { variant_idx: 1 },
        ProjectionElem::Field { field_idx: 0, ty: Ty::Int(U8) },
    ];
    let b_mixed = body(
        4,
        vec![
            Ty::Unit,
            Ty::RangeTo { elem: Box::new(u_ty.clone()) },
            Ty::RangeFrom { elem: Box::new(u_ty.clone()) },
            Ty::Option { elem: Box::new(Ty::Int(U8)) },
            Ty::Int(U16),
            u_ty.clone(),
            Ty::Bool,
            Ty::Int(ISIZE),
            Ty::Int(U8),
        ],
        vec![
            sc(vec![assign(5, use_p(1, f0_u.clone()))], (6, 5), BinOp::Ge, u_ty.clone(), 7, (1, 6)),
            sc(vec![assign(5, use_p(2, f0_u))], (6, 5), BinOp::Ge, u_ty, 7, (2, 6)),
            sc(
                vec![assign(7, Rvalue::Discriminant { place: Place::local(3) })],
                (6, 7),
                BinOp::Eq,
                Ty::Int(ISIZE),
                1,
                (3, 6),
            ),
            sc(vec![assign(8, use_p(3, opt_p))], (6, 8), BinOp::Ge, Ty::Int(U8), 7, (4, 6)),
            sc(vec![], (6, 4), BinOp::Ge, Ty::Int(U16), 5, (5, 6)),
            abort_blk(6),
            ret(),
        ],
        "demo::range_opt_tail",
    );
    let o20 = Val::OptionVal(Some(Box::new(scalar(U8, 20))));
    let o7 = Val::OptionVal(Some(Box::new(scalar(U8, 7))));
    let (am, _) = min_run(
        &prog(vec![b_mixed]),
        vec![Val::RangeTo(20), Val::RangeFrom(20), o20, scalar(U16, 20)],
        CallerMemory::default(),
    );
    assert_eq!(am, vec![Val::RangeTo(7), Val::RangeFrom(7), o7, scalar(U16, 5)]);
}

#[test]
fn repro_format_literals_tuples_slices_idents_and_paths() {
    let mk_fmt = |id: &str, mut params: Vec<Ty>, args: Vec<Val>, als: &[(u64, &[u8])]| {
        params.insert(0, Ty::Unit);
        let bs = vec![abort_blk(1), blk(Vec::new(), Terminator::Ret)];
        let p = prog(vec![body(args.len(), params, bs, id)]);
        let cm = CallerMemory { allocations: als.iter().map(|&(i, b)| alloc(i, b)).collect() };
        let tr = eval_body_with_caller_mem(&p, 0, &args, cm.clone(), 100, &v2_cfg());
        format_rust_panic_reproducer(&p, 0, &args, &cm, trace_location(&p, &tr).as_ref(), LE)
    };
    let ref_u8 = ref_t(SH, Ty::Int(U8));
    let u16_bs: Vec<u8> = [10u16, 20, 30].into_iter().flat_map(u16::to_le_bytes).collect();

    let r2 = mk_fmt("crate::foo_bar::baz", vec![sl_t(U8)], vec![sptr_v(1, 2)], &[(1, &[7, 7])]);
    assert!(r2.contains("&[0x07, 0x07]") && r2.contains("fn repro_panic_crate_foo_bar_baz()"));
    let r5 = mk_fmt("crate::m", vec![sl_t(U8)], vec![sptr_v(1, 5)], &[(1, &[1, 2, 3, 4, 5])]);
    assert!(r5.contains("&[0x01, 0x02, 0x03, 0x04, 0x05]"), "{r5}");

    let tup = Ty::Tuple { fields: vec![Ty::Int(U8), ref_u8.clone()] };
    let t_v = vec![Val::Tuple(vec![scalar(U8, 5), ptr_v(1)])];
    let rt = mk_fmt("crate::tup", vec![tup], t_v, &[(1, &[9])]);
    assert!(rt.contains("(5u8, &9u8)") && rt.contains("#[should_panic"), "{rt}");
    let rg = mk_fmt("foo::bar<T>", vec![], vec![], &[]);
    assert!(rg.contains("#[ignore =") && !rg.contains("#[should_panic"), "{rg}");

    let rr = mk_fmt(
        "crate::two",
        vec![ref_u8.clone(), ref_u8.clone()],
        vec![ptr_v(1), ptr_v(2)],
        &[(1, &[0x11]), (2, &[0x22])],
    );
    assert!(rr.contains("let arg0: &u8 = &17u8;") && rr.contains("let arg1: &u8 = &34u8;"));

    let ri8 = mk_fmt("crate::i8s", vec![sl_t(I8)], vec![sptr_v(1, 2)], &[(1, &[0xff, 2])]);
    assert!(ri8.contains("let arg0: &[i8] = &[-1i8, 2i8];"), "{ri8}");
    let ru16 = mk_fmt(
        "crate::u16s",
        vec![ref_u8, sl_t(U16)],
        vec![ptr_v(1), sptr_v(2, 3)],
        &[(1, &[0x99]), (2, &u16_bs)],
    );
    assert!(ru16.contains("let arg1: &[u16] = &[10u16, 20u16, 30u16];"), "{ru16}");
}

#[test]
fn memory_decode_encode_ref_valid_and_rodata_tuple_edges() {
    assert_eq!(decode_uint(LE, &[0xffu8; 17]), u128::MAX);
    let mut_str = ref_t(Mutability::Mut, Ty::Str);
    let rt_u8 = Ty::RangeTo { elem: Box::new(Ty::Int(U8)) };
    let rf_u8 = Ty::RangeFrom { elem: Box::new(Ty::Int(U8)) };
    for (ty, val) in
        [(&mut_str, sptr_v(1, 2)), (&rt_u8, Val::RangeTo(3)), (&rf_u8, Val::RangeFrom(3))]
    {
        assert_eq!(encode_val(LE, ty, &val, true).unwrap_err().kind, FaultKind::Unsupported);
    }
    let bs8 = init_bytes(&[0u8; 8]);
    for ty in [&rt_u8, &rf_u8] {
        assert_eq!(decode_val(LE, ty, &bs8, true).unwrap_err().kind, FaultKind::Unsupported);
    }

    // Non-ZST `Unsupported` vs invalid `bool` in `ref_valid_in_mem`.
    let mem16 =
        MemoryState { next_alloc_id: 3, allocations: vec![alloc(1, &[0u8; 16]), alloc(2, &[2u8])] };
    let e_unsup = ref_valid_in_mem(&mem16, LE, SH, &mut_str, &ptr_v(1)).unwrap_err();
    assert_eq!(e_unsup.kind, FaultKind::Unsupported);
    let e_bool = ref_valid_in_mem(&mem16, LE, SH, &Ty::Bool, &ptr_v(2)).unwrap_err();
    assert_eq!(
        (e_bool.kind, e_bool.ub_class),
        (FaultKind::Undefined, Some(UbClass::RefPointeeUninitOrInvalid))
    );

    let ref_u8 = ref_t(SH, Ty::Int(U8));
    let tup_ty = Ty::Tuple { fields: vec![ref_u8.clone(), ref_u8] };
    let empty_cm = CallerMemory::default();
    assert!(!has_escaping_rodata_ptr(&empty_cm, &mem16, &tup_ty, &Val::Tuple(vec![ptr_v(1)])));
}

#[test]
fn ir_u128_visitor_and_counterexample_sysroot_boundary_edges() {
    let lit_s = r#"{"kind":"scalar","bits":"340282366920938463463374607431768211455"}"#;
    let lit: ConstLit = serde_json::from_str(lit_s).unwrap();
    assert_eq!(lit, ConstLit::Scalar { bits: u128::MAX });

    let loc_s = r#"{"step":1,"def_id":0,"block_idx":0,"stmt_idx":0,"is_terminator":true}"#;
    let mut loc: TraceLocation = serde_json::from_str(loc_s).unwrap();
    assert!(!serde_json::to_string(&loc).unwrap().contains("is_sysroot"));
    loc.is_sysroot = true;
    assert!(serde_json::to_string(&loc).unwrap().contains("\"is_sysroot\":true"));

    let (cfg, pcfg) = (v2_cfg(), ProbeConfig { max_cases: 32, fuel: 1000, seed: 1 });
    for (ity, target) in [
        (I16, (-32767i16 as u16) as u128),
        (I16, 32766),
        (I16, (-16i16 as u16) as u128),
        (U128, (1u128 << 127) - 1),
        (U128, 1u128 << 127),
    ] {
        let sw = Terminator::SwitchInt { operand: cp(1), targets: vec![(target, 1)], otherwise: 2 };
        let bs = vec![blk(Vec::new(), sw), abort_blk(2), blk(Vec::new(), Terminator::Ret)];
        let p = prog(vec![body(1, vec![Ty::Unit, Ty::Int(ity)], bs, "demo::b")]);
        let rep = probe_body_with_policy(&p, 0, &pcfg, &cfg, false);
        let cex = rep.first_aborted.unwrap_or_else(|| panic!("no abort for {ity:?}={target}"));
        assert_eq!(cex.args, vec![scalar(ity, target)]);
    }
}
