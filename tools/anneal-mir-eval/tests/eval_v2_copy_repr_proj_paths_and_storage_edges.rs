// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Profile v2 copy representations, overlap ABI
//! classification, projection copy paths, and Profile v1 storage and op
//! validation edges in `anneal-mir-eval`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AggregateKind, AllocByte, Allocation, BinOp, Block, Body, CallerMemory, ConstLit, EnumTagRepr,
    EnumTy, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, MachineState, Mutability, Operand,
    Outcome, PanicStrategy, Program, ProjectionElem, PtrVal, Rvalue, ScalarVal, Scope, Statement,
    StepOutcome, SysrootNumKind, SysrootNumOp, TargetEndian, TerminalOut, Terminator, Ty, UbClass,
    UnOp, UnwindAction, Val, eval_body_with_caller_mem, eval_body_with_config, validate_body_entry,
    validate_body_in_program,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const I16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: true });
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const I32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: true });
const U64_TY: Ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

const ERR_STORAGE: &str = "storage annotation local id out of bounds";
const ERR_V1_CALL: &str = "calling program fails transitive Profile v1 body static admission";
const ERR_USE_OVLP: &str = "overlapping memory copy in Assign Use";
const ERR_AGG_OVLP: &str = "overlapping memory copy in Aggregate field write";
const ERR_AGG_ALIAS: &str = "in-place Aggregate field write aliases a subsequent operand";

fn ovf(w: IntWidth) -> Ty {
    Ty::OverflowPair(IntTy { width: w, signed: false })
}
fn tup(fs: Vec<Ty>) -> Ty {
    Ty::Tuple { fields: fs }
}
fn cpl(l: u32) -> Operand {
    Operand::Copy { local: l, projection: Vec::new() }
}
fn set(l: u32, v: Rvalue) -> Statement {
    Statement::Assign { local: l, projection: Vec::new(), value: v }
}
fn use_l(l: u32) -> Rvalue {
    Rvalue::Use { operand: cpl(l), with_retag: false }
}
fn sc(w: IntWidth, b: u128) -> Val {
    Val::Scalar(ScalarVal::new(w, false, b))
}
fn tv(vs: Vec<Val>) -> Val {
    Val::Tuple(vs)
}
fn blk(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}
fn body(arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: "test::entry".into() }
}

fn cpf(l: u32, fs: &[(u32, Ty)]) -> Operand {
    let f = |(i, ty): &(u32, Ty)| ProjectionElem::Field { field_idx: *i, ty: ty.clone() };
    Operand::Copy { local: l, projection: fs.iter().map(f).collect() }
}

fn prog(mir_profile_version: u32, bodies: Vec<Body>) -> Program {
    let mut roots = BTreeSet::new();
    roots.insert("test::entry".into());
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
    }
}

fn run_v2(tys: Vec<Ty>, stmts: Vec<Statement>, arg: &Val) -> Outcome {
    let p = prog(2, vec![body(1, tys, vec![blk(stmts, Terminator::Ret)])]);
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    eval_body_with_config(&p, 0, std::slice::from_ref(arg), 64, &cfg).outcome
}

fn assert_fault(d: &FaultDetail, kind: FaultKind, ub: Option<UbClass>, needle: &str) {
    assert_eq!(d.kind, kind, "unexpected fault kind: {d:?}");
    assert_eq!(d.ub_class, ub, "unexpected ub_class: {d:?}");
    assert!(d.reason.contains(needle), "missing {needle:?} in {:?}", d.reason);
}

fn out_fault(out: Outcome, kind: FaultKind, ub: Option<UbClass>, needle: &str) {
    match out {
        Outcome::Fault(d) => assert_fault(&d, kind, ub, needle),
        other => panic!("expected {kind:?}({ub:?}), got {other:?}"),
    }
}

fn out_ub(out: Outcome, ub: UbClass, needle: &str) {
    out_fault(out, FaultKind::Undefined, Some(ub), needle);
}

fn out_unsup(out: Outcome, needle: &str) {
    out_fault(out, FaultKind::Unsupported, None, needle);
}

fn ret_val(out: Outcome) -> Val {
    match out {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => ret,
        other => panic!("expected Returned, got {other:?}"),
    }
}

fn one_byte_mem() -> CallerMemory {
    let bytes = vec![AllocByte::Init { byte: b'a', prov: None }];
    CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 1,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes,
            live: true,
        }],
    }
}

fn self_v2(ty: Ty, arg: Val, retag: bool) -> Outcome {
    let rv = if retag { Rvalue::UseRetag { operand: cpl(1) } } else { use_l(1) };
    let p =
        prog(2, vec![body(1, vec![Ty::Unit, ty], vec![blk(vec![set(1, rv)], Terminator::Ret)])]);
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    eval_body_with_caller_mem(&p, 0, &[arg], one_byte_mem(), 64, &cfg).outcome
}

fn run_forced(tys: Vec<Ty>, stmts: Vec<Statement>, args: &[Val], force_ids: &[u32]) -> Outcome {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let p = prog(2, vec![body(args.len(), tys, vec![blk(stmts, Terminator::Ret)])]);
    let mut st = MachineState::init(&p, 0, args, &cfg).unwrap();
    for &id in force_ids {
        st.force_allocation(&p, id, &cfg).unwrap();
    }
    loop {
        match st.step(&p, &cfg) {
            StepOutcome::Stepped { .. } => {}
            StepOutcome::Done(t) => return Outcome::Returned(t),
            StepOutcome::Fault(d) => return Outcome::Fault(d),
            StepOutcome::Aborted { .. } => panic!("unexpected abort"),
        }
    }
}

#[test]
fn v1_storage_annotation_bounds_and_dead_temp_init_edges() {
    let cfg = EvalConfig::default();
    let mk = |s: Statement| body(0, vec![U32_TY, U32_TY], vec![blk(vec![s], Terminator::Ret)]);
    for s in [
        Statement::StorageLive { local: 2 },
        Statement::StorageDead { local: 2 },
        Statement::StorageDead { local: 9 },
    ] {
        let err = validate_body_entry(&mk(s), &cfg).unwrap_err();
        assert_fault(&err, FaultKind::Unsupported, None, ERR_STORAGE);
    }
    assert_eq!(validate_body_entry(&mk(Statement::StorageDead { local: 1 }), &cfg), Ok(()));

    // A `StorageDead`-only temp starts `Dead` via `has_storage_annotation`.
    let d_blks = vec![
        blk(vec![set(0, use_l(1))], Terminator::Goto { block: 1 }),
        blk(vec![Statement::StorageDead { local: 1 }], Terminator::Ret),
    ];
    let d_p = prog(1, vec![body(0, vec![U32_TY, U32_TY], d_blks)]);
    out_ub(eval_body_with_config(&d_p, 0, &[], 16, &cfg).outcome, UbClass::DeadLocalAccess, "dead");
    let u_out =
        eval_body_with_config(&prog(1, vec![mk(set(0, use_l(1)))]), 0, &[], 16, &cfg).outcome;
    out_ub(u_out, UbClass::UninitLocalRead, "uninitialized");
}

#[test]
fn v1_calling_body_assign_and_binop_unop_homogeneity_matrix() {
    let cfg = EvalConfig::default();
    let check = |local_tys: Vec<Ty>, stmt: Statement, ok: bool| {
        let op = SysrootNumOp {
            kind: SysrootNumKind::WrappingAdd,
            ty: IntTy { width: IntWidth::I32, signed: false },
        };
        let one = Operand::Constant { ty: U32_TY, lit: ConstLit::Scalar { bits: 1 } };
        let call = Terminator::SysrootCall {
            op,
            args: vec![one.clone(), one],
            dst_local: 0,
            dst_projection: Vec::new(),
            target: Some(2),
            unwind: UnwindAction::Continue,
        };
        let blks = vec![
            blk(vec![stmt], Terminator::Goto { block: 1 }),
            blk(Vec::new(), call),
            blk(Vec::new(), Terminator::Ret),
        ];
        let p = prog(1, vec![body(0, local_tys, blks)]);
        let res = validate_body_in_program(&p, &p.bodies[0], &cfg);
        if ok {
            assert_eq!(res, Ok(()));
        } else {
            assert_fault(&res.unwrap_err(), FaultKind::Unsupported, None, ERR_V1_CALL);
        }
    };
    let bin = |op, l, r| Rvalue::Binary { op, left: l, right: r };

    check(vec![U32_TY, U32_TY], set(0, use_l(1)), true);
    check(
        vec![U32_TY, Ty::Unit],
        set(1, Rvalue::Unary { op: UnOp::PtrMetadata, operand: cpl(0) }),
        true,
    );
    for op in [BinOp::AddWithOverflow, BinOp::SubWithOverflow, BinOp::MulWithOverflow] {
        check(vec![U32_TY, ovf(IntWidth::I32)], set(1, bin(op, cpl(0), cpl(0))), true);
    }
    for (op, dst) in [(BinOp::Eq, Ty::Bool), (BinOp::Cmp, Ty::Ordering)] {
        check(vec![U32_TY, dst], set(1, bin(op, cpl(0), cpl(0))), true);
    }
    for op in [BinOp::Shl, BinOp::ShlUnchecked, BinOp::Shr, BinOp::ShrUnchecked, BinOp::Offset] {
        check(vec![U32_TY, U8_TY], set(0, bin(op, cpl(0), cpl(1))), true);
    }

    check(vec![U32_TY, U16_TY], set(0, use_l(1)), false);
    for op in [UnOp::Not, UnOp::Neg] {
        check(vec![U32_TY, I32_TY, I16_TY], set(1, Rvalue::Unary { op, operand: cpl(2) }), false);
    }
    let l_a = [BinOp::Add, BinOp::AddUnchecked, BinOp::Sub, BinOp::SubUnchecked, BinOp::Mul];
    let l_b =
        [BinOp::MulUnchecked, BinOp::Div, BinOp::Rem, BinOp::BitXor, BinOp::BitAnd, BinOp::BitOr];
    let l_c = [BinOp::Offset, BinOp::Shl, BinOp::ShlUnchecked, BinOp::Shr, BinOp::ShrUnchecked];
    for &op in l_a.iter().chain(&l_b).chain(&l_c) {
        check(vec![U32_TY, U16_TY], set(0, bin(op, cpl(1), cpl(1))), false);
    }
    let r_a =
        [BinOp::Add, BinOp::AddUnchecked, BinOp::AddWithOverflow, BinOp::Sub, BinOp::SubUnchecked];
    let r_b = [BinOp::SubWithOverflow, BinOp::Mul, BinOp::MulUnchecked, BinOp::MulWithOverflow];
    let r_c = [BinOp::Div, BinOp::Rem, BinOp::BitXor, BinOp::BitAnd, BinOp::BitOr];
    let r_d = [BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge, BinOp::Cmp];
    for &op in r_a.iter().chain(&r_b).chain(&r_c).chain(&r_d) {
        check(vec![U32_TY, U16_TY], set(0, bin(op, cpl(0), cpl(1))), false);
    }
    let cst = Operand::Constant { ty: U32_TY, lit: ConstLit::Scalar { bits: 5 } };
    let cst_s = set(1, bin(BinOp::AddWithOverflow, cst, cpl(2)));
    check(vec![U32_TY, ovf(IntWidth::I32), U16_TY], cst_s, false);
}

#[test]
fn v2_copy_repr_and_overlap_abi_classification_edges() {
    let ok = |ty: Ty, v: Val| assert_eq!(ret_val(self_v2(ty, v, false)), Val::Unit);
    let ub = |ty: Ty, v: Val, rt: bool, cls: UbClass| {
        out_fault(self_v2(ty, v, rt), FaultKind::Undefined, Some(cls), ERR_USE_OVLP)
    };
    let ref_s = |p: Ty| Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(p) };
    let p1 = PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize };
    let (pv, sv) = (Val::Ptr(p1), Val::SlicePtr { ptr: p1, len: 1 });
    let (r_u8, r_sl, r_str) =
        (ref_s(U8_TY), ref_s(Ty::Slice { elem: Box::new(U8_TY) }), ref_s(Ty::Str));
    let (r_to, r_from) =
        (Ty::RangeTo { elem: Box::new(USIZE_TY) }, Ty::RangeFrom { elem: Box::new(USIZE_TY) });
    let z_e = EnumTy {
        id: 1,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::ZeroSized,
        discriminants: vec![0],
    };
    let t32 = EnumTagRepr::Scalar(IntTy { width: IntWidth::I32, signed: false });
    let e32 = EnumTy {
        id: 2,
        discr_width: IntWidth::I32,
        discr_signed: false,
        tag_repr: t32,
        discriminants: vec![0, 1],
    };
    let (z_ev, e32_v) = (
        Val::EnumVal { ty: z_e.clone(), variant: 0 },
        Val::EnumVal { ty: e32.clone(), variant: 0 },
    );
    let ovf8_v = tv(vec![sc(IntWidth::I8, 1), Val::Bool(false)]);
    let pad_ty = tup(vec![U32_TY, U8_TY]);
    let pad_v = tv(vec![sc(IntWidth::I32, 7), sc(IntWidth::I8, 1)]);

    ok(ovf(IntWidth::I8), ovf8_v.clone());
    ok(tup(vec![ovf(IntWidth::I8)]), tv(vec![ovf8_v]));
    ok(r_to.clone(), Val::RangeTo(1));
    ok(r_from.clone(), Val::RangeFrom(1));
    ok(tup(vec![r_to.clone(), r_from.clone()]), tv(vec![Val::RangeTo(1), Val::RangeFrom(2)]));
    ok(tup(vec![r_str.clone()]), tv(vec![sv.clone()]));
    ok(tup(vec![r_str.clone(), Ty::Unit]), tv(vec![sv.clone(), Val::Unit]));
    ok(tup(vec![r_sl.clone()]), tv(vec![sv.clone()]));
    ok(tup(vec![U16_TY, U16_TY]), tv(vec![sc(IntWidth::I16, 1), sc(IntWidth::I16, 2)]));
    let pair32_v = tv(vec![sc(IntWidth::I32, 1), sc(IntWidth::I32, 2)]);
    ok(tup(vec![tup(vec![U32_TY, U32_TY])]), tv(vec![pair32_v]));
    ok(tup(vec![Ty::Enum(z_e), U8_TY]), tv(vec![z_ev, sc(IntWidth::I8, 3)]));
    ok(tup(vec![Ty::Enum(e32.clone()), U32_TY]), tv(vec![e32_v.clone(), sc(IntWidth::I32, 4)]));

    let (cons, ovlp) = (UbClass::ConservativeOverlappingAssignCopy, UbClass::OverlappingMemoryCopy);
    ub(ovf(IntWidth::I16), tv(vec![sc(IntWidth::I16, 9), Val::Bool(true)]), false, cons);
    ub(tup(vec![r_to, U8_TY]), tv(vec![Val::RangeTo(1), sc(IntWidth::I8, 2)]), false, cons);
    ub(pad_ty.clone(), pad_v.clone(), false, cons);
    ub(tup(vec![pad_ty.clone()]), tv(vec![pad_v.clone()]), false, cons);
    ub(tup(vec![Ty::Enum(e32), U8_TY]), tv(vec![e32_v, sc(IntWidth::I8, 2)]), false, cons);
    let opt_v = Val::OptionVal(Some(Box::new(Val::Unit)));
    ub(Ty::Option { elem: Box::new(Ty::Unit) }, opt_v, false, cons);
    let rf_u8_u8 = tv(vec![Val::RangeFrom(1), sc(IntWidth::I8, 2), sc(IntWidth::I8, 3)]);
    ub(tup(vec![r_from, U8_TY, U8_TY]), rf_u8_u8, false, ovlp);
    ub(tup(vec![r_str.clone(), U64_TY]), tv(vec![sv.clone(), sc(IntWidth::I64, 5)]), false, ovlp);
    ub(tup(vec![U64_TY, r_str]), tv(vec![sc(IntWidth::I64, 5), sv.clone()]), false, ovlp);
    ub(tup(vec![r_u8.clone(), r_sl.clone()]), tv(vec![pv.clone(), sv.clone()]), false, ovlp);
    ub(tup(vec![U8_TY, r_sl]), tv(vec![sc(IntWidth::I8, 1), sv]), false, ovlp);
    let pad3_v = tv(vec![pad_v.clone(), sc(IntWidth::I32, 9)]);
    ub(tup(vec![pad_ty.clone(), U32_TY]), pad3_v, false, ovlp);
    let r_u8_2 = tv(vec![pv, sc(IntWidth::I8, 1), sc(IntWidth::I8, 2)]);
    ub(tup(vec![r_u8, U8_TY, U8_TY]), r_u8_2, true, ovlp);
    let disj = run_v2(vec![pad_ty.clone(), pad_ty], vec![set(0, use_l(1))], &pad_v);
    assert_eq!(ret_val(disj), pad_v);
}

#[test]
fn v2_projection_copy_paths_and_forced_indirect_mem_spans() {
    let agg_t = |fields: Vec<Operand>| Rvalue::AggregateTuple { fields };
    let (un, u_v) = (Ty::Unit, Val::Unit);
    let mem_p = tup(vec![U32_TY, U8_TY]);
    let mid_t = tup(vec![mem_p.clone(), U32_TY]);
    let top_t = tup(vec![mid_t.clone(), U32_TY]);
    let val_mp = tv(vec![sc(IntWidth::I32, 11), sc(IntWidth::I8, 3)]);
    let top_v = tv(vec![tv(vec![val_mp.clone(), sc(IntWidth::I32, 2)]), sc(IntWidth::I32, 3)]);

    let nested = cpf(1, &[(0, mid_t.clone()), (0, mem_p.clone())]);
    let n_rv = Rvalue::Use { operand: nested, with_retag: false };
    let n_out = run_v2(vec![mem_p.clone(), top_t.clone()], vec![set(0, n_rv)], &top_v);
    assert_eq!(ret_val(n_out), val_mp);

    // ZST swap succeeds; `Aggregate(Tuple)` swap & prefix overlap fail closed.
    let zst_rv = agg_t(vec![cpf(1, &[(1, un.clone())]), cpf(1, &[(0, un.clone())])]);
    let zst_t = vec![un.clone(), tup(vec![un.clone(), un])];
    let z_v = tv(vec![u_v.clone(), u_v]);
    assert_eq!(ret_val(run_v2(zst_t, vec![set(1, zst_rv)], &z_v)), Val::Unit);

    let s_tup = tup(vec![U32_TY, U32_TY]);
    let swap_fs = vec![cpf(1, &[(1, U32_TY)]), cpf(1, &[(0, U32_TY)])];
    let swap_rv = Rvalue::Aggregate { aggregate_kind: AggregateKind::Tuple, fields: swap_fs };
    let swap_v = tv(vec![sc(IntWidth::I32, 1), sc(IntWidth::I32, 2)]);
    let swap_out = run_v2(vec![Ty::Unit, s_tup.clone()], vec![set(1, swap_rv)], &swap_v);
    out_unsup(swap_out, ERR_AGG_ALIAS);
    let asym_f = vec![cpf(1, &[(0, s_tup.clone())]), cpf(1, &[(0, s_tup.clone()), (1, U32_TY)])];
    let asym_t = vec![Ty::Unit, tup(vec![s_tup.clone(), U32_TY])];
    let asym_v = tv(vec![swap_v, sc(IntWidth::I32, 3)]);
    out_unsup(run_v2(asym_t.clone(), vec![set(1, agg_t(asym_f))], &asym_v), ERR_AGG_ALIAS);

    // Partial field overwrite: ScalarPair ok; padded & Memory tuples fault UB.
    let c9 = Operand::Constant { ty: U32_TY, lit: ConstLit::Scalar { bits: 9 } };
    let ok_rv = agg_t(vec![cpf(1, &[(0, s_tup)]), c9.clone()]);
    assert_eq!(ret_val(run_v2(asym_t, vec![set(1, ok_rv)], &asym_v)), Val::Unit);
    let pc_t = vec![Ty::Unit, tup(vec![mem_p.clone(), U32_TY])];
    let pc_rv = agg_t(vec![cpf(1, &[(0, mem_p)]), c9.clone()]);
    let pc_out = run_v2(pc_t, vec![set(1, pc_rv)], &tv(vec![val_mp, sc(IntWidth::I32, 3)]));
    out_ub(pc_out, UbClass::ConservativeOverlappingAssignCopy, ERR_AGG_OVLP);
    let pm_rv = agg_t(vec![cpf(1, &[(0, mid_t)]), c9]);
    let pm_out = run_v2(vec![Ty::Unit, top_t], vec![set(1, pm_rv)], &top_v);
    out_ub(pm_out, UbClass::OverlappingMemoryCopy, ERR_AGG_OVLP);

    // Forced indirect `OverflowPair(I32)`: self-copy UB, disjoint allocs, and
    // adjacent `[0..4)` vs `[4..5)` field rebuild.
    let ovf32 = ovf(IntWidth::I32);
    let ovf_v = tv(vec![sc(IntWidth::I32, 42), Val::Bool(true)]);
    let ovf_one = std::slice::from_ref(&ovf_v);
    let f_self = run_forced(vec![Ty::Unit, ovf32.clone()], vec![set(1, use_l(1))], ovf_one, &[1]);
    out_ub(f_self, UbClass::OverlappingMemoryCopy, ERR_USE_OVLP);
    let disj_ts = vec![Ty::Unit, ovf32.clone(), ovf32.clone()];
    let d_in = [ovf_v.clone(), ovf_v.clone()];
    assert_eq!(ret_val(run_forced(disj_ts, vec![set(1, use_l(2))], &d_in, &[1, 2])), Val::Unit);
    let reb_rv = agg_t(vec![cpf(1, &[(0, U32_TY)]), cpf(1, &[(1, Ty::Bool)])]);
    let reb_ts = vec![ovf32.clone(), ovf32];
    let reb = run_forced(reb_ts, vec![set(1, reb_rv), set(0, use_l(1))], ovf_one, &[1]);
    assert_eq!(ret_val(reb), ovf_v);
}
