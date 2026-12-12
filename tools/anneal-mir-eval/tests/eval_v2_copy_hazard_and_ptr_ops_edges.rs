// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration edge tests for Profile v2 copy-hazard checks, pointer
//! offsets, local promotion, `Downcast` projections, `eval_rvalue_v2`,
//! `CoreCallOp`, and `SwitchInt` target evaluation.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AggregateKind, AllocByte, Allocation, BinOp, Block, Body, CallerMemory, CastKind, ConstLit,
    CoreCallOp, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, Mutability, Operand, Outcome,
    PanicStrategy, Place, Program, ProjectionElem, PtrVal, Rvalue, ScalarVal, Scope, Statement,
    TargetEndian, TerminalOut, Terminator, Ty, UbClass, UnOp, UnwindAction, Val, WitnessClass,
    encode_val, eval_body_with_caller_mem,
};

const U8_T: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U16_T: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U32_T: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const USZ_T: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const ISZ_T: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
const OVF_U32: Ty = Ty::OverflowPair(IntTy { width: IntWidth::I32, signed: false });
const SH: Mutability = Mutability::Shared;
const MU: Mutability = Mutability::Mut;
const CFG: EvalConfig = EvalConfig::profile_v2(TargetEndian::Little);

fn ptr_t(m: Mutability, pt: Ty) -> Ty {
    Ty::RawPtr { mutability: m, pointee: Box::new(pt) }
}
fn ref_t(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}
fn slc_t(e: Ty) -> Ty {
    Ty::Slice { elem: Box::new(e) }
}
fn opt_t(t: Ty) -> Ty {
    Ty::Option { elem: Box::new(t) }
}
fn pv(alloc_id: Option<u64>, offset_bytes: u64) -> PtrVal {
    PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }
}
fn cp(l: u32) -> Operand {
    Operand::Copy { local: l, projection: Vec::new() }
}
fn cpp(l: u32, p: Vec<ProjectionElem>) -> Operand {
    Operand::Copy { local: l, projection: p }
}
fn mv(l: u32) -> Operand {
    Operand::Move { local: l, projection: Vec::new() }
}
fn cu(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn isz(v: i64) -> Operand {
    cu(ISZ_T, u128::from(v as u64))
}
fn fld(field_idx: u32, ty: Ty) -> ProjectionElem {
    ProjectionElem::Field { field_idx, ty }
}
fn asgn(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn asgn_d(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: vec![ProjectionElem::Deref], value }
}
fn ruse(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}
fn i2p(t: Ty, a: u128) -> Statement {
    asgn(1, Rvalue::Cast { cast_kind: CastKind::IntToPtr, operand: cu(USZ_T, a), ty: t })
}
fn off_rv(l: u32, r: Operand) -> Rvalue {
    Rvalue::Binary { op: BinOp::Offset, left: cp(l), right: r }
}
fn blk(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}
fn run(ac: usize, tys: Vec<Ty>, blks: Vec<Block>, a: &[Val], cm: CallerMemory) -> Outcome {
    let id = "t".to_string();
    let b = Body { arg_count: ac, is_unsafe: true, local_tys: tys, blocks: blks, identity: id };
    let roots = BTreeSet::from(["t".into()]);
    let p = Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies: vec![b],
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 2,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
    };
    eval_body_with_caller_mem(&p, 0, a, cm, 256, &CFG).outcome
}
fn runs(ac: usize, tys: Vec<Ty>, s: Vec<Statement>, a: &[Val], cm: CallerMemory) -> Outcome {
    run(ac, tys, vec![blk(s, Terminator::Ret)], a, cm)
}
fn r0(tys: Vec<Ty>, s: Vec<Statement>) -> Outcome {
    runs(0, tys, s, &[], CallerMemory::default())
}
fn r1(tys: Vec<Ty>, s: Vec<Statement>, v: Val) -> Outcome {
    runs(1, tys, s, &[v], CallerMemory::default())
}
fn cc(ac: usize, tys: Vec<Ty>, st: Vec<Statement>, t: Terminator, m: CallerMemory) -> Outcome {
    run(ac, tys, vec![blk(st, t), blk(vec![], Terminator::Ret)], &[], m)
}
fn cc1(tys: Vec<Ty>, st: Vec<Statement>, t: Terminator, a: Val, m: CallerMemory) -> Outcome {
    run(1, tys, vec![blk(st, t), blk(vec![], Terminator::Ret)], &[a], m)
}
fn ccall(op: CoreCallOp, args: Vec<Operand>) -> Terminator {
    let unwind = UnwindAction::Continue;
    Terminator::CoreCall { op, args, dst: Place::local(0), target: Some(1), unwind }
}
#[track_caller]
fn ret(o: Outcome, exp: Val) {
    match o {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => assert_eq!(ret, exp),
        other => panic!("expected Returned({exp:?}), got {other:?}"),
    }
}
#[track_caller]
fn fault(o: Outcome) -> FaultDetail {
    match o {
        Outcome::Fault(d) => d,
        other => panic!("expected Fault, got {other:?}"),
    }
}
#[track_caller]
fn ub(o: Outcome, cls: Option<UbClass>, needle: &str) {
    let d = fault(o);
    assert_eq!((d.kind, d.ub_class), (FaultKind::Undefined, cls), "{d:?}");
    assert!(d.reason.contains(needle), "expected {needle:?} in {:?}", d.reason);
}
#[track_caller]
fn unsup(o: Outcome, needle: &str) {
    let d = fault(o);
    assert_eq!(d.kind, FaultKind::Unsupported, "{d:?}");
    assert!(d.reason.contains(needle), "expected {needle:?} in {:?}", d.reason);
}

#[test]
fn assign_copy_hazard_v2_self_overlap_aggregate_and_option_edges() {
    let tup3 = Ty::Tuple { fields: vec![U32_T, U32_T, U32_T] };
    let t3_v = Val::Tuple(vec![Val::u32(1), Val::u32(2), Val::u32(3)]);
    let ovf_v = Val::overflow_pair(ScalarVal::new(IntWidth::I32, false, 42), false);

    // Immediate `OverflowPair` / `Option<u32>` self-copy is conservative
    // (`ModelOnlyUnreplayed`); 3-tuple `UseRetag` self-copy is replayable.
    let d_ovf = fault(r1(vec![Ty::Unit, OVF_U32], vec![asgn(1, ruse(cp(1)))], ovf_v));
    assert_eq!(d_ovf.ub_class, Some(UbClass::ConservativeOverlappingAssignCopy));
    assert_eq!(d_ovf.witness_class(), Some(WitnessClass::ModelOnlyUnreplayed));

    let opt_v = Val::OptionVal(Some(Box::new(Val::u32(7))));
    let o_opt = r1(vec![Ty::Unit, opt_t(U32_T)], vec![asgn(1, ruse(cp(1)))], opt_v);
    ub(o_opt, Some(UbClass::ConservativeOverlappingAssignCopy), "Assign Use");

    let rt = vec![asgn(1, Rvalue::UseRetag { operand: cp(1) })];
    let d_t3 = fault(r1(vec![Ty::Unit, tup3.clone()], rt, t3_v.clone()));
    assert_eq!(d_t3.ub_class, Some(UbClass::OverlappingMemoryCopy));
    assert_eq!(d_t3.witness_class(), Some(WitnessClass::ReplayableMiriUb));

    // Field-0 write aliasing later field-0 read (`Unsupported`) vs nested
    // `MemoryCopy` field-0 self-copy (`OverlappingMemoryCopy`).
    let f0 = vec![fld(0, U32_T)];
    let flds = vec![cu(U32_T, 9), cpp(1, f0.clone()), cu(U32_T, 3)];
    let agg = Rvalue::AggregateTuple { fields: flds };
    unsup(r1(vec![Ty::Unit, tup3.clone()], vec![asgn(1, agg)], t3_v.clone()), "subsequent");

    let nest_t = Ty::Tuple { fields: vec![tup3.clone(), U32_T] };
    let nest_v = Val::Tuple(vec![t3_v, Val::u32(9)]);
    let sf = Rvalue::AggregateTuple { fields: vec![cpp(1, vec![fld(0, tup3)]), cu(U32_T, 2)] };
    let o_sf = r1(vec![Ty::Unit, nest_t], vec![asgn(1, sf)], nest_v);
    ub(o_sf, Some(UbClass::OverlappingMemoryCopy), "Aggregate field write");

    let zst = Rvalue::Aggregate { aggregate_kind: AggregateKind::Tuple, fields: vec![] };
    ret(r0(vec![Ty::Unit], vec![asgn(0, zst)]), Val::Unit);
    let tup2 = Ty::Tuple { fields: vec![U32_T, U32_T] };
    let t2_v = Val::Tuple(vec![Val::u32(4), Val::u32(5)]);
    let ak = AggregateKind::Tuple;
    let t2_a = Rvalue::Aggregate { aggregate_kind: ak, fields: vec![cu(U32_T, 1), cpp(1, f0)] };
    unsup(r1(vec![Ty::Unit, tup2], vec![asgn(1, t2_a)], t2_v), "subsequent operand");
}

#[test]
fn ptr_offset_v2_signed_bounds_provenance_and_deref_edges() {
    let mut b = encode_val(TargetEndian::Little, &U32_T, &Val::u32(10), true).unwrap();
    b.extend(encode_val(TargetEndian::Little, &U32_T, &Val::u32(20), true).unwrap());
    let b_dead = vec![AllocByte::Init { byte: 7, prov: None }; 4];
    let cm = CallerMemory {
        allocations: vec![
            Allocation { alloc_id: 1, align_log2: 2, mutability: MU, bytes: b, live: true },
            Allocation { alloc_id: 2, align_log2: 0, mutability: SH, bytes: b_dead, live: false },
        ],
    };
    let (p_u32, p_u8, p_zst) = (ptr_t(MU, U32_T), ptr_t(SH, U8_T), ptr_t(MU, Ty::Unit));
    let (p1_4, p1_0) = (Val::Ptr(pv(Some(1), 4)), Val::Ptr(pv(Some(1), 0)));
    let p_dead = Val::Ptr(pv(Some(2), 4));

    let drf = vec![ProjectionElem::Deref];
    let ok_s = vec![
        asgn(2, off_rv(1, isz(-1))),
        asgn_d(2, ruse(cu(U32_T, 99))),
        asgn(3, off_rv(2, cu(USZ_T, 1))),
        asgn(0, ruse(cpp(3, drf))),
    ];
    let lt = vec![U32_T, p_u32.clone(), p_u32.clone(), p_u32.clone()];
    ret(runs(1, lt, ok_s, &[p1_4], cm.clone()), Val::u32(20));

    let off = |t: Ty, cnt: Operand, p: Val, m: CallerMemory| {
        runs(1, vec![t.clone(), t], vec![asgn(0, off_rv(1, cnt))], &[p], m)
    };
    let oo = Some(UbClass::PtrOffsetOverflowOrOob);
    ub(off(p_u32.clone(), isz(-1), p1_0, cm.clone()), oo, "out of bounds");
    ub(off(p_u8.clone(), isz(i64::MIN), p_dead.clone(), cm.clone()), oo, "isize::MAX");
    ub(off(p_u8.clone(), isz(-1), p_dead, cm), oo, "dead allocation");
    let np0 = Val::Ptr(pv(None, 8));
    ret(off(p_u8.clone(), isz(0), np0.clone(), CallerMemory::default()), np0);
    unsup(off(p_u32, cu(U32_T, 1), Val::Ptr(pv(None, 0)), CallerMemory::default()), "isize");

    // `delta == 0` (`*mut ()`) vs `delta > 0` (`*const u8`) on raw `IntToPtr`.
    let np = |t: Ty| r0(vec![t.clone(), t.clone()], vec![i2p(t, 8), asgn(0, off_rv(1, isz(-1)))]);
    ub(np(p_zst.clone()), Some(UbClass::ZeroOffsetDeadOrOobPtr), "provenance-free");
    ub(np(p_u8), oo, "provenance-free");

    let zw = |a| {
        let z_cst = Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized };
        r0(vec![Ty::Unit, p_zst.clone()], vec![i2p(p_zst.clone(), a), asgn_d(1, ruse(z_cst))])
    };
    ub(zw(0), Some(UbClass::ZstNullRawPtrDeref), "null pointer");
    ret(zw(4), Val::Unit);
}

#[test]
fn promote_local_to_memory_and_option_projection_edges() {
    let (p_u32, pm_u32) = (ptr_t(SH, U32_T), ptr_t(MU, U32_T));
    let addr = |m, l| Rvalue::AddressOf { mutability: m, place: Place::local(l) };
    let drf = vec![ProjectionElem::Deref];

    let dead = vec![
        Statement::StorageLive { local: 1 },
        Statement::StorageDead { local: 1 },
        asgn(0, addr(SH, 1)),
    ];
    ub(r0(vec![p_u32.clone(), U32_T], dead), Some(UbClass::DeadLocalAccess), "storage-dead");

    let moved_p = vec![
        asgn(1, ruse(cu(U32_T, 5))),
        asgn(2, ruse(mv(1))),
        asgn(3, addr(SH, 1)),
        asgn(0, ruse(cpp(3, drf.clone()))),
    ];
    let o_mv = r0(vec![U32_T, U32_T, U32_T, p_u32.clone()], moved_p);
    ub(o_mv, Some(UbClass::MoveDeinitLocalRead), "uninitialized");

    let alias_p = vec![
        asgn(1, ruse(cu(U32_T, 11))),
        asgn(2, addr(MU, 1)),
        asgn(3, addr(SH, 1)),
        asgn_d(2, ruse(cu(U32_T, 55))),
        asgn(0, ruse(cpp(3, drf))),
    ];
    ret(r0(vec![U32_T, U32_T, pm_u32, p_u32], alias_p), Val::u32(55));

    let tup2 = Ty::Tuple { fields: vec![U32_T, U32_T] };
    let partial = vec![
        asgn(1, Rvalue::AggregateTuple { fields: vec![cu(U32_T, 1), cu(U32_T, 2)] }),
        asgn(2, ruse(Operand::Move { local: 1, projection: vec![fld(0, U32_T)] })),
        asgn(0, ruse(cp(1))),
    ];
    let o_part = r0(vec![tup2.clone(), tup2, U32_T], partial);
    ub(o_part, Some(UbClass::MoveDeinitLocalRead), "partially moved tuple");

    let dc = |v: u64, ty: Ty| vec![ProjectionElem::Downcast { variant_idx: v }, fld(0, ty)];
    let some77 = Val::OptionVal(Some(Box::new(Val::u32(77))));
    let op = |p, v| r1(vec![U32_T, opt_t(U32_T)], vec![asgn(0, ruse(cpp(1, p)))], v);
    ret(op(dc(1, U32_T), some77.clone()), Val::u32(77));
    ub(op(dc(1, U32_T), Val::OptionVal(None)), Some(UbClass::InactiveOptionPayloadRead), "None");
    unsup(op(dc(0, U32_T), some77), "variant 1");
    unsup(op(vec![ProjectionElem::Downcast { variant_idx: 1 }], Val::OptionVal(None)), "field 0");
    let st_z = vec![asgn(0, ruse(cpp(1, dc(1, Ty::Unit))))];
    let oz = r1(vec![Ty::Unit, opt_t(Ty::Unit)], st_z, Val::OptionVal(None));
    ub(oz, Some(UbClass::ZstOptionNonePayloadRead), "on None");

    let r_to = vec![
        asgn(1, Rvalue::AggregateRangeTo { elem_ty: USZ_T, end: cu(USZ_T, 12) }),
        asgn(0, ruse(cpp(1, vec![fld(0, USZ_T)]))),
    ];
    ret(r0(vec![USZ_T, Ty::RangeTo { elem: Box::new(USZ_T) }], r_to), Val::usize_val(12));
}

#[test]
fn rvalue_core_call_and_switch_int_v2_edges() {
    let cm0 = CallerMemory::default();
    let b4 = vec![AllocByte::Init { byte: 3, prov: None }; 4];
    let a1 = Allocation { alloc_id: 1, align_log2: 2, mutability: SH, bytes: b4, live: true };
    let cm_live = CallerMemory { allocations: vec![a1] };

    let (ru, r_u32, p1) = (
        vec![asgn(0, Rvalue::Use { operand: cp(1), with_retag: true })],
        ref_t(SH, U32_T),
        Val::Ptr(pv(Some(1), 0)),
    );
    let r_arg = core::slice::from_ref(&p1);
    unsup(runs(1, vec![r_u32.clone(), r_u32], ru, r_arg, cm_live.clone()), "UseRetag");

    let (p_m, p_s) = (ptr_t(MU, U32_T), ptr_t(SH, U32_T));
    let cast_m = Rvalue::Cast { cast_kind: CastKind::PtrToPtr, operand: cp(1), ty: p_m.clone() };
    unsup(r0(vec![p_m, p_s.clone()], vec![i2p(p_s.clone(), 4), asgn(0, cast_m)]), "*const T");

    let (rs16, rs8) = (ptr_t(SH, slc_t(U16_T)), ptr_t(SH, slc_t(U8_T)));
    let cw = Rvalue::Cast { cast_kind: CastKind::PtrToPtr, operand: cp(1), ty: rs16.clone() };
    unsup(r1(vec![rs16, rs8], vec![asgn(0, cw)], Val::slice_ptr(pv(None, 0), 2)), "slice");

    let pmo = Rvalue::Unary { op: UnOp::PtrMetadata, operand: cp(1) };
    let pm_st = vec![i2p(p_s.clone(), 4), asgn(0, pmo.clone())];
    ret(r0(vec![Ty::Unit, p_s.clone()], pm_st.clone()), Val::Unit);
    unsup(r0(vec![U32_T, p_s.clone()], pm_st), "unit destination");
    let (str_t, s3) = (ref_t(SH, Ty::Str), Val::slice_ptr(pv(Some(1), 0), 3));
    let runs_l = |t, a: Val| runs(1, t, vec![asgn(0, pmo.clone())], &[a], cm_live.clone());
    ret(runs_l(vec![USZ_T, str_t.clone()], s3.clone()), Val::usize_val(3));
    unsup(runs_l(vec![U32_T, str_t], s3), "must be usize");

    let (rt_t, rf_t) =
        (Ty::RangeTo { elem: Box::new(USZ_T) }, Ty::RangeFrom { elem: Box::new(USZ_T) });
    let s_ptr = Val::slice_ptr(pv(Some(1), 0), 4);
    let (sh_slc, mu_slc) = (ref_t(SH, slc_t(U8_T)), ref_t(MU, slc_t(U8_T)));
    let r_to = asgn(2, Rvalue::AggregateRangeTo { elem_ty: USZ_T, end: cu(USZ_T, 2) });
    let r_fr = asgn(2, Rvalue::AggregateRangeFrom { elem_ty: USZ_T, start: cu(USZ_T, 1) });
    let sl = |ot: Ty, rt: Ty, rs: Statement, op: CoreCallOp| {
        let t = ccall(op, vec![cp(1), mv(2)]);
        cc1(vec![ot, sh_slc.clone(), rt], vec![rs], t, s_ptr.clone(), cm_live.clone())
    };
    let (gto, gfr) = (CoreCallOp::SliceGetUncheckedRangeTo, CoreCallOp::SliceGetUncheckedRangeFrom);
    ub(sl(mu_slc.clone(), rt_t.clone(), r_to.clone(), gto.clone()), None, "cannot produce &mut");
    ret(sl(sh_slc.clone(), rt_t, r_to, gto), Val::slice_ptr(pv(Some(1), 0), 2));
    ub(sl(mu_slc, rf_t, r_fr, gfr), None, "cannot produce &mut");
    let sl_c = ccall(CoreCallOp::SliceLen, vec![cp(1)]);
    unsup(cc1(vec![U32_T, sh_slc], vec![], sl_c, s_ptr, cm_live.clone()), "must be usize");

    let pa = |m, pt: Ty| {
        let args = vec![cp(1), cu(USZ_T, 1)];
        let op = CoreCallOp::PtrAdd { mutability: m, pointee: pt.clone() };
        cc1(vec![ptr_t(m, pt), p_s.clone()], vec![], ccall(op, args), p1.clone(), cm_live.clone())
    };
    ret(pa(SH, U32_T), Val::Ptr(pv(Some(1), 4)));
    unsup(pa(MU, U32_T), "type mismatch");

    let sub = ccall(CoreCallOp::UsizeUncheckedSub, vec![cu(USZ_T, 5), cu(USZ_T, 3)]);
    ret(cc(0, vec![USZ_T], vec![], sub.clone(), cm0.clone()), Val::usize_val(2));
    unsup(cc(0, vec![U32_T], vec![], sub, cm0.clone()), "must be usize");
    let sub_u = ccall(CoreCallOp::UsizeUncheckedSub, vec![cu(USZ_T, 3), cu(USZ_T, 5)]);
    let uao = Some(UbClass::UncheckedArithOverflow);
    ub(cc(0, vec![USZ_T], vec![], sub_u, cm0.clone()), uao, "underflow");

    let none_s =
        vec![asgn(1, Rvalue::AggregateOption { variant_idx: 0, inner_ty: U32_T, payload: None })];
    let unwr = ccall(CoreCallOp::OptionUnwrap { inner: U32_T }, vec![mv(1)]);
    unsup(cc(0, vec![U32_T, opt_t(U32_T)], none_s, unwr, cm0.clone()), "on None panics");
    let (r_u8, pl) = (ref_t(SH, U8_T), Some(Box::new(mv(2))));
    let ao_s = Rvalue::AggregateOption { variant_idx: 1, inner_ty: r_u8.clone(), payload: pl };
    let r3 = Rvalue::Ref { mutability: SH, place: Place::local(3) };
    let (sl3, sd3) = (Statement::StorageLive { local: 3 }, Statement::StorageDead { local: 3 });
    let dng = vec![sl3, asgn(3, ruse(cu(U8_T, 9))), asgn(2, r3), asgn(1, ao_s), sd3];
    let unwr_d = ccall(CoreCallOp::OptionUnwrap { inner: r_u8.clone() }, vec![mv(1)]);
    let ts_d = vec![r_u8.clone(), opt_t(r_u8.clone()), r_u8, U8_T];
    ub(cc(0, ts_d, dng, unwr_d, cm0.clone()), Some(UbClass::InvalidReferenceProduced), "dangling");

    let sw = |op, tgts| {
        let t = Terminator::SwitchInt { operand: op, targets: tgts, otherwise: 1 };
        run(0, vec![Ty::Unit], vec![blk(vec![], t), blk(vec![], Terminator::Ret)], &[], cm0.clone())
    };
    let (ch, sics) = (u128::from('a' as u32), Some(UbClass::SyntheticInvalidConstOrSwitch));
    unsup(sw(cu(U8_T, 1), vec![(256, 1)]), "exceeds operand width");
    unsup(sw(cu(Ty::Bool, 1), vec![(256, 1)]), "exceeds 8 bits");
    ub(sw(cu(Ty::Bool, 1), vec![(2, 1)]), sics, "boolean bit pattern");
    ub(sw(cu(Ty::Char, ch), vec![(0xD800, 1)]), sics, "char scalar");
    unsup(sw(cu(Ty::Char, ch), vec![(1u128 << 32, 1)]), "exceeds 32 bits");

    let ovf_v = Val::overflow_pair(ScalarVal::new(IntWidth::I32, false, 1), false);
    let sw_t = Terminator::SwitchInt { operand: cp(1), targets: vec![(0, 1)], otherwise: 1 };
    let sw_b = vec![blk(vec![], sw_t), blk(vec![], Terminator::Ret)];
    unsup(run(1, vec![Ty::Unit, OVF_U32], sw_b, &[ovf_v], cm0), "non-scalar primitive");
}
