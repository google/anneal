// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration edge tests for Profile v2 place destination resolution/writes,
//! `read_place_v2`, pointer casts, reborrows, `&raw` places, and
//! `Discriminant` rvalues across enums, `Ordering`, and `Option`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    Allocation, Block, Body, CallerMemory, CastKind, ConstLit, EnumTagRepr, EnumTy, EvalConfig,
    FaultDetail, FaultKind, IntTy, IntWidth, Mutability, Operand, OrderingVal, Outcome,
    PanicStrategy, Place, Program, ProjectionElem, PtrVal, Rvalue, Scope, Statement, TargetEndian,
    TerminalOut, Terminator, Ty, UbClass, Val, encode_val, eval_body_with_caller_mem,
};

const U8_T: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const I8_T: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });
const U16_T: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U32_T: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const ISZ_T: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
const SH: Mutability = Mutability::Shared;
const MU: Mutability = Mutability::Mut;
const CFG: EvalConfig = EvalConfig::profile_v2(TargetEndian::Little);

fn ptr_ty(m: Mutability, pt: Ty) -> Ty {
    Ty::RawPtr { mutability: m, pointee: Box::new(pt) }
}
fn ref_ty(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}
fn slice_ty(elem: Ty) -> Ty {
    Ty::Slice { elem: Box::new(elem) }
}
fn opt_ty(elem: Ty) -> Ty {
    Ty::Option { elem: Box::new(elem) }
}
fn tuple_ty(fields: Vec<Ty>) -> Ty {
    Ty::Tuple { fields }
}
fn ptr_val(alloc_id: Option<u64>, offset_bytes: u64) -> PtrVal {
    PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }
}
fn copy_op(local: u32, projection: Vec<ProjectionElem>) -> Operand {
    Operand::Copy { local, projection }
}
fn move_op(local: u32, projection: Vec<ProjectionElem>) -> Operand {
    Operand::Move { local, projection }
}
fn const_u(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn field_elem(field_idx: u32, ty: Ty) -> ProjectionElem {
    ProjectionElem::Field { field_idx, ty }
}
fn assign_local(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn assign_deref(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: vec![ProjectionElem::Deref], value }
}
fn use_val(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}
fn run_stmts(ac: usize, lt: Vec<Ty>, st: Vec<Statement>, a: &[Val], cm: CallerMemory) -> Outcome {
    let blk = Block { statements: st, terminator: Terminator::Ret, cleanup: false };
    let body = Body {
        arg_count: ac,
        is_unsafe: true,
        local_tys: lt,
        blocks: vec![blk],
        identity: "t".into(),
    };
    let prog = Program {
        scope: Scope::SelectedUnit {
            roots: BTreeSet::from(["t".into()]),
            instantiations: BTreeSet::new(),
        },
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 2,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
    };
    eval_body_with_caller_mem(&prog, 0, a, cm, 256, &CFG).outcome
}
fn run0(local_tys: Vec<Ty>, stmts: Vec<Statement>) -> Outcome {
    run_stmts(0, local_tys, stmts, &[], CallerMemory::default())
}
fn run1(local_tys: Vec<Ty>, stmts: Vec<Statement>, arg: Val, mem: CallerMemory) -> Outcome {
    run_stmts(1, local_tys, stmts, &[arg], mem)
}
#[track_caller]
fn check_ret(outcome: Outcome, expected: Val) {
    match outcome {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => assert_eq!(ret, expected),
        other => panic!("expected Returned({expected:?}), got {other:?}"),
    }
}
#[track_caller]
fn expect_fault(outcome: Outcome) -> FaultDetail {
    match outcome {
        Outcome::Fault(detail) => detail,
        other => panic!("expected Fault, got {other:?}"),
    }
}
#[track_caller]
fn check_ub(outcome: Outcome, cls: Option<UbClass>, needle: &str) {
    let detail = expect_fault(outcome);
    assert_eq!((detail.kind, detail.ub_class), (FaultKind::Undefined, cls), "{detail:?}");
    assert!(detail.reason.contains(needle), "expected {needle:?} in {:?}", detail.reason);
}
#[track_caller]
fn check_unsup(outcome: Outcome, needle: &str) {
    let detail = expect_fault(outcome);
    assert_eq!(detail.kind, FaultKind::Unsupported, "{detail:?}");
    assert!(detail.reason.contains(needle), "expected {needle:?} in {:?}", detail.reason);
}

#[test]
fn dest_place_v2_store_refusals_and_zst_alloc_edges() {
    let cm0 = CallerMemory::default();
    let b4 = encode_val(TargetEndian::Little, &U32_T, &Val::u32(7), true).unwrap();
    let a1 =
        Allocation { alloc_id: 1, align_log2: 2, mutability: SH, bytes: b4.clone(), live: true };
    let a2 = Allocation { alloc_id: 2, align_log2: 2, mutability: MU, bytes: b4, live: false };
    let cm = CallerMemory { allocations: vec![a1, a2] };
    let (pm_u32, ps_u32, pm_unit) = (ptr_ty(MU, U32_T), ptr_ty(SH, U32_T), ptr_ty(MU, Ty::Unit));
    let z_cst = Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized };
    let p_a1 = Val::Ptr(ptr_val(Some(1), 0));

    // Shared/const stores fault; dead, uninit, and invalid places fail.
    let wr_1 = vec![assign_deref(1, use_val(const_u(U32_T, 1)))];
    let o_sh = run1(vec![Ty::Unit, ref_ty(SH, U32_T)], wr_1.clone(), p_a1.clone(), cm.clone());
    check_ub(o_sh, None, "shared");
    check_ub(run1(vec![Ty::Unit, ps_u32], wr_1.clone(), p_a1.clone(), cm.clone()), None, "*const");

    let (sl1, sd1) = (Statement::StorageLive { local: 1 }, Statement::StorageDead { local: 1 });
    let dead_wr = vec![sl1, sd1, assign_deref(1, use_val(const_u(U32_T, 1)))];
    check_ub(run0(vec![Ty::Unit, pm_u32.clone()], dead_wr), Some(UbClass::DeadLocalAccess), "dead");
    check_ub(run0(vec![Ty::Unit, pm_u32.clone()], wr_1), Some(UbClass::UninitLocalRead), "uninit");
    let mis_wr = vec![assign_deref(1, use_val(const_u(U8_T, 1)))];
    check_unsup(
        run1(vec![Ty::Unit, pm_u32.clone()], mis_wr, p_a1.clone(), cm.clone()),
        "disagrees",
    );
    let bad_p = vec![field_elem(0, U32_T)];
    let bp = Statement::Assign { local: 0, projection: bad_p, value: use_val(const_u(U32_T, 1)) };
    check_unsup(run0(vec![tuple_ty(vec![U32_T])], vec![bp]), "static type");

    // Provenance-free null/non-null vs unknown/dead/immutable allocations.
    let wr_p =
        |pt, op, ptr: Val, m| run1(vec![Ty::Unit, pt], vec![assign_deref(1, use_val(op))], ptr, m);
    let u32_1 = const_u(U32_T, 1);
    let o_np8 = wr_p(pm_unit.clone(), z_cst.clone(), Val::Ptr(ptr_val(None, 8)), cm0.clone());
    check_ret(o_np8, Val::Unit);
    let wr_ub = |pt, op, aid, off, m, cls, msg| {
        check_ub(wr_p(pt, op, Val::Ptr(ptr_val(aid, off)), m), Some(cls), msg);
    };
    let nnp = UbClass::NullOrNoProvPtrAccess;
    wr_ub(
        pm_unit.clone(),
        z_cst.clone(),
        None,
        0,
        cm0.clone(),
        UbClass::ZstNullRawPtrDeref,
        "null",
    );
    wr_ub(pm_u32.clone(), u32_1.clone(), None, 0, cm0.clone(), nnp, "null");
    wr_ub(pm_u32.clone(), u32_1.clone(), None, 8, cm0.clone(), nnp, "prov");
    wr_ub(pm_unit, z_cst, Some(99), 0, cm0, UbClass::ZstProvenanceDeadOrOob, "unknown");
    let dng = UbClass::DanglingOrUnknownAllocAccess;
    wr_ub(pm_u32.clone(), u32_1.clone(), Some(99), 0, cm.clone(), dng, "unknown");
    wr_ub(pm_u32.clone(), u32_1.clone(), Some(2), 0, cm.clone(), dng, "dangling");
    wr_ub(pm_u32, u32_1, Some(1), 0, cm, UbClass::WriteToReadOnlyMemory, "pointer to immutable");

    // Full `PartialTuple` overwrite resets slot and clears `moved`.
    let tup2 = tuple_ty(vec![U32_T, U32_T]);
    let agg_12 = Rvalue::AggregateTuple { fields: vec![const_u(U32_T, 1), const_u(U32_T, 2)] };
    let agg_34 = Rvalue::AggregateTuple { fields: vec![const_u(U32_T, 3), const_u(U32_T, 4)] };
    let ovw = vec![
        assign_local(1, agg_12),
        assign_local(2, use_val(move_op(1, vec![field_elem(0, U32_T)]))),
        assign_local(1, agg_34),
        assign_local(0, use_val(copy_op(1, vec![]))),
    ];
    check_ret(
        run0(vec![tup2.clone(), tup2, U32_T], ovw),
        Val::Tuple(vec![Val::u32(3), Val::u32(4)]),
    );
}

#[test]
fn read_place_v2_partial_tuple_downcast_and_deref_edges() {
    let cm0 = CallerMemory::default();
    let tup2 = tuple_ty(vec![U32_T, U32_T]);
    let (f0, f1) = (vec![field_elem(0, U32_T)], vec![field_elem(1, U32_T)]);
    let agg_10 = Rvalue::AggregateTuple { fields: vec![const_u(U32_T, 10), const_u(U32_T, 20)] };
    let mk_t = assign_local(1, agg_10);

    // Partial tuple moves, copies, OOB, type mismatch, and full drain.
    let ts_3 = vec![U32_T, tup2.clone(), U32_T];
    let mv_f0 = assign_local(2, use_val(move_op(1, f0.clone())));
    let cp_f0 = assign_local(0, use_val(copy_op(1, f0.clone())));
    let mv_twice =
        vec![mk_t.clone(), mv_f0.clone(), assign_local(0, use_val(move_op(1, f0.clone())))];
    check_ub(run0(ts_3.clone(), mv_twice), Some(UbClass::MoveDeinitLocalRead), "already-moved");
    check_ub(
        run0(ts_3.clone(), vec![mk_t.clone(), mv_f0.clone(), cp_f0]),
        Some(UbClass::MoveDeinitLocalRead),
        "already-moved",
    );
    let oob_mv =
        vec![mk_t.clone(), assign_local(0, use_val(move_op(1, vec![field_elem(2, U32_T)])))];
    check_unsup(run0(vec![U32_T, tup2.clone()], oob_mv), "out of bounds");
    let bad_ty =
        vec![mk_t.clone(), assign_local(0, use_val(move_op(1, vec![field_elem(1, U8_T)])))];
    check_unsup(run0(vec![U8_T, tup2.clone()], bad_ty), "type mismatch");
    let mv_f1 = assign_local(2, use_val(move_op(1, f1)));
    let mv_all =
        vec![mk_t.clone(), mv_f0.clone(), mv_f1, assign_local(0, use_val(copy_op(1, vec![])))];
    check_ub(
        run0(vec![tup2.clone(), tup2.clone(), U32_T], mv_all),
        Some(UbClass::MoveDeinitLocalRead),
        "uninitialized",
    );

    let nest_t = tuple_ty(vec![tup2.clone(), U32_T]);
    let mk_n2 = assign_local(
        2,
        Rvalue::AggregateTuple { fields: vec![const_u(U32_T, 1), const_u(U32_T, 2)] },
    );
    let mk_n1 = assign_local(
        1,
        Rvalue::AggregateTuple { fields: vec![copy_op(2, vec![]), const_u(U32_T, 3)] },
    );
    let cp_nest = copy_op(1, vec![field_elem(0, tup2.clone()), field_elem(0, U32_T)]);
    let mv_n1 = assign_local(3, use_val(move_op(1, vec![field_elem(1, U32_T)])));
    let nest_s = vec![mk_n2, mk_n1, mv_n1, assign_local(0, use_val(cp_nest))];
    check_unsup(run0(vec![U32_T, nest_t, tup2.clone(), U32_T], nest_s), "nested field copy");

    // `Downcast` edges: move refusal, uninit local, `PartialTuple` slot.
    let dc1 = vec![ProjectionElem::Downcast { variant_idx: 1 }, field_elem(0, U32_T)];
    let some5 = Val::OptionVal(Some(Box::new(Val::u32(5))));
    let dc_mv_s = vec![assign_local(0, use_val(move_op(1, dc1.clone())))];
    check_unsup(run1(vec![U32_T, opt_ty(U32_T)], dc_mv_s, some5, cm0.clone()), "Move through");
    let dc_un_s = vec![assign_local(0, use_val(copy_op(1, dc1.clone())))];
    check_ub(run0(vec![U32_T, opt_ty(U32_T)], dc_un_s), Some(UbClass::UninitLocalRead), "Downcast");
    let dc_pt = vec![mk_t, mv_f0, assign_local(0, use_val(copy_op(1, dc1)))];
    check_unsup(run0(ts_3, dc_pt), "requires an immediate local");

    // `Deref` reads: null/no-prov ZST vs non-ZST, move, chained, ConstIndex.
    let (ps_u32, ps_unit) = (ptr_ty(SH, U32_T), ptr_ty(SH, Ty::Unit));
    let rd_p = |pt: Ty, ptr: Val| {
        let out_t = if pt == ps_unit { Ty::Unit } else { U32_T };
        let op = copy_op(1, vec![ProjectionElem::Deref]);
        run1(vec![out_t, pt], vec![assign_local(0, use_val(op))], ptr, cm0.clone())
    };
    let (np0, np8) = (Val::Ptr(ptr_val(None, 0)), Val::Ptr(ptr_val(None, 8)));
    check_ret(rd_p(ps_unit.clone(), np8.clone()), Val::Unit);
    check_ub(rd_p(ps_unit.clone(), np0.clone()), Some(UbClass::ZstNullRawPtrDeref), "null");
    check_ub(rd_p(ps_u32.clone(), np0), Some(UbClass::NullOrNoProvPtrAccess), "null");
    check_ub(rd_p(ps_u32.clone(), np8.clone()), Some(UbClass::NullOrNoProvPtrAccess), "prov");
    let mv_drf = vec![assign_local(0, use_val(move_op(1, vec![ProjectionElem::Deref])))];
    check_unsup(run1(vec![U32_T, ps_u32.clone()], mv_drf, np8.clone(), cm0.clone()), "Move");
    let ch_op = copy_op(1, vec![ProjectionElem::Deref, field_elem(0, U32_T)]);
    check_unsup(
        run1(vec![U32_T, ps_u32], vec![assign_local(0, use_val(ch_op))], np8, cm0),
        "chained",
    );
    let cidx = ProjectionElem::ConstantIndex { offset: 0, min_length: 1, from_end: false };
    let ci_s = vec![assign_local(0, use_val(copy_op(1, vec![cidx])))];
    check_unsup(run0(vec![U32_T, tup2], ci_s), "unsupported place");
}

#[test]
fn ptr_cast_reborrow_and_address_of_v2_edges() {
    let b4 = encode_val(TargetEndian::Little, &U32_T, &Val::u32(99), true).unwrap();
    let a1 =
        Allocation { alloc_id: 1, align_log2: 2, mutability: MU, bytes: b4.clone(), live: true };
    let a2 = Allocation { alloc_id: 2, align_log2: 0, mutability: MU, bytes: b4, live: true };
    let cm = CallerMemory { allocations: vec![a1, a2] };
    let (p1, s2) = (Val::Ptr(ptr_val(Some(1), 0)), Val::slice_ptr(ptr_val(Some(2), 0), 4));
    let (ps_u32, pm_u32, ps_u8) = (ptr_ty(SH, U32_T), ptr_ty(MU, U32_T), ptr_ty(SH, U8_T));
    let (ps_sl8, pm_sl8) = (ptr_ty(SH, slice_ty(U8_T)), ptr_ty(MU, slice_ty(U8_T)));
    let ps_sl16 = ptr_ty(SH, slice_ty(U16_T));

    let cast_p = |st: Ty, dt: Ty, v: Val| {
        let rv = Rvalue::Cast {
            cast_kind: CastKind::PtrToPtr,
            operand: copy_op(1, vec![]),
            ty: dt.clone(),
        };
        run1(vec![dt, st], vec![assign_local(0, rv)], v, cm.clone())
    };
    check_unsup(cast_p(ps_u32.clone(), pm_u32.clone(), p1.clone()), "*const T -> *mut T");
    check_ret(cast_p(pm_u32.clone(), ps_u32.clone(), p1.clone()), p1.clone());
    check_ret(cast_p(pm_sl8, ps_sl8.clone(), s2.clone()), s2.clone());
    check_unsup(cast_p(ps_sl8, ps_sl16, s2), "matching slice element");

    // `eval_ref_rvalue_v2`: `&mut *shared`, `&*mut`, dead/uninit, dst mismatch.
    let (rs_u32, rm_u32, rs_u8) = (ref_ty(SH, U32_T), ref_ty(MU, U32_T), ref_ty(SH, U8_T));
    let drf_p = Place { local: 1, projection: vec![ProjectionElem::Deref] };
    let mk_ref = |m, pl| assign_local(0, Rvalue::Ref { mutability: m, place: pl });
    let rb1 =
        |dt: Ty, st: Ty, m, pl| run1(vec![dt, st], vec![mk_ref(m, pl)], p1.clone(), cm.clone());
    check_ub(rb1(rm_u32.clone(), rs_u32.clone(), MU, drf_p.clone()), None, "mutable reborrow");
    check_ret(rb1(rs_u32.clone(), rm_u32, SH, drf_p.clone()), p1.clone());
    let (sl1, sd1) = (Statement::StorageLive { local: 1 }, Statement::StorageDead { local: 1 });
    let t2 = |t: Ty| vec![t.clone(), t];
    let rb_st = vec![sl1.clone(), sd1.clone(), mk_ref(SH, drf_p.clone())];
    check_ub(run0(t2(rs_u32.clone()), rb_st), Some(UbClass::DeadLocalAccess), "dead");
    check_ub(
        run0(t2(rs_u32.clone()), vec![mk_ref(SH, drf_p.clone())]),
        Some(UbClass::UninitLocalRead),
        "uninit",
    );
    check_unsup(rb1(rs_u8, rs_u32.clone(), SH, drf_p), "disagrees");
    let bad_rp = Place { local: 1, projection: vec![field_elem(0, U32_T)] };
    check_unsup(run0(vec![rs_u32, U32_T], vec![mk_ref(SH, bad_rp)]), "unsupported Ref");

    // `eval_address_of_rvalue_v2`: `&raw mut *const`, dead/uninit, mismatch.
    let mk_ao = |m, pl| assign_local(0, Rvalue::AddressOf { mutability: m, place: pl });
    let ao_p = Place { local: 1, projection: vec![ProjectionElem::Deref] };
    let ao1 =
        |dt: Ty, st: Ty, m, pl| run1(vec![dt, st], vec![mk_ao(m, pl)], p1.clone(), cm.clone());
    check_ub(ao1(pm_u32.clone(), ps_u32.clone(), MU, ao_p.clone()), None, "mutable raw");
    check_ret(ao1(ps_u32.clone(), pm_u32, SH, ao_p.clone()), p1.clone());
    let ao_st = vec![sl1, sd1, mk_ao(SH, ao_p.clone())];
    check_ub(run0(t2(ps_u32.clone()), ao_st), Some(UbClass::DeadLocalAccess), "dead");
    let ao_un = vec![mk_ao(SH, ao_p.clone())];
    check_ub(run0(t2(ps_u32.clone()), ao_un), Some(UbClass::UninitLocalRead), "uninit");
    check_unsup(ao1(ps_u8, ps_u32, SH, ao_p), "disagrees");
}

#[test]
fn discriminant_v2_enum_ordering_and_option_edges() {
    let cm0 = CallerMemory::default();
    let mk_ety = |id, dw, tr, d| EnumTy {
        id,
        discr_width: dw,
        discr_signed: false,
        tag_repr: tr,
        discriminants: d,
    };
    let zst_ety = mk_ety(1, IntWidth::I8, EnumTagRepr::ZeroSized, vec![7]);
    let sc_tag = IntTy { width: IntWidth::I8, signed: false };
    let sc_ety = mk_ety(2, IntWidth::I16, EnumTagRepr::Scalar(sc_tag), vec![10, 20]);
    let (zst_t, sc_t) = (Ty::Enum(zst_ety), Ty::Enum(sc_ety.clone()));
    let d_stmt = |p| vec![assign_local(0, Rvalue::Discriminant { place: p })];
    let p_1 = Place::local(1);
    let dr0 = |out, inp| run0(vec![out, inp], d_stmt(p_1.clone()));
    let dr1 = |out, inp, v| run1(vec![out, inp], d_stmt(p_1.clone()), v, cm0.clone());

    let proj_p = Place { local: 1, projection: vec![field_elem(0, U32_T)] };
    check_unsup(run0(vec![ISZ_T, opt_ty(U32_T)], d_stmt(proj_p)), "projected Discriminant");
    let (sl1, sd1) = (Statement::StorageLive { local: 1 }, Statement::StorageDead { local: 1 });
    let dead_d = vec![sl1, sd1, assign_local(0, Rvalue::Discriminant { place: p_1.clone() })];
    check_ub(run0(vec![I8_T, Ty::Ordering], dead_d), Some(UbClass::DeadLocalAccess), "dead");

    // Fresh ZST enum local (variant 0) returns sole tag; scalar enum reads/UB.
    check_ret(dr0(U8_T, zst_t), Val::u8(7));
    check_ub(dr0(U16_T, sc_t.clone()), Some(UbClass::UninitLocalRead), "scalar-tagged");
    check_ret(dr1(U16_T, sc_t, Val::EnumVal { ty: sc_ety, variant: 1 }), Val::u16(20));

    check_ub(dr0(I8_T, Ty::Ordering), Some(UbClass::UninitLocalRead), "Ordering");
    for (ord, expected) in
        [(OrderingVal::Less, 255u128), (OrderingVal::Equal, 0), (OrderingVal::Greater, 1)]
    {
        check_ret(dr1(I8_T, Ty::Ordering, Val::Ordering(ord)), Val::i8(expected as i8));
    }

    let opt_u = opt_ty(U32_T);
    check_ub(dr0(ISZ_T, opt_u.clone()), Some(UbClass::UninitLocalRead), "Option");
    check_unsup(dr1(U8_T, opt_u.clone(), Val::OptionVal(None)), "destination type invalid");
    check_ret(dr1(ISZ_T, opt_u.clone(), Val::OptionVal(None)), Val::isize_val(0));
    check_ret(dr1(ISZ_T, opt_u, Val::OptionVal(Some(Box::new(Val::u32(4))))), Val::isize_val(1));
}
