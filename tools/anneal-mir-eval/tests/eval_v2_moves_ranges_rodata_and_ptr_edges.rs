// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_mir_eval::eval` covering Profile v1
//! admission guards, Profile v2 `StorageLive`/`Index` guards,
//! `RangeTo`/`RangeFrom`/immediate `Option` projections, in-place aggregate
//! aliasing, slice alignment, `SliceGetUnchecked*`, `UsizeUncheckedSub`,
//! `BinOp::Offset`, ZST deref writes, and `PanicAbort` validation.

#![forbid(unsafe_code)]

use std::{collections::BTreeSet, slice};

use anneal_mir_eval::{
    AggregateKind, AllocByte, Allocation, BinOp, Block, Body, CallerMemory, ConstLit, CoreCallOp,
    EnumTagRepr, EnumTy, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, Mutability, Operand,
    Outcome, PanicStrategy, Place, Program, ProjectionElem, PtrVal, RodataByte, Rvalue, Scope,
    Statement, SysrootNumKind, SysrootNumOp, TargetEndian, TerminalOut, Terminator, Ty, UbClass,
    UnwindAction, Val, eval_body_with_caller_mem, validate_body_in_program,
};

const U8_INT: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U8_TY: Ty = Ty::Int(U8_INT);
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const ISIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
const SH: Mutability = Mutability::Shared;
const MU: Mutability = Mutability::Mut;
const DEREF: ProjectionElem = ProjectionElem::Deref;

fn ptr_ty(m: Mutability, pt: Ty) -> Ty {
    Ty::RawPtr { mutability: m, pointee: Box::new(pt) }
}
fn ref_ty(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}
fn sl_ty(m: Mutability, e: Ty) -> Ty {
    ref_ty(m, Ty::Slice { elem: Box::new(e) })
}
fn pv(alloc_id: Option<u64>, offset_bytes: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}
fn sv(alloc_id: Option<u64>, offset_bytes: u64, len: u64) -> Val {
    Val::slice_ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }, len)
}
fn cp(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn cproj(local: u32, projection: Vec<ProjectionElem>) -> Operand {
    Operand::Copy { local, projection }
}
fn sc(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn use_r(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}
fn agg(fields: Vec<Operand>) -> Rvalue {
    Rvalue::Aggregate { aggregate_kind: AggregateKind::Tuple, fields }
}
fn fld(field_idx: u32, ty: Ty) -> ProjectionElem {
    ProjectionElem::Field { field_idx, ty }
}
fn set(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn body_of(argc: usize, tys: Vec<Ty>, stmts: Vec<Statement>) -> Body {
    let blocks = vec![Block { statements: stmts, terminator: Terminator::Ret, cleanup: false }];
    Body { arg_count: argc, is_unsafe: false, local_tys: tys, blocks, identity: "entry".into() }
}
fn term_bb(argc: usize, tys: Vec<Ty>, stmts: Vec<Statement>, term: Terminator) -> Body {
    let b0 = Block { statements: stmts, terminator: term, cleanup: false };
    let b1 = Block { statements: vec![], terminator: Terminator::Ret, cleanup: false };
    let blocks = vec![b0, b1];
    Body { arg_count: argc, is_unsafe: false, local_tys: tys, blocks, identity: "entry".into() }
}
fn core_bb(
    argc: usize,
    tys: Vec<Ty>,
    s: Vec<Statement>,
    op: CoreCallOp,
    a: Vec<Operand>,
    tgt: Option<u32>,
) -> Body {
    let dst = Place::local(0);
    let t = Terminator::CoreCall { op, args: a, dst, target: tgt, unwind: UnwindAction::Continue };
    term_bb(argc, tys, s, t)
}
fn prog_of(v: u32, bodies: Vec<Body>) -> Program {
    let mut roots = BTreeSet::new();
    roots.insert("entry".into());
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: v,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
    }
}
fn run_v2(b: Body, args: &[Val], mem: &CallerMemory) -> Outcome {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    eval_body_with_caller_mem(&prog_of(2, vec![b]), 0, args, mem.clone(), 128, &cfg).outcome
}
fn mem_of(live: bool, m: Mutability, align_log2: u32, raw: &[u8]) -> CallerMemory {
    let bytes = raw.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect();
    CallerMemory {
        allocations: vec![Allocation { alloc_id: 1, align_log2, mutability: m, bytes, live }],
    }
}
fn ck_ub(b: Body, a: &[Val], m: &CallerMemory, ub: UbClass, c: &str) {
    match run_v2(b, a, m) {
        Outcome::Fault(FaultDetail { kind: FaultKind::Undefined, ub_class: Some(got), reason }) => {
            assert_eq!(got, ub, "{c}: {reason}");
        }
        other => panic!("{c}: expected UB {ub:?}, got {other:?}"),
    }
}
fn ck_unsup(b: Body, a: &[Val], m: &CallerMemory, needle: &str, c: &str) {
    match run_v2(b, a, m) {
        Outcome::Fault(FaultDetail { kind: FaultKind::Unsupported, ub_class: None, reason }) => {
            assert!(reason.contains(needle), "{c}: got {reason:?}, want {needle:?}");
        }
        other => panic!("{c}: expected Unsupported({needle:?}), got {other:?}"),
    }
}
fn ck_ret(b: Body, a: &[Val], m: &CallerMemory, exp: Val, c: &str) {
    match run_v2(b, a, m) {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => assert_eq!(ret, exp, "{c}"),
        other => panic!("{c}: expected Returned({exp:?}), got {other:?}"),
    }
}
fn ck_v1(bodies: Vec<Body>, want_err: Option<&str>, c: &str) {
    let cfg = EvalConfig::profile_v1();
    let p = prog_of(1, bodies);
    let res = validate_body_in_program(&p, &p.bodies[0], &cfg);
    match want_err {
        Some(n) => {
            let err = res.expect_err(c);
            assert!(err.reason.contains(n), "{c}: got {:?}, want {n:?}", err.reason);
        }
        None => res.expect(c),
    }
}

#[test]
fn v1_admission_call_targets_sysroot_and_discriminant_edges() {
    let db = |dst, d| {
        let e = EnumTy {
            id: 7,
            discr_width: IntWidth::I8,
            discr_signed: false,
            tag_repr: EnumTagRepr::Scalar(U8_INT),
            discriminants: d,
        };
        let st = vec![set(0, Rvalue::Discriminant { place: Place::local(1) })];
        body_of(1, vec![dst, Ty::Enum(e)], st)
    };
    ck_v1(vec![db(U16_TY, vec![])], Some("unsupported local"), "unadmitted enum");
    ck_v1(vec![db(U8_TY, vec![0, 1])], None, "admitted enum");

    let c_ok = body_of(1, vec![U8_TY, U8_TY], vec![set(0, use_r(cp(1)))]);
    let c_bad = body_of(1, vec![U8_TY], vec![]);
    let caller = |args, ret| {
        let term = Terminator::Call {
            callee: 1,
            args,
            dst_local: 0,
            dst_projection: vec![],
            target: Some(1),
            unwind: UnwindAction::Continue,
        };
        term_bb(1, vec![ret, U8_TY], vec![], term)
    };
    ck_v1(vec![caller(vec![], U8_TY), c_ok.clone()], Some("call terminator"), "wrong argc");
    ck_v1(vec![caller(vec![cp(1)], U8_TY), c_bad], Some("call terminator"), "arg>=locals");
    ck_v1(vec![caller(vec![cp(1)], U16_TY), c_ok.clone()], Some("call terminator"), "ret ty");
    ck_v1(vec![caller(vec![cp(1)], U8_TY), c_ok], None, "valid v1 Call");

    let op = SysrootNumOp { kind: SysrootNumKind::UncheckedAdd, ty: U8_INT };
    let sys = Terminator::SysrootCall {
        op,
        args: vec![cp(1)],
        dst_local: 0,
        dst_projection: vec![],
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    ck_v1(vec![term_bb(1, vec![U8_TY, U8_TY], vec![], sys)], Some("call terminator"), "bad sys");
}

#[test]
fn v2_storage_live_and_index_type_guards() {
    let empty = CallerMemory::default();
    let mv1 = use_r(Operand::Move { local: 1, projection: vec![] });
    let reliv = vec![
        Statement::StorageLive { local: 1 },
        set(1, use_r(sc(U8_TY, 3))),
        set(2, mv1),
        Statement::StorageLive { local: 1 },
        set(0, use_r(cp(1))),
    ];
    let sl_b = body_of(0, vec![U8_TY, U8_TY, U8_TY], reliv);
    ck_ub(sl_b, &[], &empty, UbClass::UninitLocalRead, "StorageLive");

    let u8_mem = mem_of(true, SH, 0, &[11, 22]);
    let s_v = sv(Some(1), 0, 2);
    let sarg = slice::from_ref(&s_v);
    for (ity, bits, ok) in [(USIZE_TY, 1u128, true), (ISIZE_TY, 0, false)] {
        let st = vec![
            set(2, use_r(sc(ity.clone(), bits))),
            set(0, use_r(cproj(1, vec![DEREF, ProjectionElem::Index { local: 2 }]))),
        ];
        let b = body_of(1, vec![U8_TY, sl_ty(SH, U8_TY), ity], st);
        if ok {
            ck_ret(b, sarg, &u8_mem, Val::u8(22), "usize index reads 22");
        } else {
            ck_unsup(b, sarg, &u8_mem, "must have type usize", "non-usize index");
        }
    }
}

#[test]
fn v2_range_projection_imm_normalization_and_aggregate_alias_edges() {
    let e = &CallerMemory::default();
    let w: &[Val] = &[];
    let rt_ty = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let rf_ty = Ty::RangeFrom { elem: Box::new(USIZE_TY) };
    let rto = Rvalue::AggregateRangeTo { elem_ty: USIZE_TY, end: sc(USIZE_TY, 9) };
    let rfr = Rvalue::AggregateRangeFrom { elem_ty: USIZE_TY, start: sc(USIZE_TY, 5) };
    let pb = |dst: Ty, src: Ty, rv, pr| {
        body_of(0, vec![dst, src], vec![set(1, rv), set(0, use_r(cproj(1, pr)))])
    };
    let ok_e = |b, v, c| ck_ret(b, w, e, v, c);
    let no_e = |b, s, c| ck_unsup(b, w, e, s, c);
    ok_e(pb(USIZE_TY, rt_ty.clone(), rto.clone(), vec![fld(0, USIZE_TY)]), Val::usize_val(9), "rt");
    ok_e(pb(USIZE_TY, rf_ty.clone(), rfr.clone(), vec![fld(0, USIZE_TY)]), Val::usize_val(5), "rf");
    no_e(pb(U8_TY, rf_ty, rfr, vec![fld(0, U8_TY)]), "RangeFrom field 0 must be usize", "rf u8");
    no_e(
        pb(USIZE_TY, rt_ty.clone(), rto.clone(), vec![fld(1, USIZE_TY)]),
        "non-tuple/range",
        "rt.1",
    );

    let pair = Ty::Tuple { fields: vec![U8_TY, U16_TY] };
    let swap = vec![
        set(1, agg(vec![sc(U8_TY, 1), sc(U16_TY, 2)])),
        set(1, agg(vec![sc(U8_TY, 3), cproj(1, vec![fld(1, U16_TY)])])),
        set(0, use_r(cp(1))),
    ];
    ok_e(
        body_of(0, vec![pair.clone(), pair], swap),
        Val::Tuple(vec![Val::u8(3), Val::u16(2)]),
        "imm",
    );

    let opt16 = Ty::Option { elem: Box::new(U16_TY) };
    let some16 = Rvalue::AggregateOption {
        variant_idx: 1,
        inner_ty: U16_TY,
        payload: Some(Box::new(sc(U16_TY, 77))),
    };
    let none16 = Rvalue::AggregateOption { variant_idx: 0, inner_ty: U16_TY, payload: None };
    let opt_pair = Ty::Tuple { fields: vec![opt16.clone(), U16_TY] };
    let dc = |v_idx| ProjectionElem::Downcast { variant_idx: v_idx };
    ok_e(
        pb(U16_TY, opt16.clone(), some16.clone(), vec![dc(1), fld(0, U16_TY)]),
        Val::u16(77),
        "dc1",
    );

    let opt_rhs = cproj(1, vec![fld(0, opt16.clone()), dc(1), fld(0, U16_TY)]);
    let opt_st = vec![
        set(2, some16),
        set(1, agg(vec![cp(2), sc(U16_TY, 1)])),
        set(2, none16),
        set(1, agg(vec![cp(2), opt_rhs])),
        set(0, use_r(cp(1))),
    ];
    no_e(
        body_of(0, vec![opt_pair.clone(), opt_pair, opt16], opt_st),
        "aliases a subsequent",
        "dca",
    );

    let rt_pair = Ty::Tuple { fields: vec![rt_ty.clone(), USIZE_TY] };
    let rt_rhs = cproj(1, vec![fld(0, rt_ty.clone()), fld(0, USIZE_TY)]);
    let rt_st = vec![
        set(2, rto),
        set(1, agg(vec![cp(2), sc(USIZE_TY, 1)])),
        set(1, agg(vec![cp(2), rt_rhs])),
        set(0, use_r(cp(1))),
    ];
    no_e(body_of(0, vec![rt_pair.clone(), rt_pair, rt_ty], rt_st), "aliases a subsequent", "rta");

    let m1 = mem_of(true, SH, 0, &[9]);
    let ctys = vec![Ty::Tuple { fields: vec![U8_TY, U8_TY] }, ptr_ty(SH, U8_TY)];
    let c_ok = body_of(1, ctys, vec![set(0, agg(vec![cproj(1, vec![DEREF]), sc(U8_TY, 1)]))]);
    ck_ret(c_ok, &[pv(Some(1), 0)], &m1, Val::Tuple(vec![Val::u8(9), Val::u8(1)]), "deref agg ok");
}

#[test]
fn v2_ptr_zst_deref_slice_align_core_calls_and_panic_args_edges() {
    let e = &CallerMemory::default();
    let (mem_a0, mem_a1) = (&mem_of(true, SH, 0, &[0, 1, 2]), &mem_of(true, SH, 1, &[0, 1, 2]));
    let dead = &mem_of(false, MU, 0, &[1]);
    let (n0, n1, s0, u99) = ([pv(None, 0)], [pv(None, 1)], [pv(Some(1), 0)], [pv(Some(99), 0)]);
    let cidx0 = ProjectionElem::ConstantIndex { offset: 0, min_length: 1, from_end: false };
    let sl_st = vec![set(0, use_r(cproj(1, vec![DEREF, cidx0])))];
    let sl16 = body_of(1, vec![U16_TY, ptr_ty(SH, Ty::Slice { elem: Box::new(U16_TY) })], sl_st);
    ck_ub(sl16.clone(), &[sv(Some(1), 1, 1)], mem_a0, UbClass::SymbolicAllocAlignment, "sym align");
    ck_ub(sl16, &[sv(Some(1), 1, 1)], mem_a1, UbClass::MisalignedMemoryAccess, "align1");

    let set_d = |rv| Statement::Assign { local: 1, projection: vec![DEREF], value: rv };
    let w8 = body_of(1, vec![Ty::Unit, ptr_ty(MU, U8_TY)], vec![set_d(use_r(sc(U8_TY, 5)))]);
    ck_ub(w8.clone(), &n1, e, UbClass::NullOrNoProvPtrAccess, "no-prov u8 write");
    ck_ub(w8.clone(), &u99, e, UbClass::DanglingOrUnknownAllocAccess, "unknown u8 write");
    ck_ub(w8.clone(), &s0, dead, UbClass::DanglingOrUnknownAllocAccess, "dead u8 write");
    ck_ub(w8, &s0, mem_a0, UbClass::WriteToReadOnlyMemory, "readonly u8 write");
    let zst_w = body_of(1, vec![Ty::Unit, ptr_ty(MU, Ty::Unit)], vec![set_d(agg(vec![]))]);
    ck_ret(zst_w.clone(), &n1, e, Val::Unit, "no-prov ZST write");
    ck_ub(zst_w.clone(), &n0, e, UbClass::ZstNullRawPtrDeref, "null ZST write");
    ck_ub(zst_w.clone(), &u99, e, UbClass::ZstProvenanceDeadOrOob, "unknown ZST write");
    ck_ret(zst_w, &s0, dead, Val::Unit, "dead ZST write ok");

    let neg_off = |pt| {
        let p = ptr_ty(SH, pt);
        let rv =
            Rvalue::Binary { op: BinOp::Offset, left: cp(1), right: sc(ISIZE_TY, u64::MAX.into()) };
        body_of(1, vec![p.clone(), p], vec![set(0, rv)])
    };
    for (p, m) in [(&n1, e), (&u99, e), (&s0, dead)] {
        ck_ub(neg_off(Ty::Unit), p, m, UbClass::ZeroOffsetDeadOrOobPtr, "neg0");
        ck_ub(neg_off(U8_TY), p, m, UbClass::PtrOffsetOverflowOrOob, "neg1");
    }
    ck_ret(neg_off(Ty::Unit), &s0, mem_a0, pv(Some(1), 0), "neg0 live");

    let p_tys = vec![Ty::Never, sl_ty(SH, U8_TY)];
    let bad_p = core_bb(1, p_tys, vec![], CoreCallOp::PanicAbort, vec![cp(1)], None);
    ck_unsup(bad_p, &[sv(Some(1), 0, 1)], mem_a0, "shared `&str`", "PanicAbort &[u8]");
    let u_tys = vec![Ty::Never, ref_ty(SH, Ty::Str)];
    let bad_u = core_bb(1, u_tys, vec![], CoreCallOp::PanicAbort, vec![cp(1)], None);
    let m_bad = &mem_of(true, SH, 0, &[0xff]);
    ck_unsup(bad_u, &[sv(Some(1), 0, 1)], m_bad, "valid UTF-8", "bad utf8");
    let lit = ConstLit::RodataRef {
        bytes: vec![RodataByte::Init { byte: b'x' }],
        align_log2: 0,
        offset_bytes: 0,
        slice_len: Some(1),
    };
    let ok_arg = vec![Operand::Constant { ty: ref_ty(SH, Ty::Str), lit }];
    let ok_p = core_bb(0, vec![Ty::Never], vec![], CoreCallOp::PanicAbort, ok_arg, None);
    assert!(matches!(run_v2(ok_p, &[], e), Outcome::Aborted { .. }), "PanicAbort &str");

    let sub = |l, r| {
        let args = vec![sc(USIZE_TY, l), sc(USIZE_TY, r)];
        core_bb(0, vec![USIZE_TY], vec![], CoreCallOp::UsizeUncheckedSub, args, Some(1))
    };
    ck_ret(sub(5, 5), &[], e, Val::usize_val(0), "5 - 5 == 0");
    ck_ub(sub(4, 5), &[], e, UbClass::UncheckedArithOverflow, "4 - 5 underflow");

    let rt_t = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let rf_t = Ty::RangeFrom { elem: Box::new(USIZE_TY) };
    let rto2 = Rvalue::AggregateRangeTo { elem_ty: USIZE_TY, end: sc(USIZE_TY, 2) };
    let rfr1 = Rvalue::AggregateRangeFrom { elem_ty: USIZE_TY, start: sc(USIZE_TY, 1) };
    let to_op = CoreCallOp::SliceGetUncheckedRangeTo;
    let fr_op = CoreCallOp::SliceGetUncheckedRangeFrom;
    for (op, elem, r_ty, rval, exp) in [
        (to_op.clone(), U16_TY, rt_t.clone(), rto2.clone(), None),
        (to_op, U8_TY, rt_t, rto2, Some((0u64, 2u64))),
        (fr_op.clone(), U16_TY, rf_t.clone(), rfr1.clone(), None),
        (fr_op, U8_TY, rf_t, rfr1, Some((1u64, 2u64))),
    ] {
        let tys = vec![sl_ty(SH, elem.clone()), sl_ty(SH, elem), r_ty];
        let body = core_bb(1, tys, vec![set(2, rval)], op, vec![cp(1), cp(2)], Some(1));
        match exp {
            None => ck_unsup(body, &[sv(None, 2, 0)], e, "invalid CoreCallOp", "sl_get u16"),
            Some((o, l)) => ck_ret(body, &[sv(Some(1), 0, 3)], mem_a0, sv(Some(1), o, l), "sl u8"),
        }
    }
}
