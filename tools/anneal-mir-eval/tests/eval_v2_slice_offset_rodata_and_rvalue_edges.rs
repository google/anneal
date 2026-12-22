// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_mir_eval::eval` slice indexing and alignment
//! faults, `&mut`/`&raw mut` reborrows, negative pointer offsets, `.rodata`
//! `&str` alignment bounds, casts/aggregates, and `SliceLen`/`PtrAdd`/
//! checked-arithmetic destination checks.

#![forbid(unsafe_code)]

use std::{collections::BTreeSet, slice};

use anneal_mir_eval::{
    AggregateKind, AllocByte, Allocation, BinOp, Block, Body, CallerMemory, CastKind, ConstLit,
    CoreCallOp, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, Mutability, Operand, Outcome,
    PanicStrategy, Place, Program, ProjectionElem, PtrVal, RodataByte, Rvalue, ScalarVal, Scope,
    Statement, TargetEndian, TerminalOut, Terminator, Ty, UbClass, UnOp, UnwindAction, Val,
    eval_body_with_caller_mem,
};

const U8_INT: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U8_TY: Ty = Ty::Int(U8_INT);
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const ISIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
const SHARED: Mutability = Mutability::Shared;
const MUT: Mutability = Mutability::Mut;
const UB_OOB: UbClass = UbClass::OutOfBoundsMemoryAccess;
const UB_UNINIT: UbClass = UbClass::UninitLocalRead;

fn ref_ty(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}
fn ptr_ty(m: Mutability, pt: Ty) -> Ty {
    Ty::RawPtr { mutability: m, pointee: Box::new(pt) }
}
fn slice_ty(m: Mutability, elem: Ty) -> Ty {
    ref_ty(m, Ty::Slice { elem: Box::new(elem) })
}
fn opt_ty(elem: Ty) -> Ty {
    Ty::Option { elem: Box::new(elem) }
}
fn ptr_val(alloc_id: Option<u64>, offset_bytes: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}
fn slice_val(alloc_id: Option<u64>, offset_bytes: u64, len: u64) -> Val {
    Val::slice_ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }, len)
}
fn place0(local: u32) -> Place {
    Place { local, projection: Vec::new() }
}
fn copy_loc(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn copy_proj(local: u32, projection: Vec<ProjectionElem>) -> Operand {
    Operand::Copy { local, projection }
}
fn const_sc(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn use_op(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}
fn cast_rv(cast_kind: CastKind, operand: Operand, ty: Ty) -> Rvalue {
    Rvalue::Cast { cast_kind, operand, ty }
}
fn assign(local: u32, projection: Vec<ProjectionElem>, value: Rvalue) -> Statement {
    Statement::Assign { local, projection, value }
}
fn deref_cidx(offset: u64, min_length: u64, from_end: bool) -> Vec<ProjectionElem> {
    vec![ProjectionElem::Deref, ProjectionElem::ConstantIndex { offset, min_length, from_end }]
}
fn blk(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}
fn body_of(arg_count: usize, local_tys: Vec<Ty>, statements: Vec<Statement>) -> Body {
    let blocks = vec![blk(statements, Terminator::Ret)];
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: "entry".into() }
}
fn ret_rv(arg_count: usize, local_tys: Vec<Ty>, rv: Rvalue) -> Body {
    body_of(arg_count, local_tys, vec![assign(0, vec![], rv)])
}
fn prog_of(version: u32, bodies: Vec<Body>) -> Program {
    let mut roots = BTreeSet::new();
    roots.insert("entry".into());
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: version,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
    }
}
fn run_v2(body: Body, args: &[Val], mem: &CallerMemory) -> Outcome {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    eval_body_with_caller_mem(&prog_of(2, vec![body]), 0, args, mem.clone(), 128, &cfg).outcome
}
fn mem_bytes(mutability: Mutability, align_log2: u32, raw: &[u8]) -> CallerMemory {
    let bytes = raw.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect();
    CallerMemory {
        allocations: vec![Allocation { alloc_id: 1, align_log2, mutability, bytes, live: true }],
    }
}
fn assert_fault(out: Outcome, kind: FaultKind, ub: Option<UbClass>, ctx: &str) {
    match out {
        Outcome::Fault(FaultDetail { kind: got_k, ub_class: got_u, reason }) => {
            assert_eq!((got_k, got_u), (kind, ub), "{ctx}: reason={reason}");
        }
        other => panic!("{ctx}: expected fault ({kind:?}, {ub:?}), got {other:?}"),
    }
}
fn assert_ub(body: Body, args: &[Val], mem: &CallerMemory, ub: UbClass, ctx: &str) {
    assert_fault(run_v2(body, args, mem), FaultKind::Undefined, Some(ub), ctx);
}
fn assert_unsup_reason(body: Body, args: &[Val], mem: &CallerMemory, needle: &str, ctx: &str) {
    match run_v2(body, args, mem) {
        Outcome::Fault(FaultDetail { kind, ub_class, reason }) => {
            assert_eq!((kind, ub_class), (FaultKind::Unsupported, None), "{ctx}: {reason}");
            assert!(
                reason.contains(needle),
                "{ctx}: expected reason containing {needle:?}, got {reason:?}"
            );
        }
        other => panic!("{ctx}: expected Unsupported ({needle:?}), got {other:?}"),
    }
}
fn assert_ret(out: Outcome, expected: Val, ctx: &str) {
    match out {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => {
            assert_eq!(ret, expected, "{ctx}");
        }
        other => panic!("{ctx}: expected Returned({expected:?}), got {other:?}"),
    }
}
fn core_body(
    argc: usize,
    local_tys: Vec<Ty>,
    stmts: Vec<Statement>,
    op: CoreCallOp,
    args: Vec<Operand>,
) -> Body {
    let call = Terminator::CoreCall {
        op,
        args,
        dst: place0(0),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    Body {
        blocks: vec![blk(stmts, call), blk(vec![], Terminator::Ret)],
        ..body_of(argc, local_tys, vec![])
    }
}
fn assert_u8(out: Outcome, expected: u8, ctx: &str) {
    assert_ret(out, Val::u8(expected), ctx);
}

#[test]
fn v2_raw_addr_reborrow_and_slice_len_rodata_edges() {
    let u8_mem = mem_bytes(MUT, 0, &[42]);
    let sl_arg = slice_val(Some(1), 0, 1);
    let place_idx0 = Place { local: 1, projection: deref_cidx(0, 1, false) };
    let ro_ptr = ptr_ty(SHARED, Ty::Slice { elem: Box::new(U8_TY) });
    let rw_ptr = ptr_ty(MUT, Ty::Slice { elem: Box::new(U8_TY) });
    let addr_reb = |in_ty| {
        ret_rv(
            1,
            vec![ptr_ty(MUT, U8_TY), in_ty],
            Rvalue::AddressOf { mutability: MUT, place: place_idx0.clone() },
        )
    };
    let bad_addr = run_v2(addr_reb(ro_ptr), slice::from_ref(&sl_arg), &u8_mem);
    assert_fault(bad_addr, FaultKind::Undefined, None, "mut raw reborrow through *const");
    let ok_addr = run_v2(addr_reb(rw_ptr), slice::from_ref(&sl_arg), &u8_mem);
    assert_ret(ok_addr, ptr_val(Some(1), 0), "mut raw reborrow through *mut");

    let str_ty = ref_ty(SHARED, Ty::Str);
    let ro_lit = ConstLit::RodataRef {
        bytes: vec![RodataByte::Init { byte: b'a' }],
        align_log2: 0,
        offset_bytes: 0,
        slice_len: Some(1),
    };
    let str_op = Operand::Constant { ty: str_ty.clone(), lit: ro_lit };
    let str_len_call = core_body(
        0,
        vec![USIZE_TY, str_ty],
        vec![assign(1, vec![], use_op(str_op))],
        CoreCallOp::SliceLen,
        vec![copy_loc(1)],
    );
    assert_unsup_reason(
        str_len_call,
        &[],
        &CallerMemory::default(),
        "invalid CoreCallOp arguments or signature",
        "SliceLen rejects &str",
    );
    let u8_slice_len = core_body(
        1,
        vec![USIZE_TY, slice_ty(SHARED, U8_TY)],
        vec![],
        CoreCallOp::SliceLen,
        vec![copy_loc(1)],
    );
    let len_out = run_v2(u8_slice_len, &[slice_val(Some(1), 0, 1)], &u8_mem);
    assert_ret(len_out, Val::usize_val(1), "SliceLen returns &[u8] length");
}

#[test]
fn v2_slice_index_alignment_and_mut_reborrow_edges() {
    let s_u8 = slice_ty(SHARED, U8_TY);
    let mem3 = mem_bytes(SHARED, 0, &[10, 20, 30]);
    let sl = slice_val(Some(1), 0, 2);
    let sl_args = slice::from_ref(&sl);

    let fe0 = ret_rv(1, vec![U8_TY, s_u8.clone()], use_op(copy_proj(1, deref_cidx(0, 2, true))));
    assert_ub(fe0, sl_args, &mem3, UB_OOB, "from_end offset 0");
    let fe_len = ret_rv(1, vec![U8_TY, s_u8.clone()], use_op(copy_proj(1, deref_cidx(2, 2, true))));
    assert_u8(run_v2(fe_len, sl_args, &mem3), 10, "from_end == len");

    let idx_rv =
        use_op(copy_proj(1, vec![ProjectionElem::Deref, ProjectionElem::Index { local: 2 }]));
    let dead_idx = body_of(
        1,
        vec![U8_TY, s_u8.clone(), USIZE_TY],
        vec![Statement::StorageDead { local: 2 }, assign(0, vec![], idx_rv.clone())],
    );
    assert_ub(dead_idx, sl_args, &mem3, UbClass::DeadLocalAccess, "dead index");
    assert_ub(
        ret_rv(1, vec![U8_TY, s_u8.clone(), USIZE_TY], idx_rv.clone()),
        sl_args,
        &mem3,
        UB_UNINIT,
        "uninit index",
    );

    let indirect_idx = body_of(
        1,
        vec![U8_TY, s_u8, USIZE_TY, ref_ty(SHARED, USIZE_TY)],
        vec![
            assign(2, vec![], use_op(const_sc(USIZE_TY, 1))),
            assign(3, vec![], Rvalue::Ref { mutability: SHARED, place: place0(2) }),
            assign(0, vec![], idx_rv),
        ],
    );
    assert_u8(run_v2(indirect_idx, sl_args, &mem3), 20, "indirect index");

    let u16_slice_ptr = ptr_ty(SHARED, Ty::Slice { elem: Box::new(U16_TY) });
    let read_u16 =
        ret_rv(1, vec![U16_TY, u16_slice_ptr], use_op(copy_proj(1, deref_cidx(0, 1, false))));
    let u16_mem = mem_bytes(SHARED, 1, &[1, 2, 0, 3, 0]);
    assert_ub(
        read_u16.clone(),
        &[slice_val(Some(1), 1, 1)],
        &u16_mem,
        UbClass::MisalignedMemoryAccess,
        "misaligned",
    );
    assert_ret(
        run_v2(read_u16, &[slice_val(Some(1), 0, 1)], &u16_mem),
        Val::u16(0x0201),
        "aligned u16 slice read",
    );

    let ro_u8_ref = slice_ty(SHARED, U8_TY);
    let rw_u8_ref = slice_ty(MUT, U8_TY);
    let u8_mem = mem_bytes(MUT, 0, &[42]);
    let s_arg = slice_val(Some(1), 0, 1);
    let mut_reb = |in_ty| {
        let place = Place { local: 1, projection: deref_cidx(0, 1, false) };
        ret_rv(1, vec![ref_ty(MUT, U8_TY), in_ty], Rvalue::Ref { mutability: MUT, place })
    };
    let bad_reb = run_v2(mut_reb(ro_u8_ref), slice::from_ref(&s_arg), &u8_mem);
    assert_fault(bad_reb, FaultKind::Undefined, None, "mut reborrow through shared ref");
    let ok_reb = run_v2(mut_reb(rw_u8_ref), &[s_arg], &u8_mem);
    assert_ret(ok_reb, ptr_val(Some(1), 0), "mut reborrow through &mut");
}

#[test]
fn v2_neg_ptr_offset_rodata_casts_and_aggregates_edges() {
    let empty = CallerMemory::default();
    let ptr_u8 = ptr_ty(SHARED, U8_TY);
    let off_body = ret_rv(
        2,
        vec![ptr_u8.clone(), ptr_u8.clone(), ISIZE_TY],
        Rvalue::Binary { op: BinOp::Offset, left: copy_loc(1), right: copy_loc(2) },
    );
    let mem2 = mem_bytes(SHARED, 0, &[10, 20]);
    let neg_off = |off: u64| Val::Scalar(ScalarVal::new(IntWidth::Isize, true, (!off) as u128));
    let (neg1, neg2) = (neg_off(0), neg_off(1));
    assert_ret(
        run_v2(off_body.clone(), &[ptr_val(Some(1), 2), neg1.clone()], &mem2),
        ptr_val(Some(1), 1),
        "neg offset from one-past-end",
    );
    let oob_off = UbClass::PtrOffsetOverflowOrOob;
    assert_ub(off_body.clone(), &[ptr_val(Some(1), 1), neg2], &mem2, oob_off, "neg past start");
    assert_ub(off_body, &[ptr_val(Some(1), 3), neg1], &mem2, oob_off, "nonzero neg on oob");

    let str_ty = ref_ty(SHARED, Ty::Str);
    let ro_str = |align_log2| {
        let lit = ConstLit::RodataRef {
            bytes: vec![RodataByte::Init { byte: b'a' }],
            align_log2,
            offset_bytes: 0,
            slice_len: Some(1),
        };
        body_of(
            0,
            vec![USIZE_TY, str_ty.clone()],
            vec![
                assign(1, vec![], use_op(Operand::Constant { ty: str_ty.clone(), lit })),
                assign(0, vec![], Rvalue::Unary { op: UnOp::PtrMetadata, operand: copy_loc(1) }),
            ],
        )
    };
    assert_ret(run_v2(ro_str(29), &[], &empty), Val::usize_val(1), "rodata align 29");
    assert_unsup_reason(ro_str(30), &[], &empty, "out of range", "rodata align > 29");

    let i2i = ret_rv(1, vec![U16_TY, U8_TY], cast_rv(CastKind::IntToInt, copy_loc(1), U16_TY));
    assert_ret(run_v2(i2i, &[Val::u8(5)], &empty), Val::u16(5), "IntToInt u8 to u16");
    let i2p_rv = cast_rv(CastKind::IntToPtr, copy_loc(1), ptr_u8.clone());
    let i2p_body = ret_rv(1, vec![ptr_u8.clone(), USIZE_TY], i2p_rv.clone());
    assert_ret(run_v2(i2p_body, &[Val::usize_val(4)], &empty), ptr_val(None, 4), "IntToPtr off 4");
    assert_ub(ret_rv(0, vec![ptr_u8, USIZE_TY], i2p_rv), &[], &empty, UB_UNINIT, "uninit IntToPtr");

    let unit_tup = Rvalue::Aggregate { aggregate_kind: AggregateKind::Tuple, fields: vec![] };
    assert_ret(run_v2(ret_rv(0, vec![Ty::Unit], unit_tup), &[], &empty), Val::Unit, "unit tuple");
    let bad_tup = Rvalue::Aggregate {
        aggregate_kind: AggregateKind::Tuple,
        fields: vec![const_sc(U8_TY, 1)],
    };
    let bad_tup_body = ret_rv(0, vec![Ty::Unit], bad_tup);
    assert_unsup_reason(bad_tup_body, &[], &empty, "tuple destination", "1-elem tuple to unit");
}

#[test]
fn v2_range_option_aggregates_ptr_add_and_checked_op_edges() {
    let empty = CallerMemory::default();
    let ub0 = |tys, rv, ub, ctx| assert_ub(ret_rv(0, tys, rv), &[], &empty, ub, ctx);
    let unsup0 = |tys, rv, needle, ctx| {
        assert_unsup_reason(ret_rv(0, tys, rv), &[], &empty, needle, ctx);
    };

    let rt_ty = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let bad_rt = Rvalue::AggregateRangeTo { elem_ty: U8_TY, end: const_sc(USIZE_TY, 1) };
    unsup0(vec![rt_ty.clone()], bad_rt, "RangeTo requires usize", "RangeTo non-usize");
    ub0(
        vec![rt_ty, USIZE_TY],
        Rvalue::AggregateRangeTo { elem_ty: USIZE_TY, end: copy_loc(1) },
        UB_UNINIT,
        "RangeTo uninit",
    );

    let rf_ty = Ty::RangeFrom { elem: Box::new(USIZE_TY) };
    let bad_rf = Rvalue::AggregateRangeFrom { elem_ty: U8_TY, start: const_sc(USIZE_TY, 1) };
    unsup0(vec![rf_ty.clone()], bad_rf, "RangeFrom requires usize", "RangeFrom non-usize");
    ub0(
        vec![rf_ty, USIZE_TY],
        Rvalue::AggregateRangeFrom { elem_ty: USIZE_TY, start: copy_loc(1) },
        UB_UNINIT,
        "RangeFrom uninit",
    );

    let ro_ptr_u8 = ptr_ty(SHARED, U8_TY);
    let opt_rv = Rvalue::AggregateOption {
        variant_idx: 1,
        inner_ty: ro_ptr_u8.clone(),
        payload: Some(Box::new(copy_loc(1))),
    };
    let opt_bad_tys = vec![opt_ty(ro_ptr_u8.clone()), ptr_ty(MUT, U8_TY)];
    assert_unsup_reason(
        ret_rv(1, opt_bad_tys, opt_rv.clone()),
        &[ptr_val(None, 0)],
        &empty,
        "disagrees with inner_ty",
        "Option ptr mut mismatch",
    );
    let opt_ok_tys = vec![opt_ty(ro_ptr_u8.clone()), ro_ptr_u8.clone()];
    assert_ret(
        run_v2(ret_rv(1, opt_ok_tys, opt_rv), &[ptr_val(None, 0)], &empty),
        Val::OptionVal(Some(Box::new(ptr_val(None, 0)))),
        "Option *const u8 payload",
    );

    let ptr_add = |dst_ty| {
        core_body(
            1,
            vec![dst_ty, ro_ptr_u8.clone()],
            vec![],
            CoreCallOp::PtrAdd { mutability: SHARED, pointee: U8_TY },
            vec![copy_loc(1), const_sc(USIZE_TY, 1)],
        )
    };
    let mem2 = mem_bytes(SHARED, 0, &[1, 2]);
    assert_unsup_reason(
        ptr_add(ptr_ty(SHARED, U16_TY)),
        &[ptr_val(Some(1), 0)],
        &mem2,
        "PtrAdd argument or destination type mismatch",
        "PtrAdd dst mismatch",
    );
    assert_ret(
        run_v2(ptr_add(ro_ptr_u8.clone()), &[ptr_val(Some(1), 0)], &mem2),
        ptr_val(Some(1), 1),
        "PtrAdd *const u8 offset 1",
    );

    let chk = |elem| {
        core_body(
            0,
            vec![opt_ty(elem)],
            vec![],
            CoreCallOp::NumCheckedAdd(U8_INT),
            vec![const_sc(U8_TY, 255), const_sc(U8_TY, 1)],
        )
    };
    assert_ret(run_v2(chk(U8_TY), &[], &empty), Val::OptionVal(None), "checked_add overflow");
    assert_unsup_reason(chk(U16_TY), &[], &empty, "destination type mismatch", "checked_add");
}
