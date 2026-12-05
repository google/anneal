// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Profile v2 `read_place_v2` projected deref edges and
//! `eval_ref_rvalue_v2` reborrow alignment and bounds checks.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AllocByte, Allocation, Block, Body, CallerMemory, EvalConfig, FaultDetail, FaultKind, IntTy,
    IntWidth, LocalSlot, MachineState, Mutability, Operand, PanicStrategy, Place, Program,
    ProjectionElem, PtrVal, Rvalue, Scope, Statement, StepOutcome, TargetEndian, TerminalOut,
    Terminator, Ty, UbClass, Val,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const SHARED: Mutability = Mutability::Shared;

fn arr_ty(elem: Ty, len: u64) -> Ty {
    Ty::Array { elem: Box::new(elem), len }
}

fn ptr_ty(pointee: Ty) -> Ty {
    Ty::RawPtr { mutability: SHARED, pointee: Box::new(pointee) }
}

fn ref_ty(pointee: Ty) -> Ty {
    Ty::Ref { mutability: SHARED, pointee: Box::new(pointee) }
}

fn ptr_val(alloc_id: Option<u64>, offset_bytes: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}

fn deref_cidx(offset: u64, min_length: u64) -> Vec<ProjectionElem> {
    vec![
        ProjectionElem::Deref,
        ProjectionElem::ConstantIndex { offset, min_length, from_end: false },
    ]
}

fn copy_proj_rv(local: u32, projection: Vec<ProjectionElem>) -> Rvalue {
    Rvalue::Use { operand: Operand::Copy { local, projection }, with_retag: false }
}

fn reborrow_cidx(local: u32, offset: u64) -> Rvalue {
    Rvalue::Ref {
        mutability: SHARED,
        place: Place { local, projection: deref_cidx(offset, offset + 1) },
    }
}

fn body_with_rv(local_tys: Vec<Ty>, value: Rvalue) -> Body {
    let assign = Statement::Assign { local: 0, projection: Vec::new(), value };
    let block = Block { statements: vec![assign], terminator: Terminator::Ret, cleanup: false };
    Body {
        arg_count: 0,
        is_unsafe: false,
        local_tys,
        blocks: vec![block],
        identity: "entry".into(),
    }
}

fn prog_v2(body: Body) -> Program {
    let mut roots = BTreeSet::new();
    roots.insert("entry".into());
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 2,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
    }
}

fn alloc_mem(align_log2: u32, bytes: Vec<u8>, live: bool) -> CallerMemory {
    let init = bytes.into_iter().map(|byte| AllocByte::Init { byte, prov: None }).collect();
    let alloc = Allocation { alloc_id: 1, align_log2, mutability: SHARED, bytes: init, live };
    CallerMemory { allocations: vec![alloc] }
}

fn seed_u8_dummy() -> Body {
    let block = Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false };
    Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![U8_TY, U8_TY],
        blocks: vec![block],
        identity: "entry".into(),
    }
}

fn step_with_slot(
    mem: &CallerMemory,
    slot_val: Val,
    step_body: Body,
    label: &str,
) -> (StepOutcome, MachineState) {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let seed_prog = prog_v2(seed_u8_dummy());
    let mut state =
        MachineState::init_with_caller_mem(&seed_prog, 0, &[Val::u8(0)], mem.clone(), &cfg)
            .unwrap();
    state.frames[0].locals[1] = LocalSlot::Immediate { val: Some(slot_val) };
    let prog = prog_v2(step_body);
    let first = state.step(&prog, &cfg);
    if matches!(first, StepOutcome::Stepped { .. }) {
        let second = state.step(&prog, &cfg);
        return (second, state);
    }
    assert!(!matches!(first, StepOutcome::Done(_)), "unexpected early Done for `{label}`");
    (first, state)
}

fn assert_detail(detail: &FaultDetail, ub: UbClass, substr: &str) {
    assert_eq!(detail.kind, FaultKind::Undefined, "unexpected kind for `{substr}`: {detail:?}");
    assert_eq!(detail.ub_class, Some(ub), "ub_class mismatch for `{substr}`: {detail:?}");
    assert!(detail.reason.contains(substr), "expected `{substr}` in `{}`", detail.reason);
}

fn expect_step_ub(mem: &CallerMemory, slot_val: Val, body: Body, ub: UbClass, substr: &str) {
    let (out, _) = step_with_slot(mem, slot_val, body, substr);
    match out {
        StepOutcome::Fault(detail) => assert_detail(&detail, ub, substr),
        other => panic!("expected Fault(Undefined({ub:?}, `{substr}`)), got {other:?}"),
    }
}

fn expect_step_ret(mem: &CallerMemory, slot_val: Val, body: Body, expected: &Val, label: &str) {
    let (out, _) = step_with_slot(mem, slot_val, body, label);
    match out {
        StepOutcome::Done(TerminalOut::Returned { ret: actual, caller_mem: _ }) => {
            assert_eq!(&actual, expected, "return value mismatch for `{label}`");
        }
        other => panic!("expected Done(Returned({expected:?})) for `{label}`, got {other:?}"),
    }
}

#[test]
fn read_place_v2_provenance_free_projected_deref_edges() {
    let empty = CallerMemory::default();
    let zst_arr = arr_ty(Ty::Unit, 2);
    let u8_arr = arr_ty(U8_TY, 2);
    let rd0 = copy_proj_rv(1, deref_cidx(0, 1));

    let raw_zst_b = body_with_rv(vec![Ty::Unit, ptr_ty(zst_arr.clone())], rd0.clone());
    let ref_zst_b = body_with_rv(vec![Ty::Unit, ref_ty(zst_arr)], rd0.clone());
    let raw_u8_b = body_with_rv(vec![U8_TY, ptr_ty(u8_arr.clone())], rd0.clone());
    let ref_u8_b = body_with_rv(vec![U8_TY, ref_ty(u8_arr)], rd0);

    // Null raw ZST projected deref hits ZstNullRawPtrDeref, not ref arm.
    expect_step_ub(
        &empty,
        ptr_val(None, 0),
        raw_zst_b.clone(),
        UbClass::ZstNullRawPtrDeref,
        "projected deref of provenance-free pointer",
    );
    // Null raw non-ZST projected deref hits NullOrNoProvPtrAccess.
    expect_step_ub(
        &empty,
        ptr_val(None, 0),
        raw_u8_b.clone(),
        UbClass::NullOrNoProvPtrAccess,
        "projected deref of provenance-free pointer",
    );
    // Non-null dangling ZST ref projected deref succeeds with Unit.
    expect_step_ret(
        &empty,
        ptr_val(None, 1),
        ref_zst_b,
        &Val::Unit,
        "dangling non-null ZST ref read",
    );
    // Non-null dangling ZST raw projected deref succeeds with Unit.
    expect_step_ret(
        &empty,
        ptr_val(None, 0x1000),
        raw_zst_b,
        &Val::Unit,
        "dangling non-null ZST raw read",
    );
    // Non-null provenance-free non-ZST raw projected deref fails.
    expect_step_ub(
        &empty,
        ptr_val(None, 0x1000),
        raw_u8_b,
        UbClass::NullOrNoProvPtrAccess,
        "projected deref of provenance-free pointer",
    );
    // Non-null provenance-free non-ZST ref projected deref fails ref guard.
    expect_step_ub(
        &empty,
        ptr_val(None, 1),
        ref_u8_b,
        UbClass::NullOrNoProvPtrAccess,
        "invalid provenance-free reference",
    );
}

#[test]
fn read_place_v2_provenance_backed_projected_deref_edges() {
    let zst_arr = arr_ty(Ty::Unit, 2);
    let u8_arr = arr_ty(U8_TY, 2);
    let u16_arr = arr_ty(U16_TY, 2);
    let rd0 = copy_proj_rv(1, deref_cidx(0, 1));
    let rd1 = copy_proj_rv(1, deref_cidx(1, 2));

    let p1_unaligned = ptr_val(Some(1), 1);
    let p1_zero = ptr_val(Some(1), 0);
    let u16_b = body_with_rv(vec![U16_TY, ptr_ty(u16_arr)], rd0.clone());

    // Alignment mismatch with equal align_log2 == 1 -> MisalignedMemoryAccess.
    let align1_mem = alloc_mem(1, vec![1, 2, 3, 4], true);
    expect_step_ub(
        &align1_mem,
        p1_unaligned.clone(),
        u16_b.clone(),
        UbClass::MisalignedMemoryAccess,
        "misaligned base pointer in projected deref",
    );
    // Alignment mismatch with pt_lay.align_log2 (1) < alloc.align_log2 (2).
    let align2_mem = alloc_mem(2, vec![1, 2, 3, 4], true);
    expect_step_ub(
        &align2_mem,
        p1_unaligned,
        u16_b,
        UbClass::MisalignedMemoryAccess,
        "misaligned base pointer in projected deref",
    );

    // Dangling alloc: ZST [0] succeeds, non-ZST [0] fails dangling check.
    let dead_mem = alloc_mem(0, vec![0xaa, 0xbb], false);
    let raw_zst_b = body_with_rv(vec![Ty::Unit, ptr_ty(zst_arr)], rd0.clone());
    let raw_u8_0_b = body_with_rv(vec![U8_TY, ptr_ty(u8_arr.clone())], rd0);
    let raw_u8_1_b = body_with_rv(vec![U8_TY, ptr_ty(u8_arr)], rd1);

    expect_step_ret(
        &dead_mem,
        p1_zero.clone(),
        raw_zst_b.clone(),
        &Val::Unit,
        "dangling raw ZST element 0 read",
    );
    expect_step_ub(
        &dead_mem,
        p1_zero.clone(),
        raw_u8_0_b.clone(),
        UbClass::DanglingOrUnknownAllocAccess,
        "projected deref of dangling raw pointer",
    );

    // Live 1-byte alloc: ZST [0] at OOB offset 10 skips sub_off > 0 guard.
    let one_byte_mem = alloc_mem(0, vec![0x2a], true);
    expect_step_ret(
        &one_byte_mem,
        p1_zero.clone(),
        raw_u8_0_b,
        &Val::u8(0x2a),
        "live non-ZST element 0 read",
    );
    expect_step_ret(
        &one_byte_mem,
        ptr_val(Some(1), 10),
        raw_zst_b,
        &Val::Unit,
        "live ZST element 0 at OOB base offset",
    );
    // Live 1-byte alloc: element [1] fails exact sub_off > 0 OOB guard.
    expect_step_ub(
        &one_byte_mem,
        p1_zero.clone(),
        raw_u8_1_b.clone(),
        UbClass::OutOfBoundsMemoryAccess,
        "projected raw pointer offset out of bounds",
    );

    // Live 2-byte alloc: in-bounds element [1] succeeds.
    let two_byte_mem = alloc_mem(0, vec![0x11, 0x22], true);
    expect_step_ret(
        &two_byte_mem,
        p1_zero,
        raw_u8_1_b,
        &Val::u8(0x22),
        "live in-bounds element 1 read",
    );
}

#[test]
fn eval_ref_rvalue_v2_reborrow_projection_edges() {
    let u16_arr = arr_ty(U16_TY, 2);
    let r_u16_arr = ref_ty(u16_arr);
    let r_u16 = ref_ty(U16_TY);
    let reb0 = body_with_rv(vec![r_u16.clone(), r_u16_arr.clone()], reborrow_cidx(1, 0));
    let reb1 = body_with_rv(vec![r_u16, r_u16_arr], reborrow_cidx(1, 1));

    // Dangling allocation reborrow -> DanglingOrUnknownAllocAccess.
    let dead_mem = alloc_mem(1, vec![1, 2, 3, 4], false);
    expect_step_ub(
        &dead_mem,
        ptr_val(Some(1), 0),
        reb0.clone(),
        UbClass::DanglingOrUnknownAllocAccess,
        "Ref through dangling pointer",
    );

    // Out-of-bounds base pointer reborrow -> OutOfBoundsMemoryAccess.
    let short_mem = alloc_mem(1, vec![1, 2], true);
    expect_step_ub(
        &short_mem,
        ptr_val(Some(1), 0),
        reb0.clone(),
        UbClass::OutOfBoundsMemoryAccess,
        "Ref base pointer out of allocation",
    );

    // Misaligned in-bounds offset with equal align_log2 == 1.
    let align1_mem = alloc_mem(1, vec![1, 2, 3, 4, 5], true);
    expect_step_ub(
        &align1_mem,
        ptr_val(Some(1), 1),
        reb0.clone(),
        UbClass::MisalignedMemoryAccess,
        "misaligned base pointer in Ref",
    );

    // Misaligned in-bounds offset with pt_lay (1) < alloc (2).
    let align2_mem = alloc_mem(2, vec![1, 2, 3, 4, 5], true);
    expect_step_ub(
        &align2_mem,
        ptr_val(Some(1), 1),
        reb0,
        UbClass::MisalignedMemoryAccess,
        "misaligned base pointer in Ref",
    );

    // Valid aligned in-bounds reborrow of [1] advances offset by 2 bytes.
    expect_step_ret(
        &align2_mem,
        ptr_val(Some(1), 0),
        reb1,
        &ptr_val(Some(1), 2),
        "valid reborrow [1]",
    );
}
