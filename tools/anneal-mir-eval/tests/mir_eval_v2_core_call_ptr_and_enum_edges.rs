// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering Profile v1 `call_target_admitted`, Profile v2
//! ZST projected raw-pointer derefs, Profile v2 local-type gate rejection of
//! `*const str`, `exec_core_call_op` validation edges, ZST/indirect enum
//! `Discriminant`, `bool`/`char` `SwitchInt` bounds, and `check_val` checks.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AllocByte, Allocation, Block, Body, CallerMemory, ConstLit, CoreCallOp, EnumTagRepr, EnumTy,
    EvalConfig, FaultKind, IntTy, IntWidth, LocalSlot, MachineState, Mutability, Operand, Outcome,
    PanicStrategy, Place, Program, ProjectionElem, PtrVal, Rvalue, ScalarVal, Scope, Statement,
    StepOutcome, TargetEndian, TerminalOut, Terminator, Ty, UbClass, UnOp, UnwindAction, Val,
    check_val, eval_body, eval_body_with_caller_mem, validate_body_in_program,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U64_TY: Ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const I8_ITY: IntTy = IntTy { width: IntWidth::I8, signed: true };
const U8_ITY: IntTy = IntTy { width: IntWidth::I8, signed: false };
const SHARED: Mutability = Mutability::Shared;
const MUT: Mutability = Mutability::Mut;

fn ptr_ty(m: Mutability, p: Ty) -> Ty {
    Ty::RawPtr { mutability: m, pointee: Box::new(p) }
}
fn ref_ty(m: Mutability, p: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(p) }
}
fn slice_ty(elem: Ty) -> Ty {
    Ty::Slice { elem: Box::new(elem) }
}
fn ptr_val(alloc_id: Option<u64>, offset_bytes: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}
fn slice_ptr(alloc_id: Option<u64>, offset_bytes: u64, len: u64) -> Val {
    Val::SlicePtr { ptr: PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }, len }
}
fn copy_op(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn ret_block(statements: Vec<Statement>) -> Block {
    Block { statements, terminator: Terminator::Ret, cleanup: false }
}
fn assign_stmt(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn assign_body(arg_count: usize, local_tys: Vec<Ty>, stmts: Vec<Statement>) -> Body {
    let blocks = vec![ret_block(stmts)];
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: "entry".into() }
}
fn enum_ty(id: u32, tag_repr: EnumTagRepr, discriminants: Vec<u128>) -> EnumTy {
    EnumTy { id, discr_width: IntWidth::I8, discr_signed: true, tag_repr, discriminants }
}
fn prog_with(version: u32, bodies: Vec<Body>) -> Program {
    let mut roots = BTreeSet::new();
    roots.insert(bodies[0].identity.clone());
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
fn alloc_mem(align_log2: u32, bytes: Vec<u8>, live: bool) -> CallerMemory {
    let init = bytes.into_iter().map(|byte| AllocByte::Init { byte, prov: None }).collect();
    let alloc = Allocation { alloc_id: 1, align_log2, mutability: MUT, bytes: init, live };
    CallerMemory { allocations: vec![alloc] }
}
fn eval_v1(body: Body, args: &[Val]) -> Outcome {
    eval_body(&prog_with(1, vec![body]), 0, args, 16).outcome
}
fn eval_v2(body: Body, args: &[Val], mem: CallerMemory) -> Outcome {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    eval_body_with_caller_mem(&prog_with(2, vec![body]), 0, args, mem, 32, &cfg).outcome
}
fn step_raw_v2(mem: &CallerMemory, slot_val: Option<Val>, body: Body) -> StepOutcome {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let seed = prog_with(2, vec![assign_body(1, vec![U8_TY, U8_TY], Vec::new())]);
    let mut state =
        MachineState::init_with_caller_mem(&seed, 0, &[Val::u8(0)], mem.clone(), &cfg).unwrap();
    state.frames[0].locals[1] = LocalSlot::Immediate { val: slot_val };
    let prog = prog_with(2, vec![body]);
    let first = state.step(&prog, &cfg);
    if matches!(first, StepOutcome::Stepped { .. }) { state.step(&prog, &cfg) } else { first }
}
fn call2_v2(op: CoreCallOp, local_tys: Vec<Ty>, a1: Val, a2: Val, mem: &CallerMemory) -> Outcome {
    let dst = Place { local: 0, projection: Vec::new() };
    let args = vec![copy_op(1), copy_op(2)];
    let term =
        Terminator::CoreCall { op, args, dst, target: Some(1), unwind: UnwindAction::Terminate };
    let b0 = Block { statements: Vec::new(), terminator: term, cleanup: false };
    let body = Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys,
        blocks: vec![b0, ret_block(Vec::new())],
        identity: "entry".into(),
    };
    eval_v2(body, &[a1, a2], mem.clone())
}
fn assert_ret(out: &Outcome, expected: &Val, ctx: &str) {
    assert!(
        matches!(out, Outcome::Returned(TerminalOut::Returned { ret, .. }) if ret == expected),
        "{ctx}: {out:?}"
    );
}
fn assert_unsup(out: &Outcome, ctx: &str) {
    assert!(matches!(out, Outcome::Fault(f) if f.kind == FaultKind::Unsupported), "{ctx}: {out:?}");
}
fn assert_ub(out: &Outcome, class: UbClass, ctx: &str) {
    assert!(matches!(out, Outcome::Fault(f) if f.ub_class == Some(class)), "{ctx}: {out:?}");
}
fn assert_step_ret(step: &StepOutcome, expected: &Val, ctx: &str) {
    assert!(
        matches!(step, StepOutcome::Done(TerminalOut::Returned { ret, .. }) if ret == expected),
        "{ctx}: {step:?}"
    );
}
fn assert_step_ub(step: &StepOutcome, class: UbClass, ctx: &str) {
    assert!(matches!(step, StepOutcome::Fault(f) if f.ub_class == Some(class)), "{ctx}: {step:?}");
}

#[test]
fn v1_call_target_rejects_callee_return_type_mismatch() {
    let mk_prog = |ret_ty: Ty| {
        let call = Terminator::Call {
            callee: 1,
            args: vec![copy_op(1)],
            dst_local: 0,
            dst_projection: Vec::new(),
            target: Some(1),
            unwind: UnwindAction::Terminate,
        };
        let b0 = Block { statements: Vec::new(), terminator: call, cleanup: false };
        let caller = Body {
            arg_count: 1,
            is_unsafe: false,
            local_tys: vec![U8_TY, U8_TY],
            blocks: vec![b0, ret_block(Vec::new())],
            identity: "caller".into(),
        };
        let callee = Body {
            arg_count: 1,
            is_unsafe: false,
            local_tys: vec![ret_ty, U8_TY],
            blocks: vec![ret_block(Vec::new())],
            identity: "callee".into(),
        };
        prog_with(1, vec![caller, callee])
    };
    let cfg = EvalConfig::profile_v1();
    let ok_prog = mk_prog(U8_TY);
    assert!(validate_body_in_program(&ok_prog, &ok_prog.bodies[0], &cfg).is_ok());
    let bad_prog = mk_prog(U16_TY);
    let err = validate_body_in_program(&bad_prog, &bad_prog.bodies[0], &cfg).unwrap_err();
    assert_eq!(err.kind, FaultKind::Unsupported);
}

#[test]
fn v2_zst_projected_raw_deref_and_str_ptr_metadata_edges() {
    let deref_cidx0 = |elem_ty: Ty, out_ty: Ty| {
        let proj = vec![
            ProjectionElem::Deref,
            ProjectionElem::ConstantIndex { offset: 0, min_length: 2, from_end: false },
        ];
        let op = Operand::Copy { local: 1, projection: proj };
        let arr = Ty::Array { elem: Box::new(elem_ty), len: 2 };
        let stmts = vec![assign_stmt(0, Rvalue::Use { operand: op, with_retag: false })];
        assign_body(1, vec![out_ty, ptr_ty(SHARED, arr)], stmts)
    };
    let arr_zst = deref_cidx0(Ty::Unit, Ty::Unit);
    let empty = CallerMemory::default();
    // Provenance-free `0x10`, `0x0`, and dangling raw ZST `(*p)[0]` cases.
    let s1 = step_raw_v2(&empty, Some(ptr_val(None, 0x10)), arr_zst.clone());
    assert_step_ret(&s1, &Val::Unit, "no-prov ZST");
    let s2 = step_raw_v2(&empty, Some(ptr_val(None, 0)), arr_zst.clone());
    assert_step_ub(&s2, UbClass::ZstNullRawPtrDeref, "null ZST");
    let s3 = step_raw_v2(&alloc_mem(0, vec![0], false), Some(ptr_val(Some(1), 0)), arr_zst);
    assert_step_ret(&s3, &Val::Unit, "dangling ZST");
    let dead_u8 = alloc_mem(0, vec![0, 0], false);
    let s4 = step_raw_v2(&dead_u8, Some(ptr_val(Some(1), 0)), deref_cidx0(U8_TY, U8_TY));
    assert_step_ub(&s4, UbClass::DanglingOrUnknownAllocAccess, "dangling u8");

    // Profile v2 local-type gate rejects `*const str` before `PtrMetadata`.
    let mem = alloc_mem(0, b"abc".to_vec(), true);
    let rv = Rvalue::Unary { op: UnOp::PtrMetadata, operand: copy_op(1) };
    let meta = assign_body(1, vec![USIZE_TY, ptr_ty(SHARED, Ty::Str)], vec![assign_stmt(0, rv)]);
    let step = step_raw_v2(&mem, Some(slice_ptr(Some(1), 0, 3)), meta);
    assert!(
        matches!(
            step,
            StepOutcome::Fault(ref f)
                if f.kind == FaultKind::Unsupported
                    && f.reason.contains("local type outside Profile v2 fragment")
        ),
        "raw_str local-type gate: {step:?}"
    );
}

#[test]
fn v2_core_call_validation_and_unchecked_sub_edges() {
    let mem = alloc_mem(1, vec![1, 2, 3, 4], true);
    let s_u8_sh = ref_ty(SHARED, slice_ty(U8_TY));
    let s_u8_mut = ref_ty(MUT, slice_ty(U8_TY));
    let s_u16_sh = ref_ty(SHARED, slice_ty(U16_TY));
    let rng_to = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let rng_from = Ty::RangeFrom { elem: Box::new(USIZE_TY) };

    let r_to_ok = call2_v2(
        CoreCallOp::SliceGetUncheckedRangeTo,
        vec![s_u8_sh.clone(), s_u8_sh, rng_to.clone()],
        slice_ptr(Some(1), 0, 4),
        Val::RangeTo(2),
        &mem,
    );
    assert_ret(&r_to_ok, &slice_ptr(Some(1), 0, 2), "range_to ok");
    let r_from_ok = call2_v2(
        CoreCallOp::SliceGetUncheckedRangeFrom,
        vec![s_u8_mut.clone(), s_u8_mut, rng_from.clone()],
        slice_ptr(Some(1), 0, 4),
        Val::RangeFrom(1),
        &mem,
    );
    assert_ret(&r_from_ok, &slice_ptr(Some(1), 1, 3), "mut range_from");

    let ptr_add = CoreCallOp::PtrAdd { mutability: SHARED, pointee: U8_TY };
    let p_sh_u8 = ptr_ty(SHARED, U8_TY);
    let p_mut_u8 = ptr_ty(MUT, U8_TY);
    let p_sh_u16 = ptr_ty(SHARED, U16_TY);
    let add_ok = call2_v2(
        ptr_add.clone(),
        vec![p_sh_u8.clone(), p_sh_u8.clone(), USIZE_TY],
        ptr_val(Some(1), 0),
        Val::usize_val(2),
        &mem,
    );
    assert_ret(&add_ok, &ptr_val(Some(1), 2), "PtrAdd ok");

    let sub = CoreCallOp::UsizeUncheckedSub;
    for (label, op, tys, a1, a2) in [
        (
            "RangeTo u16",
            CoreCallOp::SliceGetUncheckedRangeTo,
            vec![s_u16_sh.clone(), s_u16_sh.clone(), rng_to],
            slice_ptr(Some(1), 0, 2),
            Val::RangeTo(1),
        ),
        (
            "RangeFrom u16",
            CoreCallOp::SliceGetUncheckedRangeFrom,
            vec![s_u16_sh.clone(), s_u16_sh, rng_from],
            slice_ptr(Some(1), 0, 2),
            Val::RangeFrom(1),
        ),
        (
            "PtrAdd u64",
            ptr_add.clone(),
            vec![p_sh_u8.clone(), p_sh_u8.clone(), U64_TY],
            ptr_val(Some(1), 0),
            Val::u64(1),
        ),
        (
            "PtrAdd mut",
            ptr_add.clone(),
            vec![p_sh_u8.clone(), p_mut_u8, USIZE_TY],
            ptr_val(Some(1), 0),
            Val::usize_val(1),
        ),
        (
            "PtrAdd pt",
            ptr_add.clone(),
            vec![p_sh_u8.clone(), p_sh_u16.clone(), USIZE_TY],
            ptr_val(Some(1), 0),
            Val::usize_val(1),
        ),
        (
            "PtrAdd dst",
            ptr_add,
            vec![p_sh_u16, p_sh_u8, USIZE_TY],
            ptr_val(Some(1), 0),
            Val::usize_val(1),
        ),
        (
            "Sub u64 r",
            sub.clone(),
            vec![USIZE_TY, USIZE_TY, U64_TY],
            Val::usize_val(5),
            Val::u64(1),
        ),
        ("Sub u64 both", sub.clone(), vec![USIZE_TY, U64_TY, U64_TY], Val::u64(5), Val::u64(1)),
    ] {
        assert_unsup(&call2_v2(op, tys, a1, a2, &mem), label);
    }

    let sub_eq =
        call2_v2(sub.clone(), vec![USIZE_TY; 3], Val::usize_val(5), Val::usize_val(5), &mem);
    assert_ret(&sub_eq, &Val::usize_val(0), "Sub eq");
    let sub_uf = call2_v2(sub, vec![USIZE_TY; 3], Val::usize_val(3), Val::usize_val(5), &mem);
    assert_ub(&sub_uf, UbClass::UncheckedArithOverflow, "Sub underflow");
}

#[test]
fn enum_discriminant_switch_int_bounds_and_check_val_edges() {
    let zst_enum = enum_ty(1, EnumTagRepr::ZeroSized, vec![7]);
    let zst_ty = Ty::Enum(zst_enum.clone());
    let i8_ty = Ty::Int(I8_ITY);
    let discr_stmt =
        assign_stmt(0, Rvalue::Discriminant { place: Place { local: 1, projection: Vec::new() } });
    let seven = Val::Scalar(ScalarVal::new(IntWidth::I8, true, 7));

    // Both `None`-slot (uninit) and `Some` ZST enum `Discriminant` return `7`.
    let zst_body = assign_body(1, vec![i8_ty.clone(), zst_ty.clone()], vec![discr_stmt.clone()]);
    assert_step_ret(
        &step_raw_v2(&CallerMemory::default(), None, zst_body.clone()),
        &seven,
        "None ZST",
    );
    let zst_v0 = Val::EnumVal { ty: zst_enum.clone(), variant: 0 };
    assert_ret(&eval_v1(zst_body, &[zst_v0]), &seven, "init ZST");

    // Indirect scalar enum `Discriminant` via `AddressOf` in Profile v2.
    let scalar_enum = enum_ty(2, EnumTagRepr::Scalar(U8_ITY), vec![3, 9]);
    let scalar_ty = Ty::Enum(scalar_enum.clone());
    let addr_stmt = assign_stmt(
        2,
        Rvalue::AddressOf { mutability: SHARED, place: Place { local: 1, projection: Vec::new() } },
    );
    let indirect = assign_body(
        1,
        vec![i8_ty, scalar_ty.clone(), ptr_ty(SHARED, scalar_ty)],
        vec![addr_stmt, discr_stmt],
    );
    let ind_res = eval_v2(
        indirect,
        &[Val::EnumVal { ty: scalar_enum.clone(), variant: 1 }],
        CallerMemory::default(),
    );
    assert_ret(
        &ind_res,
        &Val::Scalar(ScalarVal::new(IntWidth::I8, true, 9)),
        "indirect Discriminant",
    );

    // `bool` and `char` `SwitchInt` bounds (`255`/`256`, `u32::MAX`/`+1`).
    let sw = |ty: Ty, targets: Vec<(u128, u32)>, arg: Val| {
        let const_ret = |bits: u128| {
            let op = Operand::Constant { ty: U8_TY, lit: ConstLit::Scalar { bits } };
            ret_block(vec![assign_stmt(0, Rvalue::Use { operand: op, with_retag: false })])
        };
        let term = Terminator::SwitchInt { operand: copy_op(1), targets, otherwise: 2 };
        let b0 = Block { statements: Vec::new(), terminator: term, cleanup: false };
        let body = Body {
            arg_count: 1,
            is_unsafe: false,
            local_tys: vec![U8_TY, ty],
            blocks: vec![b0, const_ret(11), const_ret(22)],
            identity: "entry".into(),
        };
        eval_v1(body, &[arg])
    };
    assert_ub(
        &sw(Ty::Bool, vec![(255, 1)], Val::Bool(false)),
        UbClass::SyntheticInvalidConstOrSwitch,
        "bool 255",
    );
    assert_unsup(&sw(Ty::Bool, vec![(256, 1)], Val::Bool(false)), "bool > 255");
    assert_ret(&sw(Ty::Char, vec![(65, 1)], Val::Char('A')), &Val::u8(11), "char match");
    assert_ret(&sw(Ty::Char, vec![(66, 1)], Val::Char('A')), &Val::u8(22), "char miss");
    let max_u32 = u128::from(u32::MAX);
    assert_ub(
        &sw(Ty::Char, vec![(max_u32, 1)], Val::Char('A')),
        UbClass::SyntheticInvalidConstOrSwitch,
        "char u32::MAX",
    );
    assert_unsup(&sw(Ty::Char, vec![(max_u32 + 1, 1)], Val::Char('A')), "char > u32::MAX");

    // `check_val` enum bounds/identity/admissibility and `OverflowPair` guards.
    let bad_enum = enum_ty(3, EnumTagRepr::ZeroSized, Vec::new());
    assert!(!check_val(
        &Val::EnumVal { ty: zst_enum.clone(), variant: 1 },
        &Ty::Enum(zst_enum.clone()),
        true
    ));
    assert!(!check_val(&Val::EnumVal { ty: scalar_enum, variant: 0 }, &Ty::Enum(zst_enum), true));
    assert!(!check_val(
        &Val::EnumVal { ty: bad_enum.clone(), variant: 0 },
        &Ty::Enum(bad_enum),
        true
    ));
    assert!(!check_val(&Val::Tuple(vec![Val::u8(1)]), &Ty::OverflowPair(U8_ITY), true));
    assert!(!check_val(&Val::Tuple(vec![Val::u8(1), Val::u8(2)]), &Ty::OverflowPair(U8_ITY), true));
}
