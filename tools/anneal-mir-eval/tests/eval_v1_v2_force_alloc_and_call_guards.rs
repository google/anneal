// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for `MachineState` init/caller-mem validation, `force_allocation`,
//! `step_v1`/`step_v2` framing guards, and V1/V2 terminal call/return checks.

#![forbid(unsafe_code)]

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, Block, Body, CallReturnTarget, CallerMemory, ConstLit,
    CoreCallOp, EvalConfig, FaultDetail, FaultKind, FrameState, IntTy, IntWidth, LocalSlot,
    MachineState, MemPlace, Mutability, Operand, Outcome, PanicStrategy, Place, Program,
    ProjectionElem, PtrVal, RodataByte, Rvalue, Scope, Statement, StepOutcome, TargetEndian,
    Terminator, Ty, UbClass, UnwindAction, Val, eval_body_with_caller_mem, validate_program_config,
};

const V1_CFG: EvalConfig = EvalConfig::profile_v1();
const V2_CFG: EvalConfig = EvalConfig::profile_v2(TargetEndian::Little);

fn u8_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::I8, signed: false })
}
fn usize_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::Isize, signed: false })
}
fn ref_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}
fn ptr_val(alloc_id: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: IntWidth::Isize })
}
fn copy_op(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn move_op(local: u32) -> Operand {
    Operand::Move { local, projection: Vec::new() }
}
fn assign(local: u32, operand: Operand) -> Statement {
    let value = Rvalue::Use { operand, with_retag: false };
    Statement::Assign { local, projection: Vec::new(), value }
}
fn block(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}
fn body(id: &str, arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: id.into() }
}
fn ret_body(id: &str, arg_count: usize, local_tys: Vec<Ty>) -> Body {
    body(id, arg_count, local_tys, vec![block(vec![], Terminator::Ret)])
}
fn prog(mir_profile_version: u32, bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::Crate,
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version,
    }
}
fn ret_tgt(
    block_idx: Option<usize>,
    dst_local: u32,
    proj: Vec<ProjectionElem>,
) -> CallReturnTarget {
    CallReturnTarget { block_idx, dst_local, dst_projection: proj }
}
fn cm_one(alloc_id: u64, mutability: Mutability) -> CallerMemory {
    let bytes = vec![AllocByte::Init { byte: 7, prov: None }];
    let alloc = Allocation { alloc_id, align_log2: 0, mutability, bytes, live: true };
    CallerMemory { allocations: vec![alloc] }
}
fn assert_fault(detail: &FaultDetail, ub: Option<UbClass>, sub: &str) {
    let kind = if ub.is_some() { FaultKind::Undefined } else { FaultKind::Unsupported };
    assert_eq!(detail.kind, kind, "unexpected kind in {detail:?}");
    assert_eq!(detail.ub_class, ub, "unexpected ub_class in {detail:?}");
    assert!(detail.reason.contains(sub), "missing {sub:?} in {:?}", detail.reason);
}
fn err_unsup<T: core::fmt::Debug>(res: Result<T, FaultDetail>, sub: &str) {
    assert_fault(&res.unwrap_err(), None, sub);
}
fn err_ub<T: core::fmt::Debug>(res: Result<T, FaultDetail>, ub: UbClass, sub: &str) {
    assert_fault(&res.unwrap_err(), Some(ub), sub);
}
fn step_unsup(step: StepOutcome, sub: &str) {
    let StepOutcome::Fault(detail) = step else { panic!("expected fault, got {step:?}") };
    assert_fault(&detail, None, sub);
}
fn step_ub(step: StepOutcome, ub: UbClass, sub: &str) {
    let StepOutcome::Fault(detail) = step else { panic!("expected ub {ub:?}, got {step:?}") };
    assert_fault(&detail, Some(ub), sub);
}
fn v2_fault(program: &Program, ub: Option<UbClass>, sub: &str) {
    let cm = CallerMemory::default();
    let out = eval_body_with_caller_mem(program, 0, &[], cm, 8, &V2_CFG).outcome;
    let Outcome::Fault(detail) = out else { panic!("expected fault, got {out:?}") };
    assert_fault(&detail, ub, sub);
}

#[test]
fn init_and_validate_program_config_guards() {
    let ret_u = ret_body("crate::f", 0, vec![Ty::Unit]);
    let mut bad_entry = prog(1, vec![ret_u.clone()]);
    bad_entry.entry_def_id = 1;
    err_unsup(validate_program_config(&bad_entry, &V1_CFG), "entry_def_id out of bounds");

    let prog_v1 = prog(1, vec![ret_u]);
    let init_cm =
        |program, args, cm, cfg| MachineState::init_with_caller_mem(program, 0, args, cm, cfg);
    err_unsup(
        init_cm(&prog_v1, &[], cm_one(1, Mutability::Shared), &V1_CFG),
        "non-empty callerMem",
    );

    let v1_arg = ret_body("crate::g", 1, vec![Ty::Unit, u8_ty()]);
    let bad_v1 = prog(1, vec![v1_arg]);
    err_unsup(MachineState::init(&bad_v1, 0, &[Val::Bool(true)], &V1_CFG), "body parameter types");

    let mut_ref = ref_ty(Mutability::Mut, u8_ty());
    let prog_v2 = prog(2, vec![ret_body("crate::h", 2, vec![Ty::Unit, mut_ref.clone(), mut_ref])]);
    err_unsup(MachineState::init(&prog_v2, 1, &[], &V2_CFG), "entry body id out of bounds");
    err_unsup(
        init_cm(&prog_v2, &[], cm_one(0, Mutability::Mut), &V2_CFG),
        "invalid Profile v2 caller",
    );
    err_unsup(MachineState::init(&prog_v2, 0, &[Val::u8(1)], &V2_CFG), "Profile v2 body parameter");

    let overlap = init_cm(&prog_v2, &[ptr_val(1), ptr_val(1)], cm_one(1, Mutability::Mut), &V2_CFG);
    err_ub(overlap, UbClass::EntryInvalidRefArg, "overlapping mutable reference");
}

#[test]
fn force_allocation_and_step_dispatch_guards() {
    let pair_t = Ty::Tuple { fields: vec![u8_ty(), Ty::Bool] };
    let locals = vec![u8_ty(), u8_ty(), Ty::Bool, pair_t, u8_ty()];
    let p_fa = prog(1, vec![ret_body("crate::fa", 1, locals)]);

    let mut multi = MachineState::init(&p_fa, 0, &[Val::u8(3)], &V1_CFG).unwrap();
    multi.frames.push(multi.frames[0].clone());
    err_unsup(multi.force_allocation(&p_fa, 1, &V1_CFG), "single active frame");

    let mut state = MachineState::init(&p_fa, 0, &[Val::u8(3)], &V1_CFG).unwrap();
    err_unsup(state.force_allocation(&p_fa, 9, &V1_CFG), "local id out of bounds");
    state.frames[0].locals.pop();
    err_unsup(state.force_allocation(&p_fa, 4, &V1_CFG), "local slot out of bounds");

    state.frames[0].locals[2] = LocalSlot::Dead;
    err_ub(state.force_allocation(&p_fa, 2, &V1_CFG), UbClass::DeadLocalAccess, "dead local");

    let unsized_p = prog(1, vec![ret_body("crate::us", 0, vec![u8_ty(), Ty::Str])]);
    state.frames[0].locals[1] = LocalSlot::Immediate { val: None };
    err_unsup(state.force_allocation(&unsized_p, 1, &V1_CFG), "no layout");

    state.frames[0].locals[3] =
        LocalSlot::PartialTuple { fields: vec![Some(Val::Bool(true)), None] };
    err_unsup(state.force_allocation(&p_fa, 3, &V1_CFG), "partially moved tuple");
    state.frames[0].def_id = 5;
    err_unsup(state.force_allocation(&p_fa, 1, &V1_CFG), "active frame body id out of bounds");

    // Moving an immediate local then forcing allocation marks move-deinit.
    let deref_op = Operand::Copy { local: 2, projection: vec![ProjectionElem::Deref] };
    let mv_b0 = block(vec![assign(0, move_op(1))], Terminator::Ret);
    let mv_b1 = block(vec![assign(0, deref_op)], Terminator::Ret);
    let mv_locs = vec![u8_ty(), u8_ty(), ref_ty(Mutability::Shared, u8_ty())];
    let mv_prog = prog(2, vec![body("crate::mv", 1, mv_locs, vec![mv_b0, mv_b1])]);
    let mut mv_st = MachineState::init(&mv_prog, 0, &[Val::u8(5)], &V2_CFG).unwrap();
    assert!(matches!(mv_st.step(&mv_prog, &V2_CFG), StepOutcome::Stepped { .. }));
    let placed = mv_st.force_allocation(&mv_prog, 1, &V2_CFG).unwrap();
    mv_st.frames[0].locals[2] = LocalSlot::Immediate { val: Some(ptr_val(placed.alloc_id)) };
    mv_st.frames[0].block_idx = 1;
    mv_st.frames[0].stmt_idx = 0;
    step_ub(mv_st.step(&mv_prog, &V2_CFG), UbClass::MoveDeinitLocalRead, "uninitialized value");

    // `step_v1` / `step_v2` structural faults (empty/multi frames, OOB).
    let base = MachineState::init(&p_fa, 0, &[Val::u8(1)], &V1_CFG).unwrap();
    let mut empty = base.clone();
    empty.frames.clear();
    step_unsup(empty.step(&p_fa, &V1_CFG), "empty call stack");
    step_unsup(multi.step(&p_fa, &V2_CFG), "single active frame");

    for (cfg, blk_idx, stmt_idx, def_id, msg) in [
        (&V1_CFG, 0, 0, 2, "frame def_id out of bounds"),
        (&V2_CFG, 0, 0, 2, "frame def_id out of bounds"),
        (&V1_CFG, 3, 0, 0, "basic block index out of bounds"),
        (&V2_CFG, 3, 0, 0, "basic block index out of bounds"),
        (&V1_CFG, 0, 5, 0, "statement index out of bounds"),
        (&V2_CFG, 0, 5, 0, "statement index out of bounds"),
    ] {
        let mut st = base.clone();
        st.frames[0].def_id = def_id;
        st.frames[0].block_idx = blk_idx;
        st.frames[0].stmt_idx = stmt_idx;
        step_unsup(st.step(&p_fa, cfg), msg);
    }
}

#[test]
fn v1_ret_and_call_continuation_guards() {
    let caller = ret_body("crate::cr", 1, vec![u8_ty(), u8_ty(), u8_ty()]);
    let callee = ret_body("crate::ce", 1, vec![u8_ty(), u8_ty()]);
    let p_ret = prog(1, vec![caller, callee.clone()]);

    let mut uninit_ret = MachineState::init(&p_ret, 0, &[Val::u8(1)], &V1_CFG).unwrap();
    let _ = uninit_ret.force_allocation(&p_ret, 0, &V1_CFG).unwrap();
    step_ub(
        uninit_ret.step(&p_ret, &V1_CFG),
        UbClass::UninitMemoryRead,
        "uninitialized indirect _0",
    );

    let rt_ok = ret_tgt(Some(0), 0, Vec::new());
    let mut root_cont = MachineState::init(&p_ret, 0, &[Val::u8(1)], &V1_CFG).unwrap();
    root_cont.frames[0].locals[0] = LocalSlot::Immediate { val: Some(Val::u8(9)) };
    root_cont.frames[0].return_to = Some(rt_ok.clone());
    step_unsup(root_cont.step(&p_ret, &V1_CFG), "root frame cannot carry");

    let base_caller = MachineState::init(&p_ret, 0, &[Val::u8(1)], &V1_CFG).unwrap();
    let push_callee = |return_to, caller_def| {
        let mut st = base_caller.clone();
        st.frames[0].def_id = caller_def;
        let locals = vec![
            LocalSlot::Immediate { val: Some(Val::u8(4)) },
            LocalSlot::Immediate { val: Some(Val::u8(1)) },
        ];
        let frame = FrameState {
            def_id: 1,
            block_idx: 0,
            stmt_idx: 0,
            locals,
            sysroot_op: None,
            return_to,
        };
        st.frames.push(frame);
        st
    };
    let rt_proj = ret_tgt(Some(0), 0, vec![ProjectionElem::Deref]);
    step_unsup(push_callee(None, 0).step(&p_ret, &V1_CFG), "non-root frame missing");
    step_unsup(push_callee(Some(rt_proj), 0).step(&p_ret, &V1_CFG), "projected call return");
    step_unsup(push_callee(Some(rt_ok), 9).step(&p_ret, &V1_CFG), "caller body id out of bounds");
    step_unsup(
        push_callee(Some(ret_tgt(Some(0), 9, vec![])), 0).step(&p_ret, &V1_CFG),
        "call return destination local out of bounds",
    );
    let div = push_callee(Some(ret_tgt(None, 0, vec![])), 0).step(&p_ret, &V1_CFG);
    step_ub(div, UbClass::DivergingCallReturned, "diverging call");

    // `eval_call_terminator_v1`: indirect move/alias, admission, bad `dst`.
    let mk_call_p = |args, dst_local, callee_b| {
        let term = Terminator::Call {
            callee: 1,
            args,
            dst_local,
            dst_projection: vec![],
            target: Some(0),
            unwind: UnwindAction::Continue,
        };
        let c_b = body("crate::c", 2, vec![u8_ty(); 4], vec![block(vec![], term)]);
        prog(1, vec![c_b, callee_b])
    };
    let c2_ty = ret_body("crate::c2", 2, vec![u8_ty(), u8_ty(), u8_ty()]);
    let alias_p = mk_call_p(vec![copy_op(1), move_op(2)], 0, c2_ty);
    let mut alias_st = MachineState::init(&alias_p, 0, &[Val::u8(2), Val::u8(3)], &V1_CFG).unwrap();
    let _ = alias_st.force_allocation(&alias_p, 1, &V1_CFG).unwrap();
    step_unsup(alias_st.step(&alias_p, &V1_CFG), "indirect call argument with move");

    let ind_mv_p = mk_call_p(vec![move_op(1)], 0, callee.clone());
    let mut ind_mv = MachineState::init(&ind_mv_p, 0, &[Val::u8(2), Val::u8(3)], &V1_CFG).unwrap();
    let _ = ind_mv.force_allocation(&ind_mv_p, 1, &V1_CFG).unwrap();
    step_unsup(ind_mv.step(&ind_mv_p, &V1_CFG), "indirect call argument with move");

    let mut bad_callee = callee.clone();
    bad_callee.local_tys[1] = Ty::Bool;
    let mm_step_p = mk_call_p(vec![copy_op(1)], 0, bad_callee);
    let mut mm_st = MachineState::init(&ind_mv_p, 0, &[Val::u8(1), Val::u8(2)], &V1_CFG).unwrap();
    step_unsup(mm_st.step(&mm_step_p, &V1_CFG), "Profile v1 static admission");

    let dst_p = mk_call_p(vec![copy_op(1)], 3, callee.clone());
    let dst_base = MachineState::init(&dst_p, 0, &[Val::u8(1), Val::u8(2)], &V1_CFG).unwrap();
    let mut d_dead = dst_base.clone();
    d_dead.frames[0].locals[3] = LocalSlot::Dead;
    step_ub(d_dead.step(&dst_p, &V1_CFG), UbClass::DeadLocalAccess, "storage-dead");

    let mut d_ind = dst_base.clone();
    d_ind.frames[0].locals[3] = LocalSlot::Indirect { place: MemPlace { alloc_id: 2, offset: 0 } };
    step_unsup(d_ind.step(&dst_p, &V1_CFG), "indirect call destination");

    let mut d_pt = dst_base;
    d_pt.frames[0].locals[3] = LocalSlot::PartialTuple { fields: vec![None] };
    step_unsup(d_pt.step(&dst_p, &V1_CFG), "partially moved tuple");

    let oob_p = mk_call_p(vec![copy_op(1)], 9, callee);
    let mut d_oob = MachineState::init(&ind_mv_p, 0, &[Val::u8(1), Val::u8(2)], &V1_CFG).unwrap();
    step_unsup(d_oob.step(&oob_p, &V1_CFG), "static admission");
}

#[test]
fn v2_ret_assert_and_core_call_guards() {
    let clean_blk = Block { statements: vec![], terminator: Terminator::Ret, cleanup: true };
    let clean_p = prog(2, vec![body("crate::cl", 0, vec![Ty::Unit], vec![clean_blk])]);
    v2_fault(&clean_p, None, "cleanup");

    let tup_t = Ty::Tuple { fields: vec![Ty::Bool, Ty::Bool] };
    let tup_p = prog(2, vec![ret_body("crate::pt", 0, vec![tup_t])]);
    let mut pt_st = MachineState::init(&tup_p, 0, &[], &V2_CFG).unwrap();
    pt_st.frames[0].locals[0] =
        LocalSlot::PartialTuple { fields: vec![Some(Val::Bool(true)), None] };
    step_ub(pt_st.step(&tup_p, &V2_CFG), UbClass::MoveDeinitLocalRead, "partially moved tuple");

    let mut dead_st = MachineState::init(&tup_p, 0, &[], &V2_CFG).unwrap();
    dead_st.frames[0].locals[0] = LocalSlot::Dead;
    step_ub(dead_st.step(&tup_p, &V2_CFG), UbClass::DeadLocalAccess, "dead _0");

    // Returning `.rodata` ref, escaping stack ref, overlapping `&mut` refs.
    let str_ty = ref_ty(Mutability::Shared, Ty::Str);
    let ro_bytes = vec![RodataByte::Init { byte: b'a' }];
    let ro_lit =
        ConstLit::RodataRef { bytes: ro_bytes, align_log2: 0, offset_bytes: 0, slice_len: Some(1) };
    let ro_op = Operand::Constant { ty: str_ty.clone(), lit: ro_lit };
    let ro_blks = vec![block(vec![assign(0, ro_op)], Terminator::Ret)];
    v2_fault(&prog(2, vec![body("crate::ro", 0, vec![str_ty], ro_blks)]), None, ".rodata");

    let mut_ref = ref_ty(Mutability::Mut, u8_ty());
    let u8_const = Operand::Constant { ty: u8_ty(), lit: ConstLit::Scalar { bits: 5 } };
    let esc_ref = Statement::Assign {
        local: 0,
        projection: vec![],
        value: Rvalue::Ref { mutability: Mutability::Mut, place: Place::local(1) },
    };
    let esc_blk = block(vec![assign(1, u8_const), esc_ref], Terminator::Ret);
    let esc_p = prog(2, vec![body("crate::esc", 0, vec![mut_ref.clone(), u8_ty()], vec![esc_blk])]);
    v2_fault(&esc_p, Some(UbClass::StackRefEscaped), "escapes");

    let ov_t = Ty::Tuple { fields: vec![mut_ref.clone(), mut_ref] };
    let ov_p = prog(2, vec![ret_body("crate::ov", 0, vec![ov_t])]);
    let ov_cm = cm_one(1, Mutability::Mut);
    let mut ov_st = MachineState::init_with_caller_mem(&ov_p, 0, &[], ov_cm, &V2_CFG).unwrap();
    ov_st.frames[0].locals[0] =
        LocalSlot::Immediate { val: Some(Val::Tuple(vec![ptr_val(1), ptr_val(1)])) };
    step_ub(ov_st.step(&ov_p, &V2_CFG), UbClass::OverlappingMutRefsReturned, "disjointness");

    // `Assert`, `CoreCall`, and `PanicAbort` terminal destination guards.
    let run_term = |locals, term, sub| {
        v2_fault(&prog(2, vec![body("crate::t", 0, locals, vec![block(vec![], term)])]), None, sub)
    };
    let as_term = |cond, msg| Terminator::Assert {
        cond,
        expected: true,
        msg,
        target: 0,
        unwind: UnwindAction::Continue,
    };
    let u8_lit = Operand::Constant { ty: u8_ty(), lit: ConstLit::Scalar { bits: 1 } };
    let false_lit = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } };
    run_term(vec![Ty::Unit], as_term(u8_lit, AssertKind::BoundsCheck), "must be bool");
    run_term(vec![Ty::Unit], as_term(false_lit, AssertKind::DivByZero), "panicking Assert");

    let deref_p = Place { local: 0, projection: vec![ProjectionElem::Deref] };
    let sl_term = |dst| Terminator::CoreCall {
        op: CoreCallOp::SliceLen,
        args: vec![],
        dst,
        target: Some(0),
        unwind: UnwindAction::Continue,
    };
    let pa_term = |dst| Terminator::CoreCall {
        op: CoreCallOp::PanicAbort,
        args: vec![],
        dst,
        target: None,
        unwind: UnwindAction::Terminate,
    };
    run_term(vec![usize_ty()], sl_term(deref_p.clone()), "CoreCall destination must be");
    run_term(vec![usize_ty()], sl_term(Place::local(5)), "CoreCall destination local");
    run_term(
        vec![Ty::Never],
        pa_term(deref_p),
        "panicAbort destination must be an unprojected local",
    );
    run_term(vec![Ty::Unit], pa_term(Place::local(0)), "live `!` local");

    let pa_blks = vec![block(vec![], pa_term(Place::local(0)))];
    let pa_dead_p = prog(2, vec![body("crate::pad", 0, vec![Ty::Never], pa_blks)]);
    let mut pa_dead = MachineState::init(&pa_dead_p, 0, &[], &V2_CFG).unwrap();
    pa_dead.frames[0].locals[0] = LocalSlot::Dead;
    step_unsup(pa_dead.step(&pa_dead_p, &V2_CFG), "live `!` local");
}
