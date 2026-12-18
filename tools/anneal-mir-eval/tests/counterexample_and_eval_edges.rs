// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, BinOp, Block, Body, CallerMemory, CastKind, ConstLit,
    CoreCallOp, Counterexample, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, MachineState,
    Mutability, Operand, Outcome, PanicStrategy, Place, ProbeConfig, ProbeReport, Program,
    ProjectionElem, PtrVal, Query, RodataByte, Rvalue, ScalarVal, Scope, Statement, StepEvent,
    StepOutcome, StepTrace, TargetEndian, TerminalOut, Terminator, Ty, UnOp, UnwindAction, Val,
    WitnessClass, eval_body, eval_body_auto, eval_body_by_identity, eval_body_with_config,
    eval_body_with_query, is_undefined_fault, probe_body, probe_body_with_policy, trace_location,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const I8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

fn copy_local(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn const_scalar(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn use_operand(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}
fn block(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}
fn ret_u8_block(bits: u128) -> Block {
    block(vec![assign(0, use_operand(const_scalar(U8_TY, bits)))], Terminator::Ret)
}
fn body(arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: "test::entry".into() }
}
fn ret_body(arg_count: usize, local_tys: Vec<Ty>, statements: Vec<Statement>) -> Body {
    body(arg_count, local_tys, vec![block(statements, Terminator::Ret)])
}
fn program(ver: u32, panic: PanicStrategy, local_panic: bool, bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::Crate,
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic,
        has_local_panic_handler: local_panic,
        mir_profile_version: ver,
    }
}
fn program_v1(entry: Body) -> Program {
    program(1, PanicStrategy::Unwind, true, vec![entry])
}
fn program_v2(entry: Body) -> Program {
    program(2, PanicStrategy::Unwind, true, vec![entry])
}
fn ptr_query(bytes: &[u8], align_log2: u32) -> Query {
    let init = bytes.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect();
    let alloc = Allocation {
        alloc_id: 2,
        align_log2,
        mutability: Mutability::Shared,
        bytes: init,
        live: true,
    };
    let ptr = Val::Ptr(PtrVal { alloc_id: Some(2), offset_bytes: 0, width: IntWidth::Isize });
    Query { args: vec![ptr], caller_mem: CallerMemory { allocations: vec![alloc] } }
}
fn is_unsupported(outcome: &Outcome) -> bool {
    matches!(outcome, Outcome::Fault(FaultDetail { kind: FaultKind::Unsupported, .. }))
}
fn returned_val(outcome: Outcome) -> Option<Val> {
    match outcome {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => Some(ret),
        _ => None,
    }
}
fn u8_val(bits: u128) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I8, false, bits))
}
fn step_trace(steps_executed: usize, outcome: Outcome, events: Vec<StepEvent>) -> StepTrace {
    StepTrace {
        body_id: 0,
        identity: String::new(),
        steps_executed,
        fuel_limit: steps_executed.max(1),
        outcome,
        events,
        final_state: None,
    }
}

#[test]
fn probe_report_skipped_unsafe_aborted_model_only_and_fuel() {
    let skipped = ProbeReport::skipped_unsafe_body(7, "k::u".into());
    assert!(skipped.is_unsafe && skipped.skipped_unsafe && skipped.cases_run == 0);
    assert_eq!((skipped.body_id, skipped.identity.as_str()), (7, "k::u"));
    assert!(skipped.first_unwound.is_none() && skipped.first_aborted.is_none());
    assert!(skipped.first_model_only_undefined.is_none() && skipped.first_out_of_fuel.is_none());

    let mut valid_unsafe =
        ret_body(1, vec![U8_TY, U8_TY], vec![assign(0, use_operand(copy_local(1)))]);
    valid_unsafe.is_unsafe = true;
    let mut invalid_unsafe = body(0, vec![Ty::Unit], vec![]);
    invalid_unsafe.is_unsafe = true;
    let (cfg_v1, cfg_v2) = (EvalConfig::profile_v1(), EvalConfig::profile_v2(TargetEndian::Little));
    let probe_cfg = ProbeConfig { max_cases: 4, fuel: 16, seed: 1 };
    let rep_skip = probe_body_with_policy(&program_v1(valid_unsafe), 0, &probe_cfg, &cfg_v1, true);
    assert!(rep_skip.skipped_unsafe && rep_skip.cases_run == 0 && rep_skip.unsupported_count == 0);
    let rep_inv = probe_body_with_policy(&program_v1(invalid_unsafe), 0, &probe_cfg, &cfg_v1, true);
    assert!(!rep_inv.skipped_unsafe && rep_inv.unsupported_count == 1);
    assert!(rep_inv.first_unsupported.is_some());

    // Branch on `bool`: `true` returns 1, `false` invokes `PanicAbort`.
    let str_const = Operand::Constant {
        ty: Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) },
        lit: ConstLit::RodataRef {
            bytes: vec![RodataByte::Init { byte: b'x' }],
            align_log2: 0,
            offset_bytes: 0,
            slice_len: Some(1),
        },
    };
    let abort_term = Terminator::CoreCall {
        op: CoreCallOp::PanicAbort,
        args: vec![str_const],
        dst: Place::local(2),
        target: None,
        unwind: UnwindAction::Continue,
    };
    let switch_term =
        Terminator::SwitchInt { operand: copy_local(1), targets: vec![(1, 1)], otherwise: 2 };
    let abort_body = body(
        1,
        vec![U8_TY, Ty::Bool, Ty::Never],
        vec![block(vec![], switch_term), ret_u8_block(1), block(vec![], abort_term)],
    );
    let abort_prog = program(2, PanicStrategy::Abort, false, vec![abort_body.clone()]);
    let rep_abort = probe_body(&abort_prog, 0, &probe_cfg, &cfg_v2);
    assert_eq!((rep_abort.returned_count, rep_abort.aborted_count), (1, 1));
    let abort_fl = rep_abort.first_aborted.as_ref().unwrap().fault_location.as_ref().unwrap();
    assert!(abort_fl.is_terminator);
    let rep_unw = probe_body(&program_v2(abort_body), 0, &probe_cfg, &cfg_v2);
    assert_eq!((rep_unw.returned_count, rep_unw.unsupported_count), (1, 1));

    // Model-only UB via `AssertKind::NullPtrDeref` and `out_of_fuel` tracking.
    let assert_term = Terminator::Assert {
        cond: copy_local(1),
        expected: true,
        msg: AssertKind::NullPtrDeref,
        target: 1,
        unwind: UnwindAction::Continue,
    };
    let assert_body = body(
        1,
        vec![Ty::Unit, Ty::Bool],
        vec![block(vec![], assert_term), block(vec![], Terminator::Ret)],
    );
    let rep_model = probe_body(&program_v2(assert_body), 0, &probe_cfg, &cfg_v2);
    assert_eq!((rep_model.model_only_unreplayed_ub_count, rep_model.replayable_ub_count), (1, 0));
    let model_ce = rep_model.first_model_only_undefined.as_ref().unwrap();
    assert_eq!(model_ce.witness_class, Some(WitnessClass::ModelOnlyUnreplayed));
    assert!(model_ce.witness_note.is_some() && rep_model.first_replayable_undefined.is_none());

    let loop_body =
        body(1, vec![Ty::Unit, U8_TY], vec![block(vec![], Terminator::Goto { block: 0 })]);
    let oof_cfg = ProbeConfig { max_cases: 4, fuel: 2, seed: 1 };
    let rep_oof = probe_body(&program_v2(loop_body), 0, &oof_cfg, &cfg_v2);
    assert_eq!(rep_oof.out_of_fuel_count, 4);
    let oof_fl = rep_oof.first_out_of_fuel.as_ref().unwrap().fault_location.as_ref().unwrap();
    assert_eq!(oof_fl.kind.as_deref(), Some("out_of_fuel"));
}

#[test]
fn probe_candidates_tuples_slices_chars_ranges_and_seed_determinism() {
    let default_cfg = ProbeConfig::default();
    assert_eq!(
        (default_cfg.max_cases, default_cfg.fuel, default_cfg.seed),
        (256, 100_000, 0x9e37_79b9_7f4a_7c15)
    );
    let (cfg_v1, cfg_v2) = (EvalConfig::profile_v1(), EvalConfig::profile_v2(TargetEndian::Little));

    // Pair `(&mut u8, &mut u8)` inside one tuple gets disjoint alloc ids.
    let mut_u8 = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(U8_TY) };
    let tuple_body =
        ret_body(1, vec![Ty::Unit, Ty::Tuple { fields: vec![mut_u8.clone(), mut_u8] }], vec![]);
    let cfg_6 = ProbeConfig { max_cases: 6, fuel: 16, seed: 3 };
    assert_eq!(probe_body(&program_v2(tuple_body), 0, &cfg_6, &cfg_v2).returned_count, 6);

    // `(Never, Unsupported)` fails admission; `(Never, Bool)` is uninhabited.
    let cfg_4 = ProbeConfig { max_cases: 4, fuel: 8, seed: 1 };
    let probe_v2 = |entry: Body, max_cases| {
        probe_body(&program_v2(entry), 0, &ProbeConfig { max_cases, fuel: 8, seed: 9 }, &cfg_v2)
    };
    for (fields, unsup_cnt, uninhabited) in
        [(vec![Ty::Never, Ty::Unsupported], 1, false), (vec![Ty::Never, Ty::Bool], 0, true)]
    {
        let rep = probe_v2(ret_body(1, vec![Ty::Unit, Ty::Tuple { fields }], vec![]), 4);
        assert_eq!((rep.unsupported_count, rep.uninhabited_params), (unsup_cnt, uninhabited));
    }

    // Exercise Slice<u16>, Char, Ordering, RangeTo, RangeFrom, max_cases: 0.
    let slice_ty = Ty::Slice { elem: Box::new(U16_TY) };
    let slice_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(slice_ty) };
    let range_to = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let range_from = Ty::RangeFrom { elem: Box::new(USIZE_TY) };
    let multi_tys = vec![Ty::Unit, slice_ref, Ty::Char, Ty::Ordering, range_to.clone(), range_from];
    assert_eq!(probe_v2(ret_body(5, multi_tys.clone(), vec![]), 12).returned_count, 12);
    assert_eq!(probe_v2(ret_body(5, multi_tys, vec![]), 0).cases_run, 0);
    let v1_rt = ret_body(1, vec![Ty::Unit, range_to], vec![]);
    assert_eq!(probe_body(&program_v1(v1_rt), 0, &cfg_4, &cfg_v1).unsupported_count, 1);

    // Non-UB `Counterexample::from_trace` clears witness fields; seed matches.
    let shl_rv = Rvalue::Binary {
        op: BinOp::ShlUnchecked,
        left: const_scalar(U16_TY, 1),
        right: copy_local(1),
    };
    let shl_prog = program_v1(ret_body(1, vec![U16_TY, U16_TY], vec![assign(0, shl_rv)]));
    let cfg_7 = ProbeConfig { max_cases: 4, fuel: 16, seed: 7 };
    let cfg_8 = ProbeConfig { max_cases: 4, fuel: 16, seed: 8 };
    let rep_7a = probe_body(&shl_prog, 0, &cfg_7, &cfg_v1);
    assert_eq!(rep_7a, probe_body(&shl_prog, 0, &cfg_7, &cfg_v1));
    assert_ne!(rep_7a, probe_body(&shl_prog, 0, &cfg_8, &cfg_v1));
    assert_eq!((rep_7a.undefined_count, rep_7a.replayable_ub_count), (1, 1));
    let unsup_trace = step_trace(0, Outcome::Fault(FaultDetail::unsupported("u")), vec![]);
    let unsup_ce = Counterexample::from_trace(vec![], Default::default(), unsup_trace);
    assert!(unsup_ce.witness_class.is_none() && unsup_ce.witness_note.is_none());
}

#[test]
fn trace_location_display_and_fallback_edges() {
    let body0 = ret_body(0, vec![Ty::Unit], vec![]);
    let mut body1 = ret_body(0, vec![Ty::Unit], vec![]);
    body1.identity = "b1".into();
    let mut prog = program(1, PanicStrategy::Unwind, true, vec![body0, body1]);
    assert!(trace_location(&prog, &eval_body(&prog, 0, &[], 4)).is_none());

    prog.bodies[1].identity = String::new();
    let event = StepEvent {
        step: 3,
        def_id: 1,
        block_idx: 0,
        stmt_idx: 0,
        kind: "nop".into(),
        fault: None,
    };
    let oof_trace = step_trace(3, Outcome::OutOfFuel, vec![event]);
    let loc = trace_location(&prog, &oof_trace).unwrap();
    assert_eq!((loc.step, loc.kind.as_deref(), loc.is_terminator), (3, Some("out_of_fuel"), true));
    let site = loc.format_site(Some(0));
    assert_eq!((site.as_str(), format!("{loc}").as_str()), ("body[1] bb0:term", "bb0:term"));

    let oob_event = StepEvent {
        step: 1,
        def_id: 0,
        block_idx: 99,
        stmt_idx: 0,
        kind: "fault".into(),
        fault: None,
    };
    assert!(trace_location(&prog, &StepTrace { events: vec![oob_event], ..oof_trace }).is_none());
}

#[test]
fn eval_entrypoints_query_switch_int_polarity_and_cleanup_edges() {
    let ref_u32 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U32_TY) };
    let deref_op = Operand::Copy { local: 1, projection: vec![ProjectionElem::Deref] };
    let prog_v2 =
        program_v2(ret_body(1, vec![U32_TY, ref_u32], vec![assign(0, use_operand(deref_op))]));
    assert!(EvalConfig::for_program(&prog_v2, Some(TargetEndian::Big)).is_err());
    let mut prog_v3 = prog_v2.clone();
    prog_v3.mir_profile_version = 3;
    assert!(EvalConfig::for_program(&prog_v3, None).is_err());
    let trace_v3 = eval_body_auto(&prog_v3, 0, &[], 8);
    assert!(!is_undefined_fault(&trace_v3.outcome) && trace_v3.steps_executed == 0);
    assert!(eval_body_by_identity(&prog_v2, "no::such", &[], 4).is_err());

    let query = ptr_query(&0x0403_0201u32.to_le_bytes(), 2);
    let cfg_v2 = EvalConfig::profile_v2(TargetEndian::Little);
    let query_res = eval_body_with_query(&prog_v2, 0, &query, 8, &cfg_v2);
    let expected_val = Val::Scalar(ScalarVal::new(IntWidth::I32, false, 0x0403_0201));
    assert!(!is_undefined_fault(&query_res.outcome));
    assert_eq!(returned_val(query_res.outcome), Some(expected_val));

    // SwitchInt polarity (`otherwise` returns 7, matched target `2` returns 9)
    // and target range / OverflowPair validation.
    let switch_const = |ty: Ty, bits: u128, targets: Vec<(u128, u32)>| {
        let op = Operand::Constant { ty, lit: ConstLit::Scalar { bits } };
        let term = Terminator::SwitchInt { operand: op, targets, otherwise: 1 };
        let entry =
            body(0, vec![U8_TY], vec![block(vec![], term), ret_u8_block(7), ret_u8_block(9)]);
        eval_body_auto(&program_v2(entry), 0, &[], 8).outcome
    };
    let switch_ret =
        |bits: u128, targets: Vec<(u128, u32)>| returned_val(switch_const(Ty::Bool, bits, targets));
    assert_eq!(switch_ret(0, vec![(0, 2)]), Some(u8_val(9)));
    assert_eq!(switch_ret(1, vec![(0, 2)]), Some(u8_val(7)));
    assert_eq!(switch_ret(1, vec![(1, 2)]), Some(u8_val(9)));
    assert_eq!(switch_ret(0, vec![(1, 2)]), Some(u8_val(7)));

    assert!(is_unsupported(&switch_const(Ty::Bool, 0, vec![(256, 1)])));
    assert!(is_undefined_fault(&switch_const(Ty::Bool, 0, vec![(2, 1)])));
    assert!(is_unsupported(&switch_const(Ty::Char, 97, vec![(u128::from(u32::MAX) + 1, 1)])));
    assert!(is_undefined_fault(&switch_const(Ty::Char, 97, vec![(0xD800, 1)])));
    assert!(is_unsupported(&switch_const(I8_TY, 1, vec![(0x100, 1)])));

    let switch_ov = |targets: Vec<(u128, u32)>| {
        let ov_ty = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
        let rv = Rvalue::Binary {
            op: BinOp::AddWithOverflow,
            left: const_scalar(U8_TY, 1),
            right: const_scalar(U8_TY, 2),
        };
        let term = Terminator::SwitchInt { operand: copy_local(1), targets, otherwise: 1 };
        let entry =
            body(0, vec![U8_TY, ov_ty], vec![block(vec![assign(1, rv)], term), ret_u8_block(7)]);
        eval_body_auto(&program_v2(entry), 0, &[], 8).outcome
    };
    assert!(matches!(switch_ov(vec![]), Outcome::Returned(_)));
    assert!(is_unsupported(&switch_ov(vec![(0, 1)])));
}

#[test]
fn eval_v1_v2_machine_state_and_rvalue_fail_closed_edges() {
    let call_term = Terminator::Call {
        callee: 0,
        args: vec![],
        dst_local: 0,
        dst_projection: vec![],
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    let rec_prog = program_v1(body(
        0,
        vec![Ty::Unit],
        vec![block(vec![], call_term), block(vec![], Terminator::Ret)],
    ));
    let (cfg_v1, cfg_v2) = (EvalConfig::profile_v1(), EvalConfig::profile_v2(TargetEndian::Little));
    let rec_trace = eval_body(&rec_prog, 0, &[], 3);
    assert_eq!(rec_trace.outcome, Outcome::OutOfFuel);
    let mut state = rec_trace.final_state.unwrap();
    assert!(state.frames.len() > 1 && state.force_allocation(&rec_prog, 0, &cfg_v1).is_err());

    let eval_v1 = |entry: Body| eval_body(&program_v1(entry), 0, &[], 4).outcome;
    let init_0 = assign(0, use_operand(const_scalar(U8_TY, 9)));
    let sd_stmts = vec![init_0.clone(), Statement::StorageDead { local: 0 }];
    assert!(is_unsupported(&eval_v1(ret_body(0, vec![U8_TY], sd_stmts))));
    let pm_stmt = Statement::PlaceMention { local: 0, projection: vec![ProjectionElem::Deref] };
    assert!(is_unsupported(&eval_v1(ret_body(0, vec![U8_TY], vec![init_0, pm_stmt]))));
    let clean_prog = program_v1(body(
        0,
        vec![Ty::Unit],
        vec![Block { statements: vec![], terminator: Terminator::Ret, cleanup: true }],
    ));
    let mut clean_state = MachineState::init(&clean_prog, 0, &[], &cfg_v1).unwrap();
    let clean_step = clean_state.step(&clean_prog, &cfg_v1);
    assert!(matches!(
        clean_step,
        StepOutcome::Fault(FaultDetail { kind: FaultKind::Unsupported, .. })
    ));

    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let query_1 = ptr_query(&[7], 0);
    let eval_q = |entry| eval_body_with_query(&program_v2(entry), 0, &query_1, 4, &cfg_v2).outcome;
    let retag_stmt = assign(0, Rvalue::Use { operand: copy_local(1), with_retag: true });
    let retag_body = ret_body(1, vec![ref_u8.clone(), ref_u8.clone()], vec![retag_stmt]);
    assert!(is_unsupported(&eval_q(retag_body)));

    let meta_stmt = assign(0, Rvalue::Unary { op: UnOp::PtrMetadata, operand: copy_local(1) });
    let meta_body = ret_body(1, vec![Ty::Unit, ref_u8], vec![meta_stmt]);
    assert_eq!(returned_val(eval_q(meta_body)), Some(Val::Unit));

    let raw_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let int_to_ptr = Rvalue::Cast {
        cast_kind: CastKind::IntToPtr,
        operand: const_scalar(U32_TY, 4),
        ty: raw_u8.clone(),
    };
    let itp_prog = program_v2(ret_body(0, vec![raw_u8, U32_TY], vec![assign(0, int_to_ptr)]));
    assert!(is_unsupported(&eval_body_with_config(&itp_prog, 0, &[], 4, &cfg_v2).outcome));
}
