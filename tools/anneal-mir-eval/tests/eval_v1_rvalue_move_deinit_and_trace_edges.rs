// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_mir_eval::eval`: `sysroot_num_body`, query/event
//! tracing (`eval_body_by_identity`, `eval_body_with_query`, `record_events`),
//! move-deinit byte-span tracking, and Profile v1 `eval_operand_to_slot_v1` /
//! `eval_primitive_operand_v1` / `eval_rvalue_v1` fault classifications.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    eval::{
        EvalConfig, LocalSlot, MachineState, Outcome, Query, StepOutcome, StepTrace, TerminalOut,
        eval_body, eval_body_by_identity, eval_body_with_caller_mem, eval_body_with_config,
        eval_body_with_query, sysroot_num_body,
    },
    ir::{
        BinOp, Block, Body, CastKind, ConstLit, CoreCallOp, EnumTagRepr, EnumTy, IntTy, IntWidth,
        Mutability, Operand, PanicStrategy, Place, Program, ProjectionElem, RodataByte, Rvalue,
        Scope, Statement, SysrootNumKind, SysrootNumOp, Terminator, Ty, UnOp, UnwindAction,
    },
    memory::{CallerMemory, LayoutData, TargetEndian, store_indirect},
    value::{FaultDetail, FaultKind, ScalarVal, UbClass, Val},
};

type Flt = (FaultKind, Option<UbClass>);

const U8_IT: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U16_IT: IntTy = IntTy { width: IntWidth::I16, signed: false };
const U32_IT: IntTy = IntTy { width: IntWidth::I32, signed: false };
const T_U8: Ty = Ty::Int(U8_IT);
const T_U16: Ty = Ty::Int(U16_IT);
const T_U32: Ty = Ty::Int(U32_IT);
const UNSUP: Flt = (FaultKind::Unsupported, None);
const fn ub(c: UbClass) -> Flt {
    (FaultKind::Undefined, Some(c))
}

fn u8_val(v: u8) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I8, false, u128::from(v)))
}

fn u32_val(v: u32) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I32, false, u128::from(v)))
}

fn u32_c(v: u32) -> Operand {
    Operand::Constant { ty: T_U32, lit: ConstLit::Scalar { bits: u128::from(v) } }
}

fn cp(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn mv(local: u32) -> Operand {
    Operand::Move { local, projection: Vec::new() }
}

fn use_op(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn ref_mut(local: u32) -> Rvalue {
    Rvalue::Ref { mutability: Mutability::Mut, place: Place::local(local) }
}

fn prog(version: u32, bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::SelectedUnit { roots: BTreeSet::new(), instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: version,
    }
}

fn body1(args: usize, tys: Vec<Ty>, stmts: Vec<Statement>, term: Terminator) -> Body {
    Body {
        arg_count: args,
        is_unsafe: false,
        local_tys: tys,
        blocks: vec![Block { statements: stmts, terminator: term, cleanup: false }],
        identity: String::from("test::fn_body"),
    }
}

fn v1_ret(tys: Vec<Ty>, stmts: Vec<Statement>) -> Program {
    prog(1, vec![body1(0, tys, stmts, Terminator::Ret)])
}

fn v2_ret(tys: Vec<Ty>, stmts: Vec<Statement>) -> Program {
    prog(2, vec![body1(0, tys, stmts, Terminator::Ret)])
}

fn check_fault(lbl: &str, f: &FaultDetail, flt: Flt, msg: &str) {
    assert_eq!((f.kind, f.ub_class), flt, "{lbl}: {f:?}");
    assert!(f.reason.contains(msg), "{lbl}: want `{msg}`, got `{}`", f.reason);
}

fn check_tr_fault(lbl: &str, tr: &StepTrace, flt: Flt, msg: &str) {
    let Outcome::Fault(f) = &tr.outcome else { panic!("{lbl}: got {:?}", tr.outcome) };
    check_fault(lbl, f, flt, msg);
}

fn r1(tys: &[Ty], stmts: &[Statement], flt: Flt, msg: &str) {
    check_tr_fault(msg, &eval_body(&v1_ret(tys.to_vec(), stmts.to_vec()), 0, &[], 16), flt, msg);
}

fn v1_step_err(
    tys: &[Ty],
    stmts: &[Statement],
    tweak: impl FnOnce(&mut Program, &mut MachineState),
    flt: Flt,
    msg: &str,
) {
    let v1 = EvalConfig::profile_v1();
    let mut p = v1_ret(tys.to_vec(), stmts.to_vec());
    let mut st = MachineState::init(&p, 0, &[], &v1).unwrap();
    tweak(&mut p, &mut st);
    let StepOutcome::Fault(f) = st.step(&p, &v1) else { panic!("{msg}: expected fault") };
    check_fault(msg, &f, flt, msg);
}

fn check_ret(lbl: &str, tr: &StepTrace, want: Val) {
    match &tr.outcome {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => assert_eq!(*ret, want, "{lbl}"),
        other => panic!("{lbl}: expected Returned, got {other:?}"),
    }
}

#[test]
fn sysroot_num_body_and_trace_query_event_edges() {
    for (kind, expect_unsafe) in [
        (SysrootNumKind::UncheckedAdd, true),
        (SysrootNumKind::UncheckedSub, true),
        (SysrootNumKind::UncheckedMul, true),
        (SysrootNumKind::WrappingAdd, false),
        (SysrootNumKind::WrappingSub, false),
        (SysrootNumKind::WrappingMul, false),
    ] {
        let b = sysroot_num_body(SysrootNumOp { kind, ty: U8_IT });
        assert_eq!((b.is_unsafe, b.arg_count), (expect_unsafe, 2));
        assert_eq!(
            (&*b.identity, &b.local_tys[..]),
            ("core::num::sysroot", &[T_U8, T_U8, T_U8][..])
        );
    }

    let add = SysrootNumOp { kind: SysrootNumKind::UncheckedAdd, ty: U8_IT };
    let sys = prog(1, vec![sysroot_num_body(add)]);
    check_ret("sysroot add", &eval_body(&sys, 0, &[u8_val(200), u8_val(10)], 8), u8_val(210));

    let ovf = eval_body(&sys, 0, &[u8_val(250), u8_val(10)], 8);
    assert_eq!((ovf.steps_executed, ovf.events.len(), &*ovf.events[0].kind), (1, 1, "fault"));
    assert_eq!(
        ovf.events[0].fault.as_ref().unwrap().ub_class,
        Some(UbClass::UncheckedArithOverflow)
    );

    // `eval_body_by_identity` lookup vs unknown-identity error.
    let by_id =
        eval_body_by_identity(&sys, "core::num::sysroot", &[u8_val(1), u8_val(2)], 8).unwrap();
    assert_eq!((by_id.steps_executed, by_id.events.len()), (2, 2));
    assert!(by_id.events[1].kind == "terminal" && by_id.events[1].fault.is_none());
    let miss = eval_body_by_identity(&sys, "missing::fn", &[], 8).unwrap_err();
    assert!(miss.reason.contains("no body with identity 'missing::fn' found"));

    // `eval_body_with_query`, `record_events: false`, init fail, OutOfFuel.
    let query = Query { args: vec![u8_val(3), u8_val(4)], caller_mem: CallerMemory::default() };
    let no_ev = EvalConfig { record_events: false, ..EvalConfig::profile_v1() };
    let q_tr = eval_body_with_query(&sys, 0, &query, 8, &no_ev);
    assert!(q_tr.steps_executed == 2 && q_tr.events.is_empty());
    check_ret("no-ev", &q_tr, u8_val(7));
    let ovf_q = Query { args: vec![u8_val(250), u8_val(10)], caller_mem: CallerMemory::default() };
    let ub_ovf = Some(UbClass::UncheckedArithOverflow);
    let t = eval_body_with_query(&sys, 0, &ovf_q, 8, &no_ev);
    assert!(t.events.is_empty());
    assert!(matches!(t.outcome, Outcome::Fault(ref f) if f.ub_class == ub_ovf));
    let wr_op = SysrootNumOp { kind: SysrootNumKind::WrappingAdd, ty: U8_IT };
    let wr = prog(1, vec![sysroot_num_body(wr_op)]);
    check_ret("wrap", &eval_body(&wr, 0, &[u8_val(250), u8_val(10)], 8), u8_val(4));

    let v1 = EvalConfig::profile_v1();
    let bad = eval_body_with_caller_mem(&sys, 0, &[], CallerMemory::default(), 8, &v1);
    assert_eq!((bad.steps_executed, bad.events.len(), bad.final_state.is_none()), (0, 0, true));

    let mut lp = prog(1, vec![body1(0, vec![Ty::Unit], Vec::new(), Terminator::Goto { block: 0 })]);
    let out_of_fuel = eval_body(&lp, 0, &[], 1);
    assert_eq!((out_of_fuel.steps_executed, out_of_fuel.events.len()), (1, 1));
    assert!(out_of_fuel.final_state.is_some() && matches!(out_of_fuel.outcome, Outcome::OutOfFuel));

    // Profile v2 PanicAbort emits `"abort"` terminal event when recorded.
    lp.mir_profile_version = 2;
    lp.panic = PanicStrategy::Abort;
    lp.has_local_panic_handler = false;
    let str_ty = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };
    let str_lit = ConstLit::RodataRef {
        bytes: vec![RodataByte::Init { byte: b'x' }],
        align_log2: 0,
        offset_bytes: 0,
        slice_len: Some(1),
    };
    lp.bodies[0].local_tys = vec![Ty::Never, Ty::Unit];
    lp.bodies[0].blocks[0].terminator = Terminator::CoreCall {
        op: CoreCallOp::PanicAbort,
        args: vec![Operand::Constant { ty: str_ty, lit: str_lit }],
        dst: Place::local(0),
        target: None,
        unwind: UnwindAction::Terminate,
    };
    let v2 = EvalConfig::profile_v2(TargetEndian::Little);
    let ab = eval_body_with_config(&lp, 0, &[], 4, &v2);
    assert_eq!((ab.steps_executed, &*ab.events[0].kind), (1, "abort"));
    assert!(matches!(ab.outcome, Outcome::Aborted { .. }));
    let no_ev2 = EvalConfig { record_events: false, ..v2 };
    let ab_no_ev = eval_body_with_config(&lp, 0, &[], 4, &no_ev2);
    assert!(ab_no_ev.events.is_empty() && matches!(ab_no_ev.outcome, Outcome::Aborted { .. }));
}

#[test]
fn move_deinit_byte_spans_and_indirect_local_tracking_edges() {
    let ref_u32 = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(T_U32) };
    let ptr_u32 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(T_U32) };
    let ref_unit = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(Ty::Unit) };
    let v2 = EvalConfig::profile_v2(TargetEndian::Little);
    let deref_cp = |local| Operand::Copy { local, projection: vec![ProjectionElem::Deref] };

    // Move out of indirect u32 (`_1`), then deref-read via `_2`.
    let mv_deref = v2_ret(
        vec![T_U32, T_U32, ref_u32.clone(), T_U32],
        vec![
            Statement::StorageLive { local: 1 },
            assign(1, use_op(u32_c(77))),
            assign(2, ref_mut(1)),
            assign(3, use_op(mv(1))),
            assign(0, use_op(deref_cp(2))),
        ],
    );
    let tr_mv = eval_body_with_config(&mv_deref, 0, &[], 16, &v2);
    check_tr_fault("deref moved", &tr_mv, ub(UbClass::MoveDeinitLocalRead), "uninit");

    // Deref never-init indirect `_1` via `*const u32` -> `UninitMemoryRead`.
    let addr1 = Rvalue::AddressOf { mutability: Mutability::Shared, place: Place::local(1) };
    let uninit_deref = v2_ret(
        vec![T_U32, T_U32, ptr_u32],
        vec![Statement::StorageLive { local: 1 }, assign(2, addr1), assign(0, use_op(deref_cp(2)))],
    );
    let tr_un = eval_body_with_config(&uninit_deref, 0, &[], 16, &v2);
    check_tr_fault("deref uninit", &tr_un, ub(UbClass::UninitMemoryRead), "uninit");

    // Overwrite clears moved bytes; ZST write hits `clear_move_deinit_span(0)`.
    let zst_const = use_op(Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized });
    let ow_zst = v2_ret(
        vec![T_U32, T_U32, ref_u32.clone(), Ty::Unit, ref_unit, T_U32],
        vec![
            Statement::StorageLive { local: 1 },
            Statement::StorageLive { local: 3 },
            assign(1, use_op(u32_c(11))),
            assign(2, ref_mut(1)),
            assign(4, ref_mut(3)),
            assign(3, zst_const),
            assign(5, use_op(mv(1))),
            assign(1, use_op(u32_c(99))),
            assign(0, use_op(deref_cp(2))),
        ],
    );
    check_ret("overwrite clears", &eval_body_with_config(&ow_zst, 0, &[], 16, &v2), u32_val(99));
    let mut ow_st = MachineState::init(&ow_zst, 0, &[], &v2).expect("init ow_zst");
    for _ in 0..8 {
        assert!(matches!(ow_st.step(&ow_zst, &v2), StepOutcome::Stepped { .. }));
    }
    let LocalSlot::Indirect { place: ow_p } = ow_st.frames[0].locals[1] else { panic!("ind") };
    ow_st.mem.write_uninit(ow_p, 4, 2).expect("write_uninit");
    let StepOutcome::Fault(f_ow) = ow_st.step(&ow_zst, &v2) else { panic!("want fault") };
    check_fault("ow cleared moved bytes", &f_ow, ub(UbClass::UninitMemoryRead), "uninit");

    // `StorageDead(1)` clears only `_1`; `_3` keeps `MoveDeinitLocalRead`.
    let dead_other = v2_ret(
        vec![T_U32, T_U32, ref_u32.clone(), T_U32, ref_u32, T_U32],
        vec![
            Statement::StorageLive { local: 1 },
            Statement::StorageLive { local: 3 },
            assign(1, use_op(u32_c(1))),
            assign(3, use_op(u32_c(2))),
            assign(2, ref_mut(1)),
            assign(4, ref_mut(3)),
            assign(5, use_op(mv(1))),
            assign(0, use_op(mv(3))),
            Statement::StorageDead { local: 1 },
            assign(5, use_op(deref_cp(4))),
        ],
    );
    let tr_keep = eval_body_with_config(&dead_other, 0, &[], 16, &v2);
    check_tr_fault("keep other", &tr_keep, ub(UbClass::MoveDeinitLocalRead), "uninit");
}

#[test]
fn profile_v1_operand_slot_and_dead_uninit_move_edges() {
    use UbClass::{DeadLocalAccess, MoveDeinitLocalRead, UninitLocalRead};
    let dead = Statement::StorageDead { local: 1 };
    let u2 = &[T_U32, T_U32];
    let u3 = vec![T_U32; 3];
    let cp_dead = assign(0, use_op(Operand::CopyPlace { place: Place::local(1) }));
    let mv_dead = assign(0, use_op(Operand::MovePlace { place: Place::local(1) }));
    let proj =
        assign(0, use_op(Operand::Copy { local: 1, projection: vec![ProjectionElem::Deref] }));
    let mv_imm = [assign(1, use_op(u32_c(5))), assign(2, use_op(mv(1))), assign(0, use_op(cp(1)))];
    let non_prim = assign(0, Rvalue::Binary { op: BinOp::Eq, left: cp(1), right: cp(1) });
    let uninit_un = assign(0, Rvalue::Unary { op: UnOp::Not, operand: cp(1) });
    let (u_dl, u_mv, u_un) = (ub(DeadLocalAccess), ub(MoveDeinitLocalRead), ub(UninitLocalRead));
    r1(u2, &[dead.clone(), cp_dead], u_dl, "Copy from dead local");
    r1(u2, &[dead, mv_dead], u_dl, "Move from dead local");
    r1(&[T_U32], &[assign(0, use_op(cp(9)))], UNSUP, "operand local out of bounds");
    r1(u2, &[proj], UNSUP, "projected operand unsupported in Profile v1");
    r1(&u3, &mv_imm, u_mv, "Use reading uninitialized value");
    r1(u2, &[assign(0, use_op(cp(1)))], u_un, "Use reading uninitialized value");
    r1(&[Ty::Bool, Ty::Ordering], &[non_prim], UNSUP, "non-primitive operand type");
    r1(u2, &[uninit_un], u_un, "reading uninitialized primitive operand");

    // `LocalSlot::Indirect` moved read and `ty_ok` guard in Profile v1.
    let v1 = EvalConfig::profile_v1();
    let p_ind = v1_ret(u3, vec![assign(2, use_op(mv(1))), assign(0, use_op(cp(1)))]);
    let mut st = MachineState::init(&p_ind, 0, &[], &v1).unwrap();
    let place = st.mem.try_allocate_stack(LayoutData { size: 4, align_log2: 2 }).unwrap();
    store_indirect(&mut st.mem, TargetEndian::Big, &T_U32, place, &u32_val(12), false).unwrap();
    st.frames[0].locals[1] = LocalSlot::Indirect { place };
    assert!(matches!(st.step(&p_ind, &v1), StepOutcome::Stepped { .. }));
    let StepOutcome::Fault(f_ind) = st.step(&p_ind, &v1) else { panic!("want v1 indirect fault") };
    check_fault("v1 moved ind", &f_ind, u_mv, "Use reading uninitialized value");

    let cp1 = [assign(0, use_op(cp(1)))];
    let pt = LocalSlot::PartialTuple { fields: vec![None] };
    v1_step_err(
        &[T_U32, T_U8],
        &cp1,
        |_, st| {
            let p_u8 = st.mem.try_allocate_stack(LayoutData { size: 1, align_log2: 0 }).unwrap();
            st.frames[0].locals[1] = LocalSlot::Indirect { place: p_u8 };
        },
        UNSUP,
        "operand type rejected before indirect load",
    );
    v1_step_err(u2, &cp1, |_, st| st.frames[0].locals[1] = pt, UNSUP, "partially moved tuple");
}

#[test]
fn profile_v1_rvalue_use_cast_discriminant_and_unsupported_edges() {
    let retag = [assign(0, Rvalue::Use { operand: cp(1), with_retag: true })];
    let sh_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(T_U8) };
    let unit2 = &[const { Ty::Unit }; 2];
    v1_step_err(unit2, &retag, |p, _| p.bodies[0].local_tys[0] = sh_u8, UNSUP, "retagging Use");

    let cast = |ty| Rvalue::Cast { cast_kind: CastKind::IntToInt, operand: cp(1), ty };
    let (u16_8, u_un) = (&[T_U16, T_U8], ub(UbClass::UninitLocalRead));
    r1(u16_8, &[assign(0, use_op(cp(1)))], UNSUP, "Use operand type disagrees with destination");
    let c_u8 = [assign(0, cast(T_U8))];
    v1_step_err(
        &[T_U8; 2],
        &c_u8,
        |p, _| p.bodies[0].local_tys[0] = T_U16,
        UNSUP,
        "cast assignment destination type invalid",
    );
    let c_u16 = [assign(0, cast(T_U16))];
    let nint = |_: &mut Program, st: &mut MachineState| {
        st.frames[0].locals[1] = LocalSlot::Immediate { val: None }
    };
    v1_step_err(&[T_U16, Ty::Unit], &c_u16, nint, UNSUP, "cast source is not integer-like");
    r1(u16_8, &c_u16, u_un, "Cast reading uninitialized operand");
    r1(&[Ty::Unit], &[assign(0, Rvalue::Unsupported)], UNSUP, "unmodeled Profile v1 MIR rvalue");

    let ety = EnumTy {
        id: 1,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::Scalar(U8_IT),
        discriminants: vec![0, 5],
    };
    let d_stmt = vec![assign(0, Rvalue::Discriminant { place: Place::local(1) })];
    let discr = prog(1, vec![body1(1, vec![T_U8, Ty::Enum(ety.clone())], d_stmt, Terminator::Ret)]);
    check_ret(
        "discr",
        &eval_body(&discr, 0, &[Val::EnumVal { ty: ety, variant: 1 }], 8),
        u8_val(5),
    );
}
