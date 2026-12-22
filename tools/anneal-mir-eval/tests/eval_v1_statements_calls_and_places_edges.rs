// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v1 statement, terminator, call, and place-resolution edge tests.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AssertKind, BinOp, Block, Body, CallerMemory, CastKind, ConstLit, CoreCallOp, EvalConfig,
    FaultDetail, FaultKind, IntTy, IntWidth, LocalSlot, MachineState, MemPlace, Mutability,
    Operand, Outcome, PanicStrategy, Place, Program, ProjectionElem, Rvalue, Scope, Statement,
    StepOutcome, StepTrace, SysrootNumKind, SysrootNumOp, TerminalOut, Terminator, Ty, UbClass,
    UnwindAction, Val, eval_body_with_config,
};

const U8_INT: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U8: Ty = Ty::Int(U8_INT);
const U16: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });

fn prog(bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::SelectedUnit {
            roots: BTreeSet::from([String::from("test::entry")]),
            instantiations: BTreeSet::new(),
        },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: 1,
    }
}

fn body(id: &str, args: usize, tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count: args, is_unsafe: false, local_tys: tys, blocks, identity: id.into() }
}

fn bb(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}

fn entry(args: usize, tys: Vec<Ty>, stmts: Vec<Statement>, term: Terminator) -> Program {
    prog(vec![body("test::entry", args, tys, vec![bb(stmts, term)])])
}

fn u8_prog(stmts: Vec<Statement>, term: Terminator) -> Program {
    entry(0, vec![U8, U8], stmts, term)
}

fn cu8(bits: u8) -> Operand {
    Operand::Constant { ty: U8, lit: ConstLit::Scalar { bits: u128::from(bits) } }
}

fn cp(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn mv(local: u32) -> Operand {
    Operand::Move { local, projection: Vec::new() }
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn set(local: u32, operand: Operand) -> Statement {
    assign(local, Rvalue::Use { operand, with_retag: false })
}

fn call_t(callee: u32, args: Vec<Operand>, dst: u32, target: Option<u32>) -> Terminator {
    Terminator::Call {
        callee,
        args,
        dst_local: dst,
        dst_projection: Vec::new(),
        target,
        unwind: UnwindAction::Continue,
    }
}

fn run(p: &Program, args: &[Val]) -> StepTrace {
    eval_body_with_config(p, 0, args, 16, &EvalConfig::profile_v1())
}

fn ret_u8(trace: StepTrace, expected: u8) {
    let want =
        TerminalOut::Returned { ret: Val::u8(expected), caller_mem: CallerMemory::default() };
    assert_eq!(trace.outcome, Outcome::Returned(want));
}

fn check_fault(f: &FaultDetail, ub: Option<UbClass>, needle: &str) {
    let kind = if ub.is_some() { FaultKind::Undefined } else { FaultKind::Unsupported };
    assert_eq!(f.kind, kind, "kind mismatch: {f:?}");
    assert_eq!(f.ub_class, ub, "ub_class mismatch: {f:?}");
    assert!(f.reason.contains(needle), "`{}` missing `{needle}`", f.reason);
}

fn err(p: &Program, ub: Option<UbClass>, needle: &str) {
    match &run(p, &[]).outcome {
        Outcome::Fault(f) => check_fault(f, ub, needle),
        other => panic!("expected Fault({ub:?}, {needle:?}), got {other:?}"),
    }
}

fn u8_err(stmts: Vec<Statement>, term: Terminator, ub: Option<UbClass>, needle: &str) {
    err(&u8_prog(stmts, term), ub, needle);
}

fn step_prog(slot: Option<(usize, LocalSlot)>, p: &Program, ub: Option<UbClass>, needle: &str) {
    let seed = u8_prog(vec![], Terminator::Ret);
    let mut st = MachineState::init(&seed, 0, &[], &EvalConfig::profile_v1()).expect("init");
    st.frames[0].locals = vec![LocalSlot::Immediate { val: None }; p.bodies[0].local_tys.len()];
    if let Some((idx, s)) = slot {
        st.frames[0].locals[idx] = s;
    }
    match st.step(p, &EvalConfig::profile_v1()) {
        StepOutcome::Fault(f) => check_fault(&f, ub, needle),
        other => panic!("expected StepOutcome::Fault({ub:?}, {needle:?}), got {other:?}"),
    }
}

fn step_entry(tys: Vec<Ty>, stmts: Vec<Statement>, ub: Option<UbClass>, needle: &str) {
    step_prog(None, &entry(0, tys, stmts, Terminator::Ret), ub, needle);
}

#[test]
fn v1_statements_place_mention_storage_and_assign_edges() {
    let pm0 = Statement::PlaceMention { local: 0, projection: vec![] };
    ret_u8(run(&u8_prog(vec![Statement::Nop, set(0, cu8(42)), pm0], Terminator::Ret), &[]), 42);

    let fld = vec![ProjectionElem::Field { field_idx: 0, ty: U8 }];
    let assign_proj = Statement::Assign {
        local: 1,
        projection: fld.clone(),
        value: Rvalue::Use { operand: cu8(1), with_retag: false },
    };
    for (stmt, needle) in [
        (Statement::PlaceMention { local: 0, projection: fld }, "non-empty projection"),
        (Statement::PlaceMention { local: 9, projection: vec![] }, "PlaceMention local out"),
        (Statement::StorageDead { local: 0 }, "StorageDead on return place _0"),
        (assign_proj, "projected assignment"),
        (set(9, cu8(1)), "assignment destination local out of bounds"),
        (Statement::Unsupported, "unmodeled MIR statement"),
    ] {
        u8_err(vec![stmt], Terminator::Ret, None, needle);
    }

    let pm1 = Statement::PlaceMention { local: 1, projection: vec![] };
    for (tys, stmt, needle) in [
        (vec![U8, Ty::Str], pm1, "unsized"),
        (vec![U8], Statement::StorageLive { local: 7 }, "StorageLive local out of bounds"),
        (vec![U8], Statement::StorageDead { local: 7 }, "StorageDead local out of bounds"),
    ] {
        step_entry(tys, vec![stmt], None, needle);
    }
}

#[test]
fn v1_init_locals_storage_live_move_reset_and_dead_access() {
    let tys = vec![U8, U8, U8];
    // Locals with `StorageLive` initialize as Dead before `StorageLive`.
    let s_dead = vec![set(0, cp(2)), Statement::StorageLive { local: 2 }];
    err(
        &entry(0, tys.clone(), s_dead, Terminator::Ret),
        Some(UbClass::DeadLocalAccess),
        "Copy from dead local",
    );

    // `StorageLive` resets moved state and clears `moved_locals_per_frame`.
    let live2 = Statement::StorageLive { local: 2 };
    let stmts = vec![live2.clone(), set(2, cu8(5)), set(1, mv(2)), live2, set(0, cp(2))];
    err(
        &entry(0, tys, stmts, Terminator::Ret),
        Some(UbClass::UninitLocalRead),
        "Use reading uninitialized",
    );

    let moved = vec![set(1, cu8(3)), set(0, mv(1)), set(0, cp(1))];
    u8_err(moved, Terminator::Ret, Some(UbClass::MoveDeinitLocalRead), "Use reading uninitialized");

    // Overwriting a moved local clears the moved flag.
    let reinit = vec![set(1, cu8(3)), set(0, mv(1)), set(1, cu8(9)), set(0, cp(1))];
    ret_u8(run(&u8_prog(reinit, Terminator::Ret), &[]), 9);

    let kill1 = vec![
        Statement::StorageLive { local: 1 },
        set(1, cu8(3)),
        Statement::StorageDead { local: 1 },
    ];
    for (stmt, needle) in [
        (set(0, cp(1)), "Copy from dead local"),
        (set(0, mv(1)), "Move from dead local"),
        (set(1, cu8(9)), "write to dead destination local"),
    ] {
        let mut stmts = kill1.clone();
        stmts.push(stmt);
        u8_err(stmts, Terminator::Ret, Some(UbClass::DeadLocalAccess), needle);
    }
}

#[test]
fn v1_terminators_cleanup_uninit_dead_unreachable_switch_and_unmodeled() {
    let cl_b = Block { statements: vec![], terminator: Terminator::Ret, cleanup: true };
    let cl_p = prog(vec![body("test::entry", 0, vec![U8], vec![cl_b])]);
    err(&cl_p, None, "Return from cleanup block");

    let uninit_ret = entry(0, vec![U8], vec![], Terminator::Ret);
    err(&uninit_ret, Some(UbClass::UninitLocalRead), "returning with uninitialized _0");
    u8_err(
        vec![set(0, cu8(3)), set(1, mv(0))],
        Terminator::Ret,
        Some(UbClass::MoveDeinitLocalRead),
        "returning with uninitialized _0",
    );
    let dead0 = Some((0, LocalSlot::Dead));
    step_prog(dead0, &uninit_ret, Some(UbClass::DeadLocalAccess), "returning with dead _0");

    u8_err(vec![], Terminator::Unreachable, Some(UbClass::UnreachableExecuted), "Unreachable");
    u8_err(vec![], Terminator::Goto { block: 5 }, None, "basic block index");

    let sw_t = Terminator::SwitchInt { operand: cp(1), targets: vec![(7, 1)], otherwise: 2 };
    let b1 = bb(vec![set(0, cu8(11))], Terminator::Ret);
    let b2 = bb(vec![set(0, cu8(22))], Terminator::Ret);
    let sw = prog(vec![body("test::entry", 1, vec![U8, U8], vec![bb(vec![], sw_t), b1, b2])]);
    ret_u8(run(&sw, &[Val::u8(7)]), 11);
    ret_u8(run(&sw, &[Val::u8(8)]), 22);

    let sw_self = Terminator::SwitchInt { operand: cp(1), targets: vec![], otherwise: 0 };
    u8_err(vec![], sw_self.clone(), Some(UbClass::UninitLocalRead), "primitive");
    let unit = Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized };
    err(&entry(0, vec![U8, Ty::Unit], vec![set(1, unit)], sw_self), None, "non-primitive");

    let b_t = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 1 } };
    let assert_t = Terminator::Assert {
        cond: b_t,
        expected: true,
        msg: AssertKind::BoundsCheck,
        target: 0,
        unwind: UnwindAction::Continue,
    };
    let core_t = Terminator::CoreCall {
        op: CoreCallOp::PanicAbort,
        args: vec![],
        dst: Place::local(0),
        target: None,
        unwind: UnwindAction::Terminate,
    };
    for t in [assert_t, core_t, Terminator::UnwindResume, Terminator::Unsupported] {
        u8_err(vec![], t, None, "unmodeled Profile v1 MIR terminator");
    }
}

#[test]
fn v1_call_multiframe_writeback_diverging_and_sysroot() {
    let add_rv = Rvalue::Binary { op: BinOp::Add, left: cp(1), right: cp(2) };
    let helper =
        body("test::add", 2, vec![U8, U8, U8], vec![bb(vec![assign(0, add_rv)], Terminator::Ret)]);
    let c0 = bb(vec![set(2, cu8(1)), set(0, mv(2))], call_t(1, vec![mv(1), cu8(5)], 2, Some(1)));
    let caller = body(
        "test::entry",
        1,
        vec![U8, U8, U8],
        vec![c0, bb(vec![set(0, cp(2))], Terminator::Ret)],
    );
    ret_u8(run(&prog(vec![caller.clone(), helper.clone()]), &[Val::u8(10)]), 15);

    let mut moved_post = caller;
    moved_post.arg_count = 0;
    moved_post.blocks[0].statements.insert(0, set(1, cu8(10)));
    moved_post.blocks[1].statements = vec![set(0, cp(1))];
    err(
        &prog(vec![moved_post, helper.clone()]),
        Some(UbClass::MoveDeinitLocalRead),
        "Use reading uninitialized",
    );

    let div_b = body(
        "test::entry",
        0,
        vec![U8, U8],
        vec![bb(vec![], call_t(1, vec![cu8(1), cu8(2)], 1, None))],
    );
    err(
        &prog(vec![div_b, helper]),
        Some(UbClass::DivergingCallReturned),
        "diverging call returned",
    );

    let sys = |kind| {
        let op = SysrootNumOp { kind, ty: U8_INT };
        let t = Terminator::SysrootCall {
            op,
            args: vec![cu8(250), cu8(10)],
            dst_local: 0,
            dst_projection: vec![],
            target: Some(1),
            unwind: UnwindAction::Continue,
        };
        prog(vec![body(
            "test::entry",
            0,
            vec![U8],
            vec![bb(vec![], t), bb(vec![], Terminator::Ret)],
        )])
    };
    ret_u8(run(&sys(SysrootNumKind::WrappingAdd), &[]), 4);
    err(&sys(SysrootNumKind::UncheckedAdd), Some(UbClass::UncheckedArithOverflow), "overflow");
}

#[test]
fn v1_call_runtime_rejections_and_defense_in_depth() {
    let id = body("test::id", 1, vec![U8, U8], vec![bb(vec![set(0, cp(1))], Terminator::Ret)]);
    let mk = |stmts, term| {
        let blks = vec![bb(stmts, term), bb(vec![], Terminator::Ret)];
        prog(vec![body("test::entry", 0, vec![U8, U8, U8], blks), id.clone()])
    };
    let c0 = call_t(1, vec![cp(1)], 0, Some(1));
    let call_ub = |s, t, ub, n| err(&mk(s, t), Some(ub), n);
    call_ub(vec![], c0.clone(), UbClass::UninitLocalRead, "passing uninitialized argument");
    call_ub(
        vec![set(1, cu8(2)), set(2, mv(1))],
        c0.clone(),
        UbClass::MoveDeinitLocalRead,
        "passing uninitialized argument",
    );
    let kill1 = vec![
        Statement::StorageLive { local: 1 },
        set(1, cu8(3)),
        Statement::StorageDead { local: 1 },
    ];
    call_ub(kill1.clone(), c0, UbClass::DeadLocalAccess, "Copy from dead local");
    let dead_c = call_t(1, vec![cu8(3)], 1, Some(1));
    call_ub(kill1, dead_c, UbClass::DeadLocalAccess, "storage-dead");

    let mut unsafe_c = id.clone();
    unsafe_c.is_unsafe = true;
    let fld = vec![ProjectionElem::Field { field_idx: 0, ty: U8 }];
    let proj_call = Terminator::Call {
        callee: 1,
        args: vec![cu8(1)],
        dst_local: 0,
        dst_projection: fld,
        target: None,
        unwind: UnwindAction::Continue,
    };
    let b0 = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } };
    for (extra, term, needle) in [
        (None, call_t(9, vec![], 0, None), "callee body index out of bounds"),
        (Some(unsafe_c), call_t(1, vec![cu8(1)], 0, None), "unsafe fn"),
        (Some(id.clone()), proj_call, "static admission"),
        (Some(id.clone()), call_t(1, vec![], 0, None), "static admission"),
        (Some(id), call_t(1, vec![b0], 0, None), "static admission"),
    ] {
        let mut bs = vec![body("test::entry", 0, vec![U8], vec![bb(vec![], term)])];
        bs.extend(extra);
        step_prog(None, &prog(bs), None, needle);
    }
}

#[test]
fn v1_operand_rvalue_cast_and_write_place_edges() {
    let fld = vec![ProjectionElem::Field { field_idx: 0, ty: U8 }];
    let fld_op = Operand::Copy { local: 1, projection: fld };
    u8_err(vec![set(0, fld_op)], Terminator::Ret, None, "projected operand");
    u8_err(vec![set(0, cp(9))], Terminator::Ret, None, "operand local out of bounds");

    let cast_rv = |op, ty| Rvalue::Cast { cast_kind: CastKind::IntToInt, operand: op, ty };
    let p_cast = entry(0, vec![U16, U8], vec![assign(0, cast_rv(cp(1), U16))], Terminator::Ret);
    err(&p_cast, Some(UbClass::UninitLocalRead), "Cast reading uninitialized");

    let p_unit =
        entry(0, vec![U16, Ty::Unit], vec![assign(0, cast_rv(cp(1), U16))], Terminator::Ret);
    err(&p_unit, None, "cast source is not integer-like");
    let unmod = assign(0, Rvalue::Unsupported);
    u8_err(vec![unmod], Terminator::Ret, None, "unmodeled Profile v1 MIR rvalue");

    let read1 = u8_prog(vec![set(0, cp(1))], Terminator::Ret);
    let step_l1 = |slot, ub, needle| step_prog(Some((1, slot)), &read1, ub, needle);
    let ind = LocalSlot::Indirect { place: MemPlace { alloc_id: 1, offset: 0 } };
    step_l1(ind, Some(UbClass::DanglingOrUnknownAllocAccess), "unknown allocation");
    step_l1(LocalSlot::PartialTuple { fields: vec![None] }, None, "partially moved tuple");
    step_entry(vec![Ty::Bool, U8], vec![set(0, cu8(1))], None, "Use operand type disagrees");
    let eq_rv = Rvalue::Binary { op: BinOp::Eq, left: cu8(1), right: cu8(1) };
    step_entry(vec![U8, U8], vec![assign(0, eq_rv)], None, "assigned value disagrees");

    let ref_ty = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8) };
    let retag = Rvalue::Use { operand: cp(1), with_retag: true };
    step_entry(vec![ref_ty.clone(), ref_ty], vec![assign(0, retag)], None, "retag");
}
