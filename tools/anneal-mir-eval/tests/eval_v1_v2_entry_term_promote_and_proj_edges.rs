// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Defensive edge tests for entry memory, Profile v1/v2 `step` and terminator
//! guards, `promote_local_to_memory`, and `project_val_field_v2`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AggregateKind, AllocByte, Allocation, AssertKind, Block, Body, CallReturnTarget, CallerMemory,
    ConstLit, CoreCallOp, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, LocalSlot,
    MachineState, MemPlace, MemoryState, Mutability, Operand, Outcome, PanicStrategy, Place,
    Program, ProjectionElem, PtrVal, Rvalue, Scope, Statement, StepOutcome, TargetEndian,
    TerminalOut, Terminator, Ty, UbClass, UnwindAction, Val, eval_body_with_caller_mem,
    validate_body_entry,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });

fn ref_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}
fn raw_ty(pointee: Ty) -> Ty {
    Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(pointee) }
}
fn const_num(typ: Ty, bits: u128) -> Operand {
    Operand::Constant { ty: typ, lit: ConstLit::Scalar { bits } }
}
fn ptr_val(alloc_id: u64, offset_bytes: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id: Some(alloc_id), offset_bytes, width: IntWidth::Isize })
}
fn place(local: u32) -> Place {
    Place { local, projection: Vec::new() }
}
fn fld(field_idx: u32, typ: Ty) -> ProjectionElem {
    ProjectionElem::Field { field_idx, ty: typ }
}
fn alloc(alloc_id: u64, bytes: Vec<AllocByte>) -> Allocation {
    Allocation { alloc_id, bytes, align_log2: 2, mutability: Mutability::Mut, live: true }
}

fn prog_with(ver: u32, bodies: Vec<Body>) -> Program {
    let roots: BTreeSet<String> = bodies.iter().map(|item| item.identity.clone()).collect();
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: ver,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
    }
}

fn body(name: &str, args: usize, locals: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count: args, is_unsafe: false, local_tys: locals, blocks, identity: name.into() }
}

fn ret_blk(statements: Vec<Statement>) -> Block {
    Block { statements, terminator: Terminator::Ret, cleanup: false }
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn use_op(local: u32, operand: Operand) -> Statement {
    assign(local, Rvalue::Use { operand, with_retag: false })
}

fn pair_init(local: u32, lhs: u128, rhs: u128) -> Statement {
    let fields = vec![const_num(U32_TY, lhs), const_num(U32_TY, rhs)];
    assign(local, Rvalue::Aggregate { aggregate_kind: AggregateKind::Tuple, fields })
}

fn move_fld0(dst: u32, src: u32) -> Statement {
    use_op(dst, Operand::Move { local: src, projection: vec![fld(0, U32_TY)] })
}

fn addr_of(dst: u32, src: u32) -> Statement {
    assign(dst, Rvalue::AddressOf { mutability: Mutability::Shared, place: place(src) })
}

fn run_mem(prog: &Program, args: &[Val], allocs: Vec<Allocation>, cfg: &EvalConfig) -> Outcome {
    eval_body_with_caller_mem(prog, 0, args, CallerMemory { allocations: allocs }, 32, cfg).outcome
}

fn run_v2(locals: Vec<Ty>, blocks: Vec<Block>, args: &[Val]) -> Outcome {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let prog = prog_with(2, vec![body("test::entry", args.len(), locals, blocks)]);
    run_mem(&prog, args, Vec::new(), &cfg)
}

fn check_detail(det: &FaultDetail, kind: FaultKind, ub_cls: Option<UbClass>, msg: &str) {
    assert_eq!(det.kind, kind, "fault kind mismatch in {det:?}");
    assert_eq!(det.ub_class, ub_cls, "ub_class mismatch in {det:?}");
    assert!(det.reason.contains(msg), "expected `{msg}` in `{}`", det.reason);
}

fn unsup(out: Outcome, msg: &str) {
    match out {
        Outcome::Fault(det) => check_detail(&det, FaultKind::Unsupported, None, msg),
        other => panic!("expected Unsupported ({msg}), got {other:?}"),
    }
}

fn ub_err(out: Outcome, cls: UbClass, msg: &str) {
    match out {
        Outcome::Fault(det) => check_detail(&det, FaultKind::Undefined, Some(cls), msg),
        other => panic!("expected Undefined {cls:?} ({msg}), got {other:?}"),
    }
}

fn step_unsup(mut state: MachineState, prog: &Program, cfg: &EvalConfig, msg: &str) {
    match state.step(prog, cfg) {
        StepOutcome::Fault(det) => check_detail(&det, FaultKind::Unsupported, None, msg),
        other => panic!("expected step Unsupported ({msg}), got {other:?}"),
    }
}

#[test]
fn entry_memory_and_init_caller_mem_validation() {
    let cfg_v2 = EvalConfig::profile_v2(TargetEndian::Little);
    let cfg_v1 = EvalConfig::profile_v1();
    let max_alloc = alloc(u64::MAX, vec![AllocByte::Init { byte: 0, prov: None }]);
    let max_mem = CallerMemory { allocations: vec![max_alloc.clone()] };
    let dir_err = MemoryState::entry_memory_with_caller(&max_mem).expect_err("u64::MAX alloc_id");
    check_detail(&dir_err, FaultKind::Unsupported, None, "overflows next_alloc_id");

    let unit_prog = prog_with(2, vec![body("test::u", 0, vec![Ty::Unit], vec![ret_blk(vec![])])]);
    unsup(run_mem(&unit_prog, &[], vec![max_alloc], &cfg_v2), "invalid Profile v2 caller memory");
    let prov_alloc = alloc(1, vec![AllocByte::Init { byte: 0, prov: Some(u64::MAX) }]);
    unsup(run_mem(&unit_prog, &[], vec![prov_alloc], &cfg_v2), "overflows next_alloc_id");

    let raw_prog = prog_with(
        2,
        vec![body("test::r", 1, vec![Ty::Unit, raw_ty(U8_TY)], vec![ret_blk(vec![])])],
    );
    let raw_out = run_mem(&raw_prog, &[ptr_val(u64::MAX, 0)], Vec::new(), &cfg_v2);
    unsup(raw_out, "raw pointer argument alloc_id u64::MAX overflows next_alloc_id");

    let mut_ref = ref_ty(Mutability::Mut, U32_TY);
    let mut_prog = prog_with(
        2,
        vec![body("test::m", 2, vec![Ty::Unit, mut_ref.clone(), mut_ref], vec![ret_blk(vec![])])],
    );
    let mem8 = vec![alloc(1, vec![AllocByte::Init { byte: 0, prov: None }; 8])];
    let alias = run_mem(&mut_prog, &[ptr_val(1, 0), ptr_val(1, 0)], mem8.clone(), &cfg_v2);
    ub_err(alias, UbClass::EntryInvalidRefArg, "overlapping mutable reference arguments");
    let disjoint = run_mem(&mut_prog, &[ptr_val(1, 0), ptr_val(1, 4)], mem8, &cfg_v2);
    assert!(matches!(disjoint, Outcome::Returned(TerminalOut::Returned { ret: Val::Unit, .. })));

    let v1_prog =
        prog_with(1, vec![body("test::b", 1, vec![Ty::Unit, Ty::Bool], vec![ret_blk(vec![])])]);
    let mis = run_mem(&v1_prog, &[Val::u32(1)], Vec::new(), &cfg_v1);
    unsup(mis, "entry arguments do not match body parameter types");

    let bad_entry = body("test::bad", 1, vec![Ty::Unit], vec![ret_blk(vec![])]);
    let err = validate_body_entry(&bad_entry, &cfg_v2).expect_err("arg_count == len should fail");
    check_detail(&err, FaultKind::Unsupported, None, "MIR body arg_count exceeds local_tys length");
}

#[test]
fn v1_ret_call_and_v2_step_frame_guards() {
    let cfg_v1 = EvalConfig::profile_v1();
    let cfg_v2 = EvalConfig::profile_v2(TargetEndian::Little);
    let call_term = Terminator::Call {
        callee: 1,
        args: Vec::new(),
        dst_local: 0,
        dst_projection: Vec::new(),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    let caller = body(
        "test::caller",
        0,
        vec![U32_TY],
        vec![
            Block { statements: Vec::new(), terminator: call_term, cleanup: false },
            ret_blk(vec![]),
        ],
    );
    let callee =
        body("test::callee", 0, vec![U32_TY], vec![ret_blk(vec![use_op(0, const_num(U32_TY, 9))])]);
    let mut call_prog = prog_with(1, vec![caller, callee]);
    assert!(matches!(run_mem(&call_prog, &[], Vec::new(), &cfg_v1), Outcome::Returned(_)));
    let step_unsafe = MachineState::init(&call_prog, 0, &[], &cfg_v1).expect("init call");
    call_prog.bodies[1].is_unsafe = true;
    unsup(run_mem(&call_prog, &[], Vec::new(), &cfg_v1), "fails static admission");
    step_unsup(
        step_unsafe,
        &call_prog,
        &cfg_v1,
        "Profile v1 refuses intra-crate calls to unsafe fn",
    );

    let ret_v1 = prog_with(1, vec![body("test::rv1", 0, vec![Ty::Unit], vec![ret_blk(vec![])])]);
    let ret_v2 = prog_with(2, vec![body("test::rv2", 0, vec![Ty::Unit], vec![ret_blk(vec![])])]);
    let base_v1 = MachineState::init(&ret_v1, 0, &[], &cfg_v1).expect("init v1");

    let mut pv1 = base_v1.clone();
    pv1.frames[0].locals[0] = LocalSlot::PartialTuple { fields: vec![None, Some(Val::u32(2))] };
    step_unsup(pv1, &ret_v1, &cfg_v1, "partially moved tuple in Profile v1 return");
    let mut two_v2 = MachineState::init(&ret_v2, 0, &[], &cfg_v2).expect("init v2");
    two_v2.frames.push(two_v2.frames[0].clone());
    step_unsup(two_v2, &ret_v2, &cfg_v2, "Profile v2 requires single active frame");

    let mut ind_ret = base_v1.clone();
    let mut cal_ind = ind_ret.frames[0].clone();
    cal_ind.locals[0] = LocalSlot::Indirect { place: MemPlace { alloc_id: 1, offset: 0 } };
    ind_ret.frames.push(cal_ind);
    step_unsup(ind_ret, &ret_v1, &cfg_v1, "non-root callee return with indirect locals");

    let mut root_cont = base_v1.clone();
    root_cont.frames[0].return_to =
        Some(CallReturnTarget { dst_local: 0, dst_projection: Vec::new(), block_idx: Some(0) });
    step_unsup(root_cont, &ret_v1, &cfg_v1, "root frame cannot carry a return_to continuation");

    let mut no_ret0 = base_v1.clone();
    no_ret0.frames[0].locals.clear();
    step_unsup(no_ret0, &ret_v1, &cfg_v1, "frame missing return local _0");

    let mut no_cont = base_v1.clone();
    no_cont.frames.push(no_cont.frames[0].clone());
    step_unsup(no_cont, &ret_v1, &cfg_v1, "non-root frame missing return destination");

    let mut proj_cont = base_v1;
    let mut cal_proj = proj_cont.frames[0].clone();
    cal_proj.return_to = Some(CallReturnTarget {
        dst_local: 0,
        dst_projection: vec![fld(0, U32_TY)],
        block_idx: Some(0),
    });
    proj_cont.frames.push(cal_proj);
    step_unsup(proj_cont, &ret_v1, &cfg_v1, "projected call return destination");
}

#[test]
fn v2_terminator_return_assert_and_core_call_edges() {
    let cfg_v2 = EvalConfig::profile_v2(TargetEndian::Little);
    let pair = Ty::Tuple { fields: vec![U32_TY, U32_TY] };
    let part =
        run_v2(vec![pair, U32_TY], vec![ret_blk(vec![pair_init(0, 3, 4), move_fld0(1, 0)])], &[]);
    ub_err(part, UbClass::MoveDeinitLocalRead, "partially moved tuple in _0");

    let esc_ref = assign(0, Rvalue::Ref { mutability: Mutability::Shared, place: place(1) });
    let esc_blk = ret_blk(vec![use_op(1, const_num(U32_TY, 5)), esc_ref]);
    let esc = run_v2(vec![ref_ty(Mutability::Shared, U32_TY), U32_TY], vec![esc_blk], &[]);
    ub_err(esc, UbClass::StackRefEscaped, "returned reference escapes callee stack frame");

    let assert_blks = |cond: Operand| {
        let term = Terminator::Assert {
            cond,
            expected: true,
            msg: AssertKind::BoundsCheck,
            target: 1,
            unwind: UnwindAction::Continue,
        };
        vec![Block { statements: Vec::new(), terminator: term, cleanup: false }, ret_blk(vec![])]
    };
    let ok_assert = run_v2(
        vec![Ty::Unit, Ty::Bool],
        assert_blks(Operand::Copy { local: 1, projection: vec![] }),
        &[Val::Bool(true)],
    );
    assert!(matches!(ok_assert, Outcome::Returned(_)));
    let bad_assert = run_v2(vec![Ty::Unit], assert_blks(const_num(U32_TY, 1)), &[]);
    unsup(bad_assert, "Assert condition must be bool");

    let checked_add = CoreCallOp::NumCheckedAdd(IntTy { width: IntWidth::I8, signed: false });
    let opt_u8 = Ty::Option { elem: Box::new(U8_TY) };
    let core_blk = |dst: Place| Block {
        statements: Vec::new(),
        terminator: Terminator::CoreCall {
            op: checked_add.clone(),
            args: vec![const_num(U8_TY, 1), const_num(U8_TY, 2)],
            dst,
            target: Some(1),
            unwind: UnwindAction::Continue,
        },
        cleanup: false,
    };
    let proj_dst = Place { local: 0, projection: vec![fld(0, U8_TY)] };
    let bad_core = run_v2(vec![opt_u8.clone()], vec![core_blk(proj_dst), ret_blk(vec![])], &[]);
    unsup(bad_core, "CoreCall destination must be an unprojected local");
    let oob_core = run_v2(vec![opt_u8], vec![core_blk(place(5)), ret_blk(vec![])], &[]);
    unsup(oob_core, "CoreCall destination local out of bounds");
    let mut unit_prog =
        prog_with(2, vec![body("test::uv2", 0, vec![Ty::Unit], vec![ret_blk(vec![])])]);
    let base_v2 = MachineState::init(&unit_prog, 0, &[], &cfg_v2).expect("init v2");
    let mut root_cont = base_v2.clone();
    root_cont.frames[0].return_to =
        Some(CallReturnTarget { dst_local: 0, dst_projection: Vec::new(), block_idx: Some(0) });
    step_unsup(root_cont, &unit_prog, &cfg_v2, "root frame cannot carry a return_to continuation");
    let mut no_ret0 = base_v2.clone();
    no_ret0.frames[0].locals.clear();
    step_unsup(no_ret0, &unit_prog, &cfg_v2, "frame missing return local _0");
    unit_prog.bodies[0].local_tys.clear();
    step_unsup(base_v2, &unit_prog, &cfg_v2, "body missing return local _0 type");
}

#[test]
fn promote_local_to_memory_and_project_val_field_v2_edges() {
    let cfg_v2 = EvalConfig::profile_v2(TargetEndian::Little);
    let dead_stmts = vec![
        Statement::StorageLive { local: 1 },
        use_op(1, const_num(U32_TY, 1)),
        Statement::StorageDead { local: 1 },
        addr_of(0, 1),
    ];
    let dead = run_v2(vec![raw_ty(U32_TY), U32_TY], vec![ret_blk(dead_stmts)], &[]);
    ub_err(dead, UbClass::DeadLocalAccess, "taking address of storage-dead local");

    let opt_u8 = Ty::Option { elem: Box::new(U8_TY) };
    let no_layout = run_v2(
        vec![raw_ty(U32_TY), opt_u8],
        vec![ret_blk(vec![addr_of(0, 1)])],
        &[Val::OptionVal(None)],
    );
    unsup(no_layout, "address-taken local has no Profile v2 layout");

    let pair = Ty::Tuple { fields: vec![U32_TY, U32_TY] };
    let ppart = run_v2(
        vec![raw_ty(U32_TY), pair.clone(), U32_TY],
        vec![ret_blk(vec![pair_init(1, 1, 2), move_fld0(2, 1), addr_of(0, 1)])],
        &[],
    );
    unsup(ppart, "cannot take address of partially moved tuple");

    let dst_mis = run_v2(
        vec![raw_ty(U8_TY), U32_TY],
        vec![ret_blk(vec![use_op(1, const_num(U32_TY, 5)), addr_of(0, 1)])],
        &[],
    );
    unsup(dst_mis, "AddressOf destination type disagrees with borrowed local type");

    let bad_ref = Rvalue::Ref {
        mutability: Mutability::Shared,
        place: Place { local: 1, projection: vec![fld(0, U32_TY)] },
    };
    let bad_ref_out = run_v2(
        vec![ref_ty(Mutability::Shared, U32_TY), pair],
        vec![ret_blk(vec![pair_init(1, 1, 2), assign(0, bad_ref)])],
        &[],
    );
    unsup(bad_ref_out, "unsupported Ref place projection in Profile v2");

    let prom_body =
        body("test::p", 0, vec![raw_ty(U32_TY), U32_TY], vec![ret_blk(vec![addr_of(0, 1)])]);
    let mut mut_prog = prog_with(2, vec![prom_body]);
    let oob_state = MachineState::init(&mut_prog, 0, &[], &cfg_v2).expect("init prom");
    mut_prog.bodies[0].blocks[0].statements[0] = addr_of(0, 9);
    step_unsup(oob_state, &mut_prog, &cfg_v2, "address-taken local out of bounds");

    mut_prog.bodies[0].blocks[0].statements[0] = addr_of(0, 1);
    let mut uns_state = MachineState::init(&mut_prog, 0, &[], &cfg_v2).expect("init uns");
    mut_prog.bodies[0].local_tys[1] = Ty::Str;
    uns_state.frames[0].locals[1] =
        LocalSlot::Indirect { place: MemPlace { alloc_id: 1, offset: 0 } };
    step_unsup(uns_state, &mut_prog, &cfg_v2, "cannot promote unsized local");

    let inner = Ty::Tuple { fields: vec![U8_TY, U8_TY] };
    let outer = Ty::Tuple { fields: vec![inner.clone(), U8_TY] };
    let nested_val = Val::Tuple(vec![Val::Tuple(vec![Val::u8(10), Val::u8(20)]), Val::u8(30)]);
    let read_proj = |proj: Vec<ProjectionElem>, dst: Ty| {
        let copy_op = Operand::Copy { local: 1, projection: proj };
        let blk = ret_blk(vec![use_op(0, copy_op)]);
        run_v2(vec![dst, outer.clone()], vec![blk], std::slice::from_ref(&nested_val))
    };
    let good = read_proj(vec![fld(0, inner.clone()), fld(1, U8_TY)], U8_TY);
    assert!(
        matches!(good, Outcome::Returned(TerminalOut::Returned { ret, .. }) if ret == Val::u8(20))
    );

    let bad_cidx = ProjectionElem::ConstantIndex { offset: 0, min_length: 1, from_end: false };
    for (proj, dst, needle) in [
        (vec![fld(0, inner.clone()), bad_cidx], U8_TY, "unsupported nested projection element"),
        (vec![fld(0, inner), fld(0, Ty::Bool)], Ty::Bool, "tuple field projection type mismatch"),
        (vec![fld(1, U8_TY), fld(0, U8_TY)], U8_TY, "field projection on non-tuple/range value"),
    ] {
        unsup(read_proj(proj, dst), needle);
    }
}
