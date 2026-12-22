// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-mir-eval` static body admission rules,
//! `PlaceMention`/`StorageLive`/`StorageDead` and v1 assignment guards, v2
//! deref-destination resolution and ZST stores, and nested projection errors.

#![forbid(unsafe_code)]

use std::{collections::BTreeSet, slice};

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CallerMemory, CastKind, ConstLit, EnumTagRepr,
    EnumTy, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, LocalSlot, MachineState,
    Mutability, Operand, Outcome, PanicStrategy, Place, Program, ProjectionElem, PtrVal, Rvalue,
    Scope, Statement, StepOutcome, TargetEndian, TerminalOut, Terminator, Ty, UbClass, UnOp,
    UnwindAction, Val, body_mixes_refs_and_raw_ptrs_v2, eval_body_with_caller_mem,
    eval_body_with_config, validate_body_entry, validate_body_in_program,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const I8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const ISIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
const U8_LIT_7: Rvalue = Rvalue::Use {
    operand: Operand::Constant { ty: U8_TY, lit: ConstLit::Scalar { bits: 7 } },
    with_retag: false,
};

fn ptr_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}
fn ref_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}
fn ptr_val(alloc_id: Option<u64>, offset_bytes: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}
fn slice_null(mutability: Mutability) -> (Ty, Val) {
    let ty = ptr_ty(mutability, Ty::Slice { elem: Box::new(U8_TY) });
    let val = Val::slice_ptr(PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize }, 0);
    (ty, val)
}
fn field(field_idx: u32, ty: Ty) -> ProjectionElem {
    ProjectionElem::Field { field_idx, ty }
}
fn copy_local(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn const_u8(bits: u8) -> Operand {
    Operand::Constant { ty: U8_TY, lit: ConstLit::Scalar { bits: u128::from(bits) } }
}
fn assign(local: u32, projection: Vec<ProjectionElem>, value: Rvalue) -> Statement {
    Statement::Assign { local, projection, value }
}
fn use_op(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}
fn body_of(arg_count: usize, local_tys: Vec<Ty>, statements: Vec<Statement>) -> Body {
    let block = Block { statements, terminator: Terminator::Ret, cleanup: false };
    Body { arg_count, is_unsafe: false, local_tys, blocks: vec![block], identity: "entry".into() }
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
fn assert_detail(d: &FaultDetail, kind: FaultKind, ub: Option<UbClass>, sub: &str) {
    assert_eq!(d.kind, kind, "kind mismatch for `{sub}` in {d:?}");
    assert_eq!(d.ub_class, ub, "ub_class mismatch for `{sub}` in {d:?}");
    assert!(d.reason.contains(sub), "expected `{sub}` in `{}`", d.reason);
}
fn check_out(out: Outcome, kind: FaultKind, ub: Option<UbClass>, sub: &str) {
    match out {
        Outcome::Fault(d) => assert_detail(&d, kind, ub, sub),
        other => panic!("expected fault for `{sub}`, got {other:?}"),
    }
}
fn unsup_v2(b: Body, args: &[Val], mem: &CallerMemory, sub: &str) {
    check_out(run_v2(b, args, mem), FaultKind::Unsupported, None, sub);
}
fn ub_v2(b: Body, args: &[Val], mem: &CallerMemory, ub: Option<UbClass>, sub: &str) {
    check_out(run_v2(b, args, mem), FaultKind::Undefined, ub, sub);
}
fn cfg_for(ver: u32) -> EvalConfig {
    if ver == 1 { EvalConfig::profile_v1() } else { EvalConfig::profile_v2(TargetEndian::Little) }
}
fn run_v1(body: Body, args: &[Val]) -> Outcome {
    eval_body_with_config(&prog_of(1, vec![body]), 0, args, 128, &cfg_for(1)).outcome
}
fn run_v2(body: Body, args: &[Val], mem: &CallerMemory) -> Outcome {
    eval_body_with_caller_mem(&prog_of(2, vec![body]), 0, args, mem.clone(), 128, &cfg_for(2))
        .outcome
}
fn init_state(ver: u32, seed: &Body, force: bool, partial: bool) -> (MachineState, EvalConfig) {
    let cfg = cfg_for(ver);
    let seed_prog = prog_of(ver, vec![seed.clone()]);
    let mut state = MachineState::init(&seed_prog, 0, &[], &cfg).unwrap();
    if force {
        state.force_allocation(&seed_prog, 1, &cfg).unwrap();
    }
    if partial {
        state.frames[0].locals[1] = LocalSlot::PartialTuple { fields: vec![None] };
    }
    (state, cfg)
}
fn step_u(ver: u32, seed: &Body, partial: bool, bad: Body, sub: &str) {
    let (mut state, cfg) = init_state(ver, seed, false, partial);
    let StepOutcome::Fault(d) = state.step(&prog_of(ver, vec![bad]), &cfg) else { panic!("{sub}") };
    assert_detail(&d, FaultKind::Unsupported, None, sub);
}
fn step_ub(ver: u32, seed: &Body, force: bool, partial: bool, bad: Body, ub: UbClass, sub: &str) {
    let (mut state, cfg) = init_state(ver, seed, force, partial);
    let StepOutcome::Fault(d) = state.step(&prog_of(ver, vec![bad]), &cfg) else { panic!("{sub}") };
    assert_detail(&d, FaultKind::Undefined, Some(ub), sub);
}

#[test]
fn admission_predicates_validate_body_entry_and_calling_programs() {
    let v1 = EvalConfig::profile_v1();
    let v2 = cfg_for(2);
    let enum_u16 = Ty::Enum(EnumTy {
        id: 1,
        discr_width: IntWidth::I16,
        discr_signed: false,
        tag_repr: EnumTagRepr::Scalar(IntTy { width: IntWidth::I16, signed: false }),
        discriminants: vec![0, 1],
    });
    let opt_u8 = Ty::Option { elem: Box::new(U8_TY) };
    let discr = assign(0, vec![], Rvalue::Discriminant { place: Place::local(1) });
    let cast = Rvalue::Cast { cast_kind: CastKind::IntToInt, operand: copy_local(1), ty: U16_TY };
    let cast_1 = assign(0, vec![], cast);
    let live_dead = vec![
        Statement::StorageLive { local: 1 },
        assign(0, vec![], U8_LIT_7),
        Statement::StorageDead { local: 1 },
    ];
    let ok = |cfg, tys, stmts| assert!(validate_body_entry(&body_of(1, tys, stmts), cfg).is_ok());
    ok(&v1, vec![U8_TY, U8_TY], live_dead);
    ok(&v1, vec![U16_TY, enum_u16.clone()], vec![discr.clone()]);
    ok(&v1, vec![I8_TY, Ty::Ordering], vec![discr.clone()]);
    ok(&v2, vec![ISIZE_TY, opt_u8.clone()], vec![discr.clone()]);
    ok(&v1, vec![U16_TY, U8_TY], vec![cast_1.clone()]);

    let mixed = vec![Ty::Unit, ref_ty(Mutability::Shared, U8_TY), ptr_ty(Mutability::Mut, U8_TY)];
    assert!(body_mixes_refs_and_raw_ptrs_v2(&body_of(0, mixed.clone(), Vec::new())));

    let bad_e = |cfg, tys: Vec<Ty>, stmts, sub| {
        let body = body_of(1.min(tys.len() - 1), tys, stmts);
        let err = validate_body_entry(&body, cfg).unwrap_err();
        assert_detail(&err, FaultKind::Unsupported, None, sub);
    };
    bad_e(&v1, vec![U8_TY], vec![Statement::StorageLive { local: 4 }], "storage annotation");
    bad_e(&v1, vec![U8_TY], vec![Statement::StorageDead { local: 4 }], "storage annotation");
    bad_e(&v1, vec![U8_TY, enum_u16], vec![discr.clone()], "discriminant");
    bad_e(&v1, vec![U8_TY, Ty::Ordering], vec![discr.clone()], "discriminant");
    bad_e(&v2, vec![I8_TY, opt_u8], vec![discr], "discriminant");
    bad_e(&v1, vec![U8_TY, U8_TY], vec![cast_1], "cast assignment");
    bad_e(&v2, mixed, Vec::new(), "mixing reference");

    let callee_stmts = vec![assign(0, vec![], use_op(copy_local(1)))];
    let callee_ok =
        Body { identity: "callee".into(), ..body_of(1, vec![U8_TY, U8_TY], callee_stmts) };
    let term_call = Terminator::Call {
        callee: 1,
        args: vec![copy_local(1)],
        dst_local: 0,
        dst_projection: Vec::new(),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    let ret_bb = Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false };
    let call_bb = Block { statements: Vec::new(), terminator: term_call, cleanup: false };
    let mut caller_ok = body_of(2, vec![U8_TY, U8_TY, I8_TY], Vec::new());
    caller_ok.blocks = vec![call_bb, ret_bb];
    let ok_prog = prog_of(1, vec![caller_ok.clone(), callee_ok.clone()]);
    assert!(validate_body_in_program(&ok_prog, &ok_prog.bodies[0], &v1).is_ok());

    let bin_l = Rvalue::Binary { op: BinOp::Add, left: copy_local(2), right: const_u8(1) };
    let bin_r = Rvalue::Binary { op: BinOp::Add, left: const_u8(1), right: copy_local(2) };
    let un_neg = Rvalue::Unary { op: UnOp::Neg, operand: copy_local(2) };
    for bad in [
        assign(0, vec![], use_op(copy_local(2))),
        assign(0, vec![], bin_l),
        assign(0, vec![], bin_r),
        assign(0, vec![], un_neg),
    ] {
        let mut caller_bad = caller_ok.clone();
        caller_bad.blocks[0].statements.push(bad);
        let prog = prog_of(1, vec![caller_bad, callee_ok.clone()]);
        let err = validate_body_in_program(&prog, &prog.bodies[0], &v1).unwrap_err();
        assert_detail(&err, FaultKind::Unsupported, None, "transitive Profile v1");
    }
    let bad_c = vec![assign(0, vec![], use_op(copy_local(2)))];
    let bad_callee = Body { identity: "b".into(), ..body_of(1, vec![U8_TY, U8_TY, I8_TY], bad_c) };
    let bad_prog = prog_of(1, vec![caller_ok, bad_callee]);
    let err = validate_body_in_program(&bad_prog, &bad_prog.bodies[0], &v1).unwrap_err();
    assert_detail(&err, FaultKind::Unsupported, None, "transitive Profile v1");
}

#[test]
fn v1_and_v2_stmt_rvalue_and_v1_write_errors() {
    let ok_pm = Statement::PlaceMention { local: 0, projection: Vec::new() };
    let unit_ok = body_of(0, vec![Ty::Unit], vec![ok_pm.clone()]);
    assert!(matches!(run_v1(unit_ok.clone(), &[]), Outcome::Returned(_)));
    assert!(matches!(run_v2(unit_ok, &[], &CallerMemory::default()), Outcome::Returned(_)));

    for ver in [1u32, 2u32] {
        let cfg = cfg_for(ver);
        let stmt_err = |stmt, sub| {
            let p = prog_of(ver, vec![body_of(0, vec![Ty::Unit], vec![stmt])]);
            let out = eval_body_with_config(&p, 0, &[], 32, &cfg).outcome;
            check_out(out, FaultKind::Unsupported, None, sub);
        };
        let pm_d = Statement::PlaceMention { local: 0, projection: vec![ProjectionElem::Deref] };
        stmt_err(pm_d, "non-empty projection");
        stmt_err(
            Statement::PlaceMention { local: 8, projection: Vec::new() },
            "PlaceMention local",
        );
        stmt_err(Statement::StorageDead { local: 0 }, "return place _0");

        let seed = body_of(0, vec![Ty::Unit], Vec::new());
        let st_b = |tys, stmt, sub| step_u(ver, &seed, false, body_of(0, tys, vec![stmt]), sub);
        st_b(vec![Ty::Str], ok_pm.clone(), "unsized local");
        st_b(vec![Ty::Unit], Statement::StorageLive { local: 7 }, "StorageLive local out");
        st_b(vec![Ty::Unit], Statement::StorageDead { local: 7 }, "StorageDead local out");
    }

    let unit_op = use_op(Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized });
    let cast_rv = Rvalue::Cast { cast_kind: CastKind::IntToInt, operand: copy_local(1), ty: U8_TY };
    let bad_c = body_of(
        0,
        vec![U8_TY, Ty::Unit],
        vec![assign(1, vec![], unit_op), assign(0, vec![], cast_rv)],
    );
    check_out(run_v1(bad_c, &[]), FaultKind::Unsupported, None, "cast source is not integer-like");
    let eq_rv = Rvalue::Binary { op: BinOp::Eq, left: const_u8(1), right: const_u8(1) };
    let bad_w = body_of(0, vec![U8_TY], vec![assign(0, vec![], eq_rv)]);
    check_out(run_v1(bad_w, &[]), FaultKind::Unsupported, None, "disagrees with destination type");
    let dead_stmts = vec![Statement::StorageDead { local: 1 }, assign(1, vec![], U8_LIT_7)];
    let dead_out = run_v1(body_of(1, vec![U8_TY, U8_TY], dead_stmts), &[Val::u8(3)]);
    check_out(dead_out, FaultKind::Undefined, Some(UbClass::DeadLocalAccess), "dead destination");

    let u8_2 = body_of(0, vec![U8_TY, U8_TY], Vec::new());
    let w1 = body_of(0, vec![U8_TY, U8_TY], vec![assign(1, vec![], U8_LIT_7)]);
    step_u(1, &u8_2, true, w1, "partially moved tuple");
    let u8_1 = body_of(0, vec![U8_TY], Vec::new());
    let retag_s = assign(0, vec![], Rvalue::Use { operand: const_u8(1), with_retag: true });
    let b_retag = body_of(0, vec![ref_ty(Mutability::Shared, U8_TY)], vec![retag_s]);
    step_u(1, &u8_1, false, b_retag, "retagging Use rvalue");
    let cast_16 = Rvalue::Cast { cast_kind: CastKind::IntToInt, operand: const_u8(1), ty: U16_TY };
    step_u(1, &u8_1, false, body_of(0, vec![U8_TY], vec![assign(0, vec![], cast_16)]), "cast");
}

#[test]
fn v2_deref_destination_resolution_zst_stores_and_eval_order() {
    let mut_u8 = ptr_ty(Mutability::Mut, U8_TY);
    let mut_unit = ptr_ty(Mutability::Mut, Ty::Unit);
    let const_p = ptr_ty(Mutability::Shared, U8_TY);
    let rhs_unit = use_op(Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized });
    let null_p = ptr_val(None, 0);
    let noprov_p = ptr_val(None, 4);
    let unk_p = ptr_val(Some(99), 0);
    let p1 = ptr_val(Some(1), 0);
    let empty = CallerMemory::default();
    let mem_of = |mutability, bytes, live| CallerMemory {
        allocations: vec![Allocation { alloc_id: 1, align_log2: 0, mutability, bytes, live }],
    };
    let ro_mem = mem_of(Mutability::Shared, vec![AllocByte::Init { byte: 3, prov: None }], true);
    let dead_mem = mem_of(Mutability::Mut, vec![AllocByte::Uninit], false);
    let live_mem = mem_of(Mutability::Mut, vec![AllocByte::Uninit], true);
    let deref_s = |rhs| vec![assign(1, vec![ProjectionElem::Deref], rhs)];

    let mut_st = |arg: &Val, mem: &CallerMemory, ub, sub| {
        let b = body_of(1, vec![Ty::Unit, mut_u8.clone()], deref_s(U8_LIT_7));
        check_out(run_v2(b, slice::from_ref(arg), mem), FaultKind::Undefined, Some(ub), sub);
    };
    let zst_st = |arg: &Val, ub, sub| {
        let b = body_of(1, vec![Ty::Unit, mut_unit.clone()], deref_s(rhs_unit.clone()));
        check_out(run_v2(b, slice::from_ref(arg), &empty), FaultKind::Undefined, Some(ub), sub);
    };

    let st_raw = |ty: &Ty, arg: &Val, mem: &CallerMemory, rhs, sub| {
        let b = body_of(1, vec![Ty::Unit, ty.clone()], deref_s(rhs));
        ub_v2(b, slice::from_ref(arg), mem, None, sub);
    };
    let (sl_ty, sl_val) = slice_null(Mutability::Mut);
    let b_unsz = body_of(1, vec![Ty::Unit, sl_ty], deref_s(U8_LIT_7));
    unsup_v2(b_unsz, &[sl_val], &empty, "no Profile v2 static type");
    let ch_prj = vec![ProjectionElem::Deref, field(0, U8_TY)];
    let b_chain = body_of(1, vec![Ty::Unit, mut_u8.clone()], vec![assign(1, ch_prj, U8_LIT_7)]);
    unsup_v2(b_chain, slice::from_ref(&null_p), &empty, "no Profile v2 static type");
    let d_st =
        vec![Statement::StorageDead { local: 1 }, assign(1, vec![ProjectionElem::Deref], U8_LIT_7)];
    let b_dead = body_of(1, vec![Ty::Unit, mut_u8.clone()], d_st);
    ub_v2(b_dead, slice::from_ref(&null_p), &empty, Some(UbClass::DeadLocalAccess), "storage-dead");

    st_raw(&const_p, &null_p, &empty, U8_LIT_7, "shared reference or *const pointer");
    st_raw(&ref_ty(Mutability::Shared, U8_TY), &p1, &ro_mem, U8_LIT_7, "shared reference");

    let ui_st =
        vec![Statement::StorageLive { local: 1 }, assign(1, vec![ProjectionElem::Deref], U8_LIT_7)];
    let b_ui = body_of(0, vec![Ty::Unit, mut_u8.clone()], ui_st);
    ub_v2(b_ui, &[], &empty, Some(UbClass::UninitLocalRead), "pointer local is uninitialized");
    let seed_p = body_of(0, vec![Ty::Unit, mut_u8.clone()], Vec::new());
    let deref_b = body_of(0, vec![Ty::Unit, mut_u8.clone()], deref_s(U8_LIT_7));
    step_ub(2, &seed_p, true, false, deref_b.clone(), UbClass::UninitMemoryRead, "uninitialized");
    step_ub(2, &seed_p, false, true, deref_b, UbClass::MoveDeinitLocalRead, "partially moved");

    zst_st(&null_p, UbClass::ZstNullRawPtrDeref, "write through null pointer");
    mut_st(&null_p, &empty, UbClass::NullOrNoProvPtrAccess, "write through null pointer");
    let zst_ok = body_of(1, vec![Ty::Unit, mut_unit.clone()], deref_s(rhs_unit.clone()));
    assert!(matches!(run_v2(zst_ok, slice::from_ref(&noprov_p), &empty), Outcome::Returned(_)));
    mut_st(&noprov_p, &empty, UbClass::NullOrNoProvPtrAccess, "non-zero-sized write");
    zst_st(&unk_p, UbClass::ZstProvenanceDeadOrOob, "unknown allocation");
    mut_st(&unk_p, &empty, UbClass::DanglingOrUnknownAllocAccess, "unknown allocation");
    mut_st(&p1, &dead_mem, UbClass::DanglingOrUnknownAllocAccess, "dangling pointer");
    mut_st(&p1, &ro_mem, UbClass::WriteToReadOnlyMemory, "immutable allocation");

    let ok_b = body_of(1, vec![Ty::Unit, mut_u8], deref_s(U8_LIT_7));
    let Outcome::Returned(TerminalOut::Returned { caller_mem, .. }) =
        run_v2(ok_b, &[p1], &live_mem)
    else {
        panic!("expected store ok");
    };
    assert_eq!(caller_mem.allocations[0].bytes, vec![AllocByte::Init { byte: 7, prov: None }]);
    st_raw(&const_p, &null_p, &empty, Rvalue::Unsupported, "shared reference or *const pointer");
}

#[test]
fn v2_nested_immediate_projection_and_deref_read_errors() {
    let tup = |ty| Ty::Tuple { fields: vec![ty] };
    let v_tup = |val| Val::Tuple(vec![val]);
    let opt_u8 = Ty::Option { elem: Box::new(U8_TY) };
    let pair_u8 = Ty::Tuple { fields: vec![U8_TY, U8_TY] };
    let rto_ty = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let rfrom_ty = Ty::RangeFrom { elem: Box::new(USIZE_TY) };
    let some_5 = Val::OptionVal(Some(Box::new(Val::u8(5))));
    let pair_val = Val::Tuple(vec![Val::u8(1), Val::u8(2)]);
    let down1 = ProjectionElem::Downcast { variant_idx: 1 };
    let f_rto = field(0, rto_ty.clone());
    let f_rfrom = field(0, rfrom_ty.clone());
    let empty = CallerMemory::default();
    let pr_u = |dst, src: &Ty, arg: &Val, prj, sub| {
        let op = Operand::Copy { local: 1, projection: prj };
        let b = body_of(1, vec![dst, src.clone()], vec![assign(0, vec![], use_op(op))]);
        unsup_v2(b, slice::from_ref(arg), &empty, sub);
    };
    pr_u(U8_TY, &opt_u8, &some_5, vec![down1.clone()], "followed by field 0");
    let dc0 = ProjectionElem::Downcast { variant_idx: 0 };
    pr_u(U8_TY, &opt_u8, &some_5, vec![dc0, field(0, U8_TY)], "requires variant 1");
    pr_u(U8_TY, &pair_u8, &pair_val, vec![down1.clone(), field(0, U8_TY)], "requires variant 1");
    pr_u(U16_TY, &opt_u8, &some_5, vec![down1, field(0, U16_TY)], "payload projection");
    pr_u(U8_TY, &pair_u8, &pair_val, vec![field(3, U8_TY)], "tuple field index out of bounds");
    pr_u(U16_TY, &pair_u8, &pair_val, vec![field(0, U16_TY)], "tuple field projection type");
    let bad_el = vec![field(0, pair_u8.clone()), ProjectionElem::Index { local: 0 }];
    pr_u(U8_TY, &tup(pair_u8), &v_tup(pair_val), bad_el, "unsupported nested projection");
    pr_u(U8_TY, &U8_TY, &Val::u8(9), vec![field(0, U8_TY)], "non-tuple/range");
    let rto_b = tup(rto_ty);
    let rto_v = v_tup(Val::RangeTo(7));
    let rfr_b = tup(rfrom_ty);
    let rfr_v = v_tup(Val::RangeFrom(3));
    pr_u(U8_TY, &rto_b, &rto_v, vec![f_rto.clone(), field(0, U8_TY)], "RangeTo field 0");
    pr_u(USIZE_TY, &rto_b, &rto_v, vec![f_rto, field(1, USIZE_TY)], "non-tuple/range");
    pr_u(U8_TY, &rfr_b, &rfr_v, vec![f_rfrom.clone(), field(0, U8_TY)], "RangeFrom field 0");
    pr_u(USIZE_TY, &rfr_b, &rfr_v, vec![f_rfrom, field(1, USIZE_TY)], "non-tuple/range");
    let (sl_ty, sl_val) = slice_null(Mutability::Shared);
    pr_u(U8_TY, &sl_ty, &sl_val, vec![ProjectionElem::Deref], "unsized pointee");

    let mv_op = Operand::Move { local: 1, projection: vec![ProjectionElem::Deref] };
    let s_ptr = ptr_ty(Mutability::Shared, U8_TY);
    let b_mv = body_of(1, vec![U8_TY, s_ptr], vec![assign(0, vec![], use_op(mv_op))]);
    unsup_v2(b_mv, &[ptr_val(None, 0)], &empty, "Move through deref");
    let m_ptr = ptr_ty(Mutability::Mut, U8_TY);
    let p_seed = body_of(0, vec![U8_TY, m_ptr.clone()], Vec::new());
    let p_op = Operand::Copy { local: 1, projection: vec![ProjectionElem::Deref] };
    let p_read = body_of(0, vec![U8_TY, m_ptr], vec![assign(0, vec![], use_op(p_op))]);
    step_ub(2, &p_seed, false, true, p_read, UbClass::MoveDeinitLocalRead, "partially moved");
}
