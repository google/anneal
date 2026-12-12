// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 edge tests for aggregates, casts, terminators, and panicAbort.

#![forbid(unsafe_code)]

extern crate alloc;

use alloc::collections::BTreeSet;

use anneal_mir_eval::{
    AggregateKind, AssertKind, BinOp, Block, Body, CallerMemory,
    CastKind::{self, IntToInt, IntToPtr},
    ConstLit, CoreCallOp, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, LocalSlot,
    MachineState, Mutability, Operand, Outcome, PanicStrategy, Place, Program, ProjectionElem,
    RodataByte, Rvalue, Scope, Statement, StepOutcome, StepTrace, TargetEndian, TerminalOut,
    Terminator, Ty, UbClass, UnwindAction, Val, eval_body_with_config,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U64_TY: Ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const UNINIT: UbClass = UbClass::UninitLocalRead;
const SYNTH: UbClass = UbClass::SyntheticInvalidConstOrSwitch;

fn make_program(panic: PanicStrategy, local_panic: bool, bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::SelectedUnit {
            roots: BTreeSet::from([String::from("test::entry")]),
            instantiations: BTreeSet::new(),
        },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic,
        has_local_panic_handler: local_panic,
        mir_profile_version: 2,
    }
}

fn make_body(local_tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count: 0, is_unsafe: false, local_tys, blocks, identity: "test::entry".into() }
}

fn make_block(statements: Vec<Statement>, terminator: Terminator, cleanup: bool) -> Block {
    Block { statements, terminator, cleanup }
}

fn eval_v2(program: &Program) -> StepTrace {
    eval_body_with_config(program, 0, &[], 32, &EvalConfig::profile_v2(TargetEndian::Little))
}

fn assign_rv(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn assign_use(local: u32, operand: Operand) -> Statement {
    assign_rv(local, Rvalue::Use { operand, with_retag: false })
}

fn copy_local(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn scalar(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}

fn opt_rv(variant_idx: u64, inner_ty: &Ty, payload: Option<Operand>) -> Rvalue {
    Rvalue::AggregateOption {
        variant_idx,
        inner_ty: inner_ty.clone(),
        payload: payload.map(Box::new),
    }
}

fn cast_rv(cast_kind: CastKind, operand: Operand, ty: &Ty) -> Rvalue {
    Rvalue::Cast { cast_kind, operand, ty: ty.clone() }
}

fn rodata_str(bytes: &[u8], align_log2: u32) -> Operand {
    let rodata = bytes.iter().map(|&byte| RodataByte::Init { byte }).collect();
    let str_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };
    Operand::Constant {
        ty: str_ref,
        lit: ConstLit::RodataRef {
            bytes: rodata,
            align_log2,
            offset_bytes: 0,
            slice_len: Some(bytes.len() as u64),
        },
    }
}

fn assert_fault(label: &str, prog: Program, ub: Option<UbClass>, needle: &str) {
    let trace = eval_v2(&prog);
    let Outcome::Fault(FaultDetail { kind, ub_class, reason, .. }) = trace.outcome else {
        panic!("case `{label}`: expected Fault({ub:?}, {needle:?}), got {:?}", trace.outcome);
    };
    let want_kind = if ub.is_some() { FaultKind::Undefined } else { FaultKind::Unsupported };
    assert_eq!(kind, want_kind, "case `{label}` kind mismatch: {reason}");
    assert_eq!(ub_class, ub, "case `{label}` ub_class mismatch: {reason}");
    assert!(reason.contains(needle), "case `{label}`: `{reason}` missing `{needle}`");
}

fn rval_fault(label: &str, tys: &[Ty], rv: Rvalue, ub: Option<UbClass>, needle: &str) {
    let blks = vec![make_block(vec![assign_rv(0, rv)], Terminator::Ret, false)];
    let prog = make_program(PanicStrategy::Abort, false, vec![make_body(tys.to_vec(), blks)]);
    assert_fault(label, prog, ub, needle);
}

fn term_fault(
    label: &str,
    tys: &[Ty],
    stmts: Vec<Statement>,
    term: Terminator,
    cleanup: bool,
    ub: Option<UbClass>,
    needle: &str,
) {
    let blks = vec![make_block(stmts, term, cleanup)];
    let prog = make_program(PanicStrategy::Abort, false, vec![make_body(tys.to_vec(), blks)]);
    assert_fault(label, prog, ub, needle);
}

fn step_fault(label: &str, tys: &[Ty], stmt: Statement, needle: &str) {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let seed = make_program(
        PanicStrategy::Abort,
        false,
        vec![make_body(vec![U8_TY], vec![make_block(vec![], Terminator::Ret, false)])],
    );
    let mut state = MachineState::init(&seed, 0, &[], &cfg).expect("init");
    state.frames[0].locals = vec![LocalSlot::Immediate { val: None }; tys.len()];
    let blks = vec![make_block(vec![stmt], Terminator::Ret, false)];
    let prog = make_program(PanicStrategy::Abort, false, vec![make_body(tys.to_vec(), blks)]);
    let StepOutcome::Fault(FaultDetail { kind, reason, .. }) = state.step(&prog, &cfg) else {
        panic!("case `{label}`: expected step Fault({needle:?})");
    };
    assert_eq!(kind, FaultKind::Unsupported, "case `{label}`: {reason}");
    assert!(reason.contains(needle), "case `{label}`: `{reason}` missing `{needle}`");
}

#[test]
fn v2_aggregate_tuple_option_range_and_int_cast_edges() {
    let pair_ty = Ty::Tuple { fields: vec![U8_TY, U16_TY] };
    let opt_u8 = Ty::Option { elem: Box::new(U8_TY) };
    let r_from_ty = Ty::RangeFrom { elem: Box::new(USIZE_TY) };
    let r_to_ty = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let ptr_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let tup = |fields| Rvalue::AggregateTuple { fields };
    let agg = |fields| Rvalue::Aggregate { aggregate_kind: AggregateKind::Tuple, fields };
    let r_from = |elem_ty, start| Rvalue::AggregateRangeFrom { elem_ty, start };
    let r_to = |elem_ty, end| Rvalue::AggregateRangeTo { elem_ty, end };

    let ok_stmts = vec![
        assign_rv(1, agg(vec![])),
        assign_rv(2, tup(vec![scalar(U8_TY, 7), scalar(U16_TY, 9)])),
        assign_rv(3, opt_rv(0, &U8_TY, None)),
        assign_rv(4, opt_rv(1, &U8_TY, Some(scalar(U8_TY, 42)))),
        assign_rv(5, r_from(USIZE_TY, scalar(USIZE_TY, 2))),
        assign_rv(6, r_to(USIZE_TY, scalar(USIZE_TY, 9))),
        assign_rv(7, cast_rv(IntToPtr, scalar(USIZE_TY, 0x1000), &ptr_u8)),
        assign_rv(0, cast_rv(IntToInt, scalar(U8_TY, 5), &U16_TY)),
    ];
    let ok_tys = vec![
        U16_TY,
        Ty::Unit,
        pair_ty.clone(),
        opt_u8.clone(),
        opt_u8.clone(),
        r_from_ty.clone(),
        r_to_ty.clone(),
        ptr_u8.clone(),
    ];
    let ok_prog = make_program(
        PanicStrategy::Abort,
        false,
        vec![make_body(ok_tys, vec![make_block(ok_stmts, Terminator::Ret, false)])],
    );
    let ret5 = TerminalOut::Returned { ret: Val::u16(5), caller_mem: CallerMemory::default() };
    assert_eq!(eval_v2(&ok_prog).outcome, Outcome::Returned(ret5));

    let slice_ty = Ty::Slice { elem: Box::new(U8_TY) };
    let ptr_slice = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(slice_ty) };
    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let u8_1 = scalar(U8_TY, 1);
    let u16_2 = scalar(U16_TY, 2);
    let us_4 = scalar(USIZE_TY, 4);
    let cp1 = copy_local(1);
    let dst_u8 = [U8_TY];
    let dst_u64 = [U64_TY];
    let dst_ptr = [ptr_u8.clone()];
    let dst_opt = [opt_u8.clone()];
    let chk_unsup = |lbl, tys: &[Ty], rv, msg| rval_fault(lbl, tys, rv, None, msg);
    let chk_uninit = |lbl, tys: &[Ty], rv, msg| rval_fault(lbl, tys, rv, Some(UNINIT), msg);

    chk_unsup("tup_dst", &dst_u8, tup(vec![]), "AggregateTuple requires tuple");
    let un_tup = tup(vec![cp1.clone(), u16_2.clone()]);
    chk_uninit("tup_un", &[pair_ty.clone(), U8_TY], un_tup, "argument operand");
    let dst_pair = [pair_ty];
    let bad_tup = tup(vec![u16_2.clone(), u16_2.clone()]);
    chk_unsup("tup_fld", &dst_pair, bad_tup, "AggregateTuple field values");
    chk_unsup("agg_dst", &dst_u8, agg(vec![u8_1.clone()]), "Aggregate(Tuple) requires tuple");
    chk_unsup("agg_fld", &dst_pair, agg(vec![u8_1.clone()]), "Aggregate(Tuple) field values");
    chk_unsup("rto_dst", &dst_u8, r_to(U8_TY, u8_1.clone()), "AggregateRangeTo requires usize");
    chk_uninit(
        "rto_un",
        &[r_to_ty.clone(), USIZE_TY],
        r_to(USIZE_TY, cp1.clone()),
        "uninitialized",
    );
    chk_unsup("rto_src", &[r_to_ty], r_to(USIZE_TY, u8_1.clone()), "AggregateRangeTo end must");
    chk_unsup("rfr_dst", &dst_u8, r_from(U8_TY, u8_1.clone()), "AggregateRangeFrom requires");
    chk_uninit("rfr_un", &[r_from_ty.clone(), USIZE_TY], r_from(USIZE_TY, cp1.clone()), "uninit");
    chk_unsup(
        "rfr_src",
        &[r_from_ty],
        r_from(USIZE_TY, u8_1.clone()),
        "AggregateRangeFrom start must",
    );
    chk_unsup("opt_dst", &dst_u8, opt_rv(0, &U8_TY, None), "Option<inner_ty>");
    chk_uninit("opt_un", &[opt_u8, U8_TY], opt_rv(1, &U8_TY, Some(cp1.clone())), "uninitialized");
    chk_unsup("opt_pay", &dst_opt, opt_rv(1, &U8_TY, Some(u16_2)), "payload disagrees");
    chk_unsup("opt_var", &dst_opt, opt_rv(2, &U8_TY, None), "invalid AggregateOption");
    let bad_i2i =
        vec![assign_rv(1, agg(vec![])), assign_rv(0, cast_rv(IntToInt, cp1.clone(), &U16_TY))];
    term_fault(
        "i2i_bad",
        &[U16_TY, Ty::Unit],
        bad_i2i,
        Terminator::Ret,
        false,
        None,
        "invalid IntToInt",
    );
    chk_uninit("i2i_un", &[U16_TY, U8_TY], cast_rv(IntToInt, cp1.clone(), &U16_TY), "IntToInt");
    let p_dst = "IntToPtr destination type mismatch";
    chk_unsup("i2p_dst", &dst_u64, cast_rv(IntToPtr, us_4.clone(), &ptr_u8), p_dst);
    chk_unsup("i2p_nonptr", &dst_u64, cast_rv(IntToPtr, us_4.clone(), &U64_TY), "raw pointer");
    let unsz_dst = [ptr_slice.clone()];
    chk_unsup("i2p_unsz", &unsz_dst, cast_rv(IntToPtr, us_4, &ptr_slice), "must be sized");
    let un_p = cast_rv(IntToPtr, cp1.clone(), &ptr_u8);
    chk_uninit("i2p_un", &[ptr_u8.clone(), USIZE_TY], un_p, "IntToPtr reading uninitialized");
    chk_unsup("i2p_src", &dst_ptr, cast_rv(IntToPtr, scalar(U64_TY, 4), &ptr_u8), "usize operand");
    let retag = Rvalue::Use { operand: cp1, with_retag: true };
    chk_unsup("retag_use", &[ref_u8.clone(), ref_u8], retag, "requires UseRetag");
}

#[test]
fn v2_statements_terminators_switch_assert_and_panic_abort_edges() {
    let ovf_u8 = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
    let ovf_rv = Rvalue::Binary {
        op: BinOp::AddWithOverflow,
        left: scalar(U8_TY, 1),
        right: scalar(U8_TY, 2),
    };
    let fld = vec![ProjectionElem::Field { field_idx: 0, ty: U8_TY }];
    let bool_t = scalar(Ty::Bool, 1);
    let sw = |op, targets| Terminator::SwitchInt { operand: op, targets, otherwise: 0 };
    let asrt = |cond, expected, msg| Terminator::Assert {
        cond,
        expected,
        msg,
        target: 0,
        unwind: UnwindAction::Continue,
    };

    let bb0 = make_block(
        vec![],
        Terminator::SwitchInt { operand: bool_t.clone(), targets: vec![(1, 1)], otherwise: 3 },
        false,
    );
    let bb1 = make_block(
        vec![Statement::StorageLive { local: 1 }, assign_use(1, scalar(Ty::Char, u128::from('A')))],
        Terminator::SwitchInt { operand: copy_local(1), targets: vec![(0x41, 2)], otherwise: 4 },
        false,
    );
    let bb2 = make_block(
        vec![assign_rv(2, ovf_rv.clone())],
        Terminator::SwitchInt { operand: copy_local(2), targets: vec![], otherwise: 3 },
        false,
    );
    let bb3 =
        make_block(vec![assign_use(0, scalar(U8_TY, 7))], Terminator::Goto { block: 4 }, false);
    let bb4 = make_block(
        vec![
            Statement::Nop,
            Statement::PlaceMention { local: 0, projection: vec![] },
            Statement::StorageDead { local: 1 },
        ],
        Terminator::Ret,
        false,
    );
    let sw_body = make_body(vec![U8_TY, Ty::Char, ovf_u8.clone()], vec![bb0, bb1, bb2, bb3, bb4]);
    let sw_ok = make_program(PanicStrategy::Abort, false, vec![sw_body]);
    let ret7 = TerminalOut::Returned { ret: Val::u8(7), caller_mem: CallerMemory::default() };
    assert_eq!(eval_v2(&sw_ok).outcome, Outcome::Returned(ret7));

    let panic_term = |args, dst| Terminator::CoreCall {
        op: CoreCallOp::PanicAbort,
        args,
        dst,
        target: None,
        unwind: UnwindAction::Terminate,
    };
    let p_ok_t = panic_term(vec![rodata_str(b"boom", 0)], Place::local(0));
    let p_ok_blk = make_block(vec![], p_ok_t.clone(), false);
    let panic_ok =
        make_program(PanicStrategy::Abort, false, vec![make_body(vec![Ty::Never], vec![p_ok_blk])]);
    assert!(matches!(eval_v2(&panic_ok).outcome, Outcome::Aborted { .. }));

    let char_a = scalar(Ty::Char, u128::from('a'));
    let pm = |local, projection| Statement::PlaceMention { local, projection };
    let u8_dst = [U8_TY];
    let nv_dst = [Ty::Never];
    let chk_st = |lbl, tys: &[Ty], st: Statement, msg| {
        term_fault(lbl, tys, vec![st], Terminator::Ret, false, None, msg);
    };
    let chk_t = |lbl, tys: &[Ty], term, ub, msg| term_fault(lbl, tys, vec![], term, false, ub, msg);

    chk_st("pm_proj", &u8_dst, pm(0, fld.clone()), "PlaceMention with non-empty projection");
    chk_st("pm_oob", &u8_dst, pm(9, vec![]), "PlaceMention local out");
    step_fault("pm_unsz", &[U8_TY, Ty::Str], pm(1, vec![]), "PlaceMention on unsized");
    step_fault("sl_oob", &u8_dst, Statement::StorageLive { local: 8 }, "StorageLive local out");
    chk_st("sd_zero", &u8_dst, Statement::StorageDead { local: 0 }, "return place _0");
    step_fault("sd_oob", &u8_dst, Statement::StorageDead { local: 8 }, "StorageDead local out");
    chk_st("st_unsup", &u8_dst, Statement::Unsupported, "unmodeled MIR statement");

    term_fault("ret_cln", &u8_dst, vec![], Terminator::Ret, true, None, "Return from cleanup");
    let unreach_ub = Some(UbClass::UnreachableExecuted);
    chk_t("unreach", &u8_dst, Terminator::Unreachable, unreach_ub, "Unreachable");
    chk_t("sw_u8", &u8_dst, sw(scalar(U8_TY, 1), vec![(256, 0)]), None, "exceeds operand width");
    chk_t("sw_b256", &u8_dst, sw(bool_t.clone(), vec![(256, 0)]), None, "exceeds 8 bits");
    chk_t("sw_bbad", &u8_dst, sw(bool_t.clone(), vec![(2, 0)]), Some(SYNTH), "invalid boolean");
    chk_t("sw_c32", &u8_dst, sw(char_a.clone(), vec![(1u128 << 32, 0)]), None, "exceeds 32 bits");
    chk_t("sw_csur", &u8_dst, sw(char_a, vec![(0xD800, 0)]), Some(SYNTH), "invalid char scalar");
    let ovf_st = assign_rv(0, ovf_rv);
    let ovf_sw = sw(copy_local(0), vec![(1, 0)]);
    term_fault("sw_ns", &[ovf_u8], vec![ovf_st], ovf_sw, false, None, "non-scalar");
    chk_t("asrt_nb", &u8_dst, asrt(scalar(U8_TY, 1), true, AssertKind::BoundsCheck), None, "bool");
    let bad_a = |lbl, k, ub, msg| chk_t(lbl, &u8_dst, asrt(bool_t.clone(), false, k), ub, msg);
    bad_a("asrt_np", AssertKind::NullPtrDeref, Some(UbClass::CheckPtrAssertOnly), "pointer");
    bad_a("asrt_bd", AssertKind::BoundsCheck, None, "panicking Assert");

    let pa = |lbl, panic, local_p, tys: &[Ty], term, msg| {
        let blks = vec![make_block(vec![], term, false)];
        let prog = make_program(panic, local_p, vec![make_body(tys.to_vec(), blks)]);
        assert_fault(lbl, prog, None, msg);
    };
    let pa_ab = |lbl, tys: &[Ty], b, al, d, msg| {
        pa(lbl, PanicStrategy::Abort, false, tys, panic_term(vec![rodata_str(b, al)], d), msg);
    };
    pa_ab("ro_utf8", &nv_dst, b"\xff", 0, Place::local(0), "rodata constant is not valid UTF-8");
    pa_ab("ro_al", &nv_dst, b"ok", 30, Place::local(0), "range");
    pa_ab("pa_ty", &u8_dst, b"ok", 0, Place::local(0), "live `!`");
    pa_ab("pa_prj", &nv_dst, b"ok", 0, Place { local: 0, projection: fld }, "unprojected local");
    let bad_arg = panic_term(vec![scalar(U8_TY, 1)], Place::local(0));
    pa("pa_arg", PanicStrategy::Abort, false, &nv_dst, bad_arg, "expects one shared");
    pa("pa_loc", PanicStrategy::Abort, true, &nv_dst, p_ok_t.clone(), "handler");
    pa("pa_unw", PanicStrategy::Unwind, false, &nv_dst, p_ok_t, "abort");
}
