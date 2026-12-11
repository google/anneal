// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case integration tests for `anneal_mir_eval::counterexample`: raw
//! pointers, `&str`, ZST, enums, overflow pairs, options, multi-alloc tuples,
//! randomized sampling, policy validation, and `ProbeReport` accounting.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AllocByte, AssertKind, Block, Body, ConstLit, CoreCallOp, Counterexample, EnumTagRepr, EnumTy,
    EvalConfig, FaultDetail, IntTy, IntWidth, Mutability, Operand, Outcome, PanicStrategy, Place,
    ProbeConfig, ProbeReport, Program, ProjectionElem, PtrVal, RodataByte, Rvalue, ScalarVal,
    Scope, Statement, TargetEndian, Terminator, Ty, UbClass, UnOp, UnwindAction, Val, WitnessClass,
    eval_body_with_config, probe_body, probe_body_with_policy,
};

const U8_INT: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U8_TY: Ty = Ty::Int(U8_INT);
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const ISIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });

fn ptr_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}

fn sh_ref(pointee: Ty) -> Ty {
    Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pointee) }
}

fn u8_val(bits: u128) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I8, false, bits))
}

fn copy_local(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn use_op(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}

fn set_local(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn discr_stmt(dst: u32, src: u32) -> Statement {
    set_local(dst, Rvalue::Discriminant { place: Place { local: src, projection: Vec::new() } })
}

fn field_set(dst: u32, src: u32, idx: u32, ty: Ty) -> Statement {
    let proj = vec![ProjectionElem::Field { field_idx: idx, ty }];
    set_local(dst, use_op(Operand::Copy { local: src, projection: proj }))
}

fn enum_u8(id: u32, discriminants: Vec<u128>) -> EnumTy {
    let tag_repr = EnumTagRepr::Scalar(U8_INT);
    EnumTy { id, discr_width: IntWidth::I8, discr_signed: false, tag_repr, discriminants }
}

fn one_body(arg_count: usize, is_unsafe: bool, locals: Vec<Ty>, blocks: Vec<Block>) -> Program {
    let id = "test::entry".to_owned();
    let body = Body { arg_count, is_unsafe, local_tys: locals, blocks, identity: id.clone() };
    Program {
        scope: Scope::SelectedUnit { roots: BTreeSet::from([id]), instantiations: BTreeSet::new() },
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 2,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
    }
}

fn ret_prog(arg_count: usize, is_unsafe: bool, locals: Vec<Ty>, stmts: Vec<Statement>) -> Program {
    let bb = Block { statements: stmts, terminator: Terminator::Ret, cleanup: false };
    one_body(arg_count, is_unsafe, locals, vec![bb])
}

fn deref_ret_prog(res_ty: Ty, ptr_or_ref_ty: Ty, is_unsafe: bool) -> Program {
    let deref = use_op(Operand::Copy { local: 1, projection: vec![ProjectionElem::Deref] });
    ret_prog(1, is_unsafe, vec![res_ty, ptr_or_ref_ty], vec![set_local(0, deref)])
}

fn block_term(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}

fn block_ret() -> Block {
    block_term(Vec::new(), Terminator::Ret)
}

fn block_switch(stmts: Vec<Statement>, local: u32, targets: Vec<(u128, u32)>, other: u32) -> Block {
    let sw = Terminator::SwitchInt { operand: copy_local(local), targets, otherwise: other };
    block_term(stmts, sw)
}

fn block_abort(never_local: u32, msg: &[u8]) -> Block {
    let slice_len = Some(msg.len() as u64);
    let bytes = msg.iter().copied().map(|byte| RodataByte::Init { byte }).collect();
    let lit = ConstLit::RodataRef { bytes, align_log2: 0, offset_bytes: 0, slice_len };
    let term = Terminator::CoreCall {
        op: CoreCallOp::PanicAbort,
        args: vec![Operand::Constant { ty: sh_ref(Ty::Str), lit }],
        dst: Place { local: never_local, projection: Vec::new() },
        target: None,
        unwind: UnwindAction::Terminate,
    };
    block_term(Vec::new(), term)
}

fn block_assert_false(cond_local: u32, target: u32) -> Block {
    let false_op = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } };
    let term = Terminator::Assert {
        cond: copy_local(cond_local),
        expected: true,
        msg: AssertKind::NullPtrDeref,
        target,
        unwind: UnwindAction::Terminate,
    };
    block_term(vec![set_local(cond_local, use_op(false_op))], term)
}

fn run_probe(prog: &Program, max_cases: usize, fuel: usize, seed: u64) -> ProbeReport {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    probe_body(prog, 0, &ProbeConfig { max_cases, fuel, seed }, &cfg)
}

fn run_policy(prog: &Program, body_id: usize, skip_unsafe: bool) -> ProbeReport {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    probe_body_with_policy(prog, body_id, &ProbeConfig::default(), &cfg, skip_unsafe)
}

fn assert_counts(r: &ProbeReport, c: usize, ret: usize, ab: usize, ub: usize, un: usize) {
    assert_eq!([r.cases_run, r.returned_count, r.unwound_count], [c, ret, 0]);
    assert_eq!([r.aborted_count, r.undefined_count, r.unsupported_count], [ab, ub, un]);
    assert!(c == 0 || c == ret + ab + ub + un + r.out_of_fuel_count);
    assert_eq!(ub, r.replayable_ub_count + r.model_only_unreplayed_ub_count);
}

fn check_two_case_abort(param_ty: Ty, discr_ty: Ty, stmt: Statement) {
    let b0 = block_switch(Vec::new(), 1, vec![(0, 1)], 3);
    let b1 = block_switch(vec![stmt], 3, vec![(1, 2)], 3);
    let locals = vec![Ty::Unit, U8_TY, param_ty, discr_ty, Ty::Never];
    let prog = one_body(2, false, locals, vec![b0, b1, block_abort(4, b"x"), block_ret()]);
    assert_counts(&run_probe(&prog, 2, 8, 1), 2, 1, 1, 0, 0);
}

#[test]
fn raw_ptr_boundary_pools_cover_slices_and_scalar_ub_fixtures() {
    // Raw slice pointers: 4 cases (live 4-elem, null 0, null 4, dangling 0).
    for mutability in [Mutability::Shared, Mutability::Mut] {
        let sh = mutability == Mutability::Shared;
        let width = if sh { IntWidth::I32 } else { IntWidth::I8 };
        let elem = Ty::Int(IntTy { width, signed: sh });
        let sl = ptr_ty(mutability, Ty::Slice { elem: Box::new(elem) });
        let meta = set_local(2, Rvalue::Unary { op: UnOp::PtrMetadata, operand: copy_local(1) });
        let blocks =
            vec![block_switch(vec![meta], 2, vec![(4, 1)], 2), block_abort(3, b"s"), block_ret()];
        let prog = one_body(1, true, vec![Ty::Unit, sl, USIZE_TY, Ty::Never], blocks);
        let rep = run_probe(&prog, 16, 64, 11);
        assert_counts(&rep, 4, 2, 2, 0, 0);
        let allocs = rep.first_aborted.unwrap().caller_mem.allocations;
        assert_eq!([allocs.len(), allocs[0].bytes.len()], [1, if sh { 16 } else { 4 }]);
        assert_eq!(allocs[0].mutability, Mutability::Mut);
    }
    // `*const u32` read: 1 ok + 6 UB (null, dangling, dead, OOB, align, init).
    let raw_read = deref_ret_prog(U32_TY, ptr_ty(Mutability::Shared, U32_TY), true);
    let rr_rep = run_probe(&raw_read, 16, 64, 11);
    assert_counts(&rr_rep, 7, 1, 0, 6, 0);
    assert_eq!(rr_rep.replayable_ub_count, 6);
    let exp_null = FaultDetail::undefined_classified(
        UbClass::NullOrNoProvPtrAccess,
        "dereferencing null pointer",
    );
    let first_ub = rr_rep.first_replayable_undefined.unwrap();
    assert_eq!(first_ub.trace.outcome, Outcome::Fault(exp_null));
    assert_eq!(first_ub.fault_location.unwrap().format_site(Some(0)), "bb0:stmt0");
    // `*mut u32` write adds the `Shared` allocation fixture (8: 2 ok, 6 UB).
    let wr_v = use_op(Operand::Constant { ty: U32_TY, lit: ConstLit::Scalar { bits: 9 } });
    let wr = Statement::Assign { local: 1, projection: vec![ProjectionElem::Deref], value: wr_v };
    let raw_write = ret_prog(1, true, vec![Ty::Unit, ptr_ty(Mutability::Mut, U32_TY)], vec![wr]);
    assert_counts(&run_probe(&raw_write, 16, 64, 11), 8, 2, 0, 6, 0);
}

#[test]
fn ref_str_zst_never_and_enum_candidates() {
    // `&!`: uninhabited; `&()`: 2 candidates; `&u32`: `take(4)` cap.
    let never_p = ret_prog(1, false, vec![Ty::Unit, sh_ref(Ty::Never)], vec![]);
    let never_rep = run_policy(&never_p, 0, false);
    assert!(never_rep.uninhabited_params);
    assert_counts(&never_rep, 0, 0, 0, 0, 0);
    let unit_p = deref_ret_prog(Ty::Unit, sh_ref(Ty::Unit), false);
    assert_counts(&run_policy(&unit_p, 0, false), 2, 2, 0, 0, 0);
    let ref_u32 = deref_ret_prog(U32_TY, sh_ref(U32_TY), false);
    assert_counts(&run_probe(&ref_u32, 8, 16, 1), 4, 4, 0, 0, 0);
    // `&str`: 5 boundary candidates (`len` = 0, 1, 6, 3@offset=2, 2 non-UTF-8).
    let str_meta_rand =
        set_local(2, Rvalue::Unary { op: UnOp::PtrMetadata, operand: copy_local(1) });
    let str_meta = str_meta_rand.clone();
    let str_prog = one_body(
        1,
        false,
        vec![Ty::Unit, sh_ref(Ty::Str), USIZE_TY, Ty::Bool, Ty::Never],
        vec![
            block_switch(vec![str_meta], 2, vec![(6, 1), (3, 2), (2, 3)], 4),
            block_term(Vec::new(), Terminator::Unreachable),
            block_abort(4, b"sub"),
            block_assert_false(3, 4),
            block_ret(),
        ],
    );
    let str_b = run_probe(&str_prog, 8, 32, 5);
    let ub_len = str_b.first_replayable_undefined.unwrap().caller_mem.allocations[0].bytes.len();
    assert_eq!([str_b.cases_run, ub_len], [8, 6]);
    let sub_ptr = PtrVal { alloc_id: Some(2), offset_bytes: 2, width: IntWidth::Isize };
    assert_eq!(str_b.first_aborted.unwrap().args[0], Val::SlicePtr { ptr: sub_ptr, len: 3 });
    let b0 = str_b.first_model_only_undefined.unwrap().caller_mem.allocations[0].bytes[0];
    assert_eq!(b0, AllocByte::Init { byte: 0xFF, prov: None });
    // `SplitMix64` determinism vs seed divergence on random `&str` bytes.
    let rand_sw = vec![(0, 1), (1, 1), (2, 1), (3, 1), (6, 1)];
    let str_rand = one_body(
        1,
        false,
        vec![Ty::Unit, sh_ref(Ty::Str), USIZE_TY, Ty::Never],
        vec![block_switch(vec![str_meta_rand], 2, rand_sw, 2), block_ret(), block_abort(3, b"r")],
    );
    let rand_a = run_probe(&str_rand, 32, 32, 42);
    assert!(rand_a.cases_run == 32 && rand_a == run_probe(&str_rand, 32, 32, 42));
    let bytes_a = rand_a.first_aborted.unwrap().caller_mem.allocations[0].bytes.clone();
    let bytes_b = run_probe(&str_rand, 32, 32, 43).first_aborted.unwrap().caller_mem.allocations[0]
        .bytes
        .clone();
    assert_ne!(bytes_a, bytes_b);
    // `validate_body_entry` rejects invalid enum; 17-variant caps at 16.
    let bad_p = ret_prog(1, false, vec![Ty::Unit, Ty::Enum(enum_u8(1, vec![0, 0]))], vec![]);
    let bad_rep = run_policy(&bad_p, 0, false);
    assert_counts(&bad_rep, 0, 0, 0, 0, 1);
    let bad_msg = format!("{:?}", bad_rep.first_unsupported.unwrap().trace.outcome);
    assert!(bad_msg.contains("body contains unsupported local variable type"), "{bad_msg}");
    let ety17 = enum_u8(2, (0..17).collect());
    let e17 = one_body(
        2,
        false,
        vec![Ty::Unit, U8_TY, Ty::Enum(ety17.clone()), U8_TY, Ty::Bool, Ty::Never],
        vec![
            block_switch(vec![discr_stmt(3, 2)], 3, vec![(16, 4)], 1),
            block_switch(Vec::new(), 1, vec![(0, 2)], 3),
            block_switch(Vec::new(), 3, vec![(0, 6), (15, 5)], 3),
            block_ret(),
            block_assert_false(4, 3),
            block_term(Vec::new(), Terminator::Unreachable),
            block_abort(5, b"hit"),
        ],
    );
    let e_rep = run_probe(&e17, 80, 32, 9);
    let u15 = e_rep.first_replayable_undefined.unwrap();
    assert_eq!(u15.args, vec![u8_val(0), Val::EnumVal { ty: ety17.clone(), variant: 15 }]);
    let a0 = e_rep.first_aborted.unwrap();
    assert_eq!(a0.args, vec![u8_val(0), Val::EnumVal { ty: ety17, variant: 0 }]);
    let m16 = e_rep.first_model_only_undefined.unwrap();
    assert!(matches!(m16.args.get(1), Some(Val::EnumVal { variant: 16, .. })));
}

#[test]
fn overflow_pair_option_tuple_alloc_rebase_and_random_candidates() {
    let sl_r = sh_ref(Ty::Slice { elem: Box::new(U8_TY) });
    let opt_r = Ty::Option { elem: Box::new(sh_ref(U8_TY)) };
    let mut_u8 = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(U8_TY) };
    let tup = Ty::Tuple { fields: vec![mut_u8, sl_r.clone(), opt_r.clone()] };
    let stmts = vec![
        field_set(4, 1, 1, sl_r.clone()),
        field_set(5, 1, 2, opt_r.clone()),
        discr_stmt(6, 5),
        field_set(3, 2, 1, Ty::Bool),
    ];
    let sl_call = Terminator::CoreCall {
        op: CoreCallOp::SliceLen,
        args: vec![copy_local(4)],
        dst: Place { local: 7, projection: Vec::new() },
        target: Some(1),
        unwind: UnwindAction::Terminate,
    };
    let ovf = Ty::OverflowPair(U8_INT);
    let ov = ovf.clone();
    let locals = vec![Ty::Unit, tup, ov, Ty::Bool, sl_r, opt_r, ISIZE_TY, USIZE_TY, Ty::Never];
    let blocks = vec![
        block_term(stmts, sl_call),
        block_switch(Vec::new(), 7, vec![(0, 4)], 2),
        block_switch(Vec::new(), 6, vec![(1, 3)], 4),
        block_switch(Vec::new(), 3, vec![(1, 5)], 4),
        block_ret(),
        block_abort(8, b"ovf"),
    ];
    let rep = run_probe(&one_body(2, false, locals, blocks), 220, 32, 77);
    assert_counts(&rep, 220, 220 - rep.aborted_count, rep.aborted_count, 0, 0);
    assert!(rep.aborted_count > 0 && rep.returned_count > 0);
    let allocs = rep.first_aborted.unwrap().caller_mem.allocations;
    let ids: BTreeSet<u64> = allocs.iter().map(|a| a.alloc_id).collect();
    assert!(ids.len() >= 3 && ids.len() == allocs.len());
    // 2-case boundary checks for `OverflowPair` flag and `Option::Some`.
    check_two_case_abort(ovf.clone(), Ty::Bool, field_set(3, 2, 1, Ty::Bool));
    check_two_case_abort(Ty::Option { elem: Box::new(Ty::Bool) }, ISIZE_TY, discr_stmt(3, 2));
    // Random `RangeTo`, `RangeFrom`, and `OverflowPair` diverge across seeds.
    let b64 = |n| [0, 1, 2, 4, u64::MAX >> 1, u64::MAX].map(|x| (u128::from(x), n)).to_vec();
    let b_u8 = [0, 1, 2, 7, 8, 15, 16, 127, 128, 254, 255].map(|n| (n, 3)).to_vec();
    let rt = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let rf = Ty::RangeFrom { elem: Box::new(USIZE_TY) };
    let r_stmts =
        vec![field_set(4, 1, 0, USIZE_TY), field_set(5, 2, 0, USIZE_TY), field_set(6, 3, 0, U8_TY)];
    let rng_tys = vec![Ty::Unit, rt, rf, ovf, USIZE_TY, USIZE_TY, U8_TY, Ty::Never];
    let r_blocks = vec![
        block_switch(r_stmts, 4, b64(3), 1),
        block_switch(Vec::new(), 5, b64(3), 2),
        block_switch(Vec::new(), 6, b_u8, 4),
        block_ret(),
        block_abort(7, b"r"),
    ];
    let rng_prog = one_body(3, false, rng_tys, r_blocks);
    let r1 = run_probe(&rng_prog, 140, 16, 3);
    assert_counts(&r1, 140, 140 - r1.aborted_count, r1.aborted_count, 0, 0);
    assert!(r1.aborted_count > 0);
    let r2_ab = run_probe(&rng_prog, 140, 16, 4).first_aborted.unwrap();
    assert_ne!(r1.first_aborted.unwrap().args, r2_ab.args);
}

#[test]
fn probe_policy_validation_witness_stickiness_and_budget() {
    let chk_unsup = |rep: &ProbeReport, shape: bool| {
        assert_eq!(rep.unsupported_param_shape, shape);
        assert_counts(rep, 0, 0, 0, 0, 1);
    };
    let mut bad_prog = ret_prog(0, false, vec![Ty::Unit], vec![]);
    bad_prog.pointer_width_bits = 32;
    chk_unsup(&run_policy(&bad_prog, 0, false), false);
    let ok_unsafe = ret_prog(0, true, vec![Ty::Unit], vec![]);
    let oob_rep = run_policy(&ok_unsafe, 99, false);
    chk_unsup(&oob_rep, true);
    let exp_oob = Outcome::Fault(FaultDetail::unsupported("entry body id out of bounds"));
    assert_eq!(oob_rep.first_unsupported.unwrap().trace.outcome, exp_oob);
    let skip_ok = run_policy(&ok_unsafe, 0, true);
    assert!(skip_ok.skipped_unsafe);
    assert_counts(&skip_ok, 0, 0, 0, 0, 0);
    let mut bad_unsafe = ok_unsafe.clone();
    bad_unsafe.bodies[0].blocks.clear();
    let skip_bad = run_policy(&bad_unsafe, 0, true);
    assert!(!skip_bad.skipped_unsafe);
    chk_unsup(&skip_bad, false);
    let mut bad_argc = ok_unsafe;
    bad_argc.bodies[0].arg_count = 1;
    chk_unsup(&run_policy(&bad_argc, 0, false), false);
    // Profile v1 `validate_body_entry` rejects `(!, *const u8)` before probing.
    let v1_tys = vec![Ty::Unit, Ty::Never, ptr_ty(Mutability::Shared, U8_TY)];
    let mut v1_order = ret_prog(2, false, v1_tys, vec![]);
    v1_order.mir_profile_version = 1;
    let pdef = ProbeConfig::default();
    let v1_rep = probe_body_with_policy(&v1_order, 0, &pdef, &EvalConfig::profile_v1(), false);
    assert!(!v1_rep.uninhabited_params);
    chk_unsup(&v1_rep, false);
    let v1_msg = format!("{:?}", v1_rep.first_unsupported.unwrap().trace.outcome);
    assert!(v1_msg.contains("body contains unsupported local variable type"), "{v1_msg}");
    // Sticky `first_*`, `cartesian_budget`, and `TraceLocation::format_site`.
    let sw = vec![(0, 1), (1, 2), (2, 3), (7, 4), (8, 5), (255, 6), (254, 2), (127, 4)];
    let multi = one_body(
        1,
        false,
        vec![Ty::Unit, U8_TY, Ty::Bool, Ty::Never],
        vec![
            block_switch(Vec::new(), 1, sw, 1),
            block_ret(),
            block_abort(3, b"ab"),
            block_term(Vec::new(), Terminator::Goto { block: 3 }),
            block_term(Vec::new(), Terminator::Unreachable),
            block_assert_false(2, 1),
            block_term(Vec::new(), Terminator::Unsupported),
        ],
    );
    assert_counts(&run_probe(&multi, 2, 4, 1), 2, 1, 1, 0, 0);
    let full = run_probe(&multi, 12, 4, 1);
    assert!(full.cases_run == 12 && full.aborted_count >= 2 && full.out_of_fuel_count >= 1);
    assert!(full.unsupported_count >= 1 && full.first_undefined == full.first_replayable_undefined);
    let chk_u8 = |ce: Option<Counterexample>, b| assert_eq!(ce.unwrap().args, vec![u8_val(b)]);
    chk_u8(full.first_aborted, 1);
    chk_u8(full.first_out_of_fuel, 2);
    chk_u8(full.first_model_only_undefined, 8);
    chk_u8(full.first_unsupported, 255);
    let ub7 = full.first_replayable_undefined.unwrap();
    assert_eq!(ub7.args, vec![u8_val(7)]);
    assert_eq!(ub7.witness_class, Some(WitnessClass::ReplayableMiriUb));
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let tr = eval_body_with_config(&multi, 0, &[u8_val(255)], 4, &cfg);
    let plain = Counterexample::from_trace(Vec::new(), Default::default(), tr.clone());
    assert!(plain.fault_location.is_none());
    let ce_prog = Counterexample::from_trace_in_program(&multi, Vec::new(), Default::default(), tr);
    let loc = ce_prog.fault_location.unwrap();
    assert_eq!([loc.format_site(Some(0)), loc.format_site(None)], ["bb6:term", "bb6:term"]);
    assert_eq!(loc.format_site(Some(9)), "body[0] (test::entry) bb6:term");
}
