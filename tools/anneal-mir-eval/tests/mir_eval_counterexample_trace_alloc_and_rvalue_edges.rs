// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `trace_location` fallback attribution, Profile v2
//! raw-pointer and random counterexample sampling, `eval_address_of_rvalue_v2`
//! projected deref validation, and zero-sized enum constant evaluation.
//!
//! Note: `validate_body_in_program` currently rejects non-slice compound
//! pointees on raw pointer locals, so `step_with_slot` uses a seed/execution
//! `Body` split to unit-test `eval_address_of_rvalue_v2` directly on
//! `*const [u16; 2]` projected places (`[Deref, ConstantIndex(0)]`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, Block, Body, CallerMemory, ConstLit, CoreCallOp,
    Counterexample, EnumTagRepr, EnumTy, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth,
    LocalSlot, MachineState, Mutability, Operand, Outcome, PanicStrategy, Place, ProbeConfig,
    Program, ProjectionElem, PtrVal, Rvalue, Scope, Statement, StepEvent, StepOutcome, StepTrace,
    TargetEndian, TerminalOut, Terminator, Ty, UbClass, UnwindAction, Val, eval_body, probe_body,
    trace_location,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const SH: Mutability = Mutability::Shared;
const MU: Mutability = Mutability::Mut;

fn body(arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>, id: &str) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: id.into() }
}

fn prog(ver: u32, bodies: Vec<Body>) -> Program {
    let roots = bodies.iter().map(|b| b.identity.clone()).collect::<BTreeSet<_>>();
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        mir_profile_version: ver,
    }
}

fn p2(arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>, id: &str) -> Program {
    prog(2, vec![body(arg_count, local_tys, blocks, id)])
}

fn cfg2() -> EvalConfig {
    EvalConfig::profile_v2(TargetEndian::Little)
}

fn ptr_ty(m: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability: m, pointee: Box::new(pointee) }
}

fn slice_u8_ty() -> Ty {
    Ty::Ref { mutability: SH, pointee: Box::new(Ty::Slice { elem: Box::new(U8_TY) }) }
}

fn ptr_v(alloc_id: Option<u64>, offset_bytes: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}

fn bb(stmts: Vec<Statement>, term: Terminator) -> Block {
    Block { statements: stmts, terminator: term, cleanup: false }
}

fn ret_bb() -> Block {
    bb(Vec::new(), Terminator::Ret)
}

fn abort_bb(target: u32) -> Block {
    let cond = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } };
    let msg = AssertKind::BoundsCheck;
    let unwind = UnwindAction::Continue;
    bb(Vec::new(), Terminator::Assert { cond, expected: true, msg, target, unwind })
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn use_op(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}

fn copy_l(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn move_l(local: u32) -> Operand {
    Operand::Move { local, projection: Vec::new() }
}

fn sw(local: u32, targets: Vec<(u128, u32)>, otherwise: u32) -> Block {
    bb(Vec::new(), Terminator::SwitchInt { operand: copy_l(local), targets, otherwise })
}

fn core_call(op: CoreCallOp, args: Vec<Operand>, target: u32) -> Terminator {
    Terminator::CoreCall {
        op,
        args,
        dst: Place::local(0),
        target: Some(target),
        unwind: UnwindAction::Continue,
    }
}

/// Seed a valid Profile v2 `MachineState` from `[U8_TY; 2]`, inject `slot_val`
/// into `_1`, and step `step_body` so `eval_address_of_rvalue_v2` can be
/// unit-tested on non-admitted compound pointees such as `*const [u16; 2]`.
fn step_with_slot(mem: CallerMemory, slot_val: Val, step_body: Body, lbl: &str) -> StepOutcome {
    let cfg = cfg2();
    let seed = p2(1, vec![U8_TY, U8_TY], vec![ret_bb()], "seed");
    let mut st = MachineState::init_with_caller_mem(&seed, 0, &[Val::u8(0)], mem, &cfg).unwrap();
    st.frames[0].locals[1] = LocalSlot::Immediate { val: Some(slot_val) };
    let p = prog(2, vec![step_body]);
    loop {
        match st.step(&p, &cfg) {
            StepOutcome::Stepped { .. } => {}
            other => {
                assert!(!matches!(other, StepOutcome::Done(_)) || lbl.starts_with("ok_"), "{lbl}");
                return other;
            }
        }
    }
}

#[test]
fn trace_location_out_of_fuel_and_missing_body_identity_edges() {
    let p1 = prog(1, vec![body(0, vec![Ty::Unit], vec![ret_bb()], "fuel_fn")]);
    let ev = StepEvent {
        step: 3,
        def_id: 0,
        block_idx: 0,
        stmt_idx: 0,
        kind: "stmt_step".into(),
        fault: None,
    };
    let oof = StepTrace {
        body_id: 0,
        identity: "fuel_fn".into(),
        steps_executed: 4,
        fuel_limit: 4,
        outcome: Outcome::OutOfFuel,
        events: vec![ev],
        final_state: None,
    };
    let ce = Counterexample::from_trace_in_program(&p1, Vec::new(), Default::default(), oof);
    let loc = ce.fault_location.expect("out_of_fuel trace location");
    assert_eq!((loc.kind.as_deref(), loc.step), (Some("out_of_fuel"), 3));

    let empty_p = prog(1, Vec::new());
    let mk = |id: &str| StepTrace {
        body_id: 7,
        identity: id.into(),
        steps_executed: 0,
        fuel_limit: 10,
        outcome: Outcome::Fault(FaultDetail::undefined("entry ub")),
        events: Vec::new(),
        final_state: None,
    };
    assert_eq!(
        trace_location(&empty_p, &mk("missing_entry")).unwrap().body_identity.as_deref(),
        Some("missing_entry")
    );
    assert_eq!(trace_location(&empty_p, &mk("")).unwrap().body_identity, None);
}

#[test]
fn raw_ptr_zst_boundary_candidates_and_slice_tuple_shift_edges() {
    let (cfg, pr) = (cfg2(), ProbeConfig { max_cases: 24, fuel: 128, seed: 11 });
    let zmut = p2(1, vec![Ty::Unit, ptr_ty(MU, Ty::Unit)], vec![ret_bb()], "zm");
    assert_eq!(probe_body(&zmut, 0, &pr, &cfg).cases_run, 5);
    let znev = p2(1, vec![Ty::Unit, ptr_ty(MU, Ty::Never)], vec![ret_bb()], "zn");
    assert_eq!(probe_body(&znev, 0, &pr, &cfg).cases_run, 4);

    let cst7 = Operand::Constant { ty: U8_TY, lit: ConstLit::Scalar { bits: 7 } };
    let wr = Statement::Assign {
        local: 1,
        projection: vec![ProjectionElem::Deref],
        value: use_op(cst7),
    };
    let wr_p = p2(1, vec![Ty::Unit, ptr_ty(MU, U8_TY)], vec![bb(vec![wr], Terminator::Ret)], "wm");
    let wr_rep = probe_body(&wr_p, 0, &pr, &cfg);
    assert_eq!((wr_rep.cases_run, wr_rep.undefined_count), (7, 5));
    let out = &wr_rep.first_undefined.as_ref().unwrap().trace.outcome;
    assert!(matches!(out, Outcome::Fault(d) if d.kind == FaultKind::Undefined));

    let sref = slice_u8_ty();
    let tup = Ty::Tuple {
        fields: vec![Ty::Ref { mutability: SH, pointee: Box::new(U8_TY) }, sref.clone()],
    };
    let f1 = vec![ProjectionElem::Field { field_idx: 1, ty: sref.clone() }];
    let ex = assign(2, use_op(Operand::Copy { local: 1, projection: f1 }));
    let sl = core_call(CoreCallOp::SliceLen, vec![move_l(2)], 1);
    let tp = p2(1, vec![USIZE_TY, tup, sref], vec![bb(vec![ex], sl), ret_bb()], "tup");
    let tr = probe_body(&tp, 0, &ProbeConfig { max_cases: 16, fuel: 128, seed: 5 }, &cfg);
    assert_eq!((tr.unsupported_count, tr.undefined_count), (0, 0));
    assert!(tr.returned_count >= 10, "expected valid tuple SlicePtr shifts: {tr:?}");
}

#[test]
fn random_sampling_rng_enum_ranges_slice_bytes_option_and_counts_edges() {
    let cfg = cfg2();
    // 1. Boundary-vs-random `(rng & 1) == 0` branch on `u32`.
    let u32_tgs = vec![(65536, 1), (65535, 1), (1u128 << 31, 1), ((1u128 << 31) - 1, 1)];
    let u32_p =
        p2(1, vec![Ty::Unit, U32_TY], vec![sw(1, u32_tgs, 2), abort_bb(2), ret_bb()], "u32b");
    let ab_counts: Vec<usize> = (1..=4u64)
        .map(|seed| {
            probe_body(&u32_p, 0, &ProbeConfig { max_cases: 18, fuel: 64, seed }, &cfg)
                .aborted_count
        })
        .collect();
    assert_eq!(ab_counts, vec![2, 2, 4, 3]);

    // 2. Admitted 3-variant enum random path; 3. `&u8` RNG non-empty pool.
    let ety = EnumTy {
        id: 7,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
        discriminants: vec![0, 1, 2],
    };
    let ep = p2(1, vec![Ty::Unit, Ty::Enum(ety)], vec![ret_bb()], "enum3");
    assert_eq!(
        probe_body(&ep, 0, &ProbeConfig { max_cases: 3, fuel: 64, seed: 1 }, &cfg).cases_run,
        3
    );
    let ru8 = Ty::Ref { mutability: SH, pointee: Box::new(U8_TY) };
    let rp = p2(1, vec![Ty::Unit, ru8], vec![ret_bb()], "ref_u8");
    assert_eq!(
        probe_body(&rp, 0, &ProbeConfig { max_cases: 4, fuel: 64, seed: 1 }, &cfg).cases_run,
        4
    );

    // 4. `RangeTo<usize>` and `RangeFrom<usize>` `% 72` sampling.
    let sref = slice_u8_ty();
    let mk_rp = |to: bool| {
        let (rt, op) = if to {
            (Ty::RangeTo { elem: Box::new(USIZE_TY) }, CoreCallOp::SliceGetUncheckedRangeTo)
        } else {
            (Ty::RangeFrom { elem: Box::new(USIZE_TY) }, CoreCallOp::SliceGetUncheckedRangeFrom)
        };
        let t = core_call(op, vec![copy_l(1), move_l(2)], 1);
        p2(2, vec![sref.clone(), sref.clone(), rt], vec![bb(Vec::new(), t), ret_bb()], "ri")
    };
    let pr48 = ProbeConfig { max_cases: 48, fuel: 64, seed: 42 };
    let rtr = probe_body(&mk_rp(true), 0, &pr48, &cfg);
    let rfr = probe_body(&mk_rp(false), 0, &pr48, &cfg);
    assert_eq!((rtr.returned_count, rfr.returned_count), (20, 20));

    // 5. Stratified slice patterns (`0x00`, `0xff`, random bytes).
    let rd = |off: u64, dst: u32| {
        let proj = vec![
            ProjectionElem::Deref,
            ProjectionElem::ConstantIndex { offset: off, min_length: 2, from_end: false },
        ];
        assign(dst, use_op(Operand::Copy { local: 1, projection: proj }))
    };
    let b0 = bb(
        vec![rd(0, 2), rd(1, 3)],
        Terminator::SwitchInt {
            operand: copy_l(2),
            targets: vec![(0, 1), (255, 2), (17, 4), (18, 4), (19, 4)],
            otherwise: 3,
        },
    );
    let bbs = vec![
        b0,
        sw(3, vec![(0, 4)], 3),
        sw(3, vec![(255, 5)], 3),
        ret_bb(),
        abort_bb(3),
        bb(Vec::new(), Terminator::Unreachable),
    ];
    let sp = p2(1, vec![Ty::Unit, sref, U8_TY, U8_TY], bbs, "sp");
    let sr = probe_body(&sp, 0, &ProbeConfig { max_cases: 96, fuel: 128, seed: 7 }, &cfg);
    assert_eq!(sr.unsupported_count, 0);
    assert_eq!((sr.aborted_count, sr.undefined_count, sr.returned_count), (24, 14, 58));

    // 6. `(u8, Option<u8>)` Option None sampling (`& 3 == 0`).
    let uw = core_call(CoreCallOp::OptionUnwrap { inner: U8_TY }, vec![move_l(2)], 1);
    let op = p2(
        2,
        vec![U8_TY, U8_TY, Ty::Option { elem: Box::new(U8_TY) }],
        vec![bb(Vec::new(), uw), ret_bb()],
        "ou",
    );
    let or = probe_body(&op, 0, &ProbeConfig { max_cases: 64, fuel: 64, seed: 9 }, &cfg);
    assert!(or.aborted_count >= 6, "unexpected Option::None count: {or:?}");

    // 7. Model-only unreplayed UB count (`MoveDeinitLocalRead`).
    let mv = vec![assign(2, use_op(move_l(1))), assign(0, use_op(copy_l(1)))];
    let mv_p = p2(1, vec![U8_TY, U8_TY, U8_TY], vec![bb(mv, Terminator::Ret)], "mv");
    let mr = probe_body(&mv_p, 0, &ProbeConfig { max_cases: 4, fuel: 32, seed: 1 }, &cfg);
    assert_eq!(mr.model_only_unreplayed_ub_count, 4);
}

#[test]
fn eval_address_of_rvalue_v2_and_zst_enum_constant_edges() {
    let arr_ty = Ty::Array { elem: Box::new(U16_TY), len: 2 };
    let proj = vec![
        ProjectionElem::Deref,
        ProjectionElem::ConstantIndex { offset: 0, min_length: 1, from_end: false },
    ];
    let rv = Rvalue::AddressOf { mutability: SH, place: Place { local: 1, projection: proj } };
    let ab = body(
        1,
        vec![ptr_ty(SH, U16_TY), ptr_ty(SH, arr_ty)],
        vec![bb(vec![assign(0, rv)], Terminator::Ret)],
        "addr",
    );
    let mem = |align_log2, len, live| CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 1,
            align_log2,
            mutability: MU,
            bytes: vec![AllocByte::Init { byte: 0, prov: None }; len],
            live,
        }],
    };
    match step_with_slot(mem(1, 6, true), ptr_v(Some(1), 0), ab.clone(), "ok_addr") {
        StepOutcome::Done(TerminalOut::Returned { ret, .. }) => assert_eq!(ret, ptr_v(Some(1), 0)),
        other => panic!("expected ok AddressOf return, got {other:?}"),
    }
    let ub_check =
        |m, off, ub, needle, lbl| match step_with_slot(m, ptr_v(Some(1), off), ab.clone(), lbl) {
            StepOutcome::Fault(d) => {
                assert_eq!(d.ub_class, Some(ub));
                assert!(d.reason.contains(needle), "expected `{needle}` in `{}`", d.reason);
            }
            other => panic!("expected {ub:?} for `{lbl}`, got {other:?}"),
        };
    let mis = "misaligned base pointer in AddressOf";
    let oob = "AddressOf base pointer out of allocation bounds";
    let dang = "AddressOf through dangling pointer";
    ub_check(mem(1, 6, true), 1, UbClass::MisalignedMemoryAccess, mis, "misaligned");
    ub_check(mem(0, 6, true), 1, UbClass::SymbolicAllocAlignment, mis, "sym_align");
    ub_check(mem(1, 2, true), 0, UbClass::OutOfBoundsMemoryAccess, oob, "oob");
    ub_check(mem(1, 6, false), 0, UbClass::DanglingOrUnknownAllocAccess, dang, "dangling");

    // Zero-sized 1-variant enum ConstLit::ZeroSized evaluation (`memory.rs`).
    let ze = EnumTy {
        id: 19,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::ZeroSized,
        discriminants: vec![0],
    };
    let zc =
        assign(0, use_op(Operand::Constant { ty: Ty::Enum(ze.clone()), lit: ConstLit::ZeroSized }));
    let zp = prog(
        1,
        vec![body(0, vec![Ty::Enum(ze.clone())], vec![bb(vec![zc], Terminator::Ret)], "ze")],
    );
    let tr = eval_body(&zp, 0, &[], 32);
    let exp = TerminalOut::Returned {
        ret: Val::EnumVal { ty: ze, variant: 0 },
        caller_mem: Default::default(),
    };
    assert_eq!(tr.outcome, Outcome::Returned(exp));
}
