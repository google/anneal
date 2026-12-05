// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 integration tests for fake `PtrMetadata` validation,
//! `MoveTracker` byte-span bounds, deref alignment UB and projected
//! destination edges, and overlapping-copy classification and path checks.

#![forbid(unsafe_code)]

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CallerMemory, ConstLit, EvalConfig, FaultDetail,
    FaultKind, IntTy, IntWidth, LocalSlot, MachineState, Mutability, Operand, Outcome,
    PanicStrategy, Place, Program, ProjectionElem, PtrVal, Rvalue, ScalarVal, Scope, Statement,
    StepOutcome, TargetEndian, TerminalOut, Terminator, Ty, UbClass, UnOp, Val,
    eval_body_with_caller_mem, validate_body_entry,
};

fn u_int(w: IntWidth) -> Ty {
    Ty::Int(IntTy { width: w, signed: false })
}
fn ptr_t(m: Mutability, p: Ty) -> Ty {
    Ty::RawPtr { mutability: m, pointee: Box::new(p) }
}
fn tup(fields: Vec<Ty>) -> Ty {
    Ty::Tuple { fields }
}
fn c_sc(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn c_b(b: bool) -> Operand {
    c_sc(Ty::Bool, u128::from(b))
}
fn c_u8(v: u8) -> Operand {
    c_sc(u_int(IntWidth::I8), u128::from(v))
}
fn c_u32(v: u32) -> Operand {
    c_sc(u_int(IntWidth::I32), u128::from(v))
}
fn c_usize(v: u64) -> Operand {
    c_sc(u_int(IntWidth::Isize), u128::from(v))
}
fn c_zst() -> Operand {
    Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized }
}
fn pl(local: u32, projection: Vec<ProjectionElem>) -> Place {
    Place { local, projection }
}
fn cp(local: u32, projection: Vec<ProjectionElem>) -> Operand {
    Operand::Copy { local, projection }
}
fn fld(field_idx: u32, ty: Ty) -> ProjectionElem {
    ProjectionElem::Field { field_idx, ty }
}
fn asgn(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: vec![], value }
}
fn use_op(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}
fn put(place: Place, operand: Operand) -> Statement {
    Statement::AssignPlace { place, value: use_op(operand) }
}
fn agg(fields: Vec<Operand>) -> Rvalue {
    Rvalue::AggregateTuple { fields }
}
fn add_ovf(left: Operand, right: Operand) -> Rvalue {
    Rvalue::Binary { op: BinOp::AddWithOverflow, left, right }
}
fn ptr_v(aid: Option<u64>, off: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id: aid, offset_bytes: off, width: IntWidth::Isize })
}
fn blk(statements: Vec<Statement>) -> Block {
    Block { statements, terminator: Terminator::Ret, cleanup: false }
}
fn cfg_v2() -> EvalConfig {
    EvalConfig::profile_v2(TargetEndian::Little)
}
fn mk_alloc(align_log2: u32, mutability: Mutability, bytes: Vec<AllocByte>) -> Vec<Allocation> {
    vec![Allocation { alloc_id: 1, align_log2, mutability, bytes, live: true }]
}

fn prog_v2(arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>) -> Program {
    Program {
        scope: Scope::Crate,
        bodies: vec![Body { arg_count, is_unsafe: true, local_tys, blocks, identity: "f".into() }],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: true,
        mir_profile_version: 2,
    }
}

fn eval_v2(
    arg_count: usize,
    tys: Vec<Ty>,
    stmts: Vec<Statement>,
    args: Vec<Val>,
    allocations: Vec<Allocation>,
) -> Outcome {
    let prog = prog_v2(arg_count, tys, vec![blk(stmts)]);
    eval_body_with_caller_mem(&prog, 0, &args, CallerMemory { allocations }, 64, &cfg_v2()).outcome
}

fn step_to_end(mut st: MachineState, prog: &Program, cfg: &EvalConfig) -> Outcome {
    loop {
        match st.step(prog, cfg) {
            StepOutcome::Stepped { .. } => {}
            StepOutcome::Done(out) => return Outcome::Returned(out),
            StepOutcome::Aborted { caller_mem } => return Outcome::Aborted { caller_mem },
            StepOutcome::Fault(err) => return Outcome::Fault(err),
        }
    }
}

fn run_forced(tys: Vec<Ty>, stmts: Vec<Statement>, force_locals: &[u32]) -> Outcome {
    let cfg = cfg_v2();
    let prog = prog_v2(0, tys, vec![blk(stmts)]);
    let mut st = MachineState::init(&prog, 0, &[], &cfg).expect("init");
    for &id in force_locals {
        st.force_allocation(&prog, id, &cfg).expect("force");
    }
    step_to_end(st, &prog, &cfg)
}

fn assert_fault(out: &Outcome, expected: Result<UbClass, &str>) {
    match (out, expected) {
        (Outcome::Fault(FaultDetail { kind: FaultKind::Undefined, ub_class, .. }), Ok(ub)) => {
            assert_eq!(*ub_class, Some(ub), "got {out:?}");
        }
        (Outcome::Fault(FaultDetail { kind: FaultKind::Unsupported, reason, .. }), Err(msg)) => {
            assert!(reason.contains(msg), "expected {msg:?}, got {reason:?}");
        }
        _ => panic!("expected fault {expected:?}, got {out:?}"),
    }
}

fn assert_ret_unit(out: &Outcome) {
    assert!(
        matches!(out, Outcome::Returned(TerminalOut::Returned { ret: Val::Unit, .. })),
        "got {out:?}"
    );
}

#[test]
fn fake_ptr_metadata_and_index_projection_validation() {
    let u8_t = u_int(IntWidth::I8);
    let slice_inner = Ty::Slice { elem: Box::new(u8_t.clone()) };
    let slice_ref =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(slice_inner.clone()) };
    let raw_slice = ptr_t(Mutability::Shared, slice_inner);
    let locals = vec![u8_t.clone(), slice_ref, u_int(IntWidth::Isize), raw_slice.clone()];
    let slice_arg = Val::SlicePtr {
        ptr: PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize },
        len: 2,
    };
    let allocs = mk_alloc(
        0,
        Mutability::Shared,
        vec![AllocByte::Init { byte: 7, prov: None }, AllocByte::Init { byte: 9, prov: None }],
    );
    let deref_idx = |id| cp(1, vec![ProjectionElem::Deref, ProjectionElem::Index { local: id }]);
    let stmts = vec![
        asgn(3, Rvalue::FakeAddressOf { place: pl(1, vec![ProjectionElem::Deref]) }),
        asgn(2, Rvalue::Unary { op: UnOp::PtrMetadata, operand: cp(3, vec![]) }),
        asgn(2, use_op(c_usize(1))),
        asgn(0, use_op(deref_idx(2))),
    ];
    let p_ok = prog_v2(2, locals.clone(), vec![blk(stmts.clone())]);
    assert!(validate_body_entry(&p_ok.bodies[0], &cfg_v2()).is_ok());
    let out = eval_v2(2, locals.clone(), stmts.clone(), vec![slice_arg, Val::usize_val(0)], allocs);
    assert!(
        matches!(
            out,
            Outcome::Returned(TerminalOut::Returned {
                ret: Val::Scalar(ScalarVal { bits: 9, .. }),
                ..
            })
        ),
        "got {out:?}"
    );

    // Dead-block `Index(_3)` or projected `PtrMetadata(*_3)` disqualifies `_3`.
    // Use raw-pointer `local 1` so `FakeAddressOf` validation fires directly.
    let raw_locals = vec![u8_t, raw_slice.clone(), u_int(IntWidth::Isize), raw_slice];
    let bad_meta =
        Rvalue::Unary { op: UnOp::PtrMetadata, operand: cp(3, vec![ProjectionElem::Deref]) };
    for extra in [asgn(0, use_op(deref_idx(3))), asgn(2, bad_meta)] {
        let mut dead = stmts[..2].to_vec();
        dead.push(extra);
        let bad = prog_v2(2, raw_locals.clone(), vec![blk(stmts[..2].to_vec()), blk(dead)]);
        let err = validate_body_entry(&bad.bodies[0], &cfg_v2()).unwrap_err();
        assert!(err.reason.contains("FakeAddressOf outside metadata-only temporaries"), "{err:?}");
    }
}

#[test]
fn move_tracker_clear_and_has_deinit_byte_span_bounds() {
    // Forced `OverflowPair(u32)` (`[0..4)` `u32`, `[4]` `bool`, `[5..8)` pad)
    // probes `clear_move_deinit_span` and `has_deinit_in_span` bounds.
    let u8_t = u_int(IntWidth::I8);
    let ovf_u32 = Ty::OverflowPair(IntTy { width: IntWidth::I32, signed: false });
    let ptr_u32_m = ptr_t(Mutability::Mut, u_int(IntWidth::I32));
    let ptr_u8_m = ptr_t(Mutability::Mut, u8_t.clone());
    let mv4 = || use_op(Operand::Move { local: 4, projection: vec![] });
    let deref = |id| pl(id, vec![ProjectionElem::Deref]);
    let probe = |mode: u8, byte_off: u64| {
        let mut stmts = vec![asgn(4, add_ovf(c_u32(1), c_u32(2)))];
        match mode {
            0 => stmts.extend([
                put(deref(2), c_u32(1)),
                asgn(5, mv4()),
                asgn(4, add_ovf(c_u32(3), c_u32(4))),
            ]),
            1 => stmts.extend([asgn(5, mv4()), put(deref(1), c_u32(42))]),
            _ => stmts.extend([put(deref(3), c_u8(99)), asgn(5, mv4())]),
        }
        stmts.push(asgn(0, use_op(cp(6, vec![ProjectionElem::Deref]))));
        let cfg = cfg_v2();
        let locals = vec![
            u8_t.clone(),
            ptr_u32_m.clone(),
            ptr_u32_m.clone(),
            ptr_u8_m.clone(),
            ovf_u32.clone(),
            ovf_u32.clone(),
            ptr_u8_m.clone(),
        ];
        let prog = prog_v2(0, locals, vec![blk(stmts)]);
        let mut st = MachineState::init(&prog, 0, &[], &cfg).expect("init");
        let mp = st.force_allocation(&prog, 4, &cfg).expect("force");
        let mk =
            |off| LocalSlot::Immediate { val: Some(ptr_v(Some(mp.alloc_id), mp.offset + off)) };
        for (idx, off) in [(1usize, 0u64), (2, 4), (3, 6), (6, byte_off)] {
            st.frames[0].locals[idx] = mk(off);
        }
        step_to_end(st, &prog, &cfg)
    };
    assert_fault(&probe(0, 5), Ok(UbClass::UninitMemoryRead));
    assert_fault(&probe(0, 7), Ok(UbClass::UninitMemoryRead));
    assert_fault(&probe(1, 4), Ok(UbClass::MoveDeinitLocalRead));
    assert_fault(&probe(2, 5), Ok(UbClass::UninitMemoryRead));
}

#[test]
fn deref_alignment_class_and_projected_destination_edges() {
    let ptr_u32 = ptr_t(Mutability::Mut, u_int(IntWidth::I32));
    for (align, ub) in [(0, UbClass::SymbolicAllocAlignment), (2, UbClass::MisalignedMemoryAccess)]
    {
        let out = eval_v2(
            1,
            vec![Ty::Unit, ptr_u32.clone()],
            vec![put(pl(1, vec![ProjectionElem::Deref]), c_u32(9))],
            vec![ptr_v(Some(1), 1)],
            mk_alloc(align, Mutability::Mut, vec![AllocByte::Init { byte: 0, prov: None }; 8]),
        );
        assert_fault(&out, Ok(ub));
    }
    let bad = eval_v2(
        1,
        vec![Ty::Unit, ptr_u32],
        vec![put(pl(1, vec![ProjectionElem::Deref, fld(0, u_int(IntWidth::Isize))]), c_usize(1))],
        vec![ptr_v(Some(1), 0)],
        mk_alloc(2, Mutability::Mut, vec![AllocByte::Init { byte: 0, prov: None }; 4]),
    );
    assert_fault(&bad, Err("assignment destination place has no Profile v2 static type"));
}

#[test]
fn overlapping_copy_repr_spans_and_normalized_paths() {
    let u8_t = u_int(IntWidth::I8);
    let u32_t = u_int(IntWidth::I32);
    let usize_t = u_int(IntWidth::Isize);
    let ovf_u8 = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
    let slice_inner = Ty::Slice { elem: Box::new(u8_t) };
    let slice_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(slice_inner) };

    for (ty, fields) in [
        (tup(vec![u32_t.clone(), u32_t.clone()]), vec![c_u32(1), c_u32(2)]),
        (tup(vec![u32_t.clone(), Ty::Unit]), vec![c_u32(1), c_zst()]),
        (tup(vec![u32_t.clone(), u32_t.clone(), Ty::Unit]), vec![c_u32(1), c_u32(2), c_zst()]),
    ] {
        let out = eval_v2(
            0,
            vec![Ty::Unit, ty],
            vec![asgn(1, agg(fields)), asgn(1, use_op(cp(1, vec![])))],
            vec![],
            vec![],
        );
        assert_ret_unit(&out);
    }

    let slice_unit = eval_v2(
        1,
        vec![Ty::Unit, slice_ref.clone(), tup(vec![slice_ref, Ty::Unit])],
        vec![asgn(2, agg(vec![cp(1, vec![]), c_zst()])), asgn(2, use_op(cp(2, vec![])))],
        vec![Val::SlicePtr {
            ptr: PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize },
            len: 0,
        }],
        mk_alloc(0, Mutability::Shared, vec![]),
    );
    assert_ret_unit(&slice_unit);

    let out_ovf_u8 = run_forced(
        vec![Ty::Unit, ovf_u8],
        vec![asgn(1, add_ovf(c_u8(1), c_u8(2))), asgn(1, use_op(cp(1, vec![])))],
        &[1],
    );
    assert_ret_unit(&out_ovf_u8);

    let opt_u32 = Ty::Option { elem: Box::new(u32_t.clone()) };
    let rt_ty = Ty::RangeTo { elem: Box::new(usize_t.clone()) };
    let opt_some = Rvalue::AggregateOption {
        variant_idx: 1,
        inner_ty: u32_t.clone(),
        payload: Some(Box::new(c_u32(5))),
    };
    let opt_none =
        Rvalue::AggregateOption { variant_idx: 0, inner_ty: u32_t.clone(), payload: None };
    for (wrap, mid_ty, stmts) in [
        (
            opt_u32.clone(),
            u32_t.clone(),
            vec![
                asgn(2, opt_some),
                asgn(1, agg(vec![cp(2, vec![]), c_u32(1), c_b(true)])),
                asgn(2, opt_none),
                asgn(
                    1,
                    agg(vec![
                        cp(2, vec![]),
                        cp(
                            1,
                            vec![
                                fld(0, opt_u32),
                                ProjectionElem::Downcast { variant_idx: 1 },
                                fld(0, u32_t),
                            ],
                        ),
                        c_b(false),
                    ]),
                ),
            ],
        ),
        (
            rt_ty.clone(),
            usize_t.clone(),
            vec![
                asgn(2, Rvalue::AggregateRangeTo { elem_ty: usize_t.clone(), end: c_usize(3) }),
                asgn(1, agg(vec![cp(2, vec![]), c_usize(1), c_b(true)])),
                asgn(
                    1,
                    agg(vec![
                        cp(2, vec![]),
                        cp(1, vec![fld(0, rt_ty), fld(0, usize_t)]),
                        c_b(false),
                    ]),
                ),
            ],
        ),
    ] {
        assert_fault(
            &eval_v2(
                0,
                vec![Ty::Unit, tup(vec![wrap.clone(), mid_ty, Ty::Bool]), wrap],
                stmts,
                vec![],
                vec![],
            ),
            Err("in-place Aggregate field write aliases a subsequent operand"),
        );
    }
}
