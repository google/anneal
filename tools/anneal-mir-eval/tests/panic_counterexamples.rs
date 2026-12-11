// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Regression tests for Ring-0 `.aborted` parity (`Terminator::Assert` and
//! `CoreCallOp::OptionUnwrap(None)`), chained `Deref` +
//! `Index`/`ConstantIndex`/`Field` projections, length-stratified byte-slice
//! generation, and `--find-panic` counterexample minimization & Rust `#[test]`
//! reproducer synthesis.

#![forbid(unsafe_code)]

use std::{collections::BTreeSet, fs, path::PathBuf, process::Command};

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, BinOp, Block, Body, CallerMemory, CaptureInput, ConstLit,
    CoreCallOp, EvalConfig, FaultKind, FindPanicReport, IntTy, IntWidth, Mutability, Operand,
    Outcome, PanicStrategy, Place, ProbeConfig, Program, ProjectionElem, PtrVal, Rvalue, Scope,
    Statement, TargetEndian, TerminalOut, Terminator, Ty, UbClass, UnwindAction, Val,
    eval_body_with_caller_mem, eval_body_with_config, find_panic_body, probe_body,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-mir-eval")
}

fn shared_byte_slice_ty() -> Ty {
    Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(U8_TY) }),
    }
}

fn mut_byte_slice_ty() -> Ty {
    Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(Ty::Slice { elem: Box::new(U8_TY) }) }
}

fn raw_const_byte_slice_ty() -> Ty {
    Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(U8_TY) }),
    }
}

fn copy(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn const_bool(b: bool) -> Operand {
    Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: u128::from(b) } }
}

fn const_usize(v: u64) -> Operand {
    Operand::Constant { ty: USIZE_TY, lit: ConstLit::Scalar { bits: u128::from(v) } }
}

fn slice_mem_from(alloc_id: u64, mutability: Mutability, bytes: &[u8]) -> CallerMemory {
    CallerMemory {
        allocations: vec![Allocation {
            alloc_id,
            align_log2: 0,
            mutability,
            bytes: bytes.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect(),
            live: true,
        }],
    }
}

fn abort_v2_program(body: Body, overflow_checks: bool) -> Program {
    let mut roots = BTreeSet::new();
    roots.insert(body.identity.clone());
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    }
}

/// Build a Profile v2 body implementing:
/// ```ignore
/// fn packet::parse_header(buf: &[u8]) -> u8 {
///     if buf.len() < min_guard { return 0; }
///     buf[index_pos]
/// }
/// ```
/// using `CoreCallOp::SliceLen`, `Terminator::Assert(BoundsCheck)`, and
/// chained `[Deref, Index { local }]`.
fn build_slice_index_parser_body(identity: &str, min_guard: u64, index_pos: u64) -> Body {
    let slice_ty = shared_byte_slice_ty();
    // Locals:
    // _0: u8 (return)
    // _1: &[u8] (buf)
    // _2: usize (len)
    // _3: bool (len < min_guard)
    // _4: usize (index_pos)
    // _5: bool (index_pos < len)
    Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![U8_TY, slice_ty, USIZE_TY, Ty::Bool, USIZE_TY, Ty::Bool],
        blocks: vec![
            // bb0: _2 = slice_len(_1) -> bb1
            Block {
                statements: Vec::new(),
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::SliceLen,
                    args: vec![copy(1)],
                    dst: Place::local(2),
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            // bb1: _3 = _2 < min_guard; switchInt(_3) [1 -> bb2, _ -> bb3]
            Block {
                statements: vec![assign(
                    3,
                    Rvalue::Binary { op: BinOp::Lt, left: copy(2), right: const_usize(min_guard) },
                )],
                terminator: Terminator::SwitchInt {
                    operand: copy(3),
                    targets: vec![(1, 2)],
                    otherwise: 3,
                },
                cleanup: false,
            },
            // bb2: early safe return 0u8
            Block {
                statements: vec![assign(
                    0,
                    Rvalue::Use {
                        operand: Operand::Constant { ty: U8_TY, lit: ConstLit::Scalar { bits: 0 } },
                        with_retag: false,
                    },
                )],
                terminator: Terminator::Ret,
                cleanup: false,
            },
            // bb3: _4 = index_pos; _5 = _4 < _2; assert(_5, BoundsCheck) -> bb4
            Block {
                statements: vec![
                    assign(4, Rvalue::Use { operand: const_usize(index_pos), with_retag: false }),
                    assign(5, Rvalue::Binary { op: BinOp::Lt, left: copy(4), right: copy(2) }),
                ],
                terminator: Terminator::Assert {
                    cond: copy(5),
                    expected: true,
                    msg: AssertKind::BoundsCheck,
                    target: 4,
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            // bb4: _0 = Copy((*_1)[_4]); return
            Block {
                statements: vec![assign(
                    0,
                    Rvalue::Use {
                        operand: Operand::Copy {
                            local: 1,
                            projection: vec![
                                ProjectionElem::Deref,
                                ProjectionElem::Index { local: 4 },
                            ],
                        },
                        with_retag: false,
                    },
                )],
                terminator: Terminator::Ret,
                cleanup: false,
            },
        ],
        identity: identity.into(),
    }
}

/// Build `fn math::add_checked_panic(a: u8, b: u8) -> u8 { a + b }` under
/// `-Coverflow-checks=yes` (`AddWithOverflow` + `Assert(Overflow(Add))`).
fn build_overflow_add_body(identity: &str) -> Body {
    let ovf_ty = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
    Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![U8_TY, U8_TY, U8_TY, ovf_ty],
        blocks: vec![
            Block {
                statements: vec![assign(
                    3,
                    Rvalue::Binary { op: BinOp::AddWithOverflow, left: copy(1), right: copy(2) },
                )],
                terminator: Terminator::Assert {
                    cond: Operand::Copy {
                        local: 3,
                        projection: vec![ProjectionElem::Field { field_idx: 1, ty: Ty::Bool }],
                    },
                    expected: false,
                    msg: AssertKind::Overflow { op: BinOp::Add },
                    target: 1,
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block {
                statements: vec![assign(
                    0,
                    Rvalue::Use {
                        operand: Operand::Copy {
                            local: 3,
                            projection: vec![ProjectionElem::Field { field_idx: 0, ty: U8_TY }],
                        },
                        with_retag: false,
                    },
                )],
                terminator: Terminator::Ret,
                cleanup: false,
            },
        ],
        identity: identity.into(),
    }
}

/// Build `fn math::checked_add_unwrap(a: u8, b: u8) -> u8 { a.checked_add(b).unwrap() }`.
fn build_checked_add_unwrap_body(identity: &str) -> Body {
    let opt_u8 = Ty::Option { elem: Box::new(U8_TY) };
    let u8_ity = IntTy { width: IntWidth::I8, signed: false };
    Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![U8_TY, U8_TY, U8_TY, opt_u8],
        blocks: vec![
            Block {
                statements: Vec::new(),
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::NumCheckedAdd(u8_ity),
                    args: vec![copy(1), copy(2)],
                    dst: Place::local(3),
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block {
                statements: Vec::new(),
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::OptionUnwrap { inner: U8_TY },
                    args: vec![copy(3)],
                    dst: Place::local(0),
                    target: Some(2),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
        ],
        identity: identity.into(),
    }
}

#[test]
fn assert_parity_matches_ring0_abort_and_fail_closed_matrix() {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let mk_prog = |msg: AssertKind,
                   panic: PanicStrategy,
                   has_local_panic_handler: bool,
                   overflow_checks: bool,
                   unwind: UnwindAction| Program {
        scope: Scope::Crate,
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 2,
        overflow_checks,
        panic,
        has_local_panic_handler,
        bodies: vec![Body {
            arg_count: 0,
            is_unsafe: false,
            local_tys: vec![Ty::Unit],
            blocks: vec![
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::Assert {
                        cond: const_bool(false),
                        expected: true,
                        msg,
                        target: 1,
                        unwind,
                    },
                    cleanup: false,
                },
                Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
            ],
            identity: "test::assert_matrix".into(),
        }],
    };

    // Non-optional safe panics abort under `-Cpanic=abort` with no local panic
    // handler and non-cleanup unwind, even when `overflow_checks = false`.
    let non_optional = [
        AssertKind::BoundsCheck,
        AssertKind::Overflow { op: BinOp::Div },
        AssertKind::Overflow { op: BinOp::Rem },
        AssertKind::DivByZero,
        AssertKind::RemByZero,
    ];
    for msg in non_optional {
        for unwind in [UnwindAction::Continue, UnwindAction::Unreachable, UnwindAction::Terminate] {
            let p = mk_prog(msg, PanicStrategy::Abort, false, false, unwind);
            let tr = eval_body_with_config(&p, 0, &[], 32, &cfg);
            assert!(
                matches!(tr.outcome, Outcome::Aborted { .. }),
                "{msg:?} ({unwind:?}) expected Aborted, got {:?}",
                tr.outcome
            );
        }
        // Under `-Cpanic=unwind`, `Continue` unwinds, `Terminate` aborts, and
        // `Unreachable` faults UB.
        let p_uw_cont = mk_prog(msg, PanicStrategy::Unwind, false, false, UnwindAction::Continue);
        assert!(
            matches!(
                eval_body_with_config(&p_uw_cont, 0, &[], 32, &cfg).outcome,
                Outcome::Returned(TerminalOut::Unwound { .. })
            ),
            "{msg:?} under Unwind+Continue expected Unwound"
        );
        let p_uw_term = mk_prog(msg, PanicStrategy::Unwind, false, false, UnwindAction::Terminate);
        assert!(
            matches!(
                eval_body_with_config(&p_uw_term, 0, &[], 32, &cfg).outcome,
                Outcome::Aborted { .. }
            ),
            "{msg:?} under Unwind+Terminate expected Aborted"
        );
        let p_uw_ub = mk_prog(msg, PanicStrategy::Unwind, false, false, UnwindAction::Unreachable);
        assert!(
            matches!(
                eval_body_with_config(&p_uw_ub, 0, &[], 32, &cfg).outcome,
                Outcome::Fault(ref f) if f.kind == FaultKind::Undefined
            ),
            "{msg:?} under Unwind+Unreachable expected Undefined"
        );
        // Fail closed on local panic handler or cleanup under `-Cpanic=abort`
        // (or cleanup targeting a non-cleanup block).
        for bad in [
            mk_prog(msg, PanicStrategy::Abort, true, false, UnwindAction::Continue),
            mk_prog(msg, PanicStrategy::Unwind, true, false, UnwindAction::Continue),
            mk_prog(msg, PanicStrategy::Abort, false, false, UnwindAction::Cleanup { block: 1 }),
            mk_prog(msg, PanicStrategy::Unwind, false, false, UnwindAction::Cleanup { block: 1 }),
        ] {
            let tr = eval_body_with_config(&bad, 0, &[], 32, &cfg);
            assert!(
                matches!(tr.outcome, Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported),
                "{msg:?} expected Unsupported, got {:?}",
                tr.outcome
            );
        }
    }

    // Optional overflow checks require `overflow_checks = true` in addition to
    // `-Cpanic=abort` and `has_local_panic_handler = false`.
    let optional_overflow = [
        AssertKind::Overflow { op: BinOp::Add },
        AssertKind::Overflow { op: BinOp::Sub },
        AssertKind::Overflow { op: BinOp::Mul },
        AssertKind::Overflow { op: BinOp::Shl },
        AssertKind::Overflow { op: BinOp::Shr },
        AssertKind::OverflowNeg,
    ];
    for msg in optional_overflow {
        let p_yes = mk_prog(msg, PanicStrategy::Abort, false, true, UnwindAction::Continue);
        assert!(
            matches!(
                eval_body_with_config(&p_yes, 0, &[], 32, &cfg).outcome,
                Outcome::Aborted { .. }
            ),
            "{msg:?} with overflow_checks=true should abort"
        );
        let p_no = mk_prog(msg, PanicStrategy::Abort, false, false, UnwindAction::Continue);
        assert!(
            matches!(
                eval_body_with_config(&p_no, 0, &[], 32, &cfg).outcome,
                Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported
            ),
            "{msg:?} with overflow_checks=false must stay Unsupported"
        );
    }

    // Pointer-dereference asserts are defined nounwind panics (not UB) and
    // fail closed as `Unsupported` even under `-Cpanic=abort` +
    // `overflow_checks = true`.
    for msg in [AssertKind::NullPtrDeref, AssertKind::MisalignedPtrDeref] {
        let p = mk_prog(msg, PanicStrategy::Abort, false, true, UnwindAction::Continue);
        assert!(
            matches!(
                eval_body_with_config(&p, 0, &[], 32, &cfg).outcome,
                Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported
            ),
            "{msg:?} must fail closed as Unsupported"
        );
    }

    // Unsupported assert kinds fail closed.
    for msg in [AssertKind::Overflow { op: BinOp::BitAnd }, AssertKind::Unsupported] {
        let p = mk_prog(msg, PanicStrategy::Abort, false, true, UnwindAction::Continue);
        assert!(matches!(
            eval_body_with_config(&p, 0, &[], 32, &cfg).outcome,
            Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported
        ));
    }
}

#[test]
fn option_unwrap_and_checked_arith_abort_parity() {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let prog = abort_v2_program(
        build_checked_add_unwrap_body("rust-path-v1::math::checked_add_unwrap"),
        false,
    );

    // Positive non-panicking control.
    let ok = eval_body_with_config(&prog, 0, &[Val::u8(10), Val::u8(20)], 64, &cfg);
    assert!(matches!(
        ok.outcome,
        Outcome::Returned(TerminalOut::Returned { ret, .. }) if ret == Val::u8(30)
    ));

    // Overflowing checked_add -> None -> OptionUnwrap(None) -> Aborted.
    let ab = eval_body_with_config(&prog, 0, &[Val::u8(200), Val::u8(100)], 64, &cfg);
    assert!(matches!(ab.outcome, Outcome::Aborted { .. }), "got {:?}", ab.outcome);

    // Local panic handler stays fail-closed Unsupported; unwind strategy
    // with `UnwindAction::Continue` terminates as `TerminalOut::Unwound`.
    let mut local_ph = prog.clone();
    local_ph.has_local_panic_handler = true;
    assert!(matches!(
        eval_body_with_config(&local_ph, 0, &[Val::u8(200), Val::u8(100)], 64, &cfg).outcome,
        Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported
    ));
    let mut unwind_prog = prog.clone();
    unwind_prog.panic = PanicStrategy::Unwind;
    assert!(matches!(
        eval_body_with_config(&unwind_prog, 0, &[Val::u8(200), Val::u8(100)], 64, &cfg).outcome,
        Outcome::Returned(TerminalOut::Unwound { .. })
    ));

    // Dead destination local on panicking OptionUnwrap(None) faults UB before
    // aborting, matching `Step/CallsTermV2.lean#evalTerminatorV2`.
    let mut dead_dst_prog = abort_v2_program(
        Body {
            arg_count: 1,
            is_unsafe: false,
            local_tys: vec![U8_TY, Ty::Option { elem: Box::new(U8_TY) }, U8_TY],
            blocks: vec![
                Block {
                    statements: vec![Statement::StorageDead { local: 2 }],
                    terminator: Terminator::CoreCall {
                        op: CoreCallOp::OptionUnwrap { inner: U8_TY },
                        args: vec![copy(1)],
                        dst: Place::local(2),
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
            ],
            identity: "test::dead_dst_unwrap".into(),
        },
        false,
    );
    dead_dst_prog.has_local_panic_handler = false;
    match eval_body_with_config(&dead_dst_prog, 0, &[Val::OptionVal(None)], 32, &cfg).outcome {
        Outcome::Fault(f) => {
            assert_eq!(f.kind, FaultKind::Undefined);
            assert_eq!(f.ub_class, Some(UbClass::DeadLocalAccess));
        }
        other => panic!("expected Undefined(DeadLocalAccess), got {other:?}"),
    }

    // `find_panic_body` discovers and minimizes an overflowing input.
    let fp = find_panic_body(&prog, 0, &ProbeConfig::default(), &cfg);
    assert!(fp.report.aborted_count > 0);
    let pcex = fp.panic_counterexample.expect("expected panic counterexample");
    assert_eq!(pcex.counterexample.args.len(), 2);
    if let [Val::Scalar(a), Val::Scalar(b)] = pcex.counterexample.args.as_slice() {
        assert!(
            (a.truncated_bits() as u8).checked_add(b.truncated_bits() as u8).is_none(),
            "minimized witness must still overflow: ({a:?}, {b:?})"
        );
    } else {
        panic!("expected two scalar args");
    }
    assert!(pcex.reproducer_rust.contains("#[test]"));
    assert!(
        pcex.reproducer_rust.contains(
            "#[should_panic(expected = \"called `Option::unwrap()` on a `None` value\")]"
        ),
        "unexpected reproducer:\n{}",
        pcex.reproducer_rust
    );
    assert!(pcex.reproducer_rust.contains("math::checked_add_unwrap(arg0, arg1)"));
}

#[test]
fn chained_deref_index_constant_index_and_field_projections() {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);

    // 1. Read `(*buf)[i]` and `(*buf)[const_idx]` (both forward and from_end).
    let read_slice_body = Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![U8_TY, shared_byte_slice_ty(), USIZE_TY],
        blocks: vec![Block {
            statements: vec![assign(
                0,
                Rvalue::Use {
                    operand: Operand::Copy {
                        local: 1,
                        projection: vec![ProjectionElem::Deref, ProjectionElem::Index { local: 2 }],
                    },
                    with_retag: false,
                },
            )],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::deref_index_read".into(),
    };
    let prog_read = abort_v2_program(read_slice_body, false);
    let data: Vec<u8> = (10u8..34u8).collect();
    let slice_arg = Val::SlicePtr {
        ptr: PtrVal { alloc_id: Some(2), offset_bytes: 0, width: IntWidth::Isize },
        len: data.len() as u64,
    };
    let tr = eval_body_with_caller_mem(
        &prog_read,
        0,
        &[slice_arg.clone(), Val::usize_val(20)],
        slice_mem_from(2, Mutability::Shared, &data),
        64,
        &cfg,
    );
    assert!(matches!(
        tr.outcome,
        Outcome::Returned(TerminalOut::Returned { ret, .. }) if ret == Val::u8(30)
    ));
    // Out-of-bounds `(*buf)[i]` without an Assert guard faults `Undefined`.
    let oob = eval_body_with_caller_mem(
        &prog_read,
        0,
        &[slice_arg.clone(), Val::usize_val(24)],
        slice_mem_from(2, Mutability::Shared, &data),
        64,
        &cfg,
    );
    assert!(matches!(
        oob.outcome,
        Outcome::Fault(ref f)
            if f.kind == FaultKind::Undefined
                && f.ub_class == Some(UbClass::OutOfBoundsMemoryAccess)
    ));

    // `ConstantIndex` from_end=true (`buf[len - 1]`).
    let const_end_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![U8_TY, shared_byte_slice_ty()],
        blocks: vec![Block {
            statements: vec![assign(
                0,
                Rvalue::Use {
                    operand: Operand::Copy {
                        local: 1,
                        projection: vec![
                            ProjectionElem::Deref,
                            ProjectionElem::ConstantIndex {
                                offset: 1,
                                min_length: 20,
                                from_end: true,
                            },
                        ],
                    },
                    with_retag: false,
                },
            )],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::deref_const_from_end".into(),
    };
    let prog_ce = abort_v2_program(const_end_body, false);
    let tr_ce = eval_body_with_caller_mem(
        &prog_ce,
        0,
        std::slice::from_ref(&slice_arg),
        slice_mem_from(2, Mutability::Shared, &data),
        64,
        &cfg,
    );
    assert!(matches!(
        tr_ce.outcome,
        Outcome::Returned(TerminalOut::Returned { ret, .. }) if ret == Val::u8(33)
    ));

    // 2. Write `(*buf)[i] = 0xAA` through `&mut [u8]` updates caller memory.
    let write_slice_body = Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, mut_byte_slice_ty(), USIZE_TY],
        blocks: vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 1,
                    projection: vec![ProjectionElem::Deref, ProjectionElem::Index { local: 2 }],
                    value: Rvalue::Use {
                        operand: Operand::Constant {
                            ty: U8_TY,
                            lit: ConstLit::Scalar { bits: 0xAA },
                        },
                        with_retag: false,
                    },
                },
                assign(
                    0,
                    Rvalue::Use {
                        operand: Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized },
                        with_retag: false,
                    },
                ),
            ],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::deref_index_write".into(),
    };
    let prog_write = abort_v2_program(write_slice_body, false);
    let tr_w = eval_body_with_caller_mem(
        &prog_write,
        0,
        &[slice_arg.clone(), Val::usize_val(21)],
        slice_mem_from(2, Mutability::Mut, &data),
        64,
        &cfg,
    );
    match tr_w.outcome {
        Outcome::Returned(TerminalOut::Returned { caller_mem, .. }) => {
            assert_eq!(
                caller_mem.allocations[0].bytes[21],
                AllocByte::Init { byte: 0xAA, prov: None }
            );
        }
        other => panic!("expected Returned with mutated caller_mem, got {other:?}"),
    }

    // Store through shared `&[u8]` `[Deref, Index]` faults `Undefined`.
    let bad_shared_write = Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, shared_byte_slice_ty(), USIZE_TY],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 1,
                projection: vec![ProjectionElem::Deref, ProjectionElem::Index { local: 2 }],
                value: Rvalue::Use {
                    operand: Operand::Constant { ty: U8_TY, lit: ConstLit::Scalar { bits: 1 } },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::shared_slice_write".into(),
    };
    let tr_sw = eval_body_with_caller_mem(
        &abort_v2_program(bad_shared_write, false),
        0,
        &[slice_arg.clone(), Val::usize_val(0)],
        slice_mem_from(2, Mutability::Shared, &data),
        64,
        &cfg,
    );
    assert!(matches!(tr_sw.outcome, Outcome::Fault(ref f) if f.kind == FaultKind::Undefined));

    // `Move` through `[Deref, Index]` fails closed as `Unsupported`.
    let bad_move_slice = Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![U8_TY, shared_byte_slice_ty(), USIZE_TY],
        blocks: vec![Block {
            statements: vec![assign(
                0,
                Rvalue::Use {
                    operand: Operand::Move {
                        local: 1,
                        projection: vec![ProjectionElem::Deref, ProjectionElem::Index { local: 2 }],
                    },
                    with_retag: false,
                },
            )],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::move_deref_index".into(),
    };
    let tr_mv = eval_body_with_caller_mem(
        &abort_v2_program(bad_move_slice, false),
        0,
        &[slice_arg.clone(), Val::usize_val(0)],
        slice_mem_from(2, Mutability::Shared, &data),
        64,
        &cfg,
    );
    assert!(matches!(tr_mv.outcome, Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported));

    // 3. Reborrow `&(*buf)[i]` and `&raw const (*buf)[i]`.
    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let reborrow_body = Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![ref_u8, shared_byte_slice_ty(), USIZE_TY],
        blocks: vec![Block {
            statements: vec![assign(
                0,
                Rvalue::Ref {
                    mutability: Mutability::Shared,
                    place: Place {
                        local: 1,
                        projection: vec![ProjectionElem::Deref, ProjectionElem::Index { local: 2 }],
                    },
                },
            )],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::ref_deref_index".into(),
    };
    let prog_ref = abort_v2_program(reborrow_body, false);
    let tr_ref = eval_body_with_caller_mem(
        &prog_ref,
        0,
        &[slice_arg.clone(), Val::usize_val(19)],
        slice_mem_from(2, Mutability::Shared, &data),
        64,
        &cfg,
    );
    assert!(matches!(
        tr_ref.outcome,
        Outcome::Returned(TerminalOut::Returned {
            ret: Val::Ptr(PtrVal { alloc_id: Some(2), offset_bytes: 19, .. }),
            ..
        })
    ));

    let raw_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let addr_of_body = Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![raw_u8, raw_const_byte_slice_ty(), USIZE_TY],
        blocks: vec![Block {
            statements: vec![assign(
                0,
                Rvalue::AddressOf {
                    mutability: Mutability::Shared,
                    place: Place {
                        local: 1,
                        projection: vec![ProjectionElem::Deref, ProjectionElem::Index { local: 2 }],
                    },
                },
            )],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::addr_of_deref_index".into(),
    };
    let prog_raw = abort_v2_program(addr_of_body, false);
    let tr_raw = eval_body_with_caller_mem(
        &prog_raw,
        0,
        &[slice_arg, Val::usize_val(5)],
        slice_mem_from(2, Mutability::Shared, &data),
        64,
        &cfg,
    );
    assert!(matches!(
        tr_raw.outcome,
        Outcome::Returned(TerminalOut::Returned {
            ret: Val::Ptr(PtrVal { alloc_id: Some(2), offset_bytes: 5, .. }),
            ..
        })
    ));

    // 4. `&RangeTo<usize>` local fails closed at static admission
    //    (`Unsupported`), matching Lean `isSupportedV2LocalTy` /
    //    `BodyStaticAdmittedV2`.
    let range_to_ty = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let ref_range_to = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(range_to_ty) };
    let deref_field_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![USIZE_TY, ref_range_to],
        blocks: vec![Block {
            statements: vec![assign(
                0,
                Rvalue::Use {
                    operand: Operand::Copy {
                        local: 1,
                        projection: vec![
                            ProjectionElem::Deref,
                            ProjectionElem::Field { field_idx: 0, ty: USIZE_TY },
                        ],
                    },
                    with_retag: false,
                },
            )],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "test::deref_field_range".into(),
    };
    let prog_field = abort_v2_program(deref_field_body, false);
    let encoded_end: Vec<AllocByte> =
        42u64.to_le_bytes().into_iter().map(|byte| AllocByte::Init { byte, prov: None }).collect();
    let range_mem = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 2,
            align_log2: 3,
            mutability: Mutability::Shared,
            bytes: encoded_end,
            live: true,
        }],
    };
    let range_ptr = Val::Ptr(PtrVal { alloc_id: Some(2), offset_bytes: 0, width: IntWidth::Isize });
    let tr_field = eval_body_with_caller_mem(&prog_field, 0, &[range_ptr], range_mem, 64, &cfg);
    assert_eq!(tr_field.steps_executed, 0);
    assert!(matches!(
        tr_field.outcome,
        Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported
    ));
}

#[test]
fn stratified_slice_finds_and_minimizes_ge_20_byte_bounds_panic() {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);

    // Buggy parser: guards `len < 20` then indexes `buf[20]` -> panics ONLY
    // when `len == 20` (never reachable by short 0..=8 random slices!).
    let buggy = abort_v2_program(
        build_slice_index_parser_body("rust-path-v1::packet::parse_ipv4_hdr", 20, 20),
        false,
    );
    let fp = find_panic_body(&buggy, 0, &ProbeConfig::default(), &cfg);
    assert!(fp.report.aborted_count >= 1, "expected >= 1 abort, got {:?}", fp.report);
    assert_eq!(fp.report.undefined_count, 0);
    assert_eq!(fp.report.unsupported_count, 0);
    let pcex = fp.panic_counterexample.expect("expected panic counterexample for len == 20");
    match pcex.counterexample.args.as_slice() {
        [Val::SlicePtr { len, .. }] => assert_eq!(*len, 20),
        other => panic!("expected single SlicePtr(len=20), got {other:?}"),
    }
    // Minimized byte slice should collapse to all-zero bytes `[0x00u8; 20]`.
    assert!(
        pcex.reproducer_rust.contains("let arg0: &[u8] = &[0x00u8; 20];"),
        "unexpected reproducer:\n{}",
        pcex.reproducer_rust
    );
    assert!(pcex.reproducer_rust.contains("packet::parse_ipv4_hdr(arg0)"));

    // Positive non-panicking control: guard `len < 21` before `buf[20]`.
    let safe = abort_v2_program(
        build_slice_index_parser_body("rust-path-v1::packet::safe_parse_ipv4_hdr", 21, 20),
        false,
    );
    let safe_fp = find_panic_body(&safe, 0, &ProbeConfig::default(), &cfg);
    assert_eq!(safe_fp.report.aborted_count, 0);
    assert_eq!(safe_fp.report.undefined_count, 0);
    assert_eq!(safe_fp.report.unsupported_count, 0);
    assert!(safe_fp.panic_counterexample.is_none());

    // Confirm stratified slice generator also reaches `>= 65`-byte slices:
    // guard `len < 65`, then unconditionally fail a `BoundsCheck` assert so
    // `aborted_count >= 1` directly proves `len >= 65` inputs were generated!
    let large_guard_panics = abort_v2_program(
        build_slice_index_parser_body("rust-path-v1::packet::parse_large_hdr", 65, 1024),
        false,
    );
    let large_fp = find_panic_body(
        &large_guard_panics,
        0,
        &ProbeConfig { max_cases: 256, ..ProbeConfig::default() },
        &cfg,
    );
    assert_eq!(large_fp.report.undefined_count, 0);
    assert_eq!(large_fp.report.unsupported_count, 0);
    assert!(large_fp.report.aborted_count >= 1, "expected >= 65-byte slice abort");
    let large_pcex = large_fp.panic_counterexample.expect("expected >= 65-byte panic witness");
    match large_pcex.counterexample.args.as_slice() {
        [Val::SlicePtr { len, .. }] => assert_eq!(*len, 65),
        other => panic!("expected minimized SlicePtr(len=65), got {other:?}"),
    }

    // Confirm protocol boundary lengths `40` and `60` hit deterministically.
    for boundary in [40u64, 60] {
        let p = abort_v2_program(
            build_slice_index_parser_body("rust-path-v1::packet::hdr_boundary", boundary, boundary),
            false,
        );
        let rep = probe_body(&p, 0, &ProbeConfig { max_cases: 64, ..ProbeConfig::default() }, &cfg);
        assert!(rep.aborted_count >= 1, "expected protocol boundary len={boundary} to abort");
    }
}

#[test]
fn cli_find_panic_overflow_and_real_captured_fixtures() {
    struct TempDir(PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    let dir = TempDir(
        std::env::temp_dir().join(format!("anneal-mir-eval-find-panic-{}", std::process::id())),
    );
    fs::create_dir_all(&dir.0).unwrap();

    // 1. Overflow Assert + positive control in one program JSON.
    let prog = Program {
        scope: Scope::Crate,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: false,
        mir_profile_version: 2,
        bodies: vec![
            build_overflow_add_body("rust-path-v1::math::add_u8"),
            build_slice_index_parser_body("rust-path-v1::packet::safe_hdr", 21, 20),
        ],
    };
    let prog_path = dir.0.join("overflow_and_safe.json");
    fs::write(&prog_path, serde_json::to_string_pretty(&prog).unwrap()).unwrap();
    let p = prog_path.to_str().unwrap();

    // `anneal-mir-eval --find-panic <json> --body math::add_u8 --panic abort --overflow-checks`
    // exits 4 and prints a standalone Rust `#[test]` reproducer.
    let out = Command::new(bin_path())
        .args([
            "--find-panic",
            p,
            "--body",
            "math::add_u8",
            "--panic",
            "abort",
            "--overflow-checks",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(4), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("PANIC_COUNTEREXAMPLE (minimized)"), "{stdout}");
    assert!(stdout.contains("default unwinding"), "{stdout}");
    assert!(stdout.contains("-Coverflow-checks=yes"), "{stdout}");
    assert!(stdout.contains("#[test]"), "{stdout}");
    assert!(
        stdout.contains("#[should_panic(expected = \"attempt to add with overflow\")]"),
        "{stdout}"
    );
    assert!(stdout.contains("math::add_u8(arg0, arg1)"), "{stdout}");

    // JSON mode deserializes cleanly into `Vec<FindPanicReport>`.
    let out_json = Command::new(bin_path())
        .args([
            "probe",
            p,
            "--body",
            "math::add_u8",
            "--find-panic",
            "--panic",
            "abort",
            "--overflow-checks",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(out_json.status.code(), Some(4));
    let reports: Vec<FindPanicReport> = serde_json::from_slice(&out_json.stdout).unwrap();
    assert_eq!(reports.len(), 1);
    assert!(reports[0].panic_counterexample.is_some());

    // Positive non-panicking control exits 0 with `panic_counterexample: None`.
    let out_safe = Command::new(bin_path())
        .args([
            "probe",
            p,
            "--body",
            "packet::safe_hdr",
            "--find-panic",
            "--panic",
            "abort",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(out_safe.status.success(), "stderr={}", String::from_utf8_lossy(&out_safe.stderr));
    let safe_reports: Vec<FindPanicReport> = serde_json::from_slice(&out_safe.stdout).unwrap();
    assert_eq!(safe_reports.len(), 1);
    assert!(safe_reports[0].panic_counterexample.is_none());
    assert_eq!(safe_reports[0].report.aborted_count, 0);

    // `eval --panic abort --overflow-checks` exits 4 on overflowing u8 add,
    // and invalid `--panic` value exits 1.
    let eval_ab = Command::new(bin_path())
        .args([
            "eval",
            p,
            "--body",
            "math::add_u8",
            "--arg",
            "200",
            "--arg",
            "100",
            "--panic",
            "abort",
            "--overflow-checks",
        ])
        .output()
        .unwrap();
    assert_eq!(
        eval_ab.status.code(),
        Some(4),
        "stdout={}",
        String::from_utf8_lossy(&eval_ab.stdout)
    );
    assert!(String::from_utf8_lossy(&eval_ab.stdout).contains("ABORTED"));

    let bad_panic = Command::new(bin_path())
        .args(["eval", p, "--body", "math::add_u8", "--panic", "bogus"])
        .output()
        .unwrap();
    assert_eq!(bad_panic.status.code(), Some(1));

    // 2. Real rustc-captured `schema_v5_golden.json` `slice_byte` (`s[0]`):
    //    `--find-panic --panic abort` discovers the empty-slice panic and emits
    //    a Rust reproducer on real captured MIR!
    let golden = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/schema_v5_golden.json");
    let golden_out = Command::new(bin_path())
        .args(["--find-panic", golden, "--body", "slice_byte", "--panic", "abort"])
        .output()
        .unwrap();
    assert_eq!(
        golden_out.status.code(),
        Some(4),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&golden_out.stdout),
        String::from_utf8_lossy(&golden_out.stderr)
    );
    let golden_stdout = String::from_utf8_lossy(&golden_out.stdout);
    assert!(golden_stdout.contains("let arg0: &[u8] = &[];"), "{golden_stdout}");
    assert!(golden_stdout.contains("slice_byte(arg0)"), "{golden_stdout}");

    // 3. Real `zerocopy` captured fixture
    //    (`zerocopy_06_byte_slice_into_byte_slice_capture.json`) and
    //    `option_checked_split_capture.json`: both stay panic-free across
    //    length-stratified byte slices (`0..=64+` bytes).
    let zc_06 = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/zerocopy_06_byte_slice_into_byte_slice_capture.json"
    );
    let zc_out = Command::new(bin_path())
        .args(["--find-panic", zc_06, "--all", "--cases", "64"])
        .output()
        .unwrap();
    assert!(
        zc_out.status.success(),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&zc_out.stdout),
        String::from_utf8_lossy(&zc_out.stderr)
    );

    let opt_split =
        concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/option_checked_split_capture.json");
    let raw_split = fs::read_to_string(opt_split).unwrap();
    let mut split_prog = CaptureInput::from_json_str(&raw_split).unwrap().into_program();
    split_prog.panic = PanicStrategy::Abort;
    let split_fp = find_panic_body(
        &split_prog,
        0,
        &ProbeConfig { max_cases: 64, ..ProbeConfig::default() },
        &EvalConfig::profile_v2(TargetEndian::Little),
    );
    assert_eq!(split_fp.report.aborted_count, 0);
    assert_eq!(split_fp.report.undefined_count, 0);
    assert_eq!(split_fp.report.unsupported_count, 0);
    assert!(split_fp.panic_counterexample.is_none());

    // 4. `CoreCallOp::PanicAbort` (nounwind-capable) reproducer avoids
    //    `#[should_panic]` and directs verification to a child harness.
    let str_ty = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };
    let panic_abort_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, str_ty, Ty::Never],
        blocks: vec![Block {
            statements: Vec::new(),
            terminator: Terminator::CoreCall {
                op: CoreCallOp::PanicAbort,
                args: vec![copy(1)],
                dst: Place::local(2),
                target: None,
                unwind: UnwindAction::Terminate,
            },
            cleanup: false,
        }],
        identity: "rust-path-v1::demo::abort_nounwind".into(),
    };
    let pa_prog = abort_v2_program(panic_abort_body, false);
    let pa_fp = find_panic_body(
        &pa_prog,
        0,
        &ProbeConfig { max_cases: 16, ..ProbeConfig::default() },
        &EvalConfig::profile_v2(TargetEndian::Little),
    );
    let pa_cex = pa_fp.panic_counterexample.expect("expected PanicAbort witness");
    assert!(
        !pa_cex.reproducer_rust.contains("#[should_panic]"),
        "PanicAbort must not emit #[should_panic]:\n{}",
        pa_cex.reproducer_rust
    );
    assert!(
        pa_cex.reproducer_rust.contains("child harness"),
        "expected child-harness guidance:\n{}",
        pa_cex.reproducer_rust
    );

    // 5. Unrenderable enum argument must NEVER emit `todo!()` or
    //    `#[should_panic]` (which would pass vacuously before calling target).
    let enum_ty = anneal_mir_eval::EnumTy {
        id: 7,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: anneal_mir_eval::EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: false,
        }),
        discriminants: vec![0, 1],
    };
    let enum_panic_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, Ty::Enum(enum_ty)],
        blocks: vec![
            Block {
                statements: Vec::new(),
                terminator: Terminator::Assert {
                    cond: const_bool(false),
                    expected: true,
                    msg: AssertKind::BoundsCheck,
                    target: 1,
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
        ],
        identity: "rust-path-v1::demo::enum_bounds".into(),
    };
    let ep_prog = abort_v2_program(enum_panic_body, false);
    let ep_fp = find_panic_body(
        &ep_prog,
        0,
        &ProbeConfig { max_cases: 8, ..ProbeConfig::default() },
        &EvalConfig::profile_v2(TargetEndian::Little),
    );
    let ep_cex = ep_fp.panic_counterexample.expect("expected enum abort witness");
    assert!(
        !ep_cex.reproducer_rust.contains("todo!()"),
        "unrenderable arg must not emit todo!():\n{}",
        ep_cex.reproducer_rust
    );
    assert!(
        !ep_cex.reproducer_rust.contains("#[should_panic"),
        "unrenderable arg must not emit #[should_panic]:\n{}",
        ep_cex.reproducer_rust
    );
    assert!(
        ep_cex.reproducer_rust.contains("#[ignore = \"unrenderable argument\"]"),
        "expected #[ignore = \"unrenderable argument\"]:\n{}",
        ep_cex.reproducer_rust
    );

    // 6. Real trait-impl identity carrying named lifetimes (e.g. from
    //    `zerocopy` captures) is marked non-standalone rather than emitted as a
    //    broken `#[should_panic]` test.
    let trait_impl_prog = abort_v2_program(
        build_slice_index_parser_body(
            "rust-path-v1::<&'a [u8] as byte_slice::IntoByteSlice<'a>>::into_byte_slice",
            20,
            20,
        ),
        false,
    );
    let ti_fp = find_panic_body(
        &trait_impl_prog,
        0,
        &ProbeConfig { max_cases: 32, ..ProbeConfig::default() },
        &EvalConfig::profile_v2(TargetEndian::Little),
    );
    let ti_cex = ti_fp.panic_counterexample.expect("expected trait-impl abort witness");
    assert!(
        !ti_cex.reproducer_rust.contains("#[should_panic"),
        "lifetime-bearing trait-impl path must not emit #[should_panic]:\n{}",
        ti_cex.reproducer_rust
    );
    assert!(
        ti_cex.reproducer_rust.contains(
            "#[ignore = \"non-standalone call path; adjust target path before running\"]"
        ),
        "expected non-standalone call path ignore attribute:\n{}",
        ti_cex.reproducer_rust
    );
}
