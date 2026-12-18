// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit and edge-case tests for `anneal_mir_eval::{ir, panic_repro, value,
//! counterexample}` covering `Program` pointer-width defaults, `Block.cleanup`
//! serde behavior, Profile v1 tuple `val_ty`/`check_val`, slice prefix-offset
//! shrinking, multi-allocation probing, integer/slice boundary generation,
//! and raw-pointer random sampling past `cartesian_budget`.

#![forbid(unsafe_code)]

use std::{collections::BTreeSet, slice};

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, BinOp, Block, Body, CallerMemory, ConstLit, EvalConfig,
    IntTy, IntWidth, Mutability, Operand, Outcome, PanicStrategy, ProbeConfig, Program,
    ProjectionElem, PtrVal, Rvalue, Scope, Statement, TargetEndian, Terminator, Ty, UnOp,
    UnwindAction, Val, check_val, eval_body_with_caller_mem, minimize_panic_counterexample,
    probe_body, val_ty,
};

const U8_INT: IntTy = IntTy { width: IntWidth::I8, signed: false };
const I8_INT: IntTy = IntTy { width: IntWidth::I8, signed: true };
const U16_INT: IntTy = IntTy { width: IntWidth::I16, signed: false };
const U32_INT: IntTy = IntTy { width: IntWidth::I32, signed: false };
const I128_INT: IntTy = IntTy { width: IntWidth::I128, signed: true };
const U8_TY: Ty = Ty::Int(U8_INT);
const U16_TY: Ty = Ty::Int(U16_INT);
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

fn copy_loc(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn const_sc(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn bin_op(op: BinOp, left: Operand, right: Operand) -> Rvalue {
    Rvalue::Binary { op, left, right }
}
fn blk(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}
fn abort_blk(unwind: UnwindAction) -> Block {
    blk(
        vec![],
        Terminator::Assert {
            cond: const_sc(Ty::Bool, 0),
            expected: true,
            msg: AssertKind::BoundsCheck,
            target: 0,
            unwind,
        },
    )
}
fn prog_of(panic: PanicStrategy, body: Body) -> Program {
    let mut roots = BTreeSet::new();
    roots.insert("entry".into());
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 2,
        overflow_checks: false,
        panic,
        has_local_panic_handler: false,
    }
}
fn int_match_abort_body(ity: IntTy, targets: &[u128]) -> Body {
    let ty = Ty::Int(ity);
    let abort_idx = (targets.len() + 1) as u32;
    let mut blocks = Vec::new();
    for (i, &t) in targets.iter().enumerate() {
        let next = (i + 1) as u32;
        blocks.push(blk(
            vec![assign(2, bin_op(BinOp::Eq, copy_loc(1), const_sc(ty.clone(), t)))],
            Terminator::SwitchInt {
                operand: copy_loc(2),
                targets: vec![(1, abort_idx)],
                otherwise: next,
            },
        ));
    }
    blocks.push(blk(vec![], Terminator::Ret));
    blocks.push(abort_blk(UnwindAction::Unreachable));
    Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, ty, Ty::Bool],
        blocks,
        identity: "entry".into(),
    }
}
fn slice_len_range_abort_body(elem: Ty, min_len: u64, max_len: u64) -> Body {
    let sl_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(elem) }),
    };
    let b0 = blk(
        vec![
            assign(2, Rvalue::Unary { op: UnOp::PtrMetadata, operand: copy_loc(1) }),
            assign(3, bin_op(BinOp::Ge, copy_loc(2), const_sc(USIZE_TY, u128::from(min_len)))),
        ],
        Terminator::SwitchInt { operand: copy_loc(3), targets: vec![(1, 1)], otherwise: 2 },
    );
    let b1 = blk(
        vec![assign(3, bin_op(BinOp::Le, copy_loc(2), const_sc(USIZE_TY, u128::from(max_len))))],
        Terminator::SwitchInt { operand: copy_loc(3), targets: vec![(1, 3)], otherwise: 2 },
    );
    Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, sl_ty, USIZE_TY, Ty::Bool],
        blocks: vec![b0, b1, blk(vec![], Terminator::Ret), abort_blk(UnwindAction::Unreachable)],
        identity: "entry".into(),
    }
}
fn slice_bytes_eq_abort_body(offset: u64, b0_exp: u8, b1_exp: u8) -> Body {
    let sl_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(U8_TY) }),
    };
    let min_l = offset + 2;
    let elem_op = |idx| Operand::Copy {
        local: 1,
        projection: vec![
            ProjectionElem::Deref,
            ProjectionElem::ConstantIndex { offset: idx, min_length: min_l, from_end: false },
        ],
    };
    let bb0 = blk(
        vec![
            assign(2, Rvalue::Unary { op: UnOp::PtrMetadata, operand: copy_loc(1) }),
            assign(3, bin_op(BinOp::Ge, copy_loc(2), const_sc(USIZE_TY, u128::from(min_l)))),
        ],
        Terminator::SwitchInt { operand: copy_loc(3), targets: vec![(1, 1)], otherwise: 3 },
    );
    let bb1 = blk(
        vec![
            assign(4, Rvalue::Use { operand: elem_op(offset), with_retag: false }),
            assign(3, bin_op(BinOp::Eq, copy_loc(4), const_sc(U8_TY, u128::from(b0_exp)))),
        ],
        Terminator::SwitchInt { operand: copy_loc(3), targets: vec![(1, 2)], otherwise: 3 },
    );
    let bb2 = blk(
        vec![
            assign(4, Rvalue::Use { operand: elem_op(offset + 1), with_retag: false }),
            assign(3, bin_op(BinOp::Eq, copy_loc(4), const_sc(U8_TY, u128::from(b1_exp)))),
        ],
        Terminator::SwitchInt { operand: copy_loc(3), targets: vec![(1, 4)], otherwise: 3 },
    );
    Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, sl_ty, USIZE_TY, Ty::Bool, U8_TY],
        blocks: vec![
            bb0,
            bb1,
            bb2,
            blk(vec![], Terminator::Ret),
            abort_blk(UnwindAction::Unreachable),
        ],
        identity: "entry".into(),
    }
}

#[test]
fn ir_program_defaults_block_cleanup_json_and_v1_tuple_check_val() {
    let prog_json = r#"{"scope":{"kind":"selected_unit","roots":["entry"]},"bodies":[]}"#;
    let prog: Program = serde_json::from_str(prog_json).expect("minimal Program parses");
    assert_eq!(prog.pointer_width_bits, 64);

    let custom_json = [
        r#"{"scope":{"kind":"selected_unit","roots":["entry"]},"#,
        r#""bodies":[],"pointer_width_bits":32}"#,
    ]
    .join("");
    let custom_prog: Program = serde_json::from_str(&custom_json).expect("custom width parses");
    assert_eq!(custom_prog.pointer_width_bits, 32);

    let clean_blk = blk(vec![], Terminator::Ret);
    let clean_json = serde_json::to_string(&clean_blk).expect("serialize clean block");
    assert!(!clean_json.contains("cleanup"), "cleanup=false omitted, got {clean_json}");

    let unwind_blk = Block { cleanup: true, ..clean_blk };
    let unwind_json = serde_json::to_string(&unwind_blk).expect("serialize cleanup block");
    assert!(unwind_json.contains("\"cleanup\":true"), "cleanup=true emitted, got {unwind_json}");

    // Profile v1 tuple predicates reject 0- and 1-tuples without panicking.
    let empty_tup = Val::Tuple(vec![]);
    let one_tup = Val::Tuple(vec![Val::u8(1)]);
    assert_eq!(val_ty(&empty_tup), None);
    assert_eq!(val_ty(&one_tup), None);
    assert!(!check_val(&empty_tup, &Ty::Tuple { fields: vec![] }, false));
    assert!(!check_val(&one_tup, &Ty::Tuple { fields: vec![U8_TY] }, false));

    let pair_val = Val::Tuple(vec![Val::u8(1), Val::Bool(false)]);
    assert!(check_val(&pair_val, &Ty::OverflowPair(U8_INT), false));
}

#[test]
fn shrink_slice_with_prefix_offset_preserves_normalized_offset() {
    let sl_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(U8_TY) }),
    };
    let elem0 = Operand::Copy {
        local: 1,
        projection: vec![
            ProjectionElem::Deref,
            ProjectionElem::ConstantIndex { offset: 0, min_length: 1, from_end: false },
        ],
    };
    let bb0 = blk(
        vec![
            assign(2, Rvalue::Use { operand: elem0, with_retag: false }),
            assign(3, bin_op(BinOp::Eq, copy_loc(2), const_sc(U8_TY, 99))),
        ],
        Terminator::SwitchInt { operand: copy_loc(3), targets: vec![(1, 2)], otherwise: 1 },
    );
    let body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, sl_ty, U8_TY, Ty::Bool],
        blocks: vec![bb0, blk(vec![], Terminator::Ret), abort_blk(UnwindAction::Unreachable)],
        identity: "entry".into(),
    };
    let prog = prog_of(PanicStrategy::Abort, body);
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let init_slice = Val::SlicePtr {
        ptr: PtrVal { alloc_id: Some(1), offset_bytes: 2, width: IntWidth::Isize },
        len: 2,
    };
    let init_mem = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 1,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes: [0u8, 0, 99, 100]
                .into_iter()
                .map(|byte| AllocByte::Init { byte, prov: None })
                .collect(),
            live: true,
        }],
    };
    let trace = eval_body_with_caller_mem(
        &prog,
        0,
        slice::from_ref(&init_slice),
        init_mem.clone(),
        64,
        &cfg,
    );
    assert!(matches!(trace.outcome, Outcome::Aborted { .. }));

    let (min_args, min_mem, min_trace) =
        minimize_panic_counterexample(&prog, 0, vec![init_slice], init_mem, trace, 64, &cfg);
    assert!(matches!(min_trace.outcome, Outcome::Aborted { .. }));
    assert_eq!(
        min_args,
        vec![Val::SlicePtr {
            ptr: PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize },
            len: 1,
        }],
        "shrinker must normalize offset_bytes=0 and binary-search len=1"
    );
    assert_eq!(min_mem.allocations[0].bytes, vec![AllocByte::Init { byte: 99, prov: None }]);
}

#[test]
fn probe_multi_ptr_alloc_ids_int_boundaries_and_raw_ptr_budget() {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let ro_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let two_ref_body = Body {
        arg_count: 2,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, ro_u8.clone(), ro_u8],
        blocks: vec![abort_blk(UnwindAction::Unreachable)],
        identity: "entry".into(),
    };
    let two_prog = prog_of(PanicStrategy::Abort, two_ref_body);
    let two_cfg = ProbeConfig { max_cases: 2, fuel: 32, seed: 1 };
    let two_rep = probe_body(&two_prog, 0, &two_cfg, &cfg);
    let first = two_rep.first_aborted.expect("first_aborted present");
    let got_ids: Vec<Option<u64>> = first
        .args
        .iter()
        .map(|v| match v {
            Val::Ptr(p) => p.alloc_id,
            other => panic!("expected Ptr, got {other:?}"),
        })
        .collect();
    assert_eq!(got_ids, vec![Some(2), Some(3)], "distinct alloc IDs across parameters");
    let mem_ids: Vec<u64> = first.caller_mem.allocations.iter().map(|a| a.alloc_id).collect();
    assert_eq!(mem_ids, vec![2, 3]);

    let probe32 = ProbeConfig { max_cases: 32, fuel: 64, seed: 1 };
    let i8_prog = prog_of(PanicStrategy::Abort, int_match_abort_body(I8_INT, &[0x80, 0x7f, 0xf8]));
    assert_eq!(probe_body(&i8_prog, 0, &probe32, &cfg).aborted_count, 3, "i8 MIN/MAX/-8");

    let u16_targets = [15, 16, 255, 256, 32767, 32768];
    let u16_prog = prog_of(PanicStrategy::Abort, int_match_abort_body(U16_INT, &u16_targets));
    assert_eq!(probe_body(&u16_prog, 0, &probe32, &cfg).aborted_count, 6, "u16 shift/half masks");

    let i128_prog = prog_of(PanicStrategy::Abort, int_match_abort_body(I128_INT, &[1u128 << 127]));
    assert_eq!(probe_body(&i128_prog, 0, &probe32, &cfg).aborted_count, 1, "i128 MIN");

    // Probe u8 with max_cases=6 (cartesian_budget=4): hits 4th boundary value
    // (7) and runs 6 distinct cases.
    let probe6 = ProbeConfig { max_cases: 6, fuel: 64, seed: 1 };
    let u8_b4 = prog_of(PanicStrategy::Abort, int_match_abort_body(U8_INT, &[7]));
    assert_eq!(probe_body(&u8_b4, 0, &probe6, &cfg).aborted_count, 1, "4th cartesian candidate");
    let u8_non_boundary = prog_of(PanicStrategy::Abort, int_match_abort_body(U8_INT, &[137]));
    let u8_rand_rep = probe_body(&u8_non_boundary, 0, &probe6, &cfg);
    assert_eq!(u8_rand_rep.cases_run, 6);
    assert_eq!(u8_rand_rep.aborted_count, 0);

    // `*const u32` has 7 boundary candidates; max_cases=6 forces random
    // sampling past cartesian_budget=4.
    let raw_u32 =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(Ty::Int(U32_INT)) };
    let raw_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, raw_u32],
        blocks: vec![blk(vec![], Terminator::Ret)],
        identity: "entry".into(),
    };
    let raw_rep = probe_body(&prog_of(PanicStrategy::Abort, raw_body), 0, &probe6, &cfg);
    assert_eq!(raw_rep.cases_run, 6);
    assert_eq!(raw_rep.returned_count, 6);
}

#[test]
fn probe_slice_bytes_formula_stratified_lengths_and_random_patterns() {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let probe16 = ProbeConfig { max_cases: 16, fuel: 128, seed: 7 };
    // Boundary slice bytes follow `((i * 37 + 0x11) & 0xff)`: index 1=54, 2=91.
    let formula_prog = prog_of(PanicStrategy::Abort, slice_bytes_eq_abort_body(1, 54, 91));
    assert!(probe_body(&formula_prog, 0, &probe16, &cfg).aborted_count >= 1);

    let probe120 = ProbeConfig { max_cases: 120, fuel: 128, seed: 7 };
    for (min_l, max_l, label) in [
        (5u64, 18u64, "byte slice short bucket"),
        (25, 39, "byte slice mid bucket"),
        (65, 128, "byte slice long bucket"),
    ] {
        let p = prog_of(PanicStrategy::Abort, slice_len_range_abort_body(U8_TY, min_l, max_l));
        assert!(probe_body(&p, 0, &probe120, &cfg).aborted_count >= 1, "missing {label}");
    }
    for (b0, b1, label) in [(0x00u8, 0x00u8, "all-zero random"), (0xff, 0xff, "all-0xff random")] {
        let p = prog_of(PanicStrategy::Abort, slice_bytes_eq_abort_body(0, b0, b1));
        assert!(probe_body(&p, 0, &probe120, &cfg).aborted_count >= 1, "missing {label}");
    }

    let probe64 = ProbeConfig { max_cases: 64, fuel: 128, seed: 7 };
    for (min_l, max_l, label) in [(5u64, 8u64, "u16 short bucket"), (9, 32, "u16 long bucket")] {
        let p = prog_of(PanicStrategy::Abort, slice_len_range_abort_body(U16_TY, min_l, max_l));
        assert!(probe_body(&p, 0, &probe64, &cfg).aborted_count >= 1, "missing {label}");
    }
}
