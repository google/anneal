// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `ScheduleError` formatting, scalar `TraceCapture` /
//! `FromScheduleBytes`, `ShadowProvenanceTable`, and curated corpus builders.

#![forbid(unsafe_code)]

use std::{cmp::Ordering, collections::BTreeMap};

use anneal_itree_diff::{
    corpus::curated_corpus,
    spec::{LeanProgramSpec, TraceTestCase},
    trace_observer::{FromScheduleBytes, ScheduleError, ShadowProvenanceTable, TraceCapture},
};

#[test]
fn schedule_error_display_and_scalar_trace_capture_edges() {
    let size_err =
        ScheduleError::PayloadSizeMismatch { context: "u32".to_string(), expected: 4, actual: 2 };
    assert_eq!(
        format!("{size_err}"),
        "schedule payload size mismatch for `u32`: expected 4 bytes, got 2"
    );
    let bit_err = ScheduleError::InvalidBitPattern {
        context: "bool".to_string(),
        reason: "expected 0 or 1".to_string(),
    };
    assert_eq!(
        format!("{bit_err}"),
        "invalid bit pattern in schedule payload for `bool`: expected 0 or 1"
    );
    let rem_err = ScheduleError::UnconsumedActions { remaining: 3 };
    assert_eq!(
        format!("{rem_err}"),
        "3 scheduled environment action(s) remained unconsumed at termination"
    );

    // Unit capture representation and strict empty-slice decoding.
    assert_eq!(().trace_repr(), "()");
    assert_eq!(<() as FromScheduleBytes>::from_schedule_bytes(&[]), Ok(()));
    assert_eq!(
        <() as FromScheduleBytes>::from_schedule_bytes(&[1]),
        Err(ScheduleError::PayloadSizeMismatch {
            context: "()".to_string(),
            expected: 0,
            actual: 1,
        })
    );

    // Boolean capture bytes, representation, and decoding controls.
    let mut bool_buf = [None; 1];
    true.write_captured_bytes(&mut bool_buf);
    assert_eq!(bool_buf, [Some(1)]);
    false.write_captured_bytes(&mut bool_buf);
    assert_eq!(bool_buf, [Some(0)]);
    assert_eq!(true.trace_repr(), "true");
    assert_eq!(false.trace_repr(), "false");
    assert_eq!(bool::from_schedule_bytes(&[1]), Ok(true));
    assert_eq!(bool::from_schedule_bytes(&[0]), Ok(false));
    assert!(matches!(
        bool::from_schedule_bytes(&[2]),
        Err(ScheduleError::InvalidBitPattern { ref context, .. }) if context == "bool"
    ));
    assert_eq!(
        bool::from_schedule_bytes(&[0, 0]),
        Err(ScheduleError::PayloadSizeMismatch {
            context: "bool".to_string(),
            expected: 1,
            actual: 2,
        })
    );

    // Character LE byte encoding, representation, and surrogate rejection.
    let mut char_buf = [None; 4];
    'Z'.write_captured_bytes(&mut char_buf);
    assert_eq!(char_buf, [Some(0x5a), Some(0), Some(0), Some(0)]);
    assert_eq!('Z'.trace_repr(), "char(90)");
    assert_eq!(char::from_schedule_bytes(&[0x5a, 0, 0, 0]), Ok('Z'));
    assert!(matches!(
        char::from_schedule_bytes(&[0x00, 0xd8, 0, 0]),
        Err(ScheduleError::InvalidBitPattern { ref context, .. }) if context == "char"
    ));
    assert_eq!(
        char::from_schedule_bytes(&[0; 3]),
        Err(ScheduleError::PayloadSizeMismatch {
            context: "char".to_string(),
            expected: 4,
            actual: 3,
        })
    );

    // Ordering signed discriminant byte (-1, 0, 1) and representation.
    let mut ord_buf = [None; 1];
    Ordering::Less.write_captured_bytes(&mut ord_buf);
    assert_eq!(ord_buf, [Some(0xff)]);
    Ordering::Equal.write_captured_bytes(&mut ord_buf);
    assert_eq!(ord_buf, [Some(0x00)]);
    Ordering::Greater.write_captured_bytes(&mut ord_buf);
    assert_eq!(ord_buf, [Some(0x01)]);
    assert_eq!(Ordering::Less.trace_repr(), "Less");
    assert_eq!(Ordering::Equal.trace_repr(), "Equal");
    assert_eq!(Ordering::Greater.trace_repr(), "Greater");
    assert_eq!(Ordering::from_schedule_bytes(&[0xff]), Ok(Ordering::Less));
    assert_eq!(Ordering::from_schedule_bytes(&[0x00]), Ok(Ordering::Equal));
    assert_eq!(Ordering::from_schedule_bytes(&[0x01]), Ok(Ordering::Greater));
    assert!(matches!(
        Ordering::from_schedule_bytes(&[0x02]),
        Err(ScheduleError::InvalidBitPattern { ref context, .. }) if context == "Ordering"
    ));
    assert_eq!(
        Ordering::from_schedule_bytes(&[0, 0]),
        Err(ScheduleError::PayloadSizeMismatch {
            context: "Ordering".to_string(),
            expected: 1,
            actual: 2,
        })
    );
}

#[test]
fn shadow_provenance_table_allocation_and_bounds_edges() {
    let mut table = ShadowProvenanceTable::new();
    assert!(table.entries().is_empty());

    let id1 = table.register_allocation("buf_a", 0x1000, 4, true);
    let id2 = table.register_allocation("buf_b", 0x2000, 8, false);
    assert_eq!(id1, 1);
    assert_eq!(id2, 2);
    assert_eq!(table.entries().len(), 2);
    assert_eq!(table.entries()[0].tag, "buf_a");
    assert_eq!(table.entries()[1].alloc_id, 2);

    // One-past-the-end requires both lower and upper bounds.
    let end_res = table.resolve_addr(0x1004, true).expect("one-past-end allowed");
    assert_eq!(end_res.alloc_id, 1);
    assert_eq!(end_res.offset, 4);
    assert!(table.resolve_addr(0x1004, false).is_none());
    assert!(table.resolve_addr(0x0fff, true).is_none());
    assert!(table.resolve_addr(0x1005, true).is_none());

    // Zero-sized allocation resolves strictly at its base address.
    let id_zst = table.register_allocation("zst", 0x3000, 0, false);
    assert_eq!(id_zst, 3);
    let zst_res = table.resolve_addr(0x3000, false).expect("zst base matches");
    assert_eq!(zst_res.alloc_id, 3);
    assert_eq!(zst_res.offset, 0);
    assert!(table.resolve_addr(0x3001, false).is_none());
    assert!(table.resolve_addr(0x2fff, false).is_none());

    // Pointer byte decoding resolves valid LE bytes and rejects short/masked.
    let ptr_bytes: Vec<Option<u8>> = 0x1002usize.to_le_bytes().into_iter().map(Some).collect();
    let ptr_res = table.decode_pointer_bytes(&ptr_bytes, false).expect("valid pointer bytes");
    assert_eq!(ptr_res.alloc_id, 1);
    assert_eq!(ptr_res.offset, 2);
    let mut masked_ptr = ptr_bytes;
    masked_ptr[0] = None;
    assert!(table.decode_pointer_bytes(&masked_ptr, false).is_none());
    assert!(table.decode_pointer_bytes(&[Some(0x02), Some(0x10)], false).is_none());
    assert!(!table.unregister_allocation(999));

    // Scoped guard exposes its assigned alloc_id (> 1) and cleans up on drop.
    let scoped_val: u64 = 42;
    let scoped_addr = core::ptr::from_ref(&scoped_val).addr();
    {
        let guard = table.register_scoped_ref("scoped_u64", &scoped_val, false);
        assert_eq!(guard.alloc_id(), 4);
        assert_eq!(guard.table().entries().len(), 4);
        let hit = guard.table().resolve_addr(scoped_addr, false).expect("scoped live");
        assert_eq!(hit.alloc_id, 4);
    }
    assert_eq!(table.entries().len(), 3);
    assert!(table.resolve_addr(scoped_addr, false).is_none());
    assert!(table.unregister_allocation(id_zst));
    assert!(!table.unregister_allocation(id_zst));
}

fn by_id(cases: &[TraceTestCase]) -> BTreeMap<&str, &TraceTestCase> {
    cases.iter().map(|c| (c.id.as_str(), c)).collect()
}

fn caller_body(case: &TraceTestCase) -> &str {
    match &case.lean_program_spec {
        LeanProgramSpec::MultiCallWithCapturedCallees { caller_lean_body, .. } => caller_lean_body,
        other => panic!("expected MultiCallWithCapturedCallees for {}, got {other:?}", case.id),
    }
}

fn synthetic_expr(case: &TraceTestCase) -> &str {
    match &case.lean_program_spec {
        LeanProgramSpec::SyntheticMirAst { program_lean_expr, .. } => program_lean_expr,
        other => panic!("expected SyntheticMirAst for {}, got {other:?}", case.id),
    }
}

#[test]
fn curated_corpus_builders_lean_bodies_and_synthetic_programs() {
    let corpus = curated_corpus();
    let map = by_id(&corpus);

    let once = caller_body(map["cat4_call_once_and_postprocess"]);
    assert!(once.contains("terminator := .call 1") && once.contains(".binaryOp .add"));

    let twice = caller_body(map["cat4_call_twice_sequential"]);
    assert!(twice.contains("(some 2) .continue_") && twice.contains("argumentCount := 2"));

    let arms = caller_body(map["cat4_call_in_branch_arms"]);
    assert!(arms.contains(".binaryOp .bitAnd") && arms.contains("terminator := .call 2"));

    let loop3 = caller_body(map["cat4_call_in_bounded_loop_3x"]);
    assert!(loop3.contains("(some 2) .continue_") && loop3.contains("(some 3) .continue_"));

    let oracle = caller_body(map["cat4_scheduled_invalid_bool_return_ub"]);
    assert!(oracle.contains(".bool") && oracle.contains("(BitVec.ofNat 128 0, 3)"));

    let unwind = synthetic_expr(map["cat4_callee_panic_unwind_cleanup"]);
    assert!(unwind.contains("(.cleanup 2)") && unwind.contains("callee_panic_unwind_cleanup"));

    let pipe = caller_body(map["cat5_pipeline_two_helpers"]);
    assert!(pipe.contains("(BitVec.ofNat 128 12)") && pipe.contains("terminator := .call 2"));

    let diamond = caller_body(map["cat5_diamond_helper_dag"]);
    assert!(diamond.contains("(BitVec.ofNat 128 5)") && diamond.contains("(BitVec.ofNat 128 9)"));

    let cond = caller_body(map["cat5_conditional_helper_dispatch"]);
    assert!(cond.contains("argumentCount := 3") && cond.contains("(some 3) .continue_"));

    let stateful = caller_body(map["cat5_stateful_counter_pair"]);
    assert!(stateful.contains(".binaryOp .add") && stateful.contains("(BitVec.ofNat 128 1)"));

    let rec = caller_body(map["cat5_recursive_depth_2_unroll"]);
    assert!(rec.contains(".binaryOp .sub") && rec.contains("(some 5) .continue_"));

    let unreach = synthetic_expr(map["cat6_mir_unreachable_ub"]);
    assert!(unreach.contains("terminator := .unreachable") && unreach.contains("unreachable_ub"));

    let shl = synthetic_expr(map["cat6_shift_overflow_ub"]);
    assert!(shl.contains(".binaryOp .shlUnchecked") && shl.contains("shift_overflow_ub"));
}
