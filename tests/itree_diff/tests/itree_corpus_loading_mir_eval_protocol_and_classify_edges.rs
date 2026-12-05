// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-itree-diff` corpus loading,
//! `anneal-mir-eval` JSON protocol parsing, and spine classification edges.

#![forbid(unsafe_code)]

use std::{fs, path::Path};

use anneal_itree_diff::{
    fuzzer::{FuzzArithOp, FuzzProgram, FuzzStep},
    load_fuzz_programs_from_dir, load_fuzz_seeds_from_dir,
    mir_eval_adapter::{parse_mir_eval_output, parse_mir_eval_output_with_expected_args},
    outcome::{
        AuthorityRunResult, IntKind, OrderingVal, SpineCompareMode, TerminalOutcome, TraceVal,
        compare_spines, compute_boundary_mem_digest,
    },
    spec::ReturnShape,
    trace_observer::{ObservableEvent, ObservableSpine},
};

fn returned_json(ret_json: &str) -> String {
    format!(r#"{{"outcome":{{"kind":"returned","value":{{"kind":"returned","ret":{ret_json}}}}}}}"#)
}

fn parse_eval(json: &str) -> AuthorityRunResult {
    parse_mir_eval_output(Some(0), json, "", 1)
}

fn parse_eval_shape(
    exit_code: Option<i32>,
    json: &str,
    ret_shape: Option<&ReturnShape>,
    expected_entry_slots: Option<usize>,
) -> AuthorityRunResult {
    parse_mir_eval_output_with_expected_args(
        exit_code,
        json,
        "",
        0,
        1,
        ret_shape,
        expected_entry_slots,
    )
}

fn sample_fuzz_program(seed: u64, index: usize) -> FuzzProgram {
    FuzzProgram {
        seed,
        index,
        input_x: 11,
        input_y: 5,
        steps: vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 3 }],
        applied_mutators: Vec::new(),
    }
}

#[test]
fn corpus_loading_accepts_curdir_parentdir_and_root_dir() {
    // Leading `.` component (`CurDir`) must be accepted.
    let cur_dir = if Path::new("./src").is_dir() {
        Path::new("./src")
    } else if Path::new("./tests/itree_diff/src").is_dir() {
        Path::new("./tests/itree_diff/src")
    } else {
        panic!("expected crate src directory under current working directory");
    };
    let cur_loaded = load_fuzz_programs_from_dir(cur_dir).expect("CurDir corpus dir should load");
    assert!(cur_loaded.is_empty());

    // `ParentDir` (`..`) pushes `".."` and lstat-checks each prefix cleanly.
    let tmp = tempfile::tempdir().expect("tempdir");
    let sub = tmp.path().join("nested");
    fs::create_dir(&sub).expect("create nested dir");
    let seed = sample_fuzz_program(42, 7);
    let seed_json = serde_json::to_string(&seed).expect("serialize FuzzProgram");
    fs::write(tmp.path().join("seed.json"), seed_json).expect("write seed");

    let parent_path = sub.join("..");
    let progs =
        load_fuzz_programs_from_dir(&parent_path).expect("ParentDir corpus dir should load");
    assert_eq!(progs, vec![seed]);
    let cases =
        load_fuzz_seeds_from_dir(&parent_path).expect("ParentDir seed lowering should succeed");
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0].id, "fuzz_s42_i007");

    // Root path `/` has no non-prefix components; root validation must succeed,
    // while later directory-listing or seed-entry checks on host `/` may fail.
    if let Err(err) = load_fuzz_programs_from_dir(Path::new("/")) {
        let post_validation_err = err.starts_with("list corpus dir ")
            || err.starts_with("iterate corpus dir ")
            || err.starts_with("duplicate corpus FuzzProgram ")
            || err.contains("seed ");
        assert!(
            post_validation_err
                && !err.starts_with("corpus dir")
                && !err.starts_with("read corpus dir"),
            "root directory validation failed unexpectedly: {err}",
        );
    }
}

#[test]
fn mir_eval_protocol_rejects_unknown_scalar_width_and_ordering() {
    let bad_scalar =
        returned_json(r#"{"kind":"scalar","value":{"width":"w24","signed":false,"bits":"1"}}"#);
    let scalar_res = parse_eval(&bad_scalar);
    assert!(
        scalar_res.tool_error.as_deref().is_some_and(|e| e.contains("unknown scalar width/signed")),
        "expected unknown scalar width/signed error, got {scalar_res:?}",
    );
    assert!(matches!(scalar_res.outcome, TerminalOutcome::CaptureRefused { .. }));

    let bad_ord = returned_json(r#"{"kind":"ordering","value":"Bogus"}"#);
    let ord_res = parse_eval(&bad_ord);
    assert!(
        ord_res
            .tool_error
            .as_deref()
            .is_some_and(|e| e.contains("unknown Ordering variant") && e.contains("Bogus")),
        "expected unknown Ordering variant error, got {ord_res:?}",
    );

    let good_ord = returned_json(r#"{"kind":"ordering","value":"Less"}"#);
    let ok_ord = parse_eval(&good_ord);
    assert_eq!(ok_ord.tool_error, None);
    assert!(matches!(
        ok_ord.outcome,
        TerminalOutcome::Returned { ret: TraceVal::Ordering { value: OrderingVal::Less }, .. }
    ));
}

#[test]
fn mir_eval_protocol_pointer_conversions_and_refusals() {
    let non_null = returned_json(r#"{"kind":"ptr","value":{"alloc_id":3,"offset_bytes":0}}"#);
    let non_null_res = parse_eval_shape(Some(0), &non_null, Some(&ReturnShape::OpaquePtr), None);
    assert_eq!(non_null_res.tool_error, None);
    assert!(matches!(
        non_null_res.outcome,
        TerminalOutcome::Returned { ret: TraceVal::Scalar { kind: IntKind::Usize, bits: 1 }, .. }
    ));

    let too_large_offset = (isize::MAX as u64) + 1;
    let oob_ptr = returned_json(&format!(
        r#"{{"kind":"ptr","value":{{"alloc_id":3,"offset_bytes":{too_large_offset}}}}}"#,
    ));
    let oob_res = parse_eval_shape(Some(0), &oob_ptr, Some(&ReturnShape::OpaquePtr), None);
    assert_eq!(oob_res.tool_error, None);
    assert!(matches!(
        oob_res.outcome,
        TerminalOutcome::CaptureRefused { ref reason }
            if reason == "unsupported return value shape in anneal-mir-eval output"
    ));

    let null_nonzero =
        returned_json(r#"{"kind":"ptr","value":{"alloc_id":null,"offset_bytes":8}}"#);
    let null_nonzero_res =
        parse_eval_shape(Some(0), &null_nonzero, Some(&ReturnShape::OpaquePtr), None);
    assert_eq!(null_nonzero_res.tool_error, None);
    assert!(matches!(
        null_nonzero_res.outcome,
        TerminalOutcome::Returned { ret: TraceVal::Scalar { kind: IntKind::Usize, bits: 1 }, .. }
    ));

    let null_zero = returned_json(r#"{"kind":"ptr","value":{"alloc_id":null,"offset_bytes":0}}"#);
    let null_zero_res = parse_eval_shape(Some(0), &null_zero, Some(&ReturnShape::OpaquePtr), None);
    assert_eq!(null_zero_res.tool_error, None);
    assert!(matches!(
        null_zero_res.outcome,
        TerminalOutcome::Returned { ret: TraceVal::Scalar { kind: IntKind::Usize, bits: 0 }, .. }
    ));

    // A pointer returned under a non-`OpaquePtr` shape refuses cleanly without
    // surfacing a protocol `tool_error`.
    let non_ptr_shape_res = parse_eval_shape(Some(0), &non_null, Some(&ReturnShape::Bool), None);
    assert_eq!(non_ptr_shape_res.tool_error, None);
    assert!(matches!(non_ptr_shape_res.outcome, TerminalOutcome::CaptureRefused { .. }));
}

#[test]
fn mir_eval_protocol_unit_zero_sized_enum_and_bytes_refusal() {
    let unit_json = returned_json(r#"{"kind":"unit"}"#);
    let unit_res = parse_eval(&unit_json);
    assert_eq!(unit_res.tool_error, None);
    assert!(matches!(unit_res.outcome, TerminalOutcome::Returned { ret: TraceVal::Unit, .. }));

    let zst_ty = r#"{"discriminants":["0"],"tag_repr":{"kind":"zero_sized"}}"#;
    let zst_enum =
        returned_json(&format!(r#"{{"kind":"enum_val","value":{{"ty":{zst_ty},"variant":0}}}}"#));
    let zst_res = parse_eval(&zst_enum);
    assert_eq!(zst_res.tool_error, None);
    assert!(matches!(
        zst_res.outcome,
        TerminalOutcome::Returned {
            ret: TraceVal::Enum { variant_index: 0, discriminant: 0, tag_bytes: Some(0), .. },
            ..
        }
    ));

    let bytes_json = returned_json(r#"{"kind":"bytes","value":[1,2]}"#);
    let bytes_res = parse_eval(&bytes_json);
    assert_eq!(bytes_res.tool_error, None);
    assert!(matches!(
        bytes_res.outcome,
        TerminalOutcome::CaptureRefused { ref reason }
            if reason == "unsupported return value shape in anneal-mir-eval output"
    ));
}

#[test]
fn mir_eval_protocol_fault_boundary_slots_validation() {
    let undef_json = fault_json("undefined", "dangling deref", "[[1]]");
    let undef_res = parse_eval_shape(Some(2), &undef_json, None, Some(1));
    assert_eq!(undef_res.tool_error, None);
    assert!(!undef_res.post_only_mem_digest);
    assert_eq!(undef_res.entry_mem_digest, Some(compute_boundary_mem_digest(&[vec![Some(1)]])));
    assert!(matches!(
        undef_res.outcome,
        TerminalOutcome::FaultUb { ref detail } if detail == "dangling deref"
    ));

    let unsup_json = fault_json("unsupported", "inline asm", "[[7]]");
    let unsup_ok = parse_eval_shape(Some(3), &unsup_json, None, Some(1));
    assert_eq!(unsup_ok.tool_error, None);
    assert!(matches!(
        unsup_ok.outcome,
        TerminalOutcome::CaptureRefused { ref reason } if reason == "inline asm"
    ));

    let unsup_bad = parse_eval_shape(Some(3), &unsup_json, None, Some(2));
    assert!(
        unsup_bad
            .tool_error
            .as_deref()
            .is_some_and(|e| e.contains("boundary_slots count mismatch")),
        "expected boundary_slots count mismatch on unsupported fault, got {unsup_bad:?}",
    );
}

fn fault_json(kind: &str, reason: &str, slots: &str) -> String {
    let val = format!(r#"{{"kind":"{kind}","reason":"{reason}"}}"#);
    format!(r#"{{"outcome":{{"kind":"fault","value":{val}}},"boundary_slots":{slots}}}"#)
}

#[test]
fn compare_spines_detects_caller_frame_and_event_interleaving_divergences() {
    let call_ev = ObservableEvent::CallEnter {
        callee: "helper".to_string(),
        arg_bytes: vec![vec![Some(1)]],
        arg_reprs: vec!["1u8".to_string()],
    };
    let branch_ev = ObservableEvent::BranchTag { block: 0, discr: "1".to_string(), target: 1 };
    let frame_ok = ObservableEvent::CallerFrameCheck {
        point: "after_helper".to_string(),
        locals_preserved: true,
        allocs_preserved: true,
        preserved: true,
    };
    let frame_bad = ObservableEvent::CallerFrameCheck {
        point: "after_helper".to_string(),
        locals_preserved: true,
        allocs_preserved: false,
        preserved: false,
    };

    let ref_frame_spine =
        ObservableSpine { events: vec![call_ev.clone(), branch_ev.clone(), frame_ok.clone()] };
    let cand_frame_spine =
        ObservableSpine { events: vec![call_ev.clone(), branch_ev.clone(), frame_bad] };
    let frame_err = compare_spines(
        "miri",
        &ref_frame_spine,
        "lean",
        &cand_frame_spine,
        SpineCompareMode::FullBranchesAndCalls,
    )
    .expect_err("caller-frame divergence must fail FullBranchesAndCalls");
    assert!(
        frame_err.contains("caller-frame checkpoint spine mismatch")
            && frame_err.contains("miri=")
            && frame_err.contains("lean="),
        "unexpected caller-frame error: {frame_err}",
    );

    // Identical call, caller-frame, and branch-tag projections, but swapped
    // relative order between `BranchTag` and `CallEnter`.
    let ref_order_spine =
        ObservableSpine { events: vec![branch_ev.clone(), call_ev.clone(), frame_ok.clone()] };
    let cand_order_spine = ObservableSpine { events: vec![call_ev, branch_ev, frame_ok] };
    let order_err = compare_spines(
        "miri",
        &ref_order_spine,
        "lean",
        &cand_order_spine,
        SpineCompareMode::FullBranchesAndCalls,
    )
    .expect_err("event interleaving divergence must fail FullBranchesAndCalls");
    assert!(
        order_err.contains("full event interleaving spine mismatch")
            && order_err.contains("miri=")
            && order_err.contains("lean="),
        "unexpected interleaving error: {order_err}",
    );
}
