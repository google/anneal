// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration coverage for `anneal_itree_diff::rustc_runner::parse`
//! and `anneal_itree_diff::spec` (`ReturnShape` and `requires_strict_refusal`).

#![forbid(unsafe_code)]

use anneal_itree_diff::{
    outcome::{IntKind, TerminalOutcome, TraceVal},
    rustc_runner::{
        parse_rustc_run_output, parse_rustc_run_output_for_platform,
        parse_rustc_run_output_with_expected_args,
    },
    spec::{LeanProgramSpec, ReturnShape},
};

fn trace_json_line(prefix: &str, outcome_kind: &str, ret: Option<&str>, slots: &str) -> String {
    let ret_field = match ret {
        Some(r) => format!(",\"ret\":{r}"),
        None => String::new(),
    };
    format!(
        "{prefix}{{\"outcome_kind\":{outcome_kind:?}{ret_field},\"detail\":\"\",\
         \"boundary_slots\":{slots},\"caller_locals_preserved\":true,\
         \"untouched_alloc_bytes_preserved\":true,\"padding_mask_respected\":true,\
         \"violations\":[],\"events\":[]}}"
    )
}

#[test]
fn parse_rustc_run_output_accepts_unique_valid_sentinels_and_rejects_tampering() {
    let unit_ok = trace_json_line(
        "ANNEAL_ITREE_TRACE_JSON:",
        "returned",
        Some("{\"kind\":\"unit\"}"),
        "[[16]]",
    );
    let stdout = format!("banner\n{unit_ok}\ntrailer\n");
    let parsed = parse_rustc_run_output("rustc-O0", Some(0), None, &stdout, "diag", 42);
    assert!(parsed.tool_error.is_none(), "{:?}", parsed.tool_error);
    assert_eq!(parsed.authority, "rustc-O0");
    assert_eq!(parsed.elapsed_ms, 42);
    assert_eq!(parsed.raw_diagnostics, "diag");
    assert!(matches!(parsed.outcome, TerminalOutcome::Returned { ret: TraceVal::Unit, .. }));

    // Entry slot validation passes on matching count and rejects mismatch.
    let u32_two_args = trace_json_line(
        "ANNEAL_ITREE_TRACE_JSON:",
        "returned",
        Some("{\"kind\":\"scalar\",\"kind_id\":\"u32\",\"bits\":\"7\"}"),
        "[[1],[2],[16,7,0,0,0]]",
    );
    let with_slots = parse_rustc_run_output_with_expected_args(
        "rustc-O2",
        Some(0),
        None,
        &u32_two_args,
        "",
        15,
        Some(2),
    );
    assert!(with_slots.tool_error.is_none(), "{:?}", with_slots.tool_error);
    assert!(with_slots.entry_mem_digest.is_some());

    let bad_slots = parse_rustc_run_output_with_expected_args(
        "rustc-O2",
        Some(0),
        None,
        &u32_two_args,
        "",
        15,
        Some(3),
    );
    assert!(
        bad_slots.tool_error.as_deref().unwrap().contains("boundary_slots count mismatch"),
        "{:?}",
        bad_slots.tool_error
    );

    // Pre-entry parity mismatch fails closed.
    let pre_entry_mismatch =
        format!("ANNEAL_ITREE_PRE_ENTRY:{{\"boundary_slots\":[[1],[9]]}}\n{u32_two_args}\n");
    let mismatch_res = parse_rustc_run_output_with_expected_args(
        "rustc-O0",
        Some(0),
        None,
        &pre_entry_mismatch,
        "",
        5,
        Some(2),
    );
    assert!(
        mismatch_res.tool_error.as_deref().unwrap().contains("pre-entry boundary_slots mismatch"),
        "{:?}",
        mismatch_res.tool_error
    );

    // Zero-exit fail-closed cases: missing, duplicate, co-occurring pre-abort,
    // and unauthenticated aborted/fault_ub outcomes.
    let missing = parse_rustc_run_output("rustc-O0", Some(0), None, "no sentinel\n", "", 1);
    assert!(missing.tool_error.as_deref().unwrap().contains("missing `ANNEAL_ITREE_TRACE_JSON:`"));

    let dup = format!("{unit_ok}\n{unit_ok}\n");
    let dup_res = parse_rustc_run_output("rustc-O0", Some(0), None, &dup, "", 1);
    assert!(dup_res.tool_error.as_deref().unwrap().contains("emitted 2"));

    let pre_abort = trace_json_line("ANNEAL_ITREE_PRE_ABORT:", "aborted", None, "[[48]]");
    let mixed = format!("{pre_abort}\n{unit_ok}\n");
    let mixed_res = parse_rustc_run_output("rustc-O0", Some(0), None, &mixed, "", 1);
    assert!(
        mixed_res.tool_error.as_deref().unwrap().contains("unexpected `ANNEAL_ITREE_PRE_ABORT:`")
    );

    let bad_abort = trace_json_line("ANNEAL_ITREE_TRACE_JSON:", "aborted", None, "[[48]]");
    assert!(
        parse_rustc_run_output("rustc-O0", Some(0), None, &bad_abort, "", 1).tool_error.is_some()
    );

    let bad_ub = trace_json_line("ANNEAL_ITREE_TRACE_JSON:", "fault_ub", None, "[]");
    assert!(parse_rustc_run_output("rustc-O0", Some(0), None, &bad_ub, "", 1).tool_error.is_some());
}

#[test]
fn parse_rustc_run_output_classifies_signals_and_platform_aborts_strictly() {
    let pre_abort = trace_json_line("ANNEAL_ITREE_PRE_ABORT:", "aborted", None, "[[48]]");

    // Host panic exit(101) and fatal non-abort Unix signals fail closed even if
    // a pre-abort sentinel was printed earlier.
    for (exit_code, signal) in
        [(Some(101), None), (None, Some(9)), (None, Some(11)), (None, Some(4)), (None, Some(7))]
    {
        let res = parse_rustc_run_output_for_platform(
            "rustc-O0", exit_code, signal, &pre_abort, "fatal", 10, true,
        );
        assert!(
            res.tool_error.as_deref().unwrap().contains("unexpected host binary termination"),
            "({exit_code:?}, {signal:?}): {:?}",
            res.tool_error
        );
    }

    // Unmarked SIGABRT fails closed; marked SIGABRT maps cleanly to `Aborted`.
    let unmarked = parse_rustc_run_output_for_platform("rustc-O0", None, Some(6), "", "", 10, true);
    assert!(unmarked.tool_error.is_some());

    let unix_abort = parse_rustc_run_output_for_platform(
        "rustc-O0",
        None,
        Some(6),
        &pre_abort,
        "aborted",
        10,
        true,
    );
    assert!(unix_abort.tool_error.is_none(), "{:?}", unix_abort.tool_error);
    assert!(matches!(unix_abort.outcome, TerminalOutcome::Aborted { .. }));

    // Duplicate pre-abort, co-occurring trace line, or non-aborted kind fail.
    let dup_abort = format!("{pre_abort}\n{pre_abort}\n");
    assert!(
        parse_rustc_run_output_for_platform("rustc-O0", None, Some(6), &dup_abort, "", 1, true)
            .tool_error
            .is_some()
    );
    let trace_line = trace_json_line(
        "ANNEAL_ITREE_TRACE_JSON:",
        "returned",
        Some("{\"kind\":\"unit\"}"),
        "[[16]]",
    );
    let both = format!("{pre_abort}\n{trace_line}\n");
    assert!(
        parse_rustc_run_output_for_platform("rustc-O0", None, Some(6), &both, "", 1, true)
            .tool_error
            .is_some()
    );
    let wrong_kind = trace_json_line("ANNEAL_ITREE_PRE_ABORT:", "unwound", None, "[[32]]");
    assert!(
        parse_rustc_run_output_for_platform("rustc-O0", None, Some(6), &wrong_kind, "", 1, true)
            .tool_error
            .is_some()
    );

    // Non-Unix abort exit codes classify cleanly; normal non-zero exits fail.
    for code in [3, 0xC000_0409u32 as i32, 0xC000_001Du32 as i32, 0x8000_0003u32 as i32] {
        let non_unix = parse_rustc_run_output_for_platform(
            "rustc-O2",
            Some(code),
            None,
            &pre_abort,
            "",
            12,
            false,
        );
        assert!(non_unix.tool_error.is_none(), "code={code:#x}: {:?}", non_unix.tool_error);
        assert!(matches!(non_unix.outcome, TerminalOutcome::Aborted { .. }));
    }
    assert!(
        parse_rustc_run_output_for_platform("rustc-O2", Some(1), None, &pre_abort, "", 12, false)
            .tool_error
            .is_some()
    );
    assert!(
        parse_rustc_run_output_for_platform(
            "rustc-O2",
            Some(3),
            Some(6),
            &pre_abort,
            "",
            12,
            false
        )
        .tool_error
        .is_some()
    );
}

#[test]
fn return_shape_renders_all_twelve_int_kinds_and_non_scalar_variants() {
    let scalar_cases = [
        (IntKind::U8, "u8", "ret as u128"),
        (IntKind::U16, "u16", "ret as u128"),
        (IntKind::U32, "u32", "ret as u128"),
        (IntKind::U64, "u64", "ret as u128"),
        (IntKind::U128, "u128", "ret"),
        (IntKind::Usize, "usize", "ret as u128"),
        (IntKind::I8, "i8", "(ret as u8) as u128"),
        (IntKind::I16, "i16", "(ret as u16) as u128"),
        (IntKind::I32, "i32", "(ret as u32) as u128"),
        (IntKind::I64, "i64", "(ret as u64) as u128"),
        (IntKind::I128, "i128", "ret as u128"),
        (IntKind::Isize, "isize", "(ret as usize) as u128"),
    ];
    for (kind, name, bits_expr) in scalar_cases {
        let shape = ReturnShape::Scalar { kind };
        assert_eq!(
            shape.render_rust_to_json_expr("ret"),
            format!("anneal_rt::json_scalar(\"{name}\", {bits_expr})"),
        );
        assert_eq!(shape.render_rust_ret_bytes_expr("ret"), "anneal_rt::capture_value_bytes(&ret)");
    }

    assert_eq!(ReturnShape::Bool.render_rust_to_json_expr("r"), "anneal_rt::json_bool(r)");
    assert_eq!(ReturnShape::Char.render_rust_to_json_expr("r"), "anneal_rt::json_char(r)");
    assert_eq!(ReturnShape::Ordering.render_rust_to_json_expr("r"), "anneal_rt::json_ordering(r)");
    assert_eq!(
        ReturnShape::Unit.render_rust_to_json_expr("r"),
        "{ let () = r; anneal_rt::json_unit() }"
    );
    assert_eq!(
        ReturnShape::PaddedStruct { type_name: "Pair".to_owned() }.render_rust_to_json_expr("r"),
        "anneal_rt::json_padded(\"Pair\", &r)"
    );
    assert_eq!(
        ReturnShape::OpaquePtr.render_rust_to_json_expr("p"),
        "anneal_rt::json_scalar(\"usize\", (p as usize != 0) as u128)"
    );

    for shape in [
        ReturnShape::Bool,
        ReturnShape::Char,
        ReturnShape::Ordering,
        ReturnShape::Unit,
        ReturnShape::PaddedStruct { type_name: "Pair".to_owned() },
    ] {
        assert_eq!(shape.render_rust_ret_bytes_expr("val"), "anneal_rt::capture_value_bytes(&val)");
    }
    assert_eq!(
        ReturnShape::OpaquePtr.render_rust_ret_bytes_expr("ptr"),
        "anneal_rt::capture_value_bytes(&((ptr as usize != 0) as usize))"
    );
}

#[test]
fn lean_program_spec_requires_strict_refusal_respects_token_boundaries() {
    let captured = LeanProgramSpec::CapturedRust {
        crate_name: "demo".to_owned(),
        select_fn: "demo::f".to_owned(),
    };
    assert!(!captured.requires_strict_refusal());

    // Non-empty `external_callees` forces strict refusal on both variants.
    let ext_multi = LeanProgramSpec::MultiCallWithCapturedCallees {
        crate_name: "demo".to_owned(),
        captured_callees: vec!["callee".to_owned()],
        caller_lean_body: "TerminatorKind.return".to_owned(),
        caller_identity: "demo::caller".to_owned(),
        external_callees: vec!["ext::fn".to_owned()],
    };
    assert!(ext_multi.requires_strict_refusal());

    let ext_synth = LeanProgramSpec::SyntheticMirAst {
        program_lean_expr: "TerminatorKind.return".to_owned(),
        external_callees: vec!["ext::fn".to_owned()],
    };
    assert!(ext_synth.requires_strict_refusal());

    // All 6 strict-refusal terminator tokens match when delimited properly.
    for expr in [
        "Term (.cleanup 1)",
        ".cleanup",
        "Term UnwindAction.cleanup",
        "block (.coreCall args)",
        "TerminatorKind.coreCall arg",
        "Term (.unwindResume)",
        "TerminatorKind.unwindResume",
    ] {
        let synth = LeanProgramSpec::SyntheticMirAst {
            program_lean_expr: expr.to_owned(),
            external_callees: Vec::new(),
        };
        let multi = LeanProgramSpec::MultiCallWithCapturedCallees {
            crate_name: "demo".to_owned(),
            captured_callees: Vec::new(),
            caller_lean_body: expr.to_owned(),
            caller_identity: "demo::c".to_owned(),
            external_callees: Vec::new(),
        };
        assert!(synth.requires_strict_refusal(), "expected true for {expr:?}");
        assert!(multi.requires_strict_refusal(), "expected true for {expr:?}");
    }

    // Substrings glued to identifier chars before or after must NOT match.
    for safe_expr in [
        "foo.cleanup",
        "(.cleanup_helper 1)",
        "UnwindAction.cleanup2",
        "my_UnwindAction.cleanup",
        ".coreCallOnce",
        "TerminatorKind.coreCall_v2",
        "custom_TerminatorKind.coreCall",
        ".unwindResumeFrame",
        "TerminatorKind.unwindResume0",
        "alt_TerminatorKind.unwindResume",
    ] {
        let synth = LeanProgramSpec::SyntheticMirAst {
            program_lean_expr: safe_expr.to_owned(),
            external_callees: Vec::new(),
        };
        assert!(!synth.requires_strict_refusal(), "expected false for {safe_expr:?}");
    }
}
