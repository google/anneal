// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-testkit` covering
//! `corpora::{check_mir_assertions, DirectiveParser, FixtureCase::full_name,
//! format_stage}`, `assertions::{VerifyReceipt, CaptureStatus,
//! assert_outcome_exit}`, and `process::{Termination::describe,
//! ProcessOutcome::expect_code}`.

#![forbid(unsafe_code)]

use std::{
    path::{Path, PathBuf},
    process::Command,
};

use anneal_testkit::{
    assertions::{CaptureStatus, VerifyReceipt, assert_outcome_exit},
    corpora::{
        DirectiveParser, FailureStage, FixtureCase, PrimaryExpectation, check_mir_assertions,
        format_stage,
    },
    process::{Invocation, ProcessOutcome, Termination},
};
use serde_json::json;

fn sample_case(mir_contains: Vec<&str>, mir_not_contains: Vec<&str>) -> FixtureCase {
    FixtureCase {
        suite: "arith".to_owned(),
        name: "alpha".to_owned(),
        file_path: PathBuf::from("fixture.rs"),
        primary_line_idx: 1,
        expectation: PrimaryExpectation::Pass,
        kills_guard: None,
        mir_contains: mir_contains.into_iter().map(str::to_owned).collect(),
        mir_not_contains: mir_not_contains.into_iter().map(str::to_owned).collect(),
        source: "fn f() {}\n".to_owned(),
    }
}

#[test]
fn corpora_mir_assertions_directive_parser_full_name_and_format_stage_edges() {
    // `check_mir_assertions`: `mir-contains` and `mir-not-contains` matching
    // and mismatch diagnostics.
    let c_pos = sample_case(vec!["want"], vec!["forbid"]);
    assert!(check_mir_assertions(&c_pos, Some("def want : Nat := 1")).is_ok());

    let err_missing = check_mir_assertions(&c_pos, Some("def other : Nat := 1")).unwrap_err();
    assert!(err_missing.contains("did not contain expected substring \"want\""), "{err_missing}");

    let err_forbid = check_mir_assertions(&c_pos, Some("def want forbid := 1")).unwrap_err();
    assert!(
        err_forbid.contains("unexpectedly contained forbidden substring \"forbid\""),
        "{err_forbid}"
    );

    let p = Path::new("corpus.rs");

    // `DirectiveParser::parse`: reject `//@` directives before first case
    // header, duplicate `kills-guard`, and empty or invalid guard IDs.
    let before_hdr = "//@ pass\n// === case: c1 ===\nfn f() {}\n";
    let err_hdr = DirectiveParser::parse("s", p, before_hdr).unwrap_err();
    assert!(err_hdr.contains("appears before the first"), "{err_hdr}");

    let dup_guard =
        "// === case: c1 ===\n//@ kills-guard: g1\n//@ kills-guard: g2\n//@ pass\nfn f() {}\n";
    let err_dup = DirectiveParser::parse("s", p, dup_guard).unwrap_err();
    assert!(err_dup.contains("duplicate `kills-guard` directive"), "{err_dup}");

    for bad in ["", "bad!id"] {
        let bad_guard = format!("// === case: c1 ===\n//@ kills-guard: {bad}\n//@ pass\n");
        let err_id = DirectiveParser::parse("s", p, &bad_guard).unwrap_err();
        assert!(err_id.contains("invalid guard id"), "{err_id}");
    }

    // `FixtureCase::full_name` and `format_stage` for `Preflight` and `Spec`.
    let parsed =
        DirectiveParser::parse("arith", p, "// === case: alpha ===\n//@ pass\nfn f() {}\n")
            .unwrap();
    assert_eq!(parsed[0].full_name(), "arith::alpha");
    assert_eq!(format_stage(&FailureStage::Preflight), "preflight");
    assert_eq!(format_stage(&FailureStage::Spec), "spec");
}

#[test]
fn assertions_receipt_capture_status_and_process_outcome_exit_edges() {
    // `VerifyReceipt::from_json_slice` reports unrecognized status names, and
    // `Verified` accessors return `schema_version`, `status`, `taint_reasons`.
    let bad_vr = VerifyReceipt::from_json_slice(br#"{"status":"bogus_status"}"#).unwrap_err();
    assert!(bad_vr.contains("unrecognized verify receipt status \"bogus_status\""), "{bad_vr}");

    let vr_json = serde_json::to_vec(&json!({
        "schema_version": 3,
        "status": "tainted_crate_verified",
        "taint_reasons": ["experimental"],
        "elaboration_sandbox": null,
        "experimental": true,
        "candidate_features": [],
        "request_sha256": "a",
        "capture_sha256": "b",
        "capture_binary_sha256": "c",
        "toolchain_identity": {},
        "model_manifest_sha256": "d",
        "specification_manifest_sha256": "e",
        "correspondence_provenance": {},
        "scope": {},
        "selected": [],
        "census": [],
        "sources": [],
        "configuration": {},
        "audit": {},
        "timing_ms": {"capture": 1, "proof_and_audit": 2, "total": 3},
        "assumptions": [],
        "deferred": []
    }))
    .unwrap();
    let vr = VerifyReceipt::from_json_slice(&vr_json).unwrap();
    assert_eq!(vr.schema_version(), 3);
    assert_eq!(vr.status(), "tainted_crate_verified");
    assert_eq!(vr.taint_reasons(), &["experimental".to_owned()]);

    // `CaptureStatus::status` returns `"captured"` on `Captured`.
    let cs_json = serde_json::to_vec(&json!({
        "status": "captured",
        "capture": "cap.json",
        "lean": "Captured.lean",
        "selected_count": 1,
        "census_count": 2,
        "source_count": 1
    }))
    .unwrap();
    let cs = CaptureStatus::from_json_slice(&cs_json).unwrap();
    assert_eq!(cs.status(), "captured");

    // `Termination::describe` formats `LaunchFailed`, and `assert_outcome_exit`
    // and `ProcessOutcome::expect_code` enforce exact exit codes.
    let term_err = Termination::LaunchFailed("no binary".to_owned());
    assert_eq!(term_err.describe(), "child did not start: no binary");

    let status_7 = Command::new("/bin/sh").args(["-c", "exit 7"]).status().unwrap();
    assert_eq!(status_7.code(), Some(7));
    let outcome = ProcessOutcome {
        invocation: Invocation::new("/bin/sh", &["-c", "exit 7"]),
        working_directory: PathBuf::from("."),
        log_dir: PathBuf::from("."),
        termination: Termination::Exited(status_7),
        stdout: Vec::new(),
        stderr: Vec::new(),
    };
    assert!(assert_outcome_exit(&outcome, 7).is_ok());
    let err_exit = assert_outcome_exit(&outcome, 0).unwrap_err();
    assert!(err_exit.contains("expected exit code 0"), "{err_exit}");

    assert!(outcome.expect_code(7).is_ok());
    let err_code = outcome.expect_code(2).unwrap_err();
    assert!(err_code.contains("expected exit code 2"), "{err_code}");
}
