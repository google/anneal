// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal_testkit` covering `corpora`
//! blessing locks, atomic pre-validation, `evaluate_case`, `DirectiveParser`,
//! and `assertions` receipt/status/audit checks.

#![forbid(unsafe_code)]

use std::{fs, path::Path};

use anneal_testkit::{
    assertions::{
        AuditReport, CaptureStatus, VerifyReceipt, assert_audit_passed, assert_capture_rejected,
        assert_captured, assert_rejected, assert_verified_untainted,
    },
    corpora::{
        BlessPatch, CaseExpectationResult, CaseOutcome, DirectiveParser, FailureStage, FixtureCase,
        PrimaryExpectation, StageFailure, apply_bless_patches, check_mir_assertions, evaluate_case,
        format_stage, parse_fixture_file,
    },
};
use serde_json::{Value, json};
use tempfile::TempDir;

fn verified_json(status: &str, schema_version: u32, taint: &[&str], replay: bool) -> Vec<u8> {
    serde_json::to_vec(&json!({
        "schema_version": schema_version, "status": status, "taint_reasons": taint,
        "elaboration_sandbox": null, "experimental": false, "candidate_features": [],
        "request_sha256": "req", "capture_sha256": "cap", "capture_binary_sha256": "bin",
        "toolchain_identity": {}, "model_manifest_sha256": "mod",
        "specification_manifest_sha256": "spec", "correspondence_provenance": {}, "scope": {},
        "selected": [], "census": [], "sources": {}, "configuration": {},
        "audit": { "replay": replay },
        "timing_ms": { "capture": 1, "proof_and_audit": 1, "total": 2 },
        "assumptions": [], "deferred": []
    }))
    .unwrap()
}

fn failed_json(status: &str, schema_version: u32, phase: &str, detail: &str) -> Vec<u8> {
    serde_json::to_vec(&json!({
        "schema_version": schema_version, "taint_reasons": [], "status": status,
        "phase": phase, "detail": detail
    }))
    .unwrap()
}

fn audit_json(replay: bool, kernel_decls: u64, axioms: &[&str]) -> Vec<u8> {
    serde_json::to_vec(&json!({
        "graph": {}, "declarations": [], "kernelDeclarations": kernel_decls,
        "replayedDeclarations": kernel_decls, "checkedAlternateProofs": 0,
        "compilerOnlyNames": 0, "reachableDeclarations": kernel_decls,
        "axioms": axioms, "replay": replay, "toolchain": "4.35.0", "guarantee": "ok",
        "vettedModules": [], "candidateFeatures": {}
    }))
    .unwrap()
}

fn patch(file_path: &Path, line_idx: usize, replacement: &str) -> BlessPatch {
    BlessPatch { file_path: file_path.to_path_buf(), line_idx, replacement: replacement.to_owned() }
}

#[test]
fn apply_bless_patches_enforces_locks_and_atomic_prevalidation() {
    let dir = TempDir::new().unwrap();
    let path_a = dir.path().join("a.rs");
    let path_b = dir.path().join("b.rs");
    let orig_a = "// === case: c_fail ===\n//@ fail(spec): \"old\"\nfn f() {}\n";
    let orig_b = [
        "// === case: c_pass ===",
        "//@ pass",
        "fn g() {}",
        "// === case: c_bug ===",
        "//@ known_bug(#5, audit): \"old_bug\"",
        "fn h() {}\n",
    ]
    .join("\n");
    fs::write(&path_a, orig_a).unwrap();
    fs::write(&path_b, &orig_b).unwrap();

    let refusals = [
        (&path_b, 1, "//@ fail(capture): \"x\"", "polarity-lock refusal"),
        (&path_a, 1, "//@ pass", "polarity-lock refusal"),
        (&path_b, 1, "//@ known_bug(#1, spec): \"x\"", "polarity-lock refusal"),
        (&path_a, 1, "//@ fail(audit): \"x\"", "stage-lock refusal"),
        (&path_b, 4, "//@ fail(audit): \"x\"", "polarity-lock refusal"),
        (&path_a, 2, "//@ pass", "is not a"),
        (&path_a, 1, "fn bogus() {}", "is not a"),
        (&path_a, 99, "//@ pass", "out of bounds"),
    ];
    for (file_path, line_idx, replacement, expected) in refusals {
        let err = apply_bless_patches(&[patch(file_path, line_idx, replacement)]).unwrap_err();
        assert!(err.contains(expected), "{replacement}: {err}");
        assert_eq!(fs::read_to_string(&path_a).unwrap(), orig_a);
        assert_eq!(fs::read_to_string(&path_b).unwrap(), orig_b);
    }

    // Pre-validation must reject a bad second patch before writing the first.
    let atomic_err = apply_bless_patches(&[
        patch(&path_a, 1, "//@ fail(spec): \"updated\""),
        patch(&path_b, 1, "//@ fail(spec): \"bad\""),
    ])
    .unwrap_err();
    assert!(atomic_err.contains("polarity-lock refusal"), "{atomic_err}");
    assert_eq!(fs::read_to_string(&path_a).unwrap(), orig_a);
    assert_eq!(fs::read_to_string(&path_b).unwrap(), orig_b);

    // Valid same-stage refresh and known_bug update succeed together.
    apply_bless_patches(&[
        patch(&path_a, 1, "//@ fail(spec): \"updated\""),
        patch(&path_b, 4, "//@ known_bug(#5, capture): \"new_bug\""),
    ])
    .unwrap();
    assert!(fs::read_to_string(&path_a).unwrap().contains("//@ fail(spec): \"updated\"\n"));
    assert!(
        fs::read_to_string(&path_b).unwrap().contains("//@ known_bug(#5, capture): \"new_bug\"\n")
    );
}

#[test]
fn evaluate_case_known_bug_blessing_and_mir_on_fail_edges() {
    let src = "\
// === case: kb ===
//@ known_bug(#12, audit): \"old_diag\"
//@ mir-contains: \"marker\"
fn kb() {}

// === case: fail_mir ===
//@ fail(spec): \"expected\"
//@ mir-contains: \"need\"
fn fail_mir() {}
";
    let cases = DirectiveParser::parse("suite", Path::new("kb.rs"), src).unwrap();
    let (kb, fail_mir) = (&cases[0], &cases[1]);

    let kb_promote = evaluate_case(
        kb,
        &CaseExpectationResult::Passed {
            mir_lean: Some("def marker := 1".to_owned()),
            output_text: "ok".to_owned(),
        },
        true,
    );
    assert_eq!(
        kb_promote,
        CaseOutcome::Blessed(BlessPatch {
            file_path: Path::new("kb.rs").to_path_buf(),
            line_idx: 1,
            replacement: "//@ pass".to_owned(),
        })
    );

    let kb_no_bless = evaluate_case(
        kb,
        &CaseExpectationResult::Passed {
            mir_lean: Some("def marker := 1".to_owned()),
            output_text: "receipt".to_owned(),
        },
        false,
    );
    assert!(matches!(&kb_no_bless, CaseOutcome::Failed(m) if m.contains("ANNEAL_BLESS=1")));

    let kb_missing_mir = evaluate_case(
        kb,
        &CaseExpectationResult::Passed { mir_lean: None, output_text: "ok".to_owned() },
        true,
    );
    assert!(matches!(&kb_missing_mir, CaseOutcome::Failed(m) if m.contains("Captured.lean")));

    let kb_drift = evaluate_case(
        kb,
        &CaseExpectationResult::Failed {
            message: "err".to_owned(),
            failure: Some(StageFailure {
                stage: FailureStage::Spec,
                diagnostic: "  \n  first line\nsecond line".to_owned(),
            }),
            mir_lean: Some("def marker := 1".to_owned()),
        },
        true,
    );
    assert_eq!(
        kb_drift,
        CaseOutcome::Blessed(BlessPatch {
            file_path: Path::new("kb.rs").to_path_buf(),
            line_idx: 1,
            replacement: "//@ known_bug(#12, spec): \"first line\"".to_owned(),
        })
    );

    for case in [kb, fail_mir] {
        let op_err = evaluate_case(
            case,
            &CaseExpectationResult::Failed {
                message: "spawn failed".to_owned(),
                failure: None,
                mir_lean: Some("marker need".to_owned()),
            },
            true,
        );
        assert!(matches!(&op_err, CaseOutcome::Failed(m) if m.contains("operational")));
    }

    let fail_mir_miss = evaluate_case(
        fail_mir,
        &CaseExpectationResult::Failed {
            message: "err".to_owned(),
            failure: Some(StageFailure {
                stage: FailureStage::Spec,
                diagnostic: "expected".to_owned(),
            }),
            mir_lean: Some("unrelated".to_owned()),
        },
        true,
    );
    assert!(
        matches!(&fail_mir_miss, CaseOutcome::Failed(m) if m.contains("did not contain")),
        "{fail_mir_miss:?}"
    );
}

#[test]
fn directive_parser_rejects_malformed_stages_issues_and_duplicates() {
    let p = Path::new("bad.rs");
    let invalid = [
        ("//@ known_bug(#0, spec): \"x\"\n", "invalid issue reference"),
        ("//@ known_bug(12, spec): \"x\"\n", "invalid issue reference"),
        ("//@ known_bug(#abc, spec): \"x\"\n", "invalid issue reference"),
        ("//@ known_bug(#1): \"x\"\n", "requires"),
        ("//@ fail(proof): \"x\"\n", "requires a scope"),
        ("//@ fail(proof, ): \"x\"\n", "invalid proof scope"),
        ("//@ fail(proof, bad-scope): \"x\"\n", "invalid proof scope"),
        ("//@ fail(capture, extra): \"x\"\n", "does not take a scope"),
        ("//@ fail(preflight, extra): \"x\"\n", "does not take a scope"),
        ("//@ fail(spec, extra): \"x\"\n", "does not take a scope"),
        ("//@ fail(audit, extra): \"x\"\n", "does not take a scope"),
        ("//@ fail(bogus): \"x\"\n", "unrecognized stage"),
        ("// === case: d ===\n//@ pass\n// === case: d ===\n//@ pass\n", "duplicate case name"),
        ("// === case: unclosed\n//@ pass\n", "malformed"),
        ("//@ pass\n//@ fail(audit): \"x\"\n", "multiple primary expectation"),
        ("fn missing_dir() {}\n", "missing primary expectation"),
        ("//@ fail(spec): \"\"\n", "expected non-empty string literal"),
    ];
    for (content, needle) in invalid {
        let err = parse_fixture_file("s", p, content).unwrap_err();
        assert!(err.contains(needle), "{content:?} -> {err}");
    }

    let ok_proof = parse_fixture_file("s", p, "//@ fail(proof, fn_1): \"bad\"\n").unwrap();
    assert_eq!(
        ok_proof[0].expectation,
        PrimaryExpectation::Fail {
            stage: FailureStage::Proof { scope: "fn_1".to_owned() },
            substring: "bad".to_owned(),
        }
    );
    assert_eq!(format_stage(&FailureStage::Proof { scope: "fn_1".to_owned() }), "proof, fn_1");

    let not_contains_case = FixtureCase {
        suite: "s".to_owned(),
        name: "n".to_owned(),
        file_path: p.to_path_buf(),
        primary_line_idx: 0,
        expectation: PrimaryExpectation::Pass,
        kills_guard: None,
        mir_contains: Vec::new(),
        mir_not_contains: vec!["forbid".to_owned()],
        source: String::new(),
    };
    let mir_err = check_mir_assertions(&not_contains_case, None).unwrap_err();
    assert!(mir_err.contains("expected Captured.lean"), "{mir_err}");
}

#[test]
fn assertions_reject_tainted_mismatched_and_failing_receipts_and_reports() {
    let ok_v =
        VerifyReceipt::from_json_slice(&verified_json("crate_verified", 3, &[], true)).unwrap();
    assert_verified_untainted(&ok_v).unwrap();

    for (raw, needle) in [
        (failed_json("proof_failed", 3, "audit", "x"), "expected verified receipt"),
        (verified_json("crate_verified", 2, &[], true), "schema_version 3"),
        (verified_json("crate_verified", 3, &["stale"], true), "expected untainted receipt"),
        (
            verified_json("tainted_crate_verified", 3, &[], true),
            "expected untainted verified status",
        ),
        (
            verified_json("tainted_selected_unit_verified", 3, &[], true),
            "expected untainted verified status",
        ),
        (verified_json("crate_verified", 3, &[], false), "expected audit.replay == true"),
    ] {
        let parsed = VerifyReceipt::from_json_slice(&raw).unwrap();
        let err = assert_verified_untainted(&parsed).unwrap_err();
        assert!(err.contains(needle), "{needle}: {err}");
    }

    let ok_f = VerifyReceipt::from_json_slice(&failed_json("tool_failed", 3, "setup", "bad cache"))
        .unwrap();
    assert_rejected(&ok_f, "tool_failed", Some("setup"), "bad cache").unwrap();
    for (receipt, status, phase, substr, needle) in [
        (&ok_v, "tool_failed", None, "", "expected rejection status"),
        (&ok_f, "proof_failed", None, "", "expected rejection status"),
        (&ok_f, "tool_failed", Some("audit"), "", "expected rejection phase"),
        (&ok_f, "tool_failed", Some("setup"), "missing", "expected rejection detail"),
    ] {
        let err = assert_rejected(receipt, status, phase, substr).unwrap_err();
        assert!(err.contains(needle), "{needle}: {err}");
    }
    let bad_schema_f =
        VerifyReceipt::from_json_slice(&failed_json("tool_failed", 2, "setup", "x")).unwrap();
    assert!(
        assert_rejected(&bad_schema_f, "tool_failed", None, "")
            .unwrap_err()
            .contains("schema_version 3")
    );

    let cap_ok = CaptureStatus::from_json_slice(
        &serde_json::to_vec(&json!({
            "status": "captured", "capture": "c", "lean": "l",
            "selected_count": 1, "census_count": 1, "source_count": 1
        }))
        .unwrap(),
    )
    .unwrap();
    assert_captured(&cap_ok, 1).unwrap();
    assert!(assert_captured(&cap_ok, 2).unwrap_err().contains("expected at least 2"));
    assert!(
        CaptureStatus::from_json_slice(br#"{"status":"bogus"}"#)
            .unwrap_err()
            .contains("unrecognized capture status")
    );

    let cap_fail = CaptureStatus::from_json_slice(
        &serde_json::to_vec(&json!({
            "status": "unsupported",
            "diagnostics": ["generic failure"],
            "unsupported": [Value::String("inline_asm_item".to_owned())]
        }))
        .unwrap(),
    )
    .unwrap();
    assert!(assert_captured(&cap_fail, 0).unwrap_err().contains("expected captured status"));
    assert_capture_rejected(&cap_fail, "unsupported", "inline_asm_item").unwrap();
    assert!(
        assert_capture_rejected(&cap_ok, "unsupported", "x")
            .unwrap_err()
            .contains("expected capture failure")
    );
    assert!(
        assert_capture_rejected(&cap_fail, "compiler_failed", "generic")
            .unwrap_err()
            .contains("expected capture failure status")
    );
    assert!(
        assert_capture_rejected(&cap_fail, "unsupported", "absent")
            .unwrap_err()
            .contains("expected capture diagnostic")
    );

    let aud_no_replay = AuditReport::from_json_slice(&audit_json(false, 10, &["propext"])).unwrap();
    assert!(assert_audit_passed(&aud_no_replay, 1, &["propext"]).unwrap_err().contains("replay"));
    let aud_low = AuditReport::from_json_slice(&audit_json(true, 4, &["propext"])).unwrap();
    assert!(assert_audit_passed(&aud_low, 5, &["propext"]).unwrap_err().contains("at least 5"));
    let aud_bad_ax =
        AuditReport::from_json_slice(&audit_json(true, 10, &["Lean.ofReduceBool"])).unwrap();
    assert!(assert_audit_passed(&aud_bad_ax, 1, &["propext"]).unwrap_err().contains("disallowed"));
}
