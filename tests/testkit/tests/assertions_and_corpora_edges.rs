// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#[cfg(unix)]
use std::os::unix::process::ExitStatusExt;
use std::{
    fs,
    path::{Path, PathBuf},
    process::ExitStatus,
};

use anneal_testkit::{
    AuditReport, BlessPatch, CaptureStatus, CaseExpectationResult, CaseOutcome, DirectiveParser,
    FailureStage, FixtureCase, Invocation, PrimaryExpectation, ProcessOutcome, StageFailure,
    Termination, VerifyReceipt, apply_bless_patches, assert_audit_passed, assert_capture_rejected,
    assert_captured, assert_outcome_exit, assert_rejected, assert_verified_untainted,
    corpora::check_mir_assertions, evaluate_case, parse_fixture_file,
};
use serde_json::json;

#[cfg(unix)]
fn raw_status(raw: i32) -> ExitStatus {
    ExitStatus::from_raw(raw)
}

#[cfg(not(unix))]
fn raw_status(raw: i32) -> ExitStatus {
    let cmd = if raw == 0 { "cmd /C exit 0" } else { "cmd /C exit 2" };
    std::process::Command::new("cmd").args(["/C", cmd]).status().unwrap()
}

fn mk_outcome(termination: Termination) -> ProcessOutcome {
    ProcessOutcome {
        invocation: Invocation::new("/bin/false", &["--flag"]),
        working_directory: PathBuf::from("/tmp"),
        log_dir: PathBuf::from("/tmp"),
        termination,
        stdout: b"out".to_vec(),
        stderr: b"err".to_vec(),
    }
}

fn verified_json(status: &str, schema_version: u32, taint: &[&str], replay: bool) -> Vec<u8> {
    json!({
        "schema_version": schema_version, "status": status, "taint_reasons": taint,
        "elaboration_sandbox": null, "experimental": false, "candidate_features": [],
        "request_sha256": "r", "capture_sha256": "c", "capture_binary_sha256": "b",
        "toolchain_identity": {}, "model_manifest_sha256": "m",
        "specification_manifest_sha256": "s", "correspondence_provenance": {},
        "scope": {}, "selected": [], "census": [], "sources": {}, "configuration": {},
        "audit": {"replay": replay}, "timing_ms": {"capture": 1, "proof_and_audit": 2, "total": 3},
        "assumptions": [], "deferred": []
    })
    .to_string()
    .into_bytes()
}

fn failed_json(status: &str, schema_version: u32, phase: &str, detail: &str) -> Vec<u8> {
    json!({
        "schema_version": schema_version, "taint_reasons": ["t1"],
        "status": status, "phase": phase, "detail": detail
    })
    .to_string()
    .into_bytes()
}

fn sample_audit(replay: bool, kernel_decls: u64, axioms: &[&str]) -> AuditReport {
    let raw = json!({
        "graph": {}, "declarations": [], "kernelDeclarations": kernel_decls,
        "replayedDeclarations": kernel_decls, "checkedAlternateProofs": 0,
        "compilerOnlyNames": 0, "reachableDeclarations": kernel_decls,
        "axioms": axioms, "replay": replay, "toolchain": "4.34.1",
        "guarantee": "ok", "vettedModules": [], "candidateFeatures": {}
    })
    .to_string()
    .into_bytes();
    AuditReport::from_json_slice(&raw).unwrap()
}

#[test]
fn assertions_exit_receipt_capture_and_audit_edges() {
    let ok_out = mk_outcome(Termination::Exited(raw_status(2 << 8)));
    assert_outcome_exit(&ok_out, 2).unwrap();
    let e = assert_outcome_exit(&ok_out, 0).unwrap_err();
    assert!(e.contains("expected exit code 0") && e.contains("child exited"), "{e}");

    let sig_out = mk_outcome(Termination::Exited(raw_status(9)));
    let e = assert_outcome_exit(&sig_out, 0).unwrap_err();
    assert!(e.contains("expected exit code 0") && e.contains("child exited"), "{e}");

    let to_out = mk_outcome(Termination::TimedOut(raw_status(9)));
    let e = assert_outcome_exit(&to_out, 0).unwrap_err();
    assert!(e.contains("expected exit code 0") && e.contains("process timed out"), "{e}");

    let lf_out = mk_outcome(Termination::LaunchFailed("enoent".into()));
    let e = assert_outcome_exit(&lf_out, 0).unwrap_err();
    assert!(e.contains("expected exit code 0") && e.contains("child did not start: enoent"), "{e}");

    let bad_parse = VerifyReceipt::from_json_slice(br#"{"status":"wat"}"#).unwrap_err();
    assert!(bad_parse.contains("unrecognized verify receipt status"), "{bad_parse}");
    assert!(VerifyReceipt::from_json_slice(br#"{}"#).unwrap_err().contains("missing string"));

    let ok_v =
        VerifyReceipt::from_json_slice(&verified_json("crate_verified", 3, &[], true)).unwrap();
    assert_eq!((ok_v.schema_version(), ok_v.status()), (3, "crate_verified"));
    assert!(ok_v.taint_reasons().is_empty());
    assert_verified_untainted(&ok_v).unwrap();

    let tainted = VerifyReceipt::from_json_slice(&verified_json(
        "tainted_crate_verified",
        3,
        &["skip"],
        true,
    ))
    .unwrap();
    assert_eq!(tainted.status(), "tainted_crate_verified");
    assert_eq!(tainted.taint_reasons(), &["skip".to_owned()]);
    assert!(
        assert_verified_untainted(&tainted).unwrap_err().contains("expected untainted receipt")
    );

    let tainted_empty = VerifyReceipt::from_json_slice(&verified_json(
        "tainted_selected_unit_verified",
        3,
        &[],
        true,
    ))
    .unwrap();
    assert!(assert_verified_untainted(&tainted_empty).unwrap_err().contains("untainted verified"));

    let bad_ver =
        VerifyReceipt::from_json_slice(&verified_json("crate_verified", 2, &[], true)).unwrap();
    let e = assert_verified_untainted(&bad_ver).unwrap_err();
    assert!(e.contains("expected receipt schema_version 3, got 2"), "{e}");

    let no_replay =
        VerifyReceipt::from_json_slice(&verified_json("crate_verified", 3, &[], false)).unwrap();
    assert!(assert_verified_untainted(&no_replay).unwrap_err().contains("audit.replay == true"));

    let tf =
        VerifyReceipt::from_json_slice(&failed_json("tool_failed", 3, "spec", "bad spec")).unwrap();
    assert_eq!((tf.schema_version(), tf.status()), (3, "tool_failed"));
    assert_eq!(tf.taint_reasons(), &["t1".to_owned()]);
    assert!(assert_verified_untainted(&tf).unwrap_err().contains("expected verified receipt"));
    assert_rejected(&tf, "tool_failed", Some("spec"), "bad").unwrap();
    assert_rejected(&tf, "tool_failed", None, "spec").unwrap();
    assert!(assert_rejected(&ok_v, "tool_failed", None, "").unwrap_err().contains("got verified"));

    let tf_v2 =
        VerifyReceipt::from_json_slice(&failed_json("tool_failed", 2, "spec", "d")).unwrap();
    assert_eq!(tf_v2.schema_version(), 2);
    assert!(assert_rejected(&tf_v2, "tool_failed", None, "d").unwrap_err().contains("got 2"));
    let e = assert_rejected(&tf, "proof_failed", None, "bad").unwrap_err();
    assert!(e.contains("expected rejection status \"proof_failed\""), "{e}");
    let e = assert_rejected(&tf, "tool_failed", Some("audit"), "bad").unwrap_err();
    assert!(e.contains("expected rejection phase \"audit\""), "{e}");
    let e = assert_rejected(&tf, "tool_failed", Some("spec"), "missing").unwrap_err();
    assert!(e.contains("expected rejection detail containing \"missing\""), "{e}");

    let cap_raw = json!({
        "status": "captured", "capture": "c", "lean": "l",
        "selected_count": 2, "census_count": 2, "source_count": 1
    })
    .to_string()
    .into_bytes();
    let cap_ok = CaptureStatus::from_json_slice(&cap_raw).unwrap();
    assert_eq!(cap_ok.status(), "captured");
    assert_eq!(assert_captured(&cap_ok, 2).unwrap().selected_count, 2);
    let e = assert_captured(&cap_ok, 3).unwrap_err();
    assert!(e.contains("expected at least 3 selected items, got 2"), "{e}");
    let e = assert_capture_rejected(&cap_ok, "tool_failed", "x").unwrap_err();
    assert!(e.contains("expected capture failure \"tool_failed\""), "{e}");

    let cap_fail = CaptureStatus::from_json_slice(
        br#"{"status":"tool_failed","diagnostics":[],"unsupported":[{"kind":"asm"}]}"#,
    )
    .unwrap();
    assert_eq!(cap_fail.status(), "tool_failed");
    assert!(assert_captured(&cap_fail, 0).unwrap_err().contains("expected captured status"));
    assert_capture_rejected(&cap_fail, "tool_failed", "asm").unwrap();
    let e = assert_capture_rejected(&cap_fail, "unsupported", "asm").unwrap_err();
    assert!(e.contains("expected capture failure status \"unsupported\""), "{e}");
    let e = assert_capture_rejected(&cap_fail, "tool_failed", "nope").unwrap_err();
    assert!(e.contains("expected capture diagnostic containing \"nope\""), "{e}");
    assert!(CaptureStatus::from_json_slice(br#"{"status":"bad"}"#).is_err());

    let aud_ok = sample_audit(true, 5, &["propext"]);
    assert_audit_passed(&aud_ok, 5, &["propext"]).unwrap();
    let e = assert_audit_passed(&sample_audit(false, 5, &[]), 5, &[]).unwrap_err();
    assert!(e.contains("replay == true"), "{e}");
    let e = assert_audit_passed(&sample_audit(true, 4, &[]), 5, &[]).unwrap_err();
    assert!(e.contains("expected at least 5 kernel declarations, got 4"), "{e}");
    let e = assert_audit_passed(&aud_ok, 5, &["Quot.sound"]).unwrap_err();
    assert!(e.contains("disallowed"), "{e}");
}

#[test]
fn parse_fixture_implicit_multi_and_rejection_edges() {
    let p = Path::new("fix.rs");
    let def = parse_fixture_file("s", p, "//@ pass\nfn f() {}\n").unwrap();
    assert_eq!(def.len(), 1);
    assert_eq!((def[0].name.as_str(), def[0].full_name().as_str()), ("default", "s::default"));
    assert_eq!(def[0].expectation, PrimaryExpectation::Pass);
    assert_eq!(def[0].source, "fn f() {}\n");

    let multi = "\
// === case: c_spec ===
//@ fail(spec): \"bad pre\"
//@ kills-guard: g_1.0-ok
//@ mir-contains: \"ret\"
fn a() {}
// === case: c_kb ===
//@ known_bug(#7, proof, my_fn_1): \"unsolved\"
//@ mir-not-contains: \"panic\"
fn b() {}
";
    let parsed = DirectiveParser::parse("m", p, multi).unwrap();
    assert_eq!(parsed.len(), 2);
    assert_eq!(parsed[0].kills_guard.as_deref(), Some("g_1.0-ok"));
    assert_eq!(parsed[1].mir_not_contains, vec!["panic"]);

    // Table of invalid directives and expected exact diagnostic substrings.
    let bad_cases: &[(&str, &str)] = &[
        ("// === case: bad\n//@ pass\n", "malformed `// === case: <name> ===` header"),
        ("// === case: ===\n//@ pass\n", "invalid case name \"\""),
        ("// === case: a-b ===\n//@ pass\n", "invalid case name \"a-b\""),
        (
            "// === case: d ===\n//@ pass\n// === case: d ===\n//@ pass\n",
            "duplicate case name \"d\"",
        ),
        ("//@ pass\n// === case: c ===\n//@ pass\n", "directive appears before the first"),
        ("//@ kills-guard: a\n//@ kills-guard: b\n//@ pass\n", "duplicate `kills-guard` directive"),
        ("//@ kills-guard: \n//@ pass\n", "invalid guard id \"\""),
        ("//@ kills-guard: bad id\n//@ pass\n", "invalid guard id \"bad id\""),
        (
            "//@ fail(capture): \"x\"\n//@ mir-contains: \"y\"\n",
            "cannot be used on `capture`-stage",
        ),
        ("//@ known_bug(#5, capture): \"x\"\n//@ mir-not-contains: \"y\"\n", "`capture`-stage"),
        ("//@ pass\n//@ fail(audit): \"x\"\n", "multiple primary expectation directives"),
        ("fn only() {}\n", "missing primary expectation directive"),
        ("//@ unknown_dir\n", "unknown directive"),
        ("//@ fail(audit) \"x\"\n", "malformed `fail(...)` directive"),
        ("//@ known_bug(#5, audit) \"x\"\n", "malformed `known_bug(...)` directive"),
        ("//@ known_bug(#5): \"x\"\n", "`known_bug` requires `(#<issue>, <stage>)`"),
        ("//@ known_bug(5, audit): \"x\"\n", "invalid issue reference \"5\""),
        ("//@ known_bug(#0, audit): \"x\"\n", "invalid issue reference \"#0\""),
        ("//@ fail(capture, x): \"d\"\n", "`capture` stage does not take a scope"),
        ("//@ fail(preflight, x): \"d\"\n", "`preflight` stage does not take a scope"),
        ("//@ fail(spec, x): \"d\"\n", "`spec` stage does not take a scope"),
        ("//@ fail(audit, x): \"d\"\n", "`audit` stage does not take a scope"),
        ("//@ fail(proof): \"d\"\n", "`proof` stage requires a scope"),
        ("//@ fail(proof, bad-scope): \"d\"\n", "invalid proof scope \"bad-scope\""),
        ("//@ fail(weird): \"d\"\n", "unrecognized stage specification"),
        ("//@ fail(audit): \"\"\n", "expected non-empty string literal"),
        ("//@ fail(audit): raw\n", "expected non-empty string literal, got"),
    ];
    for (src, substr) in bad_cases {
        let err = parse_fixture_file("s", p, src).unwrap_err();
        assert!(err.contains(substr), "for {src:?}: expected {substr:?}, got {err:?}");
    }
}

#[test]
fn evaluate_case_mir_assertions_and_bless_atomicity_edges() {
    let assert_fail_has =
        |c: &FixtureCase, r: &CaseExpectationResult, bless: bool, pat: &str| match evaluate_case(
            c, r, bless,
        ) {
            CaseOutcome::Failed(m) => assert!(m.contains(pat), "expected {pat:?}, got {m}"),
            other => panic!("expected Failed({pat:?}), got {other:?}"),
        };

    let src = "\
// === case: p ===
//@ pass
//@ mir-contains: \"keep\"
//@ mir-not-contains: \"forbid\"
fn p() {}
// === case: f ===
//@ fail(spec): \"want\"
//@ mir-not-contains: \"forbid\"
fn f() {}
// === case: kb ===
//@ known_bug(#42, proof, foo): \"old goal\"
//@ mir-contains: \"keep\"
fn kb() {}
";
    let dir = tempfile::tempdir().unwrap();
    let a_path = dir.path().join("a.rs");
    let b_path = dir.path().join("b.rs");
    fs::write(&a_path, src).unwrap();
    fs::write(&b_path, "//@ pass\nfn b() {}\n").unwrap();
    let cases = parse_fixture_file("s", &a_path, src).unwrap();
    let b_cases = parse_fixture_file("s", &b_path, "//@ pass\n").unwrap();

    check_mir_assertions(&b_cases[0], None).unwrap();
    assert!(check_mir_assertions(&cases[0], None).unwrap_err().contains("expected Captured.lean"));
    assert!(check_mir_assertions(&cases[0], Some("none")).unwrap_err().contains("did not contain"));
    assert!(
        check_mir_assertions(&cases[0], Some("keep forbid")).unwrap_err().contains("forbidden")
    );
    check_mir_assertions(&cases[0], Some("keep clean")).unwrap();

    let bad_mir =
        CaseExpectationResult::Passed { mir_lean: Some("bad".into()), output_text: "ok".into() };
    assert_fail_has(&cases[0], &bad_mir, false, "did not contain");

    let op_err =
        CaseExpectationResult::Failed { message: "io".into(), failure: None, mir_lean: None };
    assert_fail_has(&cases[1], &op_err, true, "got operational error:\nio");
    assert_fail_has(&cases[2], &op_err, false, "expected structured known_bug failure");

    let fail_res = |stage, diag: &str, mir: Option<&str>| CaseExpectationResult::Failed {
        message: "m".into(),
        failure: Some(StageFailure { stage, diagnostic: diag.into() }),
        mir_lean: mir.map(str::to_owned),
    };
    assert_fail_has(
        &cases[1],
        &fail_res(FailureStage::Spec, "want", Some("forbid")),
        false,
        "unexpectedly contained",
    );
    assert_fail_has(
        &cases[1],
        &fail_res(FailureStage::Audit, "want", Some("ok")),
        false,
        "failure mismatch",
    );
    assert_fail_has(
        &cases[1],
        &fail_res(FailureStage::Spec, "other", Some("ok")),
        false,
        "failure mismatch",
    );
    assert_eq!(
        evaluate_case(&cases[1], &fail_res(FailureStage::Spec, "want ok", Some("ok")), false),
        CaseOutcome::Passed
    );

    let kb_pass =
        CaseExpectationResult::Passed { mir_lean: Some("keep".into()), output_text: "ok".into() };
    assert_fail_has(&cases[2], &kb_pass, false, "now passes");

    let kb_cross = fail_res(FailureStage::Audit, "\n  audit err  \nmore", Some("keep"));
    assert_fail_has(&cases[2], &kb_cross, false, "known_bug(#42) mismatch");
    assert_eq!(
        evaluate_case(&cases[2], &kb_cross, true),
        CaseOutcome::Blessed(BlessPatch {
            file_path: a_path.clone(),
            line_idx: cases[2].primary_line_idx,
            replacement: "//@ known_bug(#42, audit): \"audit err\"".into(),
        })
    );
    let kb_ok = fail_res(FailureStage::Proof { scope: "foo".into() }, "old goal hit", Some("keep"));
    assert_eq!(evaluate_case(&cases[2], &kb_ok, false), CaseOutcome::Passed);

    let mk_patch = |file_path: PathBuf, line_idx, repl: &str| BlessPatch {
        file_path,
        line_idx,
        replacement: repl.into(),
    };
    let e = apply_bless_patches(&[mk_patch(a_path.clone(), 99, "//@ pass")]).unwrap_err();
    assert!(e.contains("out of bounds"), "{e}");
    let e = apply_bless_patches(&[mk_patch(a_path.clone(), 0, "//@ pass")]).unwrap_err();
    assert!(e.contains("is not a `//@` directive"), "{e}");
    let e = apply_bless_patches(&[mk_patch(a_path.clone(), cases[0].primary_line_idx, "no_dir")])
        .unwrap_err();
    assert!(e.contains("is not a `//@` directive"), "{e}");
    let e = apply_bless_patches(&[mk_patch(
        a_path.clone(),
        cases[2].primary_line_idx,
        "//@ fail(audit): \"x\"",
    )])
    .unwrap_err();
    assert!(e.contains("polarity-lock refusal"), "{e}");

    // Validate-before-write: refused later patch aborts before any file write.
    let err = apply_bless_patches(&[
        mk_patch(a_path.clone(), cases[2].primary_line_idx, "//@ pass"),
        mk_patch(b_path.clone(), 0, "//@ fail(audit): \"flip\""),
    ])
    .unwrap_err();
    assert!(err.contains("polarity-lock refusal"), "{err}");
    assert_eq!(fs::read_to_string(&a_path).unwrap(), src);
    assert_eq!(fs::read_to_string(&b_path).unwrap(), "//@ pass\nfn b() {}\n");
}
