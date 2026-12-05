// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case integration tests for `anneal-testkit` receipt assertions,
//! corpus directive/bless checks, process supervisor validation, ELF64 header
//! guards, and store package creation.

#![forbid(unsafe_code)]

use std::{fs, path::Path, time::Duration};

use anneal_testkit::{
    AuditReport, BlessPatch, CaptureStatus, Invocation, ProcessSupervisor, VerifyReceipt,
    WorkspaceBuilder, apply_bless_patches, assert_audit_passed, assert_capture_rejected,
    assert_captured, assert_rejected, assert_verified_untainted, inspect_elf64, parse_fixture_file,
    store_sim::{Elf64Spec, build_elf64_image},
};
use serde_json::{Value, json};
use tempfile::TempDir;

fn base_verified_json() -> Value {
    json!({
        "schema_version": 3,
        "status": "crate_verified",
        "taint_reasons": [],
        "elaboration_sandbox": "linux_bwrap",
        "experimental": false,
        "candidate_features": [],
        "request_sha256": "aaa",
        "capture_sha256": "bbb",
        "capture_binary_sha256": "ccc",
        "toolchain_identity": {},
        "model_manifest_sha256": "ddd",
        "specification_manifest_sha256": "eee",
        "correspondence_provenance": {},
        "scope": {"kind": "crate", "roots": []},
        "selected": [],
        "census": [],
        "sources": {},
        "configuration": {},
        "audit": {"replay": true},
        "timing_ms": {"capture": 1, "proof_and_audit": 2, "total": 3},
        "assumptions": [],
        "deferred": []
    })
}

fn parse_verify_json(val: &Value) -> VerifyReceipt {
    let bytes = serde_json::to_vec(val).expect("serialize verify JSON");
    VerifyReceipt::from_json_slice(&bytes).expect("parse verify receipt")
}

fn base_audit_json() -> Value {
    json!({
        "graph": {},
        "declarations": [],
        "kernelDeclarations": 10,
        "replayedDeclarations": 10,
        "checkedAlternateProofs": 0,
        "compilerOnlyNames": 0,
        "reachableDeclarations": 10,
        "axioms": [],
        "replay": true,
        "toolchain": "4.34.1",
        "guarantee": "ok",
        "vettedModules": [],
        "candidateFeatures": {}
    })
}

fn parse_audit_json(val: &Value) -> AuditReport {
    let bytes = serde_json::to_vec(val).expect("serialize audit JSON");
    AuditReport::from_json_slice(&bytes).expect("parse audit report")
}

#[test]
fn assert_verified_untainted_rejects_bad_schema_taint_status_and_replay() {
    let ok = parse_verify_json(&base_verified_json());
    assert_verified_untainted(&ok).expect("valid v3 untainted receipt");

    let mut bad_schema = base_verified_json();
    bad_schema["schema_version"] = json!(2);
    let err = assert_verified_untainted(&parse_verify_json(&bad_schema))
        .expect_err("non-v3 schema_version must fail");
    assert!(err.contains("schema_version 3"), "{err}");

    let mut tainted_reasons = base_verified_json();
    tainted_reasons["taint_reasons"] = json!(["skipped_audit"]);
    let err = assert_verified_untainted(&parse_verify_json(&tainted_reasons))
        .expect_err("non-empty taint_reasons must fail");
    assert!(err.contains("taint_reasons"), "{err}");

    for tainted_status in ["tainted_crate_verified", "tainted_selected_unit_verified"] {
        let mut bad_status = base_verified_json();
        bad_status["status"] = json!(tainted_status);
        let err = assert_verified_untainted(&parse_verify_json(&bad_status))
            .expect_err("tainted status must fail");
        assert!(err.contains("untainted verified status"), "{err}");
    }

    for bad_audit in [json!({"replay": false}), json!({})] {
        let mut no_replay = base_verified_json();
        no_replay["audit"] = bad_audit;
        let err = assert_verified_untainted(&parse_verify_json(&no_replay))
            .expect_err("missing or false audit.replay must fail");
        assert!(err.contains("audit.replay == true"), "{err}");
    }
}

#[test]
fn assert_rejected_enforces_schema_version_and_detail_substring() {
    let mut bad_schema = json!({
        "schema_version": 2,
        "taint_reasons": [],
        "status": "proof_failed",
        "phase": "audit",
        "detail": "type mismatch"
    });
    let err = assert_rejected(
        &parse_verify_json(&bad_schema),
        "proof_failed",
        Some("audit"),
        "type mismatch",
    )
    .expect_err("non-v3 failure receipt must fail");
    assert!(err.contains("schema_version 3"), "{err}");

    bad_schema["schema_version"] = json!(3);
    let parsed_v3 = parse_verify_json(&bad_schema);
    let err = assert_rejected(&parsed_v3, "proof_failed", Some("audit"), "missing_needle")
        .expect_err("missing detail substring must fail");
    assert!(err.contains("expected rejection detail"), "{err}");

    assert_rejected(&parsed_v3, "proof_failed", Some("audit"), "type mismatch")
        .expect("matching v3 failure receipt must pass");
}

#[test]
fn capture_and_audit_assertions_enforce_thresholds_and_status() {
    let cap_ok = CaptureStatus::from_json_slice(
        br#"{"status":"captured","capture":"/tmp/c.json","lean":"/tmp/C.lean",
             "selected_count":1,"census_count":1,"source_count":1}"#,
    )
    .expect("parse capture success");
    assert_captured(&cap_ok, 1).expect("exact min_selected must pass");
    let err = assert_captured(&cap_ok, 3).expect_err("below min_selected must fail");
    assert!(err.contains("at least 3 selected items"), "{err}");

    let cap_fail = CaptureStatus::from_json_slice(
        br#"{"status":"tool_failed","diagnostics":["bad"],"unsupported":[]}"#,
    )
    .expect("parse capture tool_failed");
    let err = assert_capture_rejected(&cap_fail, "unsupported", "bad")
        .expect_err("mismatched capture failure status must fail");
    assert!(err.contains("expected capture failure status"), "{err}");

    let cap_unsupported = CaptureStatus::from_json_slice(
        br#"{"status":"unsupported","diagnostics":["other"],"unsupported":[]}"#,
    )
    .expect("parse capture unsupported");
    let err = assert_capture_rejected(&cap_unsupported, "unsupported", "absent_token")
        .expect_err("missing diagnostic substring must fail");
    assert!(err.contains("expected capture diagnostic"), "{err}");
    assert_capture_rejected(&cap_unsupported, "unsupported", "other")
        .expect("matching diagnostic substring must pass");

    let mut audit_no_replay = base_audit_json();
    audit_no_replay["replay"] = json!(false);
    let err = assert_audit_passed(&parse_audit_json(&audit_no_replay), 10, &[])
        .expect_err("replay=false must fail");
    assert!(err.contains("replay == true"), "{err}");

    let mut audit_few_decls = base_audit_json();
    audit_few_decls["kernelDeclarations"] = json!(2);
    let err = assert_audit_passed(&parse_audit_json(&audit_few_decls), 5, &[])
        .expect_err("insufficient kernel declarations must fail");
    assert!(err.contains("at least 5 kernel declarations"), "{err}");
}

#[test]
fn corpora_bless_bounds_and_duplicate_case_names_reject() {
    let tmp = TempDir::new().expect("create temp dir");
    let file_path = tmp.path().join("corpus.rs");
    let original = "// === case: first ===\n//@ pass\n";
    fs::write(&file_path, original).expect("write fixture file");

    let patch = BlessPatch {
        file_path: file_path.clone(),
        line_idx: 2,
        replacement: "//@ pass".to_owned(),
    };
    let err = apply_bless_patches(&[patch]).expect_err("line_idx == lines.len() must fail");
    assert!(err.contains("out of bounds"), "{err}");
    assert_eq!(fs::read_to_string(&file_path).expect("reread"), original);

    let dup_corpus = "\
// === case: dup ===
//@ pass
pub fn a() {}
// === case: dup ===
//@ pass
pub fn b() {}
";
    let err = parse_fixture_file("demo", Path::new("dup.rs"), dup_corpus)
        .expect_err("duplicate case names must fail");
    assert!(err.contains("duplicate case name"), "{err}");
}

#[test]
fn process_supervisor_rejects_zero_timeout_and_relative_executable() {
    let err = ProcessSupervisor::new(Duration::ZERO).expect_err("zero timeout must be rejected");
    assert!(err.contains("timeout must be positive"), "{err}");

    let tmp = TempDir::new().expect("create temp dir");
    let supervisor = ProcessSupervisor::new(Duration::from_secs(1)).expect("valid supervisor");
    let inv = Invocation::new("relative_cmd", &[]);
    let log_dir = tmp.path().join("logs").join("cmd-0");
    let err = supervisor
        .run(&inv, tmp.path(), &log_dir, tmp.path())
        .expect_err("relative executable must be rejected");
    assert!(err.contains("tool path must be absolute"), "{err}");
}

#[test]
fn inspect_elf64_rejects_malformed_headers_and_truncated_program_headers() {
    let tmp = TempDir::new().expect("create temp dir");
    let valid = build_elf64_image(&Elf64Spec::default());

    let short_path = tmp.path().join("short.elf");
    fs::write(&short_path, vec![0u8; 63]).expect("write short file");
    let err = inspect_elf64(&short_path).expect_err("short file must fail");
    assert!(err.contains("not a valid ELF64-LE binary"), "{err}");

    let mut bad_magic = valid.clone();
    bad_magic[0..4].copy_from_slice(b"\x7fBAD");
    let bad_magic_path = tmp.path().join("bad_magic.elf");
    fs::write(&bad_magic_path, &bad_magic).expect("write bad magic");
    let err = inspect_elf64(&bad_magic_path).expect_err("bad magic must fail");
    assert!(err.contains("not a valid ELF64-LE binary"), "{err}");

    let mut elf32 = valid.clone();
    elf32[4] = 1;
    let elf32_path = tmp.path().join("elf32.elf");
    fs::write(&elf32_path, &elf32).expect("write elf32");
    let err = inspect_elf64(&elf32_path).expect_err("ELF32 class must fail");
    assert!(err.contains("not a valid ELF64-LE binary"), "{err}");

    let mut big_endian = valid.clone();
    big_endian[5] = 2;
    let be_path = tmp.path().join("be.elf");
    fs::write(&be_path, &big_endian).expect("write big-endian");
    let err = inspect_elf64(&be_path).expect_err("big-endian ELF must fail");
    assert!(err.contains("not a valid ELF64-LE binary"), "{err}");

    // Reject both undersized e_phentsize (< 56) and out-of-bounds table extent.
    let mut small_phentsize = valid.clone();
    small_phentsize[54..56].copy_from_slice(&32u16.to_le_bytes());
    let small_ph_path = tmp.path().join("small_phent.elf");
    fs::write(&small_ph_path, &small_phentsize).expect("write small phentsize");
    let err = inspect_elf64(&small_ph_path).expect_err("small e_phentsize must fail");
    assert!(err.contains("truncated ELF program headers"), "{err}");

    let mut oob_phnum = valid;
    oob_phnum[56..58].copy_from_slice(&10u16.to_le_bytes());
    let oob_ph_path = tmp.path().join("oob_phnum.elf");
    fs::write(&oob_ph_path, &oob_phnum).expect("write oob phnum");
    let err = inspect_elf64(&oob_ph_path).expect_err("truncated phdr table must fail");
    assert!(err.contains("truncated ELF program headers"), "{err}");
}

#[test]
fn workspace_add_store_package_rejects_duplicate_package_name() {
    let mut ws = WorkspaceBuilder::new("anneal-store-dup-", Duration::from_secs(5))
        .expect("create workspace builder");
    ws.add_store_package("pkg-dup", false, |_| Ok(())).expect("initial store package succeeds");
    let err = ws
        .add_store_package("pkg-dup", false, |_| Ok(()))
        .expect_err("duplicate store package must fail");
    assert!(err.contains("store package already exists"), "{err}");
}
