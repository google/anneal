// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `cargo_anneal::core::inspect::{strict_json, profile,
//! render}` and `cargo-anneal inspect` CLI flag validations.

#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    path::PathBuf,
    process::{Command, Stdio},
};

use cargo_anneal::{
    SPECIFICATION_MANIFEST_VERSION,
    core::inspect::{
        diff_receipts, parse_and_validate_receipt_with_max_bytes,
        profile::{
            ArtifactAxis, AssuranceProfile, AxiomAxis, ContainmentAxis, ReplayAxis, ScopeAxis,
            TaintAxis,
        },
        render::{
            ArtifactVerificationSummary, InspectFormat, InspectSection, RenderOptions, render_diff,
            render_inspection,
        },
        strict_json::{
            DEFAULT_MAX_RECEIPT_JSON_BYTES, MAX_CONFIGURABLE_RECEIPT_JSON_BYTES, MAX_JSON_DEPTH,
            ObjectCursor, StrictJsonDom, escape_json_pointer_token,
            validate_max_receipt_json_bytes,
        },
    },
    sha256_bytes, specification_manifest_sha256,
};
use serde_json::json;

fn cli_bin() -> PathBuf {
    for key in ["ANNEAL_CLI", "ANNEAL_TEST_CARGO_ANNEAL"] {
        if let Some(val) = env::var_os(key).filter(|v| !v.is_empty()) {
            return PathBuf::from(val);
        }
    }
    PathBuf::from(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"))
}

fn sample_receipt_bytes(extra_field: bool, with_taint: bool, timing_ms: u64) -> Vec<u8> {
    let req_sha = sha256_bytes(br#"{"schema_version":1}"#);
    let cap_sha = sha256_bytes(br#"{"schema_version":1,"crate_name":"demo"}"#);
    let src_sha = sha256_bytes(b"pub fn zero() -> u32 { 0 }\n");
    let mod_sha = "c".repeat(64);
    let spec_lean_sha = sha256_bytes(b"-- spec\n");
    let spec_sha = specification_manifest_sha256(
        "Spec.zero",
        &BTreeMap::from([("Spec".to_owned(), spec_lean_sha.clone())]),
    )
    .unwrap();
    let status = if with_taint { "tainted_crate_verified" } else { "crate_verified" };
    let taints: &[&str] = if with_taint { &["unsandboxed_elaboration"] } else { &[] };
    let sandbox = if with_taint { "none" } else { "linux_bwrap" };
    let deferred: &[&str] = if with_taint { &["hostile Lean elaborator effects"] } else { &[] };
    let mut obj = json!({
        "schema_version": 3, "status": status, "taint_reasons": taints,
        "elaboration_sandbox": sandbox, "experimental": false, "candidate_features": [],
        "request_sha256": req_sha, "capture_sha256": cap_sha,
        "capture_binary_sha256": "e".repeat(64), "model_manifest_sha256": mod_sha,
        "specification_manifest_version": SPECIFICATION_MANIFEST_VERSION,
        "specification_manifest_sha256": spec_sha,
        "toolchain_identity": {
            "sha256_locked": ["Trusted.MirAst"], "sha256_recorded": ["Init.Core"], "unhashed": []
        },
        "scope": { "kind": "crate" },
        "selected": [{ "def_id": 1, "path": "demo::zero", "body_index": 0 }],
        "census": [{
            "def_id": 1, "path": "demo::zero", "kind": "fn",
            "has_body": true, "selected": true, "required": true
        }],
        "sources": [{ "relative_path": "src/lib.rs", "sha256": src_sha }],
        "configuration": {
            "crate_root": "src/lib.rs", "crate_name": "demo", "crate_type": "lib",
            "panic": "unwind", "edition": "2024", "target": "x86_64-unknown-linux-gnu",
            "cfg": [], "env": {}, "opt_level": 0, "debug_assertions": false,
            "overflow_checks": false, "mir_preserve_ub": true, "pointer_bits": 64,
            "endian": "little", "declared_source_files": ["src/lib.rs"]
        },
        "timing_ms": { "capture": timing_ms, "proof_and_audit": 34, "total": timing_ms + 34 },
        "assumptions": ["Rust MIR semantics"],
        "deferred": deferred,
        "spec_warnings": []
    });
    obj["correspondence_provenance"] = json!({
        "schema_version": 1,
        "upstream_repository": "https://github.com/proofs-rs/lean-miri",
        "upstream_commit": "c92d1d97",
        "upstream_lean_toolchain": "leanprover/lean4:v4.34.1",
        "build_lean_toolchain": "leanprover/lean4:v4.34.1",
        "upstream_pin_sha256": "f".repeat(64),
        "sysroot_foundation_manifest_sha256": "f".repeat(64),
        "minirust_upstream": {
            "upstream_repository": "https://github.com/minirust/minirust",
            "upstream_commit": "d821c6e3a3d358fa8a556774dc12b4aa5d0d65ed",
            "upstream_pin_sha256": "f".repeat(64),
            "tarball_sha256": "f".repeat(64),
            "manifest_sha256": "f".repeat(64),
            "file_count": 1,
            "files": { "README.md": "f".repeat(64) }
        }
    });
    let audit_sources: Vec<_> = [
        ("Trusted.MirSemantics", "model", "1".repeat(64), "a"),
        ("Captured", "capture", "2".repeat(64), "b"),
        ("Spec", "specification", spec_lean_sha.clone(), "c"),
        ("Proof", "proof", "4".repeat(64), "d"),
        ("Expected", "expected", "5".repeat(64), "e"),
    ]
    .into_iter()
    .map(|(m, r, s, a)| {
        let h = a.repeat(64);
        json!({ "module": m, "role": r, "sourceSha256": s, "artifacts": [{ "sha256": h }] })
    })
    .collect();
    obj["audit"] = json!({
            "theorem": "Spec.zero_ok",
            "canonicalRoot": "Trusted.MirSemantics.CrateTheorem",
            "subject": "Captured.zero",
            "specification": "Spec.zero",
            "expected": "Trusted.MirSemantics.CrateTheorem",
            "graph": { "Init.Prelude": [] },
            "axioms": ["propext", "Classical.choice", "Quot.sound"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
            "replayedDeclarations": 5,
            "checkedAlternateProofs": 0,
            "auditMode": "strict",
            "kernelsPassed": ["lean4"],
            "kernelsSkipped": [],
            "paranoidQuorum": false,
            "subjectClosure": [{ "name": "Captured.zero", "module": "Captured" }],
            "modelClosure": [{
                "name": "Trusted.MirSemantics.CrateTheorem",
                "module": "Trusted.MirSemantics"
            }],
            "specificationClosure": [{ "name": "Spec.zero", "module": "Spec" }],
            "sources": audit_sources,
            "bindings": {
                "requestSha256": req_sha,
                "captureSha256": cap_sha,
                "modelManifestSha256": mod_sha,
                "specificationManifestSha256": spec_sha
            }
    });
    if extra_field {
        obj.as_object_mut().unwrap().insert("a/b~c".to_owned(), json!("ext"));
    }
    serde_json::to_vec(&obj).unwrap()
}

#[test]
fn strict_json_byte_caps_and_dom_rejections() {
    assert!(validate_max_receipt_json_bytes(0).unwrap_err().contains("at least 1"));
    let over = MAX_CONFIGURABLE_RECEIPT_JSON_BYTES as u64 + 1;
    assert!(validate_max_receipt_json_bytes(over).unwrap_err().contains("hard ceiling"));
    assert!(validate_max_receipt_json_bytes(u64::MAX).unwrap_err().contains("hard ceiling"));
    assert_eq!(validate_max_receipt_json_bytes(1).unwrap(), 1);
    assert_eq!(
        validate_max_receipt_json_bytes(DEFAULT_MAX_RECEIPT_JSON_BYTES as u64).unwrap(),
        DEFAULT_MAX_RECEIPT_JSON_BYTES
    );
    assert_eq!(
        validate_max_receipt_json_bytes(MAX_CONFIGURABLE_RECEIPT_JSON_BYTES as u64).unwrap(),
        MAX_CONFIGURABLE_RECEIPT_JSON_BYTES
    );

    assert!(StrictJsonDom::parse(&[0xff, 0xfe]).unwrap_err().contains("not valid UTF-8"));
    for dup in [
        br#"{"k":1,"k":2}"#.as_slice(),
        br#"{"outer":{"x":1,"x":2}}"#.as_slice(),
        br#"{"arr":[{"a":true,"a":false}]}"#.as_slice(),
    ] {
        assert!(StrictJsonDom::parse(dup).unwrap_err().contains("duplicate"));
    }
    assert!(StrictJsonDom::parse(br#"{"a":1} extra"#).unwrap_err().contains("trailing"));

    let max_ok = format!("{}{}", "[".repeat(MAX_JSON_DEPTH), "]".repeat(MAX_JSON_DEPTH));
    assert!(StrictJsonDom::parse(max_ok.as_bytes()).is_ok());
    let too_deep = format!("{}{}", "[".repeat(MAX_JSON_DEPTH + 1), "]".repeat(MAX_JSON_DEPTH + 1));
    assert!(StrictJsonDom::parse(too_deep.as_bytes()).unwrap_err().contains("depth"));

    let payload = br#"{"ok":true}"#;
    let err = StrictJsonDom::parse_with_max_bytes(payload, 5).unwrap_err();
    assert!(err.contains("5-byte cap (11 bytes)"), "unexpected err: {err}");
    assert_eq!(StrictJsonDom::parse_with_max_bytes(payload, payload.len()).unwrap()["ok"], true);
}

#[test]
fn object_cursor_pointers_typed_reads_and_unrecognized() {
    assert_eq!(escape_json_pointer_token(""), "");
    assert_eq!(escape_json_pointer_token("plain"), "plain");
    assert_eq!(escape_json_pointer_token("a/b~c"), "a~1b~0c");
    assert_eq!(escape_json_pointer_token("~/"), "~0~1");

    let dom = StrictJsonDom::parse(
        br#"{
            "s":"hi","os":null,"b":true,"u":7,"ou":null,
            "arr":[1],"oarr":null,"sarr":["x","y"],
            "bad_sarr":["x",3],
            "obj":{"nested_k":9,"m~n/p":1},
            "oobj":null,"opaque":{"any":1},
            "z_extra":2,"a/b~c":3
        }"#,
    )
    .unwrap();
    let mut cur = ObjectCursor::root(dom.as_object().unwrap());
    assert_eq!(cur.req("s").unwrap(), "hi");
    assert_eq!(cur.req_str("s").unwrap(), "hi");
    assert_eq!(cur.opt_str("os").unwrap(), None);
    assert_eq!(cur.opt_str("absent").unwrap(), None);
    assert!(cur.req_bool("b").unwrap());
    assert_eq!(cur.req_u64("u").unwrap(), 7);
    assert_eq!(cur.opt_u64("ou").unwrap(), None);
    assert_eq!(cur.req_array("arr").unwrap().len(), 1);
    assert!(cur.opt_array("oarr").unwrap().is_none());
    assert_eq!(cur.req_str_array("sarr").unwrap(), vec!["x", "y"]);
    assert!(cur.opt_obj("oobj").unwrap().is_none());
    cur.mark_visited("opaque");

    assert!(cur.req("missing").unwrap_err().contains("missing required field `/missing`"));
    assert!(cur.req_str("u").unwrap_err().contains("`/u` must be a string"));
    assert!(cur.opt_str("u").unwrap_err().contains("`/u` must be a string or null"));
    assert!(cur.req_bool("u").unwrap_err().contains("`/u` must be a boolean"));
    assert!(cur.req_u64("s").unwrap_err().contains("`/s` must be a non-negative integer"));
    assert!(cur.opt_u64("s").unwrap_err().contains("`/s` must be a non-negative integer"));
    assert!(cur.req_array("s").unwrap_err().contains("`/s` must be an array"));
    assert!(cur.opt_array("s").unwrap_err().contains("`/s` must be an array"));
    assert!(cur.req_str_array("bad_sarr").unwrap_err().contains("`/bad_sarr/1` must be a string"));
    assert!(cur.req_obj("s").unwrap_err().contains("`/s` must be an object"));
    assert!(cur.opt_obj("s").unwrap_err().contains("`/s` must be an object"));

    let nested_map = cur.req_obj("obj").unwrap();
    let mut nested = ObjectCursor::nested("/obj", nested_map);
    assert_eq!(nested.req_u64("nested_k").unwrap(), 9);

    let mut unknown = Vec::new();
    cur.collect_unrecognized(&mut unknown);
    nested.collect_unrecognized(&mut unknown);
    assert_eq!(unknown, vec!["/a~1b~0c", "/z_extra", "/obj/m~0n~1p"]);
}

#[test]
fn assurance_profile_serde_render_inspection_and_diff() {
    let prof_a = AssuranceProfile {
        taint: TaintAxis::Tainted { reasons: vec!["sorry_used".to_owned()] },
        scope: ScopeAxis::WholeCrate {
            selected_bodies: 2,
            census_items: 5,
            excluded_traits: vec!["core::fmt::Debug".to_owned()],
            excluded_items: 1,
        },
        containment: ContainmentAxis::Sandboxed { mode: "linux_bwrap".to_owned() },
        replay: ReplayAxis::MultiKernel {
            replayed_declarations: 42,
            kernels_passed: vec!["lean4".to_owned(), "nanoda".to_owned()],
            kernels_skipped: vec!["con_leche".to_owned()],
        },
        axioms: AxiomAxis::ContainsSorry { axioms: vec!["sorryAx".to_owned()], sorry_count: 1 },
        artifacts: ArtifactAxis::VerifiedLocal { path: "/tmp/art".to_owned(), checked_files: 4 },
    };
    let json_a = serde_json::to_value(&prof_a).unwrap();
    assert_eq!(json_a["taint"]["kind"], "tainted");
    assert_eq!(json_a["scope"]["kind"], "whole_crate");
    assert_eq!(json_a["scope"]["excluded_items"], 1);
    assert_eq!(json_a["replay"]["kind"], "multi_kernel");
    assert_eq!(json_a["axioms"]["kind"], "contains_sorry");
    assert_eq!(json_a["artifacts"]["kind"], "verified_local");

    let prof_b = AssuranceProfile {
        taint: TaintAxis::Untainted,
        scope: ScopeAxis::SelectedUnits {
            roots: 1,
            instantiations: 2,
            selected_bodies: 3,
            census_items: 4,
        },
        containment: ContainmentAxis::Unsandboxed,
        replay: ReplayAxis::SingleKernel { replayed_declarations: 9 },
        axioms: AxiomAxis::StrictFoundation { axioms: vec!["propext".to_owned()] },
        artifacts: ArtifactAxis::RetainedPathRecorded { path: "art".to_owned() },
    };
    let json_b = serde_json::to_value(&prof_b).unwrap();
    assert_eq!(json_b["scope"]["kind"], "selected_units");
    assert_eq!(json_b["containment"]["kind"], "unsandboxed");
    assert_eq!(json_b["artifacts"]["kind"], "retained_path_recorded");

    let prof_c = AssuranceProfile {
        taint: TaintAxis::Untainted,
        scope: ScopeAxis::Failed { status: "unsupported".to_owned() },
        containment: ContainmentAxis::Unknown,
        replay: ReplayAxis::NotReached,
        axioms: AxiomAxis::Unexpected { axioms: vec!["EvilAx".to_owned()] },
        artifacts: ArtifactAxis::Omitted,
    };
    let json_c = serde_json::to_value(&prof_c).unwrap();
    assert_eq!(json_c["scope"]["kind"], "failed");
    assert_eq!(json_c["axioms"]["kind"], "unexpected");
    assert_eq!(json_c["artifacts"]["kind"], "omitted");

    let base_bytes = sample_receipt_bytes(false, false, 12);
    let head_bytes = sample_receipt_bytes(true, true, 25);
    let base = parse_and_validate_receipt_with_max_bytes(&base_bytes, 1024 * 1024).unwrap();
    let head = parse_and_validate_receipt_with_max_bytes(&head_bytes, 1024 * 1024).unwrap();
    assert!(base.invariant_violations.is_empty(), "{:?}", base.invariant_violations);
    assert!(head.invariant_violations.is_empty(), "{:?}", head.invariant_violations);
    assert_eq!(head.unrecognized_fields, vec!["/a~1b~0c"]);

    let art = ArtifactVerificationSummary {
        directory: "/tmp/art".to_owned(),
        exact_match: false,
        checked_files: 3,
        failures: vec!["missing request.json".to_owned()],
    };
    let policy = vec!["unmodeled feature violation".to_owned()];

    let full_opts = RenderOptions {
        format: InspectFormat::Human,
        full_digests: true,
        sections: Some(BTreeSet::from([InspectSection::Digests, InspectSection::UnknownFields])),
        ..RenderOptions::default()
    };
    let human_filtered = render_inspection(&head, Some(&art), &policy, &full_opts);
    assert!(human_filtered.contains(&"e".repeat(64)));
    assert!(human_filtered.contains("Unrecognized Fields (1): /a~1b~0c"));
    assert!(human_filtered.contains("Artifacts Check: FAIL (3 files verified"));
    assert!(human_filtered.contains("Policy Violations:\n  ! unmodeled feature violation"));
    assert!(!human_filtered.contains("Assurance Profile:"));

    let quiet_opts =
        RenderOptions { format: InspectFormat::Human, quiet: true, ..RenderOptions::default() };
    let human_quiet = render_inspection(&head, None, &[], &quiet_opts);
    assert!(human_quiet.contains("Anneal Receipt v3:"));
    assert!(!human_quiet.contains("Digests:"));

    for fmt in [InspectFormat::Ledger, InspectFormat::Markdown, InspectFormat::Json] {
        let out = render_inspection(
            &head,
            Some(&art),
            &policy,
            &RenderOptions { format: fmt, ..RenderOptions::default() },
        );
        assert!(out.contains("/a~1b~0c"), "missing pointer in {fmt:?}: {out}");
    }

    let diff = diff_receipts(&base, &head, true);
    assert!(diff.has_regressions);
    for (fmt, needle) in [
        (InspectFormat::Human, "[Tier A REGRESSION] taint_reasons"),
        (InspectFormat::Ledger, "tier_a_regression: taint_reasons"),
        (InspectFormat::Markdown, "Tier A (Regression) | `taint_reasons`"),
        (InspectFormat::Json, "\"taint_reasons\""),
    ] {
        let rendered =
            render_diff(&diff, &RenderOptions { format: fmt, ..RenderOptions::default() });
        assert!(rendered.contains(needle), "missing `{needle}` in {fmt:?}: {rendered}");
    }
}

#[test]
fn inspect_cli_flag_rejections_exit_2() {
    let bin = cli_bin();
    for (args, needle) in [
        (&["--max-receipt-bytes", "0", "missing.json"][..], "at least 1"),
        (&["--max-receipt-bytes", "1073741825", "missing.json"][..], "hard ceiling"),
        (&["--allowed-unstable-features", "BadName", "missing.json"][..], "invalid feature name"),
        (&["--allow-anneal-unstable", "1bad", "missing.json"][..], "invalid feature name"),
        (&["--diff", "-", "-"][..], "cannot read both"),
        (&["--diff", "a.json", "b.json", "--verify-artifacts", "/tmp"][..], "cannot be used with"),
        (&["--diff", "a.json", "b.json", "--section", "summary"][..], "cannot be used with"),
    ] {
        let out = Command::new(&bin)
            .arg("inspect")
            .args(args)
            .stdin(Stdio::null())
            .output()
            .expect("spawn cargo-anneal-test-bin inspect");
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for {args:?}, got {:?}; stderr={}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(needle), "expected {needle:?} in stderr for {args:?}: {stderr}");
    }
}
