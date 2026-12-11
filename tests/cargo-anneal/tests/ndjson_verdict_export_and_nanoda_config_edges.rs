// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust unit-scale boundary tests for `NdjsonAuditVerdict` schema/checks,
//! `build_nanoda_config_json`, and `render_leanexport_name`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use cargo_anneal::{
    Failure, ImportEdge,
    ndjson_comparator::{
        CanonicalArena, ClosureEntry, NdjsonAuditVerdict, NdjsonTimingMs, PINNED_INIT_PRIMITIVES,
        STANDARD_PERMITTED_AXIOMS, SkippedKernel, build_nanoda_config_json, render_leanexport_name,
        validate_ndjson_verdict,
    },
};
use serde_json::{Value, json};

fn hex64(ch: char) -> String {
    std::iter::repeat_n(ch, 64).collect()
}

fn valid_verdict() -> NdjsonAuditVerdict {
    let mut graph = BTreeMap::new();
    graph.insert("Captured".to_owned(), Vec::new());
    graph.insert("Trusted.MirSemantics".to_owned(), Vec::new());
    graph.insert("Spec".to_owned(), Vec::new());

    NdjsonAuditVerdict {
        audit_mode: "ndjson_comparator".to_owned(),
        theorem: "Proof.verify".to_owned(),
        canonical_root: "Trusted.MirSemantics.UnitTheorem".to_owned(),
        subject: "Captured.program".to_owned(),
        specification: "Spec.specs".to_owned(),
        graph,
        expected: "Expected.claim".to_owned(),
        axioms: vec!["Classical.choice".to_owned(), "propext".to_owned()],
        sorry_declarations: Vec::new(),
        replay: true,
        exact_type: true,
        replayed_declarations: 12,
        expected_cone_declarations: 5,
        pinned_primitives_count: PINNED_INIT_PRIMITIVES.len(),
        sysroot_pinned_declarations: 3,
        expected_cone_sha256: hex64('0'),
        proof_ndjson_sha256: hex64('1'),
        init_primitives_sha256: hex64('2'),
        sysroot_pins_sha256: hex64('3'),
        leanexport_sha256: hex64('4'),
        nanoda_bin_sha256: hex64('5'),
        con_ron_sha256: hex64('6'),
        con_leche_sha256: None,
        lean4lean_sha256: None,
        kernels_passed: vec!["con-ron".to_owned()],
        kernels_skipped: Vec::new(),
        paranoid_quorum: false,
        timing_ms: NdjsonTimingMs::default(),
        subject_closure: vec![ClosureEntry {
            name: "Captured.program".to_owned(),
            module: "Captured".to_owned(),
        }],
        model_closure: vec![ClosureEntry {
            name: "Trusted.MirSemantics.UnitTheorem".to_owned(),
            module: "Trusted.MirSemantics".to_owned(),
        }],
        specification_closure: vec![ClosureEntry {
            name: "Spec.specs".to_owned(),
            module: "Spec".to_owned(),
        }],
    }
}

fn validate_default(
    verdict: &NdjsonAuditVerdict,
    allow_sorry_in_proof: bool,
    require_nanoda: bool,
) -> Result<(), Failure> {
    validate_ndjson_verdict(
        verdict,
        "Proof.verify",
        "Trusted.MirSemantics.UnitTheorem",
        "Captured.program",
        "Spec.specs",
        "Expected.claim",
        allow_sorry_in_proof,
        require_nanoda,
    )
}

fn assert_rejects(
    verdict: &NdjsonAuditVerdict,
    allow_sorry_in_proof: bool,
    require_nanoda: bool,
    expected_code: i32,
    needles: &[&str],
) {
    let err = validate_default(verdict, allow_sorry_in_proof, require_nanoda)
        .expect_err("expected verdict validation failure");
    assert_eq!(err.code, expected_code, "unexpected error code: {err:?}");
    assert_eq!(err.phase, "ndjson-comparator", "unexpected phase: {err:?}");
    for needle in needles {
        assert!(
            err.message.contains(needle),
            "expected {needle:?} in error message, got {:?}",
            err.message
        );
    }
}

#[test]
fn validate_verdict_mode_replay_claims_and_primitive_count() {
    validate_default(&valid_verdict(), false, false).expect("baseline passes");

    let mut bad_mode = valid_verdict();
    bad_mode.audit_mode = "legacy".to_owned();
    assert_rejects(&bad_mode, false, false, 2, &["unexpected auditMode"]);

    for (replay, exact_type) in [(false, true), (true, false)] {
        let mut v = valid_verdict();
        v.replay = replay;
        v.exact_type = exact_type;
        assert_rejects(&v, false, false, 1, &["replay and exactType"]);
    }

    let mut zero_replayed = valid_verdict();
    zero_replayed.replayed_declarations = 0;
    assert_rejects(&zero_replayed, false, false, 1, &["zero replayed declarations"]);

    type ClaimMutator = (&'static str, fn(&mut NdjsonAuditVerdict));
    let claim_mutators: [ClaimMutator; 5] = [
        ("theorem", |v| v.theorem = "Proof.other".to_owned()),
        ("canonical_root", |v| v.canonical_root = "Trusted.Other".to_owned()),
        ("subject", |v| v.subject = "Captured.other".to_owned()),
        ("specification", |v| v.specification = "Spec.other".to_owned()),
        ("expected", |v| v.expected = "Expected.other".to_owned()),
    ];
    for (field, mutate) in claim_mutators {
        let mut v = valid_verdict();
        mutate(&mut v);
        assert_rejects(&v, false, false, 1, &["claim identities differ"]);
        let _ = field;
    }

    for bad_count in [PINNED_INIT_PRIMITIVES.len() - 1, PINNED_INIT_PRIMITIVES.len() + 1] {
        let mut v = valid_verdict();
        v.pinned_primitives_count = bad_count;
        assert_rejects(&v, false, false, 1, &["pinned primitives", &bad_count.to_string()]);
    }
}

#[test]
fn validate_verdict_digests_and_closures() {
    type DigestSetter = (&'static str, fn(&mut NdjsonAuditVerdict, String));
    let required_digest_fields: [DigestSetter; 7] = [
        ("expectedConeSha256", |v, s| v.expected_cone_sha256 = s),
        ("proofNdjsonSha256", |v, s| v.proof_ndjson_sha256 = s),
        ("initPrimitivesSha256", |v, s| v.init_primitives_sha256 = s),
        ("sysrootPinsSha256", |v, s| v.sysroot_pins_sha256 = s),
        ("leanexportSha256", |v, s| v.leanexport_sha256 = s),
        ("nanodaBinSha256", |v, s| v.nanoda_bin_sha256 = s),
        ("conRonSha256", |v, s| v.con_ron_sha256 = s),
    ];
    let bad_shas = [hex64('A'), "0".repeat(63), "0".repeat(65), format!("{}g", "0".repeat(63))];
    for (label, set_digest) in required_digest_fields {
        for bad in &bad_shas {
            let mut v = valid_verdict();
            set_digest(&mut v, bad.clone());
            assert_rejects(&v, false, false, 2, &[label]);
        }
    }

    // Optional kernel digests validate syntax even when paranoid_quorum is off.
    let mut bad_con_leche = valid_verdict();
    bad_con_leche.con_leche_sha256 = Some(hex64('F'));
    assert_rejects(&bad_con_leche, false, false, 2, &["malformed conLecheSha256"]);

    let mut bad_lean4lean = valid_verdict();
    bad_lean4lean.lean4lean_sha256 = Some("abc".to_owned());
    assert_rejects(&bad_lean4lean, false, false, 2, &["malformed lean4leanSha256"]);

    type ClosureAccessor = (&'static str, fn(&mut NdjsonAuditVerdict) -> &mut Vec<ClosureEntry>);
    let closure_accessors: [ClosureAccessor; 3] = [
        ("subjectClosure", |v| &mut v.subject_closure),
        ("modelClosure", |v| &mut v.model_closure),
        ("specificationClosure", |v| &mut v.specification_closure),
    ];
    for (label, access) in closure_accessors {
        let mut empty = valid_verdict();
        access(&mut empty).clear();
        assert_rejects(&empty, false, false, 1, &["empty or malformed", label]);

        let mut blank_name = valid_verdict();
        access(&mut blank_name)[0].name.clear();
        assert_rejects(&blank_name, false, false, 1, &["empty or malformed", label]);

        let mut blank_mod = valid_verdict();
        access(&mut blank_mod)[0].module.clear();
        assert_rejects(&blank_mod, false, false, 1, &["empty or malformed", label]);

        let mut missing_node = valid_verdict();
        access(&mut missing_node)[0].module = "Unadmitted.Mod".to_owned();
        assert_rejects(&missing_node, false, false, 1, &[label, "Unadmitted.Mod", "absent"]);
    }
}

#[test]
fn validate_verdict_axioms_sorry_and_kernel_quorum() {
    let mut dup_ax = valid_verdict();
    dup_ax.axioms = vec!["Classical.choice".to_owned(), "Classical.choice".to_owned()];
    assert_rejects(&dup_ax, false, false, 1, &["duplicate", "Classical.choice"]);

    let mut evil_ax = valid_verdict();
    evil_ax.axioms.push("Evil.customAx".to_owned());
    assert_rejects(&evil_ax, false, false, 1, &["unpermitted", "Evil.customAx"]);

    let mut sorry_disallowed = valid_verdict();
    sorry_disallowed.axioms.push("sorryAx".to_owned());
    assert_rejects(&sorry_disallowed, false, false, 1, &["unpermitted", "sorryAx"]);

    let mut empty_sorry_decl = valid_verdict();
    empty_sorry_decl.sorry_declarations = vec![String::new()];
    assert_rejects(&empty_sorry_decl, true, false, 1, &["malformed entry in sorryDeclarations"]);

    let mut unexpected_sorry_decl = valid_verdict();
    unexpected_sorry_decl.sorry_declarations = vec!["Proof.wip".to_owned()];
    assert_rejects(&unexpected_sorry_decl, false, false, 1, &["unexpected sorryDeclarations"]);
    assert_rejects(&unexpected_sorry_decl, true, false, 1, &["sorryAx", "sorryDeclarations"]);

    let mut missing_sorry_decl = valid_verdict();
    missing_sorry_decl.axioms.push("sorryAx".to_owned());
    assert_rejects(&missing_sorry_decl, true, false, 1, &["sorryAx", "sorryDeclarations"]);

    // With sorryAx active, nanoda_bin replaces con-ron.
    let mut sorry_without_nanoda = valid_verdict();
    sorry_without_nanoda.axioms.push("sorryAx".to_owned());
    sorry_without_nanoda.sorry_declarations = vec!["Proof.wip".to_owned()];
    assert_rejects(&sorry_without_nanoda, true, false, 1, &["nanoda_bin kernel check missing"]);

    let mut sorry_with_nanoda = sorry_without_nanoda;
    sorry_with_nanoda.kernels_passed = vec!["nanoda_bin".to_owned()];
    validate_default(&sorry_with_nanoda, true, false).expect("nanoda_bin suffices with sorryAx");

    // Without sorryAx, con-ron is required; require_nanoda adds nanoda_bin.
    let mut missing_con_ron = valid_verdict();
    missing_con_ron.kernels_passed = vec!["nanoda_bin".to_owned()];
    assert_rejects(&missing_con_ron, false, false, 1, &["con-ron kernel check missing"]);
    assert_rejects(&valid_verdict(), false, true, 1, &["nanoda_bin kernel check missing"]);

    // Progressive paranoid_quorum gates.
    let mut pq = valid_verdict();
    pq.paranoid_quorum = true;
    assert_rejects(&pq, false, false, 1, &["nanoda_bin kernel check missing"]);

    pq.kernels_passed.push("nanoda_bin".to_owned());
    assert_rejects(&pq, false, false, 1, &["lean4lean quorum check missing"]);

    pq.kernels_passed.push("lean4lean".to_owned());
    assert_rejects(&pq, false, false, 2, &["missing lean4leanSha256"]);

    pq.lean4lean_sha256 = Some(hex64('7'));
    assert_rejects(&pq, false, false, 1, &["con-leche quorum check missing"]);

    pq.kernels_passed.push("con-leche".to_owned());
    assert_rejects(&pq, false, false, 2, &["missing conLecheSha256"]);

    pq.con_leche_sha256 = Some(hex64('8'));
    validate_default(&pq, false, false).expect("full paranoid quorum succeeds");

    // With sorryAx active under paranoid_quorum, con-leche checks are skipped.
    pq.axioms.push("sorryAx".to_owned());
    pq.sorry_declarations = vec!["Proof.wip".to_owned()];
    pq.kernels_passed = vec!["nanoda_bin".to_owned(), "lean4lean".to_owned()];
    pq.con_leche_sha256 = None;
    validate_default(&pq, true, false).expect("paranoid sorryAx skips con-leche");
}

#[test]
fn ndjson_verdict_strict_deny_unknown_fields_and_roundtrip() {
    let base = valid_verdict();
    let v_json = serde_json::to_value(&base).expect("serialize verdict");
    let obj = v_json.as_object().expect("verdict JSON object");
    assert!(obj.contains_key("auditMode"));
    assert!(obj.contains_key("pinnedPrimitivesCount"));
    assert!(!obj.contains_key("conLecheSha256"));
    assert!(!obj.contains_key("lean4leanSha256"));
    assert!(!obj.contains_key("kernelsSkipped"));

    let decoded: NdjsonAuditVerdict = serde_json::from_value(v_json.clone()).expect("roundtrip");
    assert_eq!(decoded, base);

    // Populated graph edges and skipped kernels roundtrip faithfully.
    let mut with_meta = valid_verdict();
    with_meta
        .kernels_skipped
        .push(SkippedKernel { kernel: "con-leche".to_owned(), reason: "not enabled".to_owned() });
    with_meta.graph.get_mut("Captured").unwrap().push(ImportEdge {
        module: "Trusted.MirSemantics".to_owned(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    });
    let meta_json = serde_json::to_value(&with_meta).expect("serialize populated verdict");
    assert_eq!(serde_json::from_value::<NdjsonAuditVerdict>(meta_json.clone()).unwrap(), with_meta);

    // Unknown fields at root and every nested schema must be rejected.
    let mut top_extra = v_json.clone();
    top_extra.as_object_mut().unwrap().insert("injected".to_owned(), json!(true));
    let err = serde_json::from_value::<NdjsonAuditVerdict>(top_extra).unwrap_err().to_string();
    assert!(err.contains("unknown field"), "{err}");

    let mut timing_extra = v_json.clone();
    timing_extra["timingMs"].as_object_mut().unwrap().insert("extraMs".to_owned(), json!(1));
    let err = serde_json::from_value::<NdjsonAuditVerdict>(timing_extra).unwrap_err().to_string();
    assert!(err.contains("unknown field"), "{err}");

    let mut closure_extra = v_json.clone();
    closure_extra["subjectClosure"][0]
        .as_object_mut()
        .unwrap()
        .insert("extra".to_owned(), json!("x"));
    let err = serde_json::from_value::<NdjsonAuditVerdict>(closure_extra).unwrap_err().to_string();
    assert!(err.contains("unknown field"), "{err}");

    let mut skipped_extra = meta_json.clone();
    skipped_extra["kernelsSkipped"][0]
        .as_object_mut()
        .unwrap()
        .insert("extra".to_owned(), json!(1));
    let err = serde_json::from_value::<NdjsonAuditVerdict>(skipped_extra).unwrap_err().to_string();
    assert!(err.contains("unknown field"), "{err}");

    let mut edge_extra = meta_json;
    edge_extra["graph"]["Captured"][0]
        .as_object_mut()
        .unwrap()
        .insert("extra".to_owned(), json!(false));
    let err = serde_json::from_value::<NdjsonAuditVerdict>(edge_extra).unwrap_err().to_string();
    assert!(err.contains("unknown field"), "{err}");
}

#[test]
fn build_nanoda_config_and_render_leanexport_name_edges() {
    let cfg_strict = build_nanoda_config_json("/tmp/proof.ndjson", false, 0);
    assert_eq!(cfg_strict["use_stdin"], false);
    assert_eq!(cfg_strict["export_file_path"], "/tmp/proof.ndjson");
    assert_eq!(cfg_strict["unpermitted_axiom_hard_error"], true);
    assert_eq!(cfg_strict["nat_extension"], true);
    assert_eq!(cfg_strict["string_extension"], true);
    assert_eq!(cfg_strict["num_threads"], 1);
    let expected_std: Vec<Value> = STANDARD_PERMITTED_AXIOMS.iter().map(|s| json!(s)).collect();
    assert_eq!(cfg_strict["permitted_axioms"], Value::Array(expected_std));

    let cfg_sorry = build_nanoda_config_json("/tmp/wip.ndjson", true, 6);
    assert_eq!(cfg_sorry["num_threads"], 6);
    let mut expected_sorry: Vec<Value> =
        STANDARD_PERMITTED_AXIOMS.iter().map(|s| json!(s)).collect();
    expected_sorry.push(json!("sorryAx"));
    assert_eq!(cfg_sorry["permitted_axioms"], Value::Array(expected_sorry));

    let mut arena = CanonicalArena::new();
    let cases = [
        ("Expected.claim", Some("Expected.claim")),
        ("Foo._bar'1!?", Some("Foo._bar'1!?")),
        ("Nat.add.#0.#42", Some("Nat.add.0.42")),
        ("_private.Proof.#0.helper", Some("_private.Proof.0.helper")),
        ("_", Some("\u{00ab}_\u{00bb}")),
        ("", Some("\u{00ab}\u{00bb}")),
        ("foo-bar", Some("\u{00ab}foo-bar\u{00bb}")),
        ("1abc", Some("\u{00ab}1abc\u{00bb}")),
        ("a b", Some("\u{00ab}a b\u{00bb}")),
        ("#anon", None),
        ("#0", None),
        ("#7.Foo", None),
        ("bad\u{00ab}name", None),
        ("bad\u{00bb}name", None),
        ("bad\nname", None),
        ("bad\rname", None),
    ];
    for (encoded, expected) in cases {
        let id = arena.intern_encoded_name(encoded);
        assert_eq!(
            render_leanexport_name(&arena, id).as_deref(),
            expected,
            "mismatch for {encoded:?}"
        );
    }
}
