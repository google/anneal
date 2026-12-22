// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeMap, io::BufReader};

use cargo_anneal::{
    ClosureEntry, Failure, NdjsonAuditVerdict, PINNED_INIT_PRIMITIVES, STANDARD_PERMITTED_AXIOMS,
    ndjson_comparator::{
        CanonicalArena, NdjsonTimingMs, TargetConstOrigin, TargetOriginRole,
        build_nanoda_config_json, parse_ndjson_reader, plan_expected_export,
        plan_sysroot_pin_export, render_leanexport_name, validate_ndjson_verdict,
    },
};
use serde_json::json;

const META: &str = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"#,
    r#""format":{"version":"3.1.0"},"lean":{"#,
    r#""githash":"0000000000000000000000000000000000000000","version":"4.35.0"}}}"#,
);

fn ndjson_def(nid: u32, val_expr: u32) -> String {
    json!({"def": {"all": [nid], "hints": "abbrev", "levelParams": [],
        "name": nid, "safety": "safe", "type": 0, "value": val_expr}})
    .to_string()
}

fn base_verdict() -> NdjsonAuditVerdict {
    let z = "0".repeat(64);
    let cl = |n: &str, m: &str| vec![ClosureEntry { name: n.into(), module: m.into() }];
    NdjsonAuditVerdict {
        audit_mode: "ndjson_comparator".into(),
        theorem: "Proof.verify".into(),
        canonical_root: "Trusted.MirSemantics.UnitTheorem".into(),
        subject: "Captured.program".into(),
        specification: "Spec.specs".into(),
        graph: BTreeMap::from([
            ("Captured".into(), vec![]),
            ("Spec".into(), vec![]),
            ("Trusted.MirSemantics".into(), vec![]),
        ]),
        expected: "Expected.claim".into(),
        axioms: vec![],
        sorry_declarations: vec![],
        replay: true,
        exact_type: true,
        replayed_declarations: 6,
        expected_cone_declarations: 5,
        pinned_primitives_count: PINNED_INIT_PRIMITIVES.len(),
        sysroot_pinned_declarations: 0,
        expected_cone_sha256: z.clone(),
        proof_ndjson_sha256: z.clone(),
        init_primitives_sha256: z.clone(),
        sysroot_pins_sha256: z.clone(),
        leanexport_sha256: z.clone(),
        nanoda_bin_sha256: z.clone(),
        con_ron_sha256: z,
        con_leche_sha256: None,
        lean4lean_sha256: None,
        kernels_passed: vec!["con-ron".into()],
        kernels_skipped: vec![],
        paranoid_quorum: false,
        timing_ms: NdjsonTimingMs::default(),
        subject_closure: cl("Captured.program", "Captured"),
        model_closure: cl("Trusted.MirSemantics.UnitTheorem", "Trusted.MirSemantics"),
        specification_closure: cl("Spec.specs", "Spec"),
    }
}

fn check(v: &NdjsonAuditVerdict, allow_sorry: bool, require_nanoda: bool) -> Result<(), Failure> {
    validate_ndjson_verdict(
        v,
        "Proof.verify",
        "Trusted.MirSemantics.UnitTheorem",
        "Captured.program",
        "Spec.specs",
        "Expected.claim",
        allow_sorry,
        require_nanoda,
    )
}

fn assert_err(
    label: &str,
    v: &NdjsonAuditVerdict,
    allow_sorry: bool,
    require_nanoda: bool,
    code: i32,
    needle: &str,
) {
    let err = check(v, allow_sorry, require_nanoda)
        .expect_err(&format!("{label}: expected error containing `{needle}`"));
    assert_eq!(err.code, code, "{label}: code mismatch ({err})");
    assert_eq!(err.phase, "ndjson-comparator", "{label}: phase mismatch ({err})");
    assert!(err.message.contains(needle), "{label}: missing `{needle}` in `{err}`");
}

#[test]
fn validate_ndjson_verdict_enforces_full_schema_closure_axiom_and_quorum_matrix() {
    type VerdictMut = fn(&mut NdjsonAuditVerdict);
    type ShaSetter = fn(&mut NdjsonAuditVerdict, String);
    type ClosurePick = fn(&mut NdjsonAuditVerdict) -> &mut Vec<ClosureEntry>;

    let hex1 = "1".repeat(64);
    let base = base_verdict();

    // Positive controls across standard, unpinned, `sorryAx`, and quorum modes.
    check(&base, false, false).unwrap();

    let mut unpinned = base.clone();
    unpinned.kernels_passed.push("nanoda_bin".into());
    unpinned.con_ron_sha256 = "a".repeat(64);
    check(&unpinned, false, true).unwrap();

    let mut with_sorry_ax = base.clone();
    with_sorry_ax.axioms = vec!["sorryAx".into()];
    with_sorry_ax.sorry_declarations = vec!["Proof.verify".into()];
    with_sorry_ax.kernels_passed = vec!["nanoda_bin".into()];
    check(&with_sorry_ax, true, false).unwrap();
    check(&with_sorry_ax, true, true).unwrap();

    let mut quorum = unpinned.clone();
    quorum.paranoid_quorum = true;
    quorum.kernels_passed.extend(["con-leche".into(), "lean4lean".into()]);
    quorum.con_leche_sha256 = Some(hex1.clone());
    quorum.lean4lean_sha256 = Some(hex1.clone());
    check(&quorum, false, false).unwrap();

    let mut sorry_quorum = with_sorry_ax.clone();
    sorry_quorum.paranoid_quorum = true;
    sorry_quorum.kernels_passed.push("lean4lean".into());
    sorry_quorum.lean4lean_sha256 = Some(hex1);
    check(&sorry_quorum, true, false).unwrap();

    let mut v = base.clone();
    v.audit_mode = "legacy".into();
    assert_err("audit_mode", &v, false, false, 2, "unexpected auditMode");

    let scalar_cases: [(&str, VerdictMut, &str); 9] = [
        ("replay-false", |v| v.replay = false, "replay and exactType"),
        ("exact-type-false", |v| v.exact_type = false, "replay and exactType"),
        ("zero-replayed", |v| v.replayed_declarations = 0, "zero replayed"),
        ("theorem", |v| v.theorem = "Proof.other".into(), "claim identities differ"),
        ("root", |v| v.canonical_root = "Trusted.Other".into(), "claim identities differ"),
        ("subject", |v| v.subject = "Captured.other".into(), "claim identities differ"),
        ("spec", |v| v.specification = "Spec.other".into(), "claim identities differ"),
        ("expected", |v| v.expected = "Expected.other".into(), "claim identities differ"),
        ("pinned-cnt", |v| v.pinned_primitives_count -= 1, "pinned primitives"),
    ];
    for (label, mutate, needle) in scalar_cases {
        let mut bad = base.clone();
        mutate(&mut bad);
        assert_err(label, &bad, false, false, 1, needle);
    }

    let sha_cases: [(&str, ShaSetter); 7] = [
        ("expectedConeSha256", |v, s| v.expected_cone_sha256 = s),
        ("proofNdjsonSha256", |v, s| v.proof_ndjson_sha256 = s),
        ("initPrimitivesSha256", |v, s| v.init_primitives_sha256 = s),
        ("sysrootPinsSha256", |v, s| v.sysroot_pins_sha256 = s),
        ("leanexportSha256", |v, s| v.leanexport_sha256 = s),
        ("nanodaBinSha256", |v, s| v.nanoda_bin_sha256 = s),
        ("conRonSha256", |v, s| v.con_ron_sha256 = s),
    ];
    for (label, mutate) in sha_cases {
        let mut bad = base.clone();
        mutate(&mut bad, "z".repeat(64));
        assert_err(label, &bad, false, false, 2, &format!("SHA-256 digest for {label}"));
    }
    let mut upper_sha = base.clone();
    upper_sha.expected_cone_sha256 = "A".repeat(64);
    assert_err("upper_sha", &upper_sha, false, false, 2, "SHA-256 digest for expectedConeSha256");

    let closures: [(&str, ClosurePick); 3] = [
        ("subjectClosure", |v| &mut v.subject_closure),
        ("modelClosure", |v| &mut v.model_closure),
        ("specificationClosure", |v| &mut v.specification_closure),
    ];
    for (label, pick) in closures {
        for sub in ["empty", "empty-name", "empty-mod", "no-graph"] {
            let mut bad = base.clone();
            match sub {
                "empty" => pick(&mut bad).clear(),
                "empty-name" => pick(&mut bad)[0].name.clear(),
                "empty-mod" => {
                    pick(&mut bad)[0].module.clear();
                    bad.graph.insert(String::new(), vec![]);
                }
                _ => {
                    let mod_name = pick(&mut bad)[0].module.clone();
                    bad.graph.remove(&mod_name);
                }
            }
            let needle = if sub == "no-graph" {
                "absent from the verdict graph".to_owned()
            } else {
                format!("empty or malformed {label}")
            };
            assert_err(&format!("{label}-{sub}"), &bad, false, false, 1, &needle);
        }
    }

    for (label, allow_sorry, axioms, decls, needle) in [
        ("dup-ax", false, &["propext", "propext"][..], &[][..], "duplicate"),
        ("bad-ax", false, &["Lean.ofReduceBool"], &[], "Lean.ofReduceBool"),
        ("bad_sorry_ax", false, &["sorryAx"], &["Proof.verify"], "unpermitted"),
        ("empty_sorry_decl", true, &["sorryAx"], &[""], "malformed entry in sorryDeclarations"),
        ("sorry_ax_empty_decl", true, &["sorryAx"], &[], "mismatch between sorryAx"),
        ("no_ax_with_decl", true, &[], &["Proof.verify"], "mismatch between sorryAx"),
        ("forbid_sorry_decl", false, &[], &["Proof.verify"], "unexpected sorryDeclarations"),
    ] {
        let mut bad = base.clone();
        bad.axioms = axioms.iter().map(|&s| s.into()).collect();
        bad.sorry_declarations = decls.iter().map(|&s| s.into()).collect();
        assert_err(label, &bad, allow_sorry, false, 1, needle);
    }

    // Kernel requirements, optional SHA checks, and paranoid quorum gates.
    let mut sorry_no_nan = with_sorry_ax.clone();
    sorry_no_nan.kernels_passed = vec!["con-ron".into()];
    assert_err("sorry_ax_no_nanoda", &sorry_no_nan, true, false, 1, "nanoda_bin kernel");
    assert_err("unpinned-no-nanoda", &base, false, true, 1, "nanoda_bin kernel");

    let gate_cases: [(&str, &NdjsonAuditVerdict, VerdictMut, i32, &str); 8] = [
        ("no-con-ron", &base, |v| v.kernels_passed = vec!["nanoda_bin".into()], 1, "con-ron"),
        ("bad-leche-sha", &base, |v| v.con_leche_sha256 = Some("bad".into()), 2, "conLecheSha"),
        ("bad-l4l-sha", &base, |v| v.lean4lean_sha256 = Some("bad".into()), 2, "lean4leanSha"),
        ("q-no-nan", &quorum, |v| v.kernels_passed.retain(|k| k != "nanoda_bin"), 1, "nanoda_bin"),
        ("q-no-l4l", &quorum, |v| v.kernels_passed.retain(|k| k != "lean4lean"), 1, "lean4lean"),
        ("q-no-l4l-sha", &quorum, |v| v.lean4lean_sha256 = None, 2, "missing lean4leanSha"),
        ("q-no-leche", &quorum, |v| v.kernels_passed.retain(|k| k != "con-leche"), 1, "con-leche"),
        ("q-no-leche-sha", &quorum, |v| v.con_leche_sha256 = None, 2, "missing conLeche"),
    ];
    for (label, src, mutate, code, needle) in gate_cases {
        let mut bad = src.clone();
        mutate(&mut bad);
        assert_err(label, &bad, false, false, code, needle);
    }
}

#[test]
fn leanexport_name_rendering_export_planning_and_nanoda_config_invariants() {
    let mut arena = CanonicalArena::new();
    let anon = arena.intern_dotted_name("");
    assert_eq!(render_leanexport_name(&arena, anon), None);

    for (encoded, expected) in [
        ("_", Some("«_»")),
        ("Foo_1.bar'?!", Some("Foo_1.bar'?!")),
        ("Foo.#0.bar", Some("Foo.0.bar")),
        ("Foo.0", Some("Foo.«0»")),
        ("Foo.a\\.b", Some("Foo.«a.b»")),
        ("#3.x", None),
    ] {
        let id = arena.intern_encoded_name(encoded);
        assert_eq!(render_leanexport_name(&arena, id).as_deref(), expected, "{encoded}");
    }
    for bad_dotted in ["Spec.a«b", "Spec.a»b", "Spec.a\nb", "Spec.a\rb"] {
        let id = arena.intern_dotted_name(bad_dotted);
        assert_eq!(render_leanexport_name(&arena, id), None, "{bad_dotted:?}");
    }

    // `Target.helper` references `Model.base`, so `Model.base` is covered.
    let mut lines = vec![META.to_owned()];
    for (id, pre, s) in [
        (1, 0, "Sys"),
        (2, 1, "pin"),
        (3, 0, "Model"),
        (4, 3, "base"),
        (5, 0, "Spec"),
        (6, 5, "keep"),
        (7, 0, "Target"),
        (8, 7, "helper"),
        (9, 7, "rec_aux"),
        (10, 9, "_unsafe_rec"),
        (11, 0, "Proof"),
        (12, 11, "main"),
    ] {
        lines.push(format!(r#"{{"in":{id},"str":{{"pre":{pre},"str":"{s}"}}}}"#));
    }
    lines.push(r#"{"ie":0,"sort":0}"#.into());
    for (id, name) in [(1, 2), (2, 8), (3, 10), (4, 4)] {
        lines.push(format!(r#"{{"ie":{id},"const":{{"name":{name},"us":[]}}}}"#));
    }
    lines.extend([
        ndjson_def(2, 0),
        ndjson_def(4, 0),
        ndjson_def(6, 1),
        ndjson_def(8, 4),
        ndjson_def(10, 2),
        ndjson_def(12, 3),
    ]);
    let ndjson = lines.join("\n");
    let proof_env =
        parse_ndjson_reader(BufReader::new(ndjson.as_bytes()), &mut arena, "p").unwrap();

    let sysroot_map = BTreeMap::from([("Sys.pin".into(), "Init.Pin".into())]);
    let sys_plan = plan_sysroot_pin_export(&arena, &[&proof_env], &sysroot_map).unwrap();
    assert_eq!(
        (&sys_plan.modules, &sys_plan.roots),
        (&vec!["Init.Pin".into()], &vec!["Sys.pin".into()])
    );

    let origin = |module: &str, role, paired_unsafe_rec| TargetConstOrigin {
        module: module.into(),
        role,
        paired_unsafe_rec,
    };
    let origins = BTreeMap::from([
        ("Model.base".into(), origin("Model", TargetOriginRole::Model, false)),
        ("Spec.keep".into(), origin("Spec", TargetOriginRole::Specification, false)),
        ("Spec.bad._unsafe_rec".into(), origin("Spec", TargetOriginRole::Specification, true)),
        ("Target.helper".into(), origin("Target", TargetOriginRole::Capture, false)),
        ("Target.rec_aux._unsafe_rec".into(), origin("Target", TargetOriginRole::Capture, true)),
    ]);
    let exp_plan = plan_expected_export(
        &mut arena,
        &proof_env,
        &origins,
        &["Target".into(), "Model".into(), "Target".into(), "Expected".into()],
        "Expected.claim",
    )
    .unwrap();
    assert_eq!(exp_plan.modules, vec!["Expected", "Model", "Target"]);
    assert_eq!(exp_plan.roots, vec!["Expected.claim", "Spec.keep", "Target.helper"]);

    // Unrenderable constant names fail both export planners with policy code 1.
    let bad_ndjson = [
        META.to_owned(),
        r#"{"in":1,"str":{"pre":0,"str":"Bad\nPin"}}"#.into(),
        r#"{"in":2,"str":{"pre":0,"str":"Bad«Target"}}"#.into(),
        r#"{"ie":0,"sort":0}"#.into(),
        ndjson_def(1, 0),
        ndjson_def(2, 0),
    ]
    .join("\n");
    let bad_env =
        parse_ndjson_reader(BufReader::new(bad_ndjson.as_bytes()), &mut arena, "b").unwrap();
    let bad_sys = BTreeMap::from([("Bad\nPin".into(), "Init.Bad".into())]);
    let err = plan_sysroot_pin_export(&arena, &[&bad_env], &bad_sys).unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "ndjson-sysroot-pins"), "{err}");

    let mut bad_origins = BTreeMap::new();
    bad_origins.insert("Bad«Target".into(), origin("BadMod", TargetOriginRole::Capture, false));
    let err = plan_expected_export(&mut arena, &bad_env, &bad_origins, &[], "Expected.claim")
        .unwrap_err();
    assert_eq!((err.code, err.phase.as_str()), (1, "ndjson-export-expected"), "{err}");

    let cfg_plain = build_nanoda_config_json("/tmp/p.ndjson", false, 0);
    assert_eq!(cfg_plain["num_threads"], json!(1));
    assert_eq!(cfg_plain["permitted_axioms"], json!(STANDARD_PERMITTED_AXIOMS));
    assert_eq!(
        (&cfg_plain["use_stdin"], &cfg_plain["unpermitted_axiom_hard_error"]),
        (&json!(false), &json!(true))
    );
    assert_eq!(
        (&cfg_plain["nat_extension"], &cfg_plain["string_extension"]),
        (&json!(true), &json!(true))
    );
    let sorry_axioms = [STANDARD_PERMITTED_AXIOMS.as_slice(), &["sorryAx"]].concat();
    let cfg_sorry = build_nanoda_config_json("/tmp/s.ndjson", true, 4);
    assert_eq!(cfg_sorry["num_threads"], json!(4));
    assert_eq!(cfg_sorry["permitted_axioms"], json!(sorry_axioms));
}
