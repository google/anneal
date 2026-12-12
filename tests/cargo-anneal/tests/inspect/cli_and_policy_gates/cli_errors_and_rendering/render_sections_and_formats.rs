// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use cargo_anneal::core::inspect::{
    AxiomAxis, ContainmentAxis, DiffChange, DiffTier, InspectFormat, InspectSection, ReceiptDiff,
    ReceiptEnvelope, RenderOptions, ReplayAxis, ScopeAxis,
    profile::ArtifactAxis,
    render::{ArtifactVerificationSummary, render_diff, render_inspection},
    schema::parse_and_validate_receipt,
};
use serde_json::{Value, json};

use super::*;

fn sample_envelope(tmp: &Path, mutate: impl FnOnce(&mut Value)) -> ReceiptEnvelope {
    let (mut val, ..) = sample_receipt_bundle(tmp);
    mutate(&mut val);
    parse_and_validate_receipt(&serde_json::to_vec(&val).unwrap()).unwrap()
}

fn fmt_opts(format: InspectFormat) -> RenderOptions {
    RenderOptions { format, ..Default::default() }
}

fn color_opts(format: InspectFormat) -> RenderOptions {
    RenderOptions { format, use_color: true, ..Default::default() }
}

fn contains_all(haystack: &str, needles: &[&str], label: &str) {
    for n in needles {
        assert!(haystack.contains(n), "{label}: missing `{n}` in:\n{haystack}");
    }
}

fn omits_all(haystack: &str, needles: &[&str], label: &str) {
    for n in needles {
        assert!(!haystack.contains(n), "{label}: unexpected `{n}` in:\n{haystack}");
    }
}

#[test]
fn render_options_sections_full_digests_and_color_modes() {
    let tmp = tempfile::tempdir().unwrap();
    let env = sample_envelope(&tmp.path().join("art"), |v| {
        v["assurance_stage"] = json!("local_verified");
        v["horizon"] = json!({"kind": "bounded", "k": 4});
        v["candidate_features"] = json!(["beta"]);
        v["configuration"]["stdlib_crate"] = json!("core");
        v["tcb_shims"] = json!([{"id": "shim1", "kind": "custom_ffi", "status": "active"}]);
        v["model_system_relation"] = json!({
            "kind": "refines", "qualifier": "bounded", "direction": "model_to_sys",
            "anchored_at": "pkg::fn1", "licensed_claim_shapes": ["safety"],
            "unmodeled_downstream": ["irq"]
        });
        v["unstable_features"] =
            json!({"allowed": ["u1"], "observed": ["u1"], "incomplete_observed": ["u2"]});
        v["spec_warnings"] = json!([{"code": "W01", "declaration": "Spec.d", "message": "weak"}]);
        v["deferred"] = json!(["def_item"]);
        v["extra_ext"] = json!(1);
    });
    let sha_full = env.receipt_sha256.clone();
    let art_fail = ArtifactVerificationSummary {
        directory: "art_dir".into(),
        exact_match: false,
        checked_files: 3,
        failures: vec!["hash mismatch".into()],
    };
    let pol = vec!["policy breach".into()];

    // Single-section filtering isolates each InspectSection in Human output.
    let all_headers = [
        ("Anneal Receipt v3:", InspectSection::Summary),
        ("Assurance Profile:", InspectSection::Assurance),
        ("Digests:", InspectSection::Digests),
        ("Closures:", InspectSection::Closures),
        ("Census:", InspectSection::Census),
        ("Anti-Vacuity Warnings:", InspectSection::Warnings),
        ("Assumptions:", InspectSection::Assumptions),
        ("Timing:", InspectSection::Timing),
        ("Unrecognized Fields (1):", InspectSection::UnknownFields),
    ];
    for &(hdr, sec) in &all_headers {
        let opts = RenderOptions { sections: Some(BTreeSet::from([sec])), ..Default::default() };
        let out = render_inspection(&env, Some(&art_fail), &pol, &opts);
        assert!(out.contains(hdr), "{sec:?}: missing `{hdr}`");
        for &(other_hdr, other_sec) in &all_headers {
            if other_sec != sec {
                assert!(!out.contains(other_hdr), "{sec:?}: leaked `{other_hdr}`");
            }
        }
    }

    // Quiet keeps Summary only; non-verbose hides Closures/Census/Assumptions.
    let q_opts = RenderOptions { quiet: true, ..Default::default() };
    let q_out = render_inspection(&env, None, &[], &q_opts);
    contains_all(&q_out, &["Anneal Receipt v3:", "candidate_features: beta", ", stdlib=core"], "q");
    omits_all(&q_out, &["Assurance Profile:", "Digests:", "Timing:"], "q");

    let def_out = render_inspection(&env, None, &[], &RenderOptions::default());
    contains_all(
        &def_out,
        &["Assurance Profile:", "Digests:", "Anti-Vacuity Warnings:", "Timing:"],
        "def",
    );
    omits_all(&def_out, &["Closures:", "Census:", "Assumptions:"], "def");

    let full_opts =
        RenderOptions { full_digests: true, verbose: true, use_color: true, ..Default::default() };
    let full_h = render_inspection(&env, Some(&art_fail), &pol, &full_opts);
    contains_all(
        &full_h,
        &[
            "\x1b[31;1mcrate_verified\x1b[0m [QUALIFIED]",
            "horizon=bounded(k=4)",
            "tcb_shims=non_empty",
            &format!("receipt_sha256: {sha_full}"),
            "horizon: bounded(k=4)",
            "tcb_shims (1): shim1 (custom_ffi:active)",
            "relation: refines (bounded, model_to_sys, anchor=pkg::fn1",
            "claims=[safety], unmodeled=[irq]",
            "unstable features: allowed=[u1], observed=[u1], incomplete=[u2]",
            "Closures: subject=1, model=1, specification=1",
            "selected[0]: demo::zero (def_id=1)",
            "[W01] Spec.d: weak",
            "Deferred:\n  - def_item",
            "Artifacts Check: FAIL (3 files verified at art_dir)",
            "  ! hash mismatch",
            "Unrecognized Fields (1): /extra_ext",
            "Policy Violations:\n  ! policy breach",
        ],
        "full-human",
    );
    assert!(def_out.contains(&format!("  receipt_sha256: {}\n", &sha_full[..12])));
    assert!(!def_out.contains('\x1b'));

    let md_opts = RenderOptions { full_digests: true, ..color_opts(InspectFormat::Markdown) };
    let full_md = render_inspection(&env, Some(&art_fail), &pol, &md_opts);
    contains_all(
        &full_md,
        &[
            &sha_full,
            "| Assurance Stage | `local_verified` |",
            "| Horizon | `bounded(k=4)` |",
            "| Candidate Features | `beta` |",
            "| TCB Shims | `shim1 (custom_ffi:active)` |",
            "| Model-System Relation |",
            "| Artifacts Check | `fail` (3 files) |",
            "### Policy Violations",
            "- policy breach",
        ],
        "full-md",
    );
    assert!(!full_md.contains('\x1b'));

    let plain_env = sample_envelope(&tmp.path().join("art_ok"), |_| {});
    let green_out = render_inspection(&plain_env, None, &[], &color_opts(InspectFormat::Human));
    assert!(green_out.contains("\x1b[32;1mcrate_verified\x1b[0m"), "{green_out}");
    let warn_env = sample_envelope(&tmp.path().join("art_w"), |v| v["extra_ext"] = json!(1));
    let yellow_out = render_inspection(&warn_env, None, &[], &color_opts(InspectFormat::Human));
    assert!(yellow_out.contains("\x1b[33;1mcrate_verified\x1b[0m"), "{yellow_out}");
}

#[test]
fn render_failure_axes_ledger_markdown_and_json_envelopes() {
    let tmp = tempfile::tempdir().unwrap();
    let fail_json = json!({
        "schema_version": 3, "status": "proof_failed", "taint_reasons": ["t1"],
        "assurance_stage": "local_eval", "horizon": {"kind": "custom_h"},
        "phase": "audit", "reason": "limit_exceeded", "detail": "line1\nline2",
        "hint": "increase limit",
    });
    let mut fail_env =
        parse_and_validate_receipt(&serde_json::to_vec(&fail_json).unwrap()).unwrap();
    fail_env.invariant_violations.push("broken binding".into());
    let art_ok = ArtifactVerificationSummary {
        directory: "vdir".into(),
        exact_match: true,
        checked_files: 2,
        failures: vec![],
    };

    let red_h = render_inspection(&fail_env, Some(&art_ok), &[], &color_opts(InspectFormat::Human));
    contains_all(
        &red_h,
        &[
            "\x1b[31;1mproof_failed\x1b[0m [QUALIFIED]",
            "stage: local_eval",
            "horizon: unknown(custom_h)",
            "phase: audit",
            "reason: limit_exceeded",
            "detail:\n  | line1\n  | line2",
            "hint:\n  | increase limit",
            "4. replay:      not reached",
            "Artifacts Check: PASS (2 files verified at vdir)",
            "Invariant Violations:",
            "  ! broken binding",
        ],
        "fail-human",
    );

    let fail_ldg =
        render_inspection(&fail_env, Some(&art_ok), &[], &fmt_opts(InspectFormat::Ledger));
    contains_all(
        &fail_ldg,
        &[
            "status=proof_failed\ntaint_reasons=t1\ninvariant_violations=5\n",
            "assurance_stage=local_eval\nhorizon=unknown(custom_h)\nfailure.phase=audit\n",
            "failure.reason=limit_exceeded\nfailure.detail=line1\\nline2\n",
            "artifacts.verified=true\nartifacts.checked_files=2\n",
        ],
        "fail-ledger",
    );

    let md_plain =
        render_inspection(&fail_env, Some(&art_ok), &[], &fmt_opts(InspectFormat::Markdown));
    omits_all(&md_plain, &["### Failure Detail"], "fail-md-nonverb");
    let md_v_opts =
        RenderOptions { format: InspectFormat::Markdown, verbose: true, ..Default::default() };
    let md_verb = render_inspection(&fail_env, Some(&art_ok), &[], &md_v_opts);
    contains_all(
        &md_verb,
        &[
            "| Horizon | `unknown(custom_h)` |",
            "| Artifacts Check | `pass` (2 files) |",
            "### Failure Detail\n\n```text\nline1\nline2\n```",
            "### Invariant Violations",
            "- broken binding",
        ],
        "fail-md-verb",
    );

    let pol1 = vec!["pol1".into()];
    let json_s =
        render_inspection(&fail_env, Some(&art_ok), &pol1, &color_opts(InspectFormat::Json));
    assert!(!json_s.contains('\x1b'));
    let p: Value = serde_json::from_str(&json_s).unwrap();
    assert_eq!((&p["status"], &p["tainted"]), (&json!("proof_failed"), &json!(true)));
    assert_eq!(p["policy_violations"], json!(["pol1"]));
    assert_eq!(p["artifact_verification"]["directory"], "vdir");

    // Probe profile axis arms directly on a success envelope.
    let mut env = sample_envelope(&tmp.path().join("art_axes"), |_| {});
    env.profile.scope = ScopeAxis::SelectedUnits {
        roots: 2,
        instantiations: 3,
        selected_bodies: 4,
        census_items: 9,
    };
    env.profile.containment = ContainmentAxis::Unsandboxed;
    env.profile.replay = ReplayAxis::MultiKernel {
        replayed_declarations: 11,
        kernels_passed: vec!["con-ron".into(), "nanoda_bin".into()],
        kernels_skipped: vec!["lean4lean".into()],
    };
    env.profile.axioms = AxiomAxis::Unexpected { axioms: vec!["badAx".into()] };
    env.profile.artifacts = ArtifactAxis::VerifiedLocal { path: "vdir".into(), checked_files: 5 };
    let axes_h = render_inspection(&env, None, &[], &RenderOptions::default());
    contains_all(
        &axes_h,
        &[
            "selected_unit (2 roots, 3 inst, 4 selected body(s), 9 census item(s))",
            "unsandboxed (none)",
            "multi-kernel (11 decls, passed=con-ron,nanoda_bin, skipped=lean4lean)",
            "UNEXPECTED ([badAx])",
            "verified (5 files at vdir)",
        ],
        "axes-human",
    );
    env.profile.containment = ContainmentAxis::Unknown;
    env.profile.artifacts = ArtifactAxis::RetainedPathRecorded { path: "ret".into() };
    let axes2_h = render_inspection(&env, None, &[], &RenderOptions::default());
    contains_all(
        &axes2_h,
        &["3. containment: unknown\n", "6. artifacts:   recorded (ret)\n"],
        "axes2",
    );
}

#[test]
fn render_diff_covers_empty_tiers_extensions_violations_and_all_formats() {
    let empty = ReceiptDiff {
        base_receipt_sha256: "a".repeat(64),
        head_receipt_sha256: "b".repeat(64),
        has_regressions: false,
        base_invariant_violations: vec![],
        head_invariant_violations: vec![],
        base_unrecognized_fields: vec![],
        head_unrecognized_fields: vec![],
        changes: vec![],
    };
    for (fmt, expected) in [
        (InspectFormat::Human, "NO REGRESSIONS\n  no changes\n"),
        (InspectFormat::Markdown, "No differences recorded across verified fields.\n"),
        (InspectFormat::Ledger, "diff.change_count=0\n"),
    ] {
        let out = render_diff(&empty, &fmt_opts(fmt));
        assert!(out.contains(expected), "{fmt:?}:\n{out}");
    }
    let ej: Value =
        serde_json::from_str(&render_diff(&empty, &fmt_opts(InspectFormat::Json))).unwrap();
    assert_eq!((&ej["has_regressions"], &ej["changes"]), (&json!(false), &json!([])));

    let ch = |tier, f: &str, b: &str, h: &str, n: &str| DiffChange {
        tier,
        field: f.into(),
        base: b.into(),
        head: h.into(),
        note: n.into(),
    };
    let rich = ReceiptDiff {
        base_receipt_sha256: "nonhex_base_12345".into(),
        head_receipt_sha256: "short_head".into(),
        has_regressions: true,
        base_invariant_violations: vec!["b_inv".into()],
        head_invariant_violations: vec!["h_inv".into()],
        base_unrecognized_fields: vec!["/b_ext".into()],
        head_unrecognized_fields: vec!["/h_ext".into()],
        changes: vec![
            ch(DiffTier::TierA, "f.a", "1", "2", "reg"),
            ch(DiffTier::TierB, "f.b", "x", "y", "spec"),
            ch(DiffTier::TierC, "f.c", "3", "4", "meta"),
        ],
    };

    let h_short = render_diff(&rich, &RenderOptions::default());
    contains_all(
        &h_short,
        &[
            "Receipt Diff (nonhex_base_... -> short_head): ",
            "INVALID ENVELOPE(S) / REGRESSIONS DETECTED [UNVERIFIED EXTENSIONS]",
            "Base Unrecognized Fields (1): /b_ext",
            "Head Unrecognized Fields (1): /h_ext",
            "Base Invariant Violations:\n    ! b_inv",
            "Head Invariant Violations:\n    ! h_inv",
            "[Tier A REGRESSION] f.a: 1 -> 2 (reg)",
            "[Tier B Trusted/Spec] f.b: x -> y (spec)",
            "[Tier C Info] f.c: 3 -> 4 (meta)",
        ],
        "diff-human-short",
    );
    let no_chg = ReceiptDiff { changes: vec![], ..rich.clone() };
    let no_chg_md = render_diff(&no_chg, &fmt_opts(InspectFormat::Markdown));
    assert!(!render_diff(&no_chg, &RenderOptions::default()).contains("  no changes"));
    assert!(!no_chg_md.contains("No differences recorded"));

    let h_full = render_diff(&rich, &RenderOptions { full_digests: true, ..Default::default() });
    assert!(h_full.contains("Receipt Diff (nonhex_base_12345 -> short_head):"));

    let md = render_diff(&rich, &fmt_opts(InspectFormat::Markdown));
    contains_all(
        &md,
        &[
            "`nonhex_base_...`",
            "`short_head`",
            "**Envelope Validity:** `INVALID ENVELOPE(S)`",
            "> **UNVERIFIED EXTENSIONS:** base: `/b_ext`; head: `/h_ext`",
            "### Invariant Violations\n\n- **base:** b\\_inv\n- **head:** h\\_inv",
            "| Tier A (Regression) | `f.a` | `1` | `2` | reg |",
            "| Tier B (Trusted/Spec) | `f.b` | `x` | `y` | spec |",
            "| Tier C (Metadata) | `f.c` | `3` | `4` | meta |",
        ],
        "diff-md",
    );

    let ldg = render_diff(&rich, &fmt_opts(InspectFormat::Ledger));
    contains_all(
        &ldg,
        &[
            "diff.has_regressions=true",
            "diff.change_count=3",
            "diff.base_invariant_violations=1",
            "diff.head_invariant_violation.0=h_inv",
            "diff.base_unrecognized_field.0=/b_ext",
            "diff.head_unrecognized_field.0=/h_ext",
            "diff.change.0=tier_a_regression: f.a (1 -> 2) [reg]",
            "diff.change.1=tier_b_trusted: f.b (x -> y) [spec]",
            "diff.change.2=tier_c_metadata: f.c (3 -> 4) [meta]",
        ],
        "diff-ledger",
    );

    let mut reg_only = rich.clone();
    reg_only.base_invariant_violations.clear();
    reg_only.head_invariant_violations.clear();
    let reg_h = render_diff(&reg_only, &RenderOptions::default());
    assert!(reg_h.contains("): REGRESSIONS DETECTED [UNVERIFIED EXTENSIONS]\n"), "{reg_h}");
}
