// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Multi-kernel replay, specification symbol, `tcb_shims`, relation, and
// `candidate_features` diff-tier and rendering regression tests.

use super::*;

#[derive(Clone, Copy)]
enum DiffTier {
    TierA,
    TierB,
}

impl DiffTier {
    fn exit_code(self) -> i32 {
        match self {
            Self::TierA => 1,
            Self::TierB => 0,
        }
    }

    fn has_regressions(self) -> bool {
        matches!(self, Self::TierA)
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::TierA => "tier_a",
            Self::TierB => "tier_b",
        }
    }
}

fn shim_entry(kind: &str, status: &str, sha256: &str) -> Value {
    json!([{
        "id": "s1",
        "kind": kind,
        "commit": "c1",
        "sha256": sha256,
        "status": status,
    }])
}

fn assert_diff_tiers(
    base_path: &Path,
    head_path: &Path,
    base: &Value,
    head: &Value,
    expected_tier: DiffTier,
    expected_fields: &[&str],
) {
    fs::write(base_path, base.to_string()).unwrap();
    fs::write(head_path, head.to_string()).unwrap();
    let output = run_inspect(
        &[
            "--diff",
            base_path.to_str().unwrap(),
            head_path.to_str().unwrap(),
            "--format",
            "json",
            "--no-regressions",
        ],
        None,
    );
    let parsed: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected_tier.exit_code()),
        "unexpected diff exit code for {expected_fields:?}: {parsed}",
    );
    assert_eq!(
        parsed["has_regressions"],
        json!(expected_tier.has_regressions()),
        "unexpected has_regressions for {expected_fields:?}: {parsed}",
    );
    let changes = parsed["changes"].as_array().unwrap();
    let tier_str = expected_tier.as_str();
    for field in expected_fields {
        assert!(
            changes.iter().any(|change| change["field"] == *field && change["tier"] == tier_str),
            "missing field {field:?} at tier {tier_str:?} in: {parsed}",
        );
    }
}

fn assert_render_contains(
    receipt_path: &Path,
    receipt: &Value,
    flag: &str,
    expected_code: i32,
    expected_present: bool,
    needle: &str,
) {
    fs::write(receipt_path, receipt.to_string()).unwrap();
    let output = run_inspect(&[receipt_path.to_str().unwrap(), flag, "--color", "never"], None);
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected_code),
        "unexpected exit code for flag={flag} needle={needle:?}:\n{stdout}",
    );
    assert_eq!(
        stdout.contains(needle),
        expected_present,
        "expected contains({needle:?}) == {expected_present} for flag={flag} in:\n{stdout}",
    );
}

#[test]
fn multi_kernel_specs_shims_relation_and_candidate_features_gates() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let hex_ones = "1".repeat(64);
    let (clean, ..) = sample_receipt_bundle(&dir.join("art"));
    let base_path = dir.join("base.json");
    let head_path = dir.join("head.json");

    // Empty `candidate_features: []` must be omitted from human `--check`.
    assert_render_contains(&base_path, &clean, "--check", 0, false, "candidate_features:");

    let mut base = clean.clone();
    let mut head = clean.clone();
    base.as_object_mut().unwrap().remove("candidate_features");
    base["audit"].as_object_mut().unwrap().remove("paranoidQuorum");
    base["audit"].as_object_mut().unwrap().remove("auditMode");
    base["audit"]["kernelsSkipped"] = json!(["con-ron"]);
    base["tcb_shims"] = shim_entry("append_only_spec_lemma", "tested", &hex_ones);

    head["audit"]["specification"] = json!("Spec.zero_alt");
    head["tcb_shims"] = shim_entry("append_only_spec_lemma", "proved", &hex_ones);
    head["model_system_relation"] = json!({
        "kind": "simulation",
        "qualifier": "wf_stutter",
        "direction": "bidirectional",
        "anchored_at": "mir_op",
        "licensed_claim_shapes": ["forall_safety", "termination"],
    });

    assert_diff_tiers(
        &base_path,
        &head_path,
        &base,
        &head,
        DiffTier::TierB,
        &["audit.kernelsSkipped", "audit.specification", "tcb_shims", "candidate_features"],
    );
    assert_render_contains(&base_path, &base, "--check", 0, true, "passed=lean4, skipped=con-ron");

    base["audit"]["kernelsPassed"] = json!(["lean4", "con-ron"]);
    head["audit"]["kernelsPassed"] = json!(["lean4", "nanoda"]);
    base["tcb_shims"] = shim_entry("assumed_seam", "proved", &hex_ones);

    assert_diff_tiers(
        &base_path,
        &head_path,
        &head,
        &base,
        DiffTier::TierA,
        &[
            "audit.kernelsPassed",
            "audit.auditMode",
            "tcb_shims",
            "candidate_features",
            "model_system_relation",
        ],
    );

    head["experimental"] = json!(true);
    head["candidate_features"] = json!(["mir_semantics"]);
    assert_render_contains(
        &base_path,
        &head,
        "--check",
        0,
        true,
        "candidate_features: mir_semantics",
    );

    // Positive control: a non-`capture_driver` shim emits
    // `tcb_shims=non_empty`, while a `capture_driver` shim does not.
    assert_render_contains(&base_path, &head, "--passive", 0, true, "tcb_shims=non_empty");
    let capture_sha = clean["capture_binary_sha256"].as_str().unwrap();
    head["tcb_shims"] = shim_entry("capture_driver", "assumed", capture_sha);
    assert_render_contains(&base_path, &head, "--passive", 0, false, "tcb_shims=non_empty");
}
