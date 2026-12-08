// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Gate test for the candidate Lean cartridge features registered in
//! `docs/unstable/` (`mir_ast`, `mir_semantics`, and `refinement`).
//!
//! `cargo anneal verify` copies every candidate feature its proof reached
//! from `candidate_features` into `observed_anneal_unstable_features[]` with
//! `source: "cartridge"`. This test pins the auditor side of that contract:
//! `inspect --check` must reject such a receipt until every observed feature
//! is explicitly admitted with `--allow-anneal-unstable`.

use super::*;

const CANDIDATE_CARTRIDGE_FEATURES: [&str; 3] = ["mir_ast", "mir_semantics", "refinement"];

#[test]
fn candidate_cartridge_features_require_explicit_auditor_opt_in() {
    let tmp = tempfile::tempdir().unwrap();
    let (mut receipt, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    receipt["experimental"] = json!(true);
    receipt["candidate_features"] = json!(CANDIDATE_CARTRIDGE_FEATURES);
    receipt["observed_anneal_unstable_features"] = Value::Array(
        CANDIDATE_CARTRIDGE_FEATURES
            .iter()
            .map(|id| json!({ "id": id, "source": "cartridge" }))
            .collect(),
    );
    let path = tmp.path().join("candidate.json");
    wr(&path, &receipt);
    let p = path.to_str().unwrap();

    // The default check rejects every unadmitted candidate feature.
    let out = run_inspect(&[p, "--format", "json"], None);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{stdout}");
    for id in CANDIDATE_CARTRIDGE_FEATURES {
        assert!(stdout.contains(&format!("unallowed_unstable_feature:{id}")), "{id}: {stdout}");
    }

    // Admitting a strict subset still fails, naming only the missing feature.
    let out = run_inspect(&[p, "--allow-anneal-unstable", "mir_ast,mir_semantics"], None);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{stdout}");
    assert!(stdout.contains("unallowed_unstable_feature:refinement"), "{stdout}");
    assert!(!stdout.contains("unallowed_unstable_feature:mir_ast"), "{stdout}");

    // Admitting every observed feature passes the check.
    let all = CANDIDATE_CARTRIDGE_FEATURES.join(",");
    let allow = format!("--allow-anneal-unstable={all}");
    let out = run_inspect(&[p, &allow, "--format", "json"], None);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["stability_channel"], "unstable", "{v}");
}

/// A receipt that names candidate features but has no (or an empty)
/// `observed_anneal_unstable_features[]` (receipts written before the mirror
/// existed, or one whose list was removed) is audited from
/// `candidate_features` and is never on the `stable` channel.
#[test]
fn candidate_features_without_observed_list_still_fail_closed() {
    for observed in [None, Some(json!([]))] {
        let tmp = tempfile::tempdir().unwrap();
        let (mut receipt, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
        receipt["experimental"] = json!(true);
        receipt["candidate_features"] = json!(CANDIDATE_CARTRIDGE_FEATURES);
        match &observed {
            None => {
                receipt.as_object_mut().unwrap().remove("observed_anneal_unstable_features");
            }
            Some(list) => receipt["observed_anneal_unstable_features"] = list.clone(),
        }
        let path = tmp.path().join("legacy.json");
        wr(&path, &receipt);
        let p = path.to_str().unwrap();

        let out = run_inspect(&[p, "--format", "json"], None);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.code(), Some(1), "{observed:?}: {stdout}");
        for id in CANDIDATE_CARTRIDGE_FEATURES {
            assert!(
                stdout.contains(&format!("unallowed_unstable_feature:{id}")),
                "{observed:?} {id}: {stdout}"
            );
        }
        let v: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(v["stability_channel"], "unstable", "{observed:?}: {v}");

        let allow = format!("--allow-anneal-unstable={}", CANDIDATE_CARTRIDGE_FEATURES.join(","));
        let out = run_inspect(&[p, &allow, "--format", "json"], None);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{observed:?}: stdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let v: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(v["stability_channel"], "unstable", "{observed:?}: {v}");
    }
}

/// `experimental: true` without any `candidate_features` cannot be admitted
/// by any `--allow-anneal-unstable` value.
#[test]
fn unnamed_experimental_receipt_fails_closed() {
    let tmp = tempfile::tempdir().unwrap();
    let (mut receipt, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    receipt["experimental"] = json!(true);
    let obj = receipt.as_object_mut().unwrap();
    obj.remove("candidate_features");
    obj.remove("observed_anneal_unstable_features");
    let path = tmp.path().join("unnamed.json");
    wr(&path, &receipt);
    let p = path.to_str().unwrap();
    let allow = format!("--allow-anneal-unstable={}", CANDIDATE_CARTRIDGE_FEATURES.join(","));
    for args in [vec![p, "--format", "json"], vec![p, allow.as_str(), "--format", "json"]] {
        let out = run_inspect(&args, None);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {stdout}");
        assert!(stdout.contains("unallowed_experimental_receipt"), "{args:?}: {stdout}");
        let v: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(v["stability_channel"], "unstable", "{args:?}: {v}");
    }
}

/// Unconditional Ring-0 `capture_alpha` (`source: "capture"`) keeps a receipt
/// on the `unstable` channel and fails closed even when `experimental: false`
/// and `candidate_features: []` (vetted-only Lean cartridges).
#[test]
fn capture_alpha_without_candidate_cartridges_still_fails_closed() {
    let tmp = tempfile::tempdir().unwrap();
    let (mut receipt, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    receipt["experimental"] = json!(false);
    receipt["candidate_features"] = json!([]);
    receipt["observed_anneal_unstable_features"] =
        json!([{ "id": "capture_alpha", "source": "capture" }]);
    let path = tmp.path().join("capture_alpha.json");
    wr(&path, &receipt);
    let p = path.to_str().unwrap();

    // Default inspection rejects `capture_alpha` and reports `unstable`.
    let out = run_inspect(&[p, "--format", "json"], None);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{stdout}");
    assert!(stdout.contains("unallowed_unstable_feature:capture_alpha"), "{stdout}");
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["stability_channel"], "unstable", "{v}");

    // Admitting only candidate cartridges still fails on `capture_alpha`.
    let cart_only = format!("--allow-anneal-unstable={}", CANDIDATE_CARTRIDGE_FEATURES.join(","));
    let out = run_inspect(&[p, &cart_only, "--format", "json"], None);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{stdout}");
    assert!(stdout.contains("unallowed_unstable_feature:capture_alpha"), "{stdout}");

    // Explicitly admitting `capture_alpha` passes while keeping `unstable`.
    let out = run_inspect(&[p, "--allow-anneal-unstable=capture_alpha", "--format", "json"], None);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let v: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["stability_channel"], "unstable", "{v}");
}
