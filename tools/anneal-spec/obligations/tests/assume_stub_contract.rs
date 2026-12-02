// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Production `anneal-obligations` receipt-parser test over the mirrored
//! `tests/contracts/assume_stub/vectors/{valid,invalid}` JSON vectors (kept in
//! byte-for-byte lockstep under `tools/anneal-spec/tests/fixtures/assume_stub/`
//! by `ci/check_contract_lockstep.py` and embedded via `include_str!` so
//! `tools-anneal-spec` tracks every fixture in `tools/anneal-spec/tests/**`).

use anneal_obligations::{Discharge, Receipt};
use serde_json::{json, Value};

const VALID_VECTORS: &[(&str, &str)] = &[
    (
        "receipt_clean_baseline",
        include_str!("../../tests/fixtures/assume_stub/valid/receipt_clean_baseline.json"),
    ),
    (
        "receipt_stub_attr_only_subset_valid",
        include_str!(
            "../../tests/fixtures/assume_stub/valid/receipt_stub_attr_only_subset_valid.json"
        ),
    ),
    (
        "receipt_stub_null_fields_valid",
        include_str!("../../tests/fixtures/assume_stub/valid/receipt_stub_null_fields_valid.json"),
    ),
    (
        "receipt_stub_valid",
        include_str!("../../tests/fixtures/assume_stub/valid/receipt_stub_valid.json"),
    ),
];

const INVALID_VECTORS: &[(&str, &str)] = &[
    (
        "receipt_stub_blank_entry",
        include_str!("../../tests/fixtures/assume_stub/invalid/receipt_stub_blank_entry.json"),
    ),
    (
        "receipt_stub_cfg_census_mismatch",
        include_str!(
            "../../tests/fixtures/assume_stub/invalid/receipt_stub_cfg_census_mismatch.json"
        ),
    ),
    (
        "receipt_stub_cfg_empty_array",
        include_str!("../../tests/fixtures/assume_stub/invalid/receipt_stub_cfg_empty_array.json"),
    ),
    (
        "receipt_stub_duplicate_cfg",
        include_str!("../../tests/fixtures/assume_stub/invalid/receipt_stub_duplicate_cfg.json"),
    ),
    (
        "receipt_stub_empty_array",
        include_str!("../../tests/fixtures/assume_stub/invalid/receipt_stub_empty_array.json"),
    ),
    (
        "receipt_stub_empty_reason",
        include_str!("../../tests/fixtures/assume_stub/invalid/receipt_stub_empty_reason.json"),
    ),
    (
        "receipt_stub_missing_disclosure",
        include_str!(
            "../../tests/fixtures/assume_stub/invalid/receipt_stub_missing_disclosure.json"
        ),
    ),
    (
        "receipt_stub_missing_identity_disclosure",
        include_str!(
            "../../tests/fixtures/assume_stub/invalid/receipt_stub_missing_identity_disclosure.json"
        ),
    ),
    (
        "receipt_stub_scope_not_subset_of_cfg",
        include_str!(
            "../../tests/fixtures/assume_stub/invalid/receipt_stub_scope_not_subset_of_cfg.json"
        ),
    ),
    (
        "receipt_stub_selected_true",
        include_str!("../../tests/fixtures/assume_stub/invalid/receipt_stub_selected_true.json"),
    ),
    (
        "receipt_stub_unexpected_disclosure",
        include_str!(
            "../../tests/fixtures/assume_stub/invalid/receipt_stub_unexpected_disclosure.json"
        ),
    ),
    (
        "receipt_stub_unsorted_scope",
        include_str!("../../tests/fixtures/assume_stub/invalid/receipt_stub_unsorted_scope.json"),
    ),
];

fn build_obligations_receipt(vec: &Value) -> Value {
    let mut scope = json!({ "kind": "crate" });
    if let Some(v) = vec["scope"].get("assumed_stubs") {
        scope["assumed_stubs"] = v.clone();
    }
    let mut config = json!({ "crate_name": "demo" });
    if let Some(v) = vec["configuration"].get("assumed_stubs") {
        config["assumed_stubs"] = v.clone();
    }
    json!({
        "schema_version": vec["schema_version"],
        "status": "crate_verified",
        "taint_reasons": [],
        "experimental": false,
        "deferred": [],
        "spec_warnings": [],
        "correspondence_provenance": {},
        "scope": scope,
        "configuration": config,
        "selected": vec["selected"],
        "census": vec["census"],
        "assumptions": vec["assumptions"],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.CrateTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
        }
    })
}

#[test]
fn assume_stub_contract_receipt_vectors_match_obligations_parser() {
    let mut valid_count = 0usize;
    for &(stem, raw) in VALID_VECTORS {
        let vec: Value = serde_json::from_str(raw).unwrap();
        assert_eq!(vec["kind"].as_str(), Some("receipt"));
        valid_count += 1;
        let receipt_json = build_obligations_receipt(&vec);
        let parsed = Receipt::from_json(&receipt_json)
            .unwrap_or_else(|e| panic!("valid vector `{stem}` failed Receipt::from_json: {e}"));
        let expected_stubs: Vec<String> = vec["configuration"]
            .get("assumed_stubs")
            .and_then(Value::as_array)
            .map(|a| a.iter().map(|v| v.as_str().unwrap().to_owned()).collect())
            .unwrap_or_default();
        let Some(Discharge::Proven(conditions)) = &parsed.discharge else {
            panic!("valid vector `{stem}` expected Discharge::Proven, got {:?}", parsed.discharge);
        };
        let actual_stub_conditions: Vec<String> = conditions
            .iter()
            .filter_map(|c| c.strip_prefix("assumed_stub:").map(str::to_owned))
            .collect();
        assert_eq!(
            actual_stub_conditions, expected_stubs,
            "valid vector `{stem}` assumed_stub:* discharge conditions mismatch"
        );
        for stub in &expected_stubs {
            assert!(
                parsed.functions.contains(stub),
                "valid vector `{stem}` missing stub `{stub}` in parsed.functions"
            );
            assert!(
                !parsed.selected.contains(stub),
                "valid vector `{stem}` must not mark stub `{stub}` as selected"
            );
        }
        assert!(parsed.selected.contains("demo::caller"));
    }
    assert!(valid_count >= 4, "expected >= 4 valid receipt vectors, found {valid_count}");

    let mut enforced_invalid = 0usize;
    let mut inspect_only_invalid = 0usize;
    for &(stem, raw) in INVALID_VECTORS {
        let vec: Value = serde_json::from_str(raw).unwrap();
        assert_eq!(vec["kind"].as_str(), Some("receipt"));
        let receipt_json = build_obligations_receipt(&vec);
        // `anneal-obligations` enforces `configuration.assumed_stubs`,
        // `census[*].assumed_stub_reason`, and `selected` consistency;
        // `scope.assumed_stubs` and `assumptions` disclosure belong to
        // `cargo-anneal inspect` (see `lib.rs` crate docs).
        match stem {
            "receipt_stub_cfg_empty_array" => {
                enforced_invalid += 1;
                let err = Receipt::from_json(&receipt_json).unwrap_err();
                assert!(err.contains("must be omitted rather than empty"), "{stem}: {err}");
            }
            "receipt_stub_blank_entry" => {
                enforced_invalid += 1;
                let err = Receipt::from_json(&receipt_json).unwrap_err();
                assert!(err.contains("must not be blank"), "{stem}: {err}");
            }
            "receipt_stub_duplicate_cfg" => {
                enforced_invalid += 1;
                let err = Receipt::from_json(&receipt_json).unwrap_err();
                assert!(err.contains("must be sorted and deduplicated"), "{stem}: {err}");
            }
            "receipt_stub_cfg_census_mismatch" => {
                enforced_invalid += 1;
                let err = Receipt::from_json(&receipt_json).unwrap_err();
                assert!(err.contains("disagrees with census"), "{stem}: {err}");
            }
            "receipt_stub_empty_reason" => {
                enforced_invalid += 1;
                let err = Receipt::from_json(&receipt_json).unwrap_err();
                assert!(
                    err.contains("assumed_stub_reason must be a non-blank string"),
                    "{stem}: {err}"
                );
            }
            "receipt_stub_selected_true" => {
                enforced_invalid += 1;
                let err = Receipt::from_json(&receipt_json).unwrap_err();
                assert!(err.contains("marks assumed-stub item"), "{stem}: {err}");
            }
            "receipt_stub_empty_array"
            | "receipt_stub_unsorted_scope"
            | "receipt_stub_scope_not_subset_of_cfg"
            | "receipt_stub_missing_disclosure"
            | "receipt_stub_missing_identity_disclosure"
            | "receipt_stub_unexpected_disclosure" => {
                inspect_only_invalid += 1;
                let res = Receipt::from_json(&receipt_json);
                assert!(
                    res.is_ok(),
                    "inspect-only vector `{stem}` unexpectedly rejected by anneal-obligations: {res:?}"
                );
            }
            other => panic!(
                "unclassified invalid vector `{other}` in anneal-obligations contract test; \
                 classify as enforced or inspect-only"
            ),
        }
    }
    assert_eq!(enforced_invalid, 6, "expected 6 obligations-enforced invalid vectors");
    assert_eq!(inspect_only_invalid, 6, "expected 6 inspect-only invalid vectors");
}
