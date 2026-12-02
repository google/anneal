// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Production `cargo-anneal inspect` consumer test for the shared
//! `tests/contracts/assume_stub/vectors/{valid,invalid}` JSON contract vectors.
//!
//! Ensures the real Rust receipt validator (`inspect/schema.rs`) agrees with
//! every valid and invalid receipt vector in `tests/contracts/assume_stub/`
//! rather than relying solely on the Python lockstep evaluator.

use super::*;

fn apply_receipt_vector(receipt: &mut Value, vec: &Value) {
    receipt["schema_version"] = vec["schema_version"].clone();
    let scope = receipt["scope"].as_object_mut().expect("sample scope object");
    match vec["scope"].get("assumed_stubs") {
        Some(v) => {
            scope.insert("assumed_stubs".into(), v.clone());
        }
        None => {
            scope.remove("assumed_stubs");
        }
    }

    let cfg = receipt["configuration"].as_object_mut().expect("sample configuration object");
    match vec["configuration"].get("assumed_stubs") {
        Some(v) => {
            cfg.insert("assumed_stubs".into(), v.clone());
        }
        None => {
            cfg.remove("assumed_stubs");
        }
    }

    receipt["selected"] = vec["selected"].clone();
    receipt["census"] = vec["census"].clone();
    receipt["assumptions"] = vec["assumptions"].clone();
}

fn expected_diagnostic_substrings(expected_failure: &str) -> &'static [&'static str] {
    match expected_failure {
        "empty_assumed_stubs_array" => &["must be omitted rather than empty"],
        "blank_assumed_stub_entry" => &["must not be blank"],
        "unsorted_or_duplicate_assumed_stubs" => &["must be sorted and deduplicated"],
        "scope_not_subset_of_cfg" => &["is missing from `configuration.assumed_stubs`"],
        "cfg_disagrees_with_census_stubs" => &["disagrees with census `assumed_stub_reason` items"],
        "missing_nonempty_stub_reason" => &["assumed_stub_reason must not be blank"],
        "missing_assumptions_disclosure" => &["`assumptions` lacks matching stub disclosure"],
        "stub_cannot_be_selected" => &[
            "has `assumed_stub_reason` but `selected: true`",
            "is marked as an assumed stub in census",
        ],
        "unexpected_stub_disclosure" => &["while `configuration.assumed_stubs` is empty"],
        other => panic!("unmapped expected_failure `{other}` in assume_stub_contract.rs"),
    }
}

fn expected_failure_codes(vec: &Value, stem: &str) -> Vec<String> {
    if let Some(arr) = vec.get("expected_failures").and_then(Value::as_array) {
        let codes: Vec<String> = arr
            .iter()
            .map(|v| {
                v.as_str()
                    .unwrap_or_else(|| {
                        panic!("invalid vector `{stem}` non-string expected_failures entry")
                    })
                    .to_owned()
            })
            .collect();
        assert!(!codes.is_empty(), "invalid vector `{stem}` empty expected_failures");
        return codes;
    }
    let single = vec["expected_failure"]
        .as_str()
        .unwrap_or_else(|| panic!("invalid vector `{stem}` missing expected_failure(s)"));
    vec![single.to_owned()]
}

fn sorted_json_files(dir: &Path) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .map(|entry| entry.expect("dir entry").path())
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("json"))
        .collect();
    files.sort();
    files
}

#[test]
fn assume_stub_contract_receipt_vectors_match_production_inspect() {
    let tmp = tempfile::tempdir().unwrap();
    let vectors_root = anneal_root().join("tests/contracts/assume_stub/vectors");

    let mut valid_receipt_count = 0usize;
    for path in sorted_json_files(&vectors_root.join("valid")) {
        let vec: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        if vec["kind"].as_str() != Some("receipt") {
            continue;
        }
        valid_receipt_count += 1;
        let stem = path.file_stem().unwrap().to_str().unwrap();
        let (mut receipt, ..) = sample_receipt_bundle(&tmp.path().join(format!("valid_{stem}")));
        apply_receipt_vector(&mut receipt, &vec);

        let receipt_path = tmp.path().join(format!("valid_{stem}.json"));
        fs::write(&receipt_path, serde_json::to_vec(&receipt).unwrap()).unwrap();
        let out = run_inspect(&[receipt_path.to_str().unwrap(), "--format", "json"], None);
        assert!(
            out.status.success(),
            "valid vector `{stem}` failed cargo-anneal inspect (rc={:?}):\nstdout: {}\nstderr: {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(
            parsed["invariant_violations"],
            json!([]),
            "valid vector `{stem}` reported unexpected invariant_violations: {parsed}",
        );
        assert_eq!(
            parsed["unrecognized_fields"],
            json!([]),
            "valid vector `{stem}` reported unexpected unrecognized_fields: {parsed}",
        );
        let expected_stubs = vec["configuration"].get("assumed_stubs").filter(|v| !v.is_null());
        assert_eq!(
            parsed["receipt"].get("assumed_stubs"),
            expected_stubs,
            "valid vector `{stem}` parsed assumed_stubs mismatch (parsed={parsed})",
        );
    }
    assert!(
        valid_receipt_count >= 4,
        "expected >= 4 valid receipt vectors, found {valid_receipt_count}",
    );

    let mut invalid_receipt_count = 0usize;
    for path in sorted_json_files(&vectors_root.join("invalid")) {
        let vec: Value = serde_json::from_str(&fs::read_to_string(&path).unwrap()).unwrap();
        if vec["kind"].as_str() != Some("receipt") {
            continue;
        }
        invalid_receipt_count += 1;
        let stem = path.file_stem().unwrap().to_str().unwrap();
        let expected_codes = expected_failure_codes(&vec, stem);
        let code_needles: Vec<(&str, &'static [&'static str])> = expected_codes
            .iter()
            .map(|c| (c.as_str(), expected_diagnostic_substrings(c)))
            .collect();
        let all_needles: Vec<&'static str> =
            code_needles.iter().flat_map(|(_, ns)| ns.iter().copied()).collect();

        let (mut receipt, ..) = sample_receipt_bundle(&tmp.path().join(format!("invalid_{stem}")));
        apply_receipt_vector(&mut receipt, &vec);

        let receipt_path = tmp.path().join(format!("invalid_{stem}.json"));
        fs::write(&receipt_path, serde_json::to_vec(&receipt).unwrap()).unwrap();
        let out = run_inspect(&[receipt_path.to_str().unwrap(), "--format", "json"], None);
        assert!(
            !out.status.success(),
            "invalid vector `{stem}` (expected `{expected_codes:?}`) unexpectedly passed inspect"
        );
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        if let Ok(parsed) = serde_json::from_slice::<Value>(&out.stdout)
            && let Some(viols) = parsed["invariant_violations"].as_array()
        {
            assert!(
                !viols.is_empty(),
                "invalid vector `{stem}` (`{expected_codes:?}`) reported no invariant_violations"
            );
            for (code, needles) in &code_needles {
                assert!(
                    viols.iter().any(|v| {
                        let msg = v.as_str().unwrap_or("");
                        needles.iter().any(|n| msg.contains(n))
                    }),
                    "invalid vector `{stem}` missing violation for `{code}` ({needles:?}) in {viols:?}"
                );
            }
            for v in viols {
                let msg = v.as_str().unwrap_or("");
                assert!(
                    all_needles.iter().any(|n| msg.contains(n)),
                    "invalid vector `{stem}` (`{expected_codes:?}`) unexpected violation `{msg}` (expected one of {all_needles:?})"
                );
            }
        } else {
            for (code, needles) in &code_needles {
                assert!(
                    needles.iter().any(|n| combined.contains(n)),
                    "invalid vector `{stem}` missing expected diagnostic for `{code}` ({needles:?}):\n{combined}"
                );
            }
        }
    }
    assert!(
        invalid_receipt_count >= 12,
        "expected >= 12 invalid receipt vectors, found {invalid_receipt_count}"
    );
}
