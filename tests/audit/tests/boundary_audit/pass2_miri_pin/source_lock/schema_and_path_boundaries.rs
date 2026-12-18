// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{fs, path::Path};

use anneal_audit::verify_source_lock_bytes;
use serde_json::json;

struct RejectCase {
    label: &'static str,
    expected_needle: &'static str,
    mutate: fn(&mut serde_json::Value),
}

fn load_upstream_source_lock_json() -> serde_json::Value {
    let lock_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../vendor/lean-miri/upstream/source-lock.json");
    let raw_bytes = fs::read(&lock_path)
        .unwrap_or_else(|err| panic!("failed to read {}: {err}", lock_path.display()));
    serde_json::from_slice(&raw_bytes)
        .unwrap_or_else(|err| panic!("failed to parse {}: {err}", lock_path.display()))
}

fn assert_policy_rejected_in_miri_pin_phase(
    case_label: &str,
    lock: &serde_json::Value,
    expected_needle: &str,
) {
    assert!(!expected_needle.is_empty(), "{case_label}: expected diagnostic needle is empty");
    let encoded = serde_json::to_vec(lock)
        .unwrap_or_else(|err| panic!("{case_label}: failed to serialize lock JSON: {err}"));
    let err = verify_source_lock_bytes(&encoded)
        .expect_err(&format!("{case_label}: expected policy rejection, got Ok"));
    assert_eq!(err.code, 1, "{case_label}: unexpected exit code in error {err:?}");
    assert_eq!(err.phase, "miri-pin", "{case_label}: unexpected phase in error {err:?}");
    assert!(
        err.message.contains(expected_needle),
        "{case_label}: expected message containing {expected_needle:?}, got {:?}",
        err.message,
    );
}

#[test]
fn accepts_digit_component_empty_pkg_features_and_uppercase_hex_digests() {
    // Digit suffixes in `rustc_*` components, empty `Some([])` package
    // features, and uppercase hexadecimal OIDs/SHA-256 digests are valid.
    let mut lock_with_edges = load_upstream_source_lock_json();
    lock_with_edges["files"][0]["component"] = json!("rustc_v2");
    lock_with_edges["external_dependencies"]["cargo_packages"][0]["features"] = json!([]);

    let upper_tree = lock_with_edges["pins"]["rustc"]["tree"]
        .as_str()
        .expect("pins.rustc.tree must be present")
        .to_ascii_uppercase();
    lock_with_edges["pins"]["rustc"]["tree"] = json!(upper_tree);

    let upper_res_sha = lock_with_edges["external_dependencies"]["resolution_file"]["sha256"]
        .as_str()
        .expect("resolution_file.sha256 must be present")
        .to_ascii_uppercase();
    lock_with_edges["external_dependencies"]["resolution_file"]["sha256"] = json!(upper_res_sha);

    let upper_file_sha = lock_with_edges["files"][0]["sha256"]
        .as_str()
        .expect("files[0].sha256 must be present")
        .to_ascii_uppercase();
    lock_with_edges["files"][0]["sha256"] = json!(upper_file_sha);

    let upper_file_blob = lock_with_edges["files"][0]["git_blob"]
        .as_str()
        .expect("files[0].git_blob must be present")
        .to_ascii_uppercase();
    lock_with_edges["files"][0]["git_blob"] = json!(upper_file_blob);

    let encoded = serde_json::to_vec(&lock_with_edges).unwrap();
    let parsed = verify_source_lock_bytes(&encoded)
        .expect("digit component, empty features, and uppercase hex should succeed");
    assert_eq!(parsed.files[0].component, "rustc_v2");
    assert_eq!(parsed.external_dependencies.cargo_packages[0].features.as_deref(), Some(&[][..]),);
    assert_eq!(parsed.pins.rustc.tree.as_deref(), Some(upper_tree.as_str()));
    assert_eq!(parsed.files[0].sha256, upper_file_sha);
    assert_eq!(parsed.files[0].git_blob, upper_file_blob);
}

#[test]
fn rejects_padded_metadata_invalid_component_bytes_and_empty_supporting_files() {
    let base_lock = load_upstream_source_lock_json();
    let cases = [
        RejectCase {
            label: "leading_whitespace_file_path",
            expected_needle: "invalid `files` path in upstream/source-lock.json",
            mutate: |lock| {
                lock["files"][0]["path"] = json!(" upstream/a");
            },
        },
        RejectCase {
            label: "trailing_whitespace_coverage_root",
            expected_needle: "invalid coverage or feature metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["coverage_roots"][0] = json!("upstream/a ");
            },
        },
        RejectCase {
            label: "hyphen_in_rustc_component",
            expected_needle: "invalid `files` component name in upstream/source-lock.json",
            mutate: |lock| {
                lock["files"][0]["component"] = json!("rustc_a-b");
            },
        },
        RejectCase {
            label: "empty_supporting_files",
            expected_needle: "upstream/source-lock.json `supporting_files` must not be empty",
            mutate: |lock| {
                lock["supporting_files"] = json!([]);
            },
        },
        RejectCase {
            label: "padded_pin_checksum_source",
            expected_needle: "invalid `aes` pin record in upstream/source-lock.json",
            mutate: |lock| {
                lock["pins"]["aes"]["checksum_source"] = json!(" crates-io");
            },
        },
        RejectCase {
            label: "padded_pin_commit_date_utc",
            expected_needle: "invalid `rustc` pin record in upstream/source-lock.json",
            mutate: |lock| {
                lock["pins"]["rustc"]["commit_date_utc"] = json!("2026-01-01T00:00:00Z ");
            },
        },
        RejectCase {
            label: "padded_pin_commit_url",
            expected_needle: "invalid `miri` pin record in upstream/source-lock.json",
            mutate: |lock| {
                lock["pins"]["miri"]["commit_url"] = json!(" https://example.invalid/commit");
            },
        },
        RejectCase {
            label: "padded_pin_package_version",
            expected_needle: "invalid `aes` pin record in upstream/source-lock.json",
            mutate: |lock| {
                lock["pins"]["aes"]["package_version"] = json!(" 0.9.3");
            },
        },
        RejectCase {
            label: "padded_pin_pinned_via",
            expected_needle: "invalid `rustc` pin record in upstream/source-lock.json",
            mutate: |lock| {
                lock["pins"]["rustc"]["pinned_via"] = json!("git ");
            },
        },
        RejectCase {
            label: "padded_pin_registry",
            expected_needle: "invalid `rustc_apfloat` pin record in upstream/source-lock.json",
            mutate: |lock| {
                lock["pins"]["rustc_apfloat"]["registry"] = json!(" crates-io");
            },
        },
        RejectCase {
            label: "padded_cargo_package_name",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["cargo_packages"][0]["name"] = json!(" aes");
            },
        },
        RejectCase {
            label: "padded_cargo_package_scope",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["cargo_packages"][0]["scope"] =
                    json!("miri-runtime ");
            },
        },
        RejectCase {
            label: "padded_cargo_package_version",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["cargo_packages"][0]["version"] = json!(" 0.9");
            },
        },
        RejectCase {
            label: "padded_cargo_package_requirement",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["cargo_packages"][0]["requirement"] = json!("^1.0 ");
            },
        },
        RejectCase {
            label: "padded_cargo_package_path",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["cargo_packages"][0]["path"] = json!(" crates/aes");
            },
        },
        RejectCase {
            label: "padded_cargo_package_feature",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["cargo_packages"][0]["features"] = json!([" hazmat"]);
            },
        },
        RejectCase {
            label: "padded_rustc_private_crate_name",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["rustc_private_crates"][0]["name"] =
                    json!(" rustc_abi");
            },
        },
        RejectCase {
            label: "padded_rustc_private_crate_status",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["rustc_private_crates"][0]["status"] =
                    json!("partial ");
            },
        },
        RejectCase {
            label: "padded_rustc_private_crate_evidence",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["rustc_private_crates"][0]["evidence"] =
                    json!(" upstream/miri-source/src/lib.rs:61");
            },
        },
        RejectCase {
            label: "padded_rustc_private_crate_version",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["rustc_private_crates"][0]["version"] = json!("0.1 ");
            },
        },
        RejectCase {
            label: "padded_toolchain_and_native_entry",
            expected_needle: "invalid `external_dependencies` metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["external_dependencies"]["toolchain_and_native"][0] = json!(" nightly");
            },
        },
        RejectCase {
            label: "padded_feature_key_and_value",
            expected_needle: "invalid coverage or feature metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["features"] = json!({" default": ["stack-cache"]});
            },
        },
        RejectCase {
            label: "padded_feature_value",
            expected_needle: "invalid coverage or feature metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["features"] = json!({"default": [" stack-cache"]});
            },
        },
        RejectCase {
            label: "padded_scope_note",
            expected_needle: "invalid coverage or feature metadata in upstream/source-lock.json",
            mutate: |lock| {
                lock["scope_notes"][0] = json!(" note");
            },
        },
    ];

    for case in cases {
        let mut mutated = base_lock.clone();
        (case.mutate)(&mut mutated);
        assert_policy_rejected_in_miri_pin_phase(case.label, &mutated, case.expected_needle);
    }
}
