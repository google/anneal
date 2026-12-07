// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Receipt validation and diff tiers for `configuration.externs` and
//! `configuration.pruned_native_libraries`.

use cargo_anneal::core::inspect::schema::{
    PINNED_EXTERNS_ASSUMPTION, PRUNED_NATIVE_LIBRARIES_ASSUMPTION, RESERVED_OR_SYSROOT_CRATE_NAMES,
};

use super::*;

const DIGEST_A: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const DIGEST_B: &str = "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210";

/// A library `selected_unit` receipt with `externs` (and optionally
/// `pruned_native_libraries`) and their disclosing assumptions.
fn pinned_receipt(clean: &Value, externs: Value, native: bool) -> Value {
    let mut r = clean.clone();
    r["status"] = json!("selected_unit_verified");
    r["scope"] = json!({ "kind": "selected_unit", "roots": ["demo::zero"], "instantiations": [] });
    r["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheorem");
    let has_externs = externs.as_object().is_some_and(|m| !m.is_empty());
    if has_externs {
        r["configuration"]["externs"] = externs;
        r["assumptions"].as_array_mut().unwrap().push(json!(PINNED_EXTERNS_ASSUMPTION));
    }
    if native {
        r["configuration"]["pruned_native_libraries"] = json!(true);
        r["assumptions"].as_array_mut().unwrap().push(json!(PRUNED_NATIVE_LIBRARIES_ASSUMPTION));
    }
    r
}

fn passive_violations(dir: &Path, receipt: &Value) -> Value {
    let p = dir.join("receipt.json");
    fs::write(&p, serde_json::to_vec(receipt).unwrap()).unwrap();
    let out = run_inspect(
        &[p.to_str().unwrap(), "--passive", "--unknown-fields", "deny", "--format", "json"],
        None,
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "{e}: {}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    parsed["invariant_violations"].clone()
}

#[test]
fn pinned_externs_and_native_libraries_require_exact_disclosure_and_scope() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    let valid = pinned_receipt(&clean, json!({ "dep": DIGEST_A, "dep_2": DIGEST_B }), true);
    assert_eq!(passive_violations(tmp.path(), &valid), json!([]));

    let mut missing = valid.clone();
    missing["assumptions"] = clean["assumptions"].clone();
    let mut stray = clean.clone();
    stray["assumptions"].as_array_mut().unwrap().push(json!(PINNED_EXTERNS_ASSUMPTION));
    stray["assumptions"].as_array_mut().unwrap().push(json!(PRUNED_NATIVE_LIBRARIES_ASSUMPTION));
    let mut doubled = valid.clone();
    doubled["assumptions"].as_array_mut().unwrap().push(json!(PINNED_EXTERNS_ASSUMPTION));
    let mut crate_scope = valid.clone();
    crate_scope["scope"] = clean["scope"].clone();
    let mut stdlib = valid.clone();
    stdlib["configuration"]["stdlib_crate"] = json!("core");
    let mut native_false = clean.clone();
    native_false["configuration"]["pruned_native_libraries"] = json!(false);
    let mut empty = clean.clone();
    empty["configuration"]["externs"] = json!({});
    let mut foreign = valid.clone();
    foreign["configuration"]["allow_foreign_exports"] = json!(true);
    for (label, receipt, needle) in [
        ("foreign-exports", foreign, "configuration.externs excludes allow_foreign_exports"),
        ("missing", missing, "`configuration.externs` must match exactly one"),
        ("stray", stray.clone(), "`configuration.externs` must match exactly one"),
        ("stray-native", stray, "`configuration.pruned_native_libraries` must match exactly one"),
        ("doubled", doubled, "`configuration.externs` must match exactly one"),
        ("crate-scope", crate_scope, "require a `selected_unit` `lib` capture"),
        ("stdlib", stdlib, "require a `selected_unit` `lib` capture"),
        ("native-false", native_false, "must be omitted or true"),
        ("empty", empty, "must be omitted rather than empty"),
        ("reserved", pinned_receipt(&clean, json!({ "core": DIGEST_A }), false), "non-reserved"),
        ("ident", pinned_receipt(&clean, json!({ "bad-name": DIGEST_A }), false), "non-reserved"),
        ("short", pinned_receipt(&clean, json!({ "dep": "abcd" }), false), "lowercase SHA-256"),
        (
            "upper",
            pinned_receipt(&clean, json!({ "dep": DIGEST_A.to_uppercase() }), false),
            "lowercase SHA-256",
        ),
        ("number", pinned_receipt(&clean, json!({ "dep": 7 }), false), "lowercase SHA-256"),
    ] {
        let violations = passive_violations(tmp.path(), &receipt);
        assert!(violations.to_string().contains(needle), "{label}: {violations}");
    }
}

#[test]
fn pinned_extern_additions_and_digest_changes_are_tier_a_and_retirements_tier_b() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("artifacts"));
    let none = pinned_receipt(&clean, json!({}), false);
    let one = pinned_receipt(&clean, json!({ "dep": DIGEST_A }), false);
    let two = pinned_receipt(&clean, json!({ "dep": DIGEST_A, "dep_2": DIGEST_B }), false);
    let changed = pinned_receipt(&clean, json!({ "dep": DIGEST_B }), false);
    let native = pinned_receipt(&clean, json!({ "dep": DIGEST_A }), true);
    let write = |name: &str, v: &Value| {
        let p = tmp.path().join(name);
        fs::write(&p, serde_json::to_vec(v).unwrap()).unwrap();
        p.to_str().unwrap().to_owned()
    };
    for (base, head, rc, field) in [
        (&none, &one, 1, "configuration.externs"),
        (&one, &two, 1, "configuration.externs"),
        (&one, &changed, 1, "configuration.externs"),
        (&one, &native, 1, "configuration.pruned_native_libraries"),
        (&two, &one, 0, "configuration.externs"),
        (&one, &none, 0, "configuration.externs"),
        (&native, &one, 0, "configuration.pruned_native_libraries"),
    ] {
        let (b, h) = (write("base.json", base), write("head.json", head));
        let out = run_inspect(&["--diff", &b, &h, "--no-regressions", "--format", "json"], None);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.code(), Some(rc), "{field}: {stdout}");
        assert!(stdout.contains(field), "{field}: {stdout}");
    }
}

/// The receipt schema's reserved crate names must match the list capture
/// enforces on `--extern` bindings and loaded crate metadata.
#[test]
fn reserved_extern_crate_names_match_rustc_capture() {
    let src = fs::read_to_string(anneal_root().join("trusted/rustc-capture/src/lib.rs")).unwrap();
    let marker = "pub(crate) const RESERVED_OR_SYSROOT_CRATE_NAMES: &[&str] = &[";
    let start = src.find(marker).expect("capture reserved-name list") + marker.len();
    let end = start + src[start..].find("];").unwrap();
    let capture: Vec<&str> = src[start..end]
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| s.trim_matches('"'))
        .collect();
    assert_eq!(capture, RESERVED_OR_SYSROOT_CRATE_NAMES);
}
