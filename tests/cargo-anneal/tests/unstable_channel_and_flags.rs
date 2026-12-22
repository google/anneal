// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration coverage for `cargo_anneal::core::unstable` and
//! `cargo_anneal::unstable`.
//!
//! Exercises source parsing, serde round-trips, total-order anti-aliasing,
//! transitive dependency folding, verdict-channel evaluation, and `-Z` flag
//! resolution against live feature registries without invoking Lean.

#![forbid(unsafe_code)]

use std::{cmp::Ordering, collections::BTreeSet};

use cargo_anneal::{
    core::unstable::{
        ObservedUnstableFeature, ObservedUnstableSource, StabilityChannel, UnstableChannelAudit,
        evaluate_unstable_channel, fold_observed_features,
    },
    unstable::{
        GRADUATED_FEATURES, GraduatedFeatureSpec, UNSTABLE_FEATURES, UnstableFlagResolution,
        evaluate_unstable_channel as reexported_evaluate_unstable_channel,
        format_graduated_warning, render_unstable_help, resolve_unstable_flag,
    },
};

fn feature(id: &str, source: ObservedUnstableSource) -> ObservedUnstableFeature {
    ObservedUnstableFeature { id: id.to_owned(), source }
}

#[test]
fn observed_unstable_source_round_trip_serde_and_total_order() {
    let known = [
        (ObservedUnstableSource::Capture, "capture"),
        (ObservedUnstableSource::Cartridge, "cartridge"),
        (ObservedUnstableSource::Dependency, "dependency"),
        (ObservedUnstableSource::SpecPrelude, "spec_prelude"),
    ];
    for (variant, raw) in &known {
        assert_eq!(variant.as_str(), *raw);
        assert_eq!(ObservedUnstableSource::parse_str(raw).as_ref(), Some(variant));
        assert_eq!(ObservedUnstableSource::from((*raw).to_owned()), *variant);
        let owned: String = variant.clone().into();
        assert_eq!(owned, *raw);

        let json = serde_json::to_string(variant).unwrap();
        assert_eq!(json, format!("\"{raw}\""));
        let decoded: ObservedUnstableSource = serde_json::from_str(&json).unwrap();
        assert_eq!(decoded, *variant);
    }

    for invalid in ["", "Capture", " capture", "capture ", "future_source", "spec-prelude"] {
        assert_eq!(ObservedUnstableSource::parse_str(invalid), None, "raw={invalid:?}");
    }

    let unknown = ObservedUnstableSource::from("future_source".to_owned());
    assert_eq!(unknown, ObservedUnstableSource::Unknown("future_source".to_owned()));
    assert_eq!(unknown.as_str(), "future_source");
    let unknown_round_trip: ObservedUnstableSource =
        serde_json::from_str(&serde_json::to_string(&unknown).unwrap()).unwrap();
    assert_eq!(unknown_round_trip, unknown);

    // Canonical string ordering must remain a strict total order even when an
    // explicit `Unknown("capture")` collides in string spelling with `Capture`.
    assert!(ObservedUnstableSource::Capture < ObservedUnstableSource::Cartridge);
    assert!(ObservedUnstableSource::Cartridge < ObservedUnstableSource::Dependency);
    assert!(ObservedUnstableSource::Dependency < ObservedUnstableSource::SpecPrelude);

    let ordered_samples = [
        ObservedUnstableSource::Unknown("alpha".to_owned()),
        ObservedUnstableSource::Capture,
        ObservedUnstableSource::Unknown("capture".to_owned()),
        ObservedUnstableSource::Cartridge,
        ObservedUnstableSource::Dependency,
        ObservedUnstableSource::SpecPrelude,
        ObservedUnstableSource::Unknown("zeta".to_owned()),
    ];
    assert_ne!(ordered_samples[1], ordered_samples[2]);
    for (i, a) in ordered_samples.iter().enumerate() {
        assert_eq!(a.cmp(a), Ordering::Equal);
        for (j, b) in ordered_samples.iter().enumerate() {
            assert_eq!(a.cmp(b), i.cmp(&j), "pair ({i}, {j})");
            assert_eq!(a.cmp(b), b.cmp(a).reverse(), "antisymmetry ({i}, {j})");
            assert_eq!(a.partial_cmp(b), Some(a.cmp(b)));
        }
    }

    let entry = feature("mir_alloc", ObservedUnstableSource::SpecPrelude);
    let json = serde_json::to_value(&entry).unwrap();
    assert_eq!(json["id"], "mir_alloc");
    assert_eq!(json["source"], "spec_prelude");
    let decoded_entry: ObservedUnstableFeature = serde_json::from_value(json).unwrap();
    assert_eq!(decoded_entry, entry);
}

#[test]
fn stability_channel_as_str_and_audit_json_serialization() {
    assert_eq!(StabilityChannel::Stable.as_str(), "stable");
    assert_eq!(StabilityChannel::Unstable.as_str(), "unstable");
    assert_eq!(serde_json::to_string(&StabilityChannel::Stable).unwrap(), "\"stable\"");
    assert_eq!(serde_json::to_string(&StabilityChannel::Unstable).unwrap(), "\"unstable\"");

    let decoded_stable: StabilityChannel = serde_json::from_str("\"stable\"").unwrap();
    let decoded_unstable: StabilityChannel = serde_json::from_str("\"unstable\"").unwrap();
    assert_eq!(decoded_stable, StabilityChannel::Stable);
    assert_eq!(decoded_unstable, StabilityChannel::Unstable);

    let audit = UnstableChannelAudit {
        stability_channel: StabilityChannel::Unstable,
        allowed_anneal_unstable: vec!["alpha".to_owned()],
        blocking_taints: vec!["unallowed_unstable_feature:beta".to_owned()],
    };
    let rendered = serde_json::to_value(&audit).unwrap();
    assert_eq!(rendered["stability_channel"], "unstable");
    assert_eq!(rendered["allowed_anneal_unstable"], serde_json::json!(["alpha"]));
    let expected_taints = serde_json::json!(["unallowed_unstable_feature:beta"]);
    assert_eq!(rendered["blocking_taints"], expected_taints);
}

#[test]
fn fold_observed_features_normalizes_deps_and_deduplicates_deterministically() {
    assert!(fold_observed_features(&[], &[]).is_empty());

    let direct = vec![
        feature("zeta_feat", ObservedUnstableSource::SpecPrelude),
        feature("alpha_feat", ObservedUnstableSource::Capture),
        feature("alpha_feat", ObservedUnstableSource::Capture),
        feature("custom_feat", ObservedUnstableSource::Unknown("future_surface".to_owned())),
    ];
    let dep = vec![
        feature("zeta_feat", ObservedUnstableSource::Cartridge),
        feature("beta_feat", ObservedUnstableSource::Capture),
        feature("beta_feat", ObservedUnstableSource::SpecPrelude),
        feature("gamma_feat", ObservedUnstableSource::Unknown("external".to_owned())),
    ];

    let folded = fold_observed_features(&direct, &dep);
    assert_eq!(
        folded,
        vec![
            feature("alpha_feat", ObservedUnstableSource::Capture),
            feature("beta_feat", ObservedUnstableSource::Dependency),
            feature("custom_feat", ObservedUnstableSource::Unknown("future_surface".to_owned())),
            feature("gamma_feat", ObservedUnstableSource::Dependency),
            feature("zeta_feat", ObservedUnstableSource::Dependency),
            feature("zeta_feat", ObservedUnstableSource::SpecPrelude),
        ]
    );

    // Reversing input slices must preserve the exact deduplicated order.
    let mut rev_direct = direct;
    rev_direct.reverse();
    let mut rev_dep = dep;
    rev_dep.reverse();
    assert_eq!(fold_observed_features(&rev_direct, &rev_dep), folded);
}

#[test]
fn evaluate_unstable_channel_handles_allowlists_duplicates_and_unknown_sources() {
    let non_empty_allowed = BTreeSet::from(["zebra".to_owned(), "alpha".to_owned()]);
    let stable_with_allow = evaluate_unstable_channel(&[], &non_empty_allowed);
    assert_eq!(stable_with_allow.stability_channel, StabilityChannel::Stable);
    assert_eq!(stable_with_allow.allowed_anneal_unstable, vec!["alpha", "zebra"]);
    assert!(stable_with_allow.blocking_taints.is_empty());

    let observed = vec![
        feature("beta", ObservedUnstableSource::SpecPrelude),
        feature("alpha", ObservedUnstableSource::Capture),
        feature("alpha", ObservedUnstableSource::Dependency),
        feature("gamma", ObservedUnstableSource::Unknown("future".to_owned())),
        feature("beta", ObservedUnstableSource::Dependency),
    ];

    // No allowlist: deduplicated, lexicographically sorted blocking taints.
    let all_blocked = evaluate_unstable_channel(&observed, &BTreeSet::new());
    assert_eq!(all_blocked.stability_channel, StabilityChannel::Unstable);
    assert!(all_blocked.allowed_anneal_unstable.is_empty());
    assert_eq!(
        all_blocked.blocking_taints,
        vec![
            "unallowed_unstable_feature:alpha",
            "unallowed_unstable_feature:beta",
            "unallowed_unstable_feature:gamma",
        ]
    );

    // Partial allowlist removes admitted IDs and keeps Unknown-source taints.
    let partial = evaluate_unstable_channel(&observed, &BTreeSet::from(["alpha".to_owned()]));
    assert_eq!(partial.stability_channel, StabilityChannel::Unstable);
    assert_eq!(partial.allowed_anneal_unstable, vec!["alpha"]);
    assert_eq!(
        partial.blocking_taints,
        vec!["unallowed_unstable_feature:beta", "unallowed_unstable_feature:gamma",]
    );

    // Allowing every observed ID clears taints while staying on `Unstable`.
    let full_allowed = BTreeSet::from([
        "alpha".to_owned(),
        "beta".to_owned(),
        "gamma".to_owned(),
        "unused_extra".to_owned(),
    ]);
    let admitted = evaluate_unstable_channel(&observed, &full_allowed);
    assert_eq!(admitted.stability_channel, StabilityChannel::Unstable);
    assert!(admitted.blocking_taints.is_empty());
    assert_eq!(reexported_evaluate_unstable_channel(&observed, &full_allowed), admitted);
}

#[test]
fn resolve_unstable_flag_and_help_follow_live_registries_and_syntax_rules() {
    assert_eq!(resolve_unstable_flag("help").unwrap(), UnstableFlagResolution::Help);

    let help = render_unstable_help();
    assert!(help.starts_with("Opt-in unstable features"));
    if UNSTABLE_FEATURES.is_empty() {
        assert!(help.contains("no opt-in unstable features are currently registered"));
    } else {
        for spec in UNSTABLE_FEATURES {
            assert_eq!(
                resolve_unstable_flag(spec.id).unwrap(),
                UnstableFlagResolution::Active(spec),
            );
            assert!(help.contains(spec.id), "missing {} in help", spec.id);
            assert!(help.contains(spec.summary), "missing summary for {}", spec.id);
            assert!(help.contains(&format!("docs/unstable/{}.md", spec.id)));
        }
    }

    for grad in GRADUATED_FEATURES {
        assert_eq!(
            resolve_unstable_flag(grad.id).unwrap(),
            UnstableFlagResolution::Graduated(grad),
        );
        assert!(help.contains(grad.id), "missing graduated {} in help", grad.id);
        let warning = format_graduated_warning(grad);
        assert!(warning.contains(grad.id));
        assert!(warning.contains(grad.graduated_in));
        assert!(warning.contains(grad.guide_path));
    }

    let synthetic_grad = GraduatedFeatureSpec {
        id: "sample_graduated",
        graduated_in: "0.2.0-alpha.1",
        guide_path: "docs/guide/sample.md",
    };
    assert_eq!(
        format_graduated_warning(&synthetic_grad),
        "warning: unstable feature `sample_graduated` graduated in 0.2.0-alpha.1; \
         drop `-Z sample_graduated` (see docs/guide/sample.md)",
    );

    for valid_unknown in ["definitely_unregistered_feature", "a", "a1_b2"] {
        let err = resolve_unstable_flag(valid_unknown).unwrap_err();
        assert!(err.contains("unknown unstable feature"), "{valid_unknown}: {err}");
        assert!(err.contains(valid_unknown), "{valid_unknown}: {err}");
    }

    for malformed in [
        "",
        "_leading",
        "0digit",
        "UpperCase",
        "kebab-case",
        "has space",
        "a.b",
        "*",
        "a,b",
        "help ",
    ] {
        let err = resolve_unstable_flag(malformed).unwrap_err();
        assert!(err.contains("invalid unstable feature identifier"), "{malformed:?}: {err}");
        assert!(err.contains("lowercase snake_case"), "{malformed:?}: {err}");
    }
}
