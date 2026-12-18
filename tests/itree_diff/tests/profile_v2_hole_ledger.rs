// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end differential tests for hole-ledger weighting and Profile v2
//! (`v2_alloc_adt`) patterns paired with `rustc`, `Miri`, `Lean`, and
//! `anneal-mir-eval`.

use std::{collections::BTreeSet, path::PathBuf};

use anneal_itree_diff::{
    DifferentialConfig, DifferentialEngine,
    hole_ledger::{HoleTargetFamily, LoadedHoleLedger},
    outcome::TraceVerdict,
    v2_fuzz::{
        V2FuzzMode, V2FuzzProgram, generate_v2_fuzz_programs, select_hole_directed_v1_batch,
    },
};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("tests/itree_diff has repo root ancestor")
        .to_path_buf()
}

fn representative_templates_for_family(family: HoleTargetFamily) -> Vec<V2FuzzProgram> {
    let progs = generate_v2_fuzz_programs(0xA11E_4200, 128, V2FuzzMode::AllocAndAdt, None);
    let mut seen_entries = BTreeSet::new();
    let mut selected = Vec::new();
    for p in progs {
        if p.family == family && seen_entries.insert(p.trace_case.entry_fn.clone()) {
            selected.push(p);
        }
    }
    selected
}

fn assert_live_v2_family_passes(family: HoleTargetFamily, expected_count: usize) {
    let selected = representative_templates_for_family(family);
    assert_eq!(
        selected.len(),
        expected_count,
        "unexpected template count for family {:?}: {:?}",
        family,
        selected.iter().map(|p| &p.trace_case.entry_fn).collect::<Vec<_>>()
    );

    let mut cfg = DifferentialConfig::for_workspace(workspace_root());
    cfg.enable_miri = true;
    cfg.enable_lean = true;
    cfg.shrink_on_divergence = false;

    let engine = DifferentialEngine::prepare(cfg).expect("prepare differential engine");
    let total = selected.len();
    let cases: Vec<_> = selected.into_iter().map(|p| p.trace_case).collect();
    let report = engine.run_cases(&cases);
    assert_eq!(report.counts.total, total);
    assert_eq!(report.counts.tool_error, 0, "tool errors in report: {report:#?}");
    assert_eq!(report.counts.unsound_accept, 0, "unsound_accept in report: {report:#?}");
    assert_eq!(report.counts.undeclared_ub_fault, 0, "undeclared_ub_fault in report: {report:#?}");
    assert_eq!(
        report.counts.expectation_mismatches, 0,
        "expectation mismatches in report: {report:#?}"
    );
    for c in &report.cases {
        assert!(
            matches!(
                c.verdict,
                TraceVerdict::ConservativeOverApprox { undeclared_ub_fault: false, .. }
            ),
            "unexpected verdict on `{}`: {:?}",
            c.case_id,
            c.verdict
        );
    }
}

#[test]
fn hole_directed_v1_selection_preserves_program_validity() {
    let ledger = LoadedHoleLedger::parse_json_str(
        r#"{
          "schema": "anneal-correspondence-ledger/v1",
          "schema_version": 1,
          "zone": "public",
          "profiles": [{
            "profile_version": "v2",
            "constructs": [{
              "construct_key": "TerminatorKind::drop",
              "category": "TerminatorKind",
              "facet": "soundness",
              "state": "UNAUDITED_DEBT",
              "scope_kind": "DOMAIN_CANARY_ONLY",
              "hole_priority": {"score": 95.0, "tier": "P0", "quiescent": true, "soundness_risk": "high"}
            }]
          }]
        }"#,
    )
    .expect("valid test ledger");
    let chosen = select_hole_directed_v1_batch(0x9876_5432, 6, &ledger);
    assert_eq!(chosen.len(), 6);
    for prog in &chosen {
        prog.validate().expect("selected v1 program must stay valid");
    }
}

#[test]
fn profile_v2_alloc_adt_generator_covers_all_17_templates() {
    let mut total = 0usize;
    let mut seen_entries = BTreeSet::new();
    for family in HoleTargetFamily::ALL {
        let progs = representative_templates_for_family(family);
        assert!(!progs.is_empty(), "missing templates for {family:?}");
        total += progs.len();
        for p in progs {
            assert!(
                seen_entries.insert(p.trace_case.entry_fn),
                "duplicate template across families"
            );
        }
    }
    assert_eq!(total, 17, "expected all 17 Profile v2 templates, got: {seen_entries:?}");
}

#[test]
fn live_profile_v2_bitops_endian_checked() {
    assert_live_v2_family_passes(HoleTargetFamily::BitopsEndianChecked, 3);
}

#[test]
fn live_profile_v2_adt_enum_option_try() {
    assert_live_v2_family_passes(HoleTargetFamily::AdtEnumOptionResultTry, 3);
}

#[test]
fn live_profile_v2_alloc_box_vec_drop() {
    assert_live_v2_family_passes(HoleTargetFamily::AllocBoxVecDropUnwind, 3);
}

#[test]
fn live_profile_v2_slices_strings_ranges_simd() {
    assert_live_v2_family_passes(HoleTargetFamily::SlicesStringsRangesSimd, 3);
}

#[test]
fn live_profile_v2_pointers_unions_indirect_ffi() {
    assert_live_v2_family_passes(HoleTargetFamily::PointersUnionsIndirectFfi, 3);
}

#[test]
fn live_profile_v2_scalar_float_bounds() {
    assert_live_v2_family_passes(HoleTargetFamily::ScalarFloatConcurrency, 2);
}
