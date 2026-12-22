// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case integration tests for `anneal_corpus_scan` covering taxonomy
//! validation, `finalize_crate_report` counters and callee closure, and
//! `compute_line_dedup_pareto` exact rational tiebreaking and bundle metrics.

#![forbid(unsafe_code)]

use anneal_corpus_scan::{
    CrateScanReport, FunctionScanRecord, MacroOrigin, RawFunctionInput, ScanMetadata,
    TaxonomyRegistry, compute_line_dedup_pareto, finalize_crate_report,
};

fn raw_fn(
    def_index: u32,
    def_path: &str,
    lines: &[u32],
    blockers: &[&str],
    callees: &[u32],
    is_macro_generated: bool,
) -> RawFunctionInput {
    RawFunctionInput {
        def_index,
        def_path: def_path.to_string(),
        is_macro_generated,
        direct_blockers: blockers.iter().map(|s| (*s).to_string()).collect(),
        local_arg_lines: lines.iter().map(|&l| ("src/lib.rs".to_string(), l)).collect(),
        callees: callees.iter().copied().collect(),
        ..Default::default()
    }
}

fn fn_record(def_path: &str, line: u32, blockers: &[&str]) -> FunctionScanRecord {
    let admissible = blockers.is_empty();
    FunctionScanRecord {
        def_path: def_path.to_string(),
        is_unsafe_fn: false,
        is_generic: false,
        is_macro_generated: false,
        macro_origin: MacroOrigin::DirectSource,
        unique_source_lines: vec![("src/lib.rs".to_string(), line)],
        direct_blockers: blockers.iter().map(|s| (*s).to_string()).collect(),
        transitive_blockers: blockers.iter().map(|s| (*s).to_string()).collect(),
        direct_admissible: admissible,
        transitive_admissible: admissible,
        intra_crate_callees: Vec::new(),
        unsafe_ops: Vec::new(),
    }
}

fn minimal_report(crate_name: &str, functions: Vec<FunctionScanRecord>) -> CrateScanReport {
    CrateScanReport {
        schema: String::from("anneal-crate-scan/v1"),
        scanner_version: String::from("0.1.0"),
        taxonomy_version: String::from("1.0.0"),
        rustc_version: String::from("rustc 1.100.0"),
        crate_name: crate_name.to_string(),
        target_spec: String::from("x86_64-unknown-linux-gnu"),
        crate_type: String::from("lib"),
        edition: String::from("2024"),
        rustc_exit_code: 0,
        post_write_compiler_error: false,
        crate_level_blockers: Vec::new(),
        unit_level_blockers: Vec::new(),
        zero_fn_crate: functions.is_empty(),
        scanned_loc: functions.len(),
        direct_admitted_loc: 0,
        transitive_admitted_loc: 0,
        out_dir_generated_loc: 0,
        macro_generated_fns: 0,
        fns_only_blocked_by_diverging_unsupported_call: 0,
        unsafe_trait_or_impl_decls: 0,
        functions,
    }
}

#[test]
fn taxonomy_empty_constructs_and_finalize_counters_edges() {
    let empty_json = concat_empty_taxonomy();
    let err = TaxonomyRegistry::from_json_str(empty_json).unwrap_err();
    assert_eq!(err, "total_constructs mismatch");

    let reg = TaxonomyRegistry::checked_in().expect("checked-in taxonomy parses");
    let meta = ScanMetadata {
        taxonomy_version: reg.taxonomy_version.clone(),
        crate_name: String::from("demo"),
        ..Default::default()
    };

    let raw_fns = [
        raw_fn(0, "demo::callee", &[1], &[], &[], true),
        raw_fn(1, "demo::caller", &[2], &[], &[0], true),
        raw_fn(2, "demo::div_only_a", &[3], &["term_call_diverging_other_unsupported"], &[], false),
        raw_fn(3, "demo::div_only_b", &[4], &["term_call_diverging_other_unsupported"], &[], false),
        raw_fn(
            4,
            "demo::div_plus_float",
            &[5],
            &["term_call_diverging_other_unsupported", "ty_floats"],
            &[],
            false,
        ),
        raw_fn(5, "demo::float_only", &[6], &["ty_floats"], &[], false),
    ];

    let rep = finalize_crate_report(meta, &raw_fns, Some(&reg));
    assert_eq!(rep.taxonomy_version, reg.taxonomy_version);
    assert!(!rep.unit_level_blockers.contains(&String::from("taxonomy_version_mismatch")));
    assert_eq!(rep.macro_generated_fns, 2);
    assert_eq!(rep.fns_only_blocked_by_diverging_unsupported_call, 2);

    let caller = rep.functions.iter().find(|f| f.def_path == "demo::caller").unwrap();
    assert!(caller.transitive_admissible);
    assert!(!caller.transitive_blockers.contains(&String::from("duplicate_def_index")));
    assert_eq!(caller.intra_crate_callees, vec![String::from("demo::callee")]);
}

const fn concat_empty_taxonomy() -> &'static str {
    "{\"schema\":\"anneal-taxonomy/v1\",\"taxonomy_version\":\"1.0.0\",\
     \"total_constructs\":0,\"categories\":{},\"constructs\":[]}"
}

#[test]
fn pareto_filters_inadmissible_without_blockers_and_computes_exact_metrics() {
    let mut bad_rec = fn_record("c::inadmissible_no_blockers", 1, &[]);
    bad_rec.transitive_admissible = false;
    let rep_empty = compute_line_dedup_pareto(&[minimal_report("c_bad", vec![bad_rec])]);
    assert_eq!(rep_empty.total_blocked_loc, 0);
    assert_eq!(rep_empty.synthetic_only_blocked_loc, 0);
    assert!(rep_empty.entries.is_empty());

    // 3 lines with `{"b_x", "b_y"}` and 2 lines with `{"b_x"}` -> bundle
    // `["b_x", "b_y"]` has `exact_unlock_loc = 5`, `len = 2`, ratio `2.5`.
    let mut fns = Vec::new();
    for line in 1..=3u32 {
        fns.push(fn_record(&format!("c::pair_{line}"), line, &["b_x", "b_y"]));
    }
    for line in 4..=5u32 {
        fns.push(fn_record(&format!("c::solo_{line}"), line, &["b_x"]));
    }
    let rep = compute_line_dedup_pareto(&[minimal_report("c_bundle", fns)]);
    let bx = rep.entries.iter().find(|e| e.construct_id == "b_x").unwrap();
    let by = rep.entries.iter().find(|e| e.construct_id == "b_y").unwrap();
    // `b_x`: 3 * (1/2) + 2 * 1 = 3.5; `b_y`: 3 * (1/2) = 1.5.
    assert!((bx.equal_split_credit_loc - 3.5).abs() < 1e-12, "got {}", bx.equal_split_credit_loc);
    assert!((by.equal_split_credit_loc - 1.5).abs() < 1e-12, "got {}", by.equal_split_credit_loc);

    assert_eq!(rep.actionable_bundles.len(), 1);
    let bundle = &rep.actionable_bundles[0];
    assert_eq!(bundle.construct_ids, vec![String::from("b_x"), String::from("b_y")]);
    assert_eq!(bundle.exact_unlock_loc, 5);
    assert!(
        (bundle.unlock_per_construct_loc - 2.5).abs() < 1e-12,
        "got {}",
        bundle.unlock_per_construct_loc
    );
}

#[test]
fn pareto_rational_tiebreak_resists_den_reduction_and_gcd_overflow() {
    // Part A: `c_half_plus_quarter` (1/2 + 1/4 = 3/4) sits strictly between
    // `c_five_eighths` (5/8) and `c_seven_eighths` (7/8). Scaling `den` or
    // `add_d` by `* g` instead of `/ g` yields `3/2` (> `7/8`) or `9/16`
    // (< `5/8`), and omitting `/ g` yields `1` or `5/8` (tiebreak loss).
    let mut fns_a = Vec::new();
    let mut next_line = 1u32;
    let mut push_line = |blockers: &[&str]| {
        fns_a.push(fn_record(&format!("a::f_{next_line}"), next_line, blockers));
        next_line += 1;
    };
    push_line(&["c_half_plus_quarter", "pad_a1"]); // k = 2
    push_line(&["c_half_plus_quarter", "pad_a2", "pad_a3", "pad_a4"]); // k = 4
    let five_eighths_pads: Vec<String> = (0..7).map(|i| format!("p5_{i}")).collect();
    let five_eighths_refs: Vec<&str> = std::iter::once("c_five_eighths")
        .chain(five_eighths_pads.iter().map(String::as_str))
        .collect();
    for _ in 0..5 {
        push_line(&five_eighths_refs); // 5 * (1/8) = 5/8
    }
    let seven_eighths_pads: Vec<String> = (0..7).map(|i| format!("p7_{i}")).collect();
    let seven_eighths_refs: Vec<&str> = std::iter::once("c_seven_eighths")
        .chain(seven_eighths_pads.iter().map(String::as_str))
        .collect();
    for _ in 0..7 {
        push_line(&seven_eighths_refs); // 7 * (1/8) = 7/8
    }

    let rep_a = compute_line_dedup_pareto(&[minimal_report("a", fns_a)]);
    let pos = |id: &str| rep_a.entries.iter().position(|e| e.construct_id == id).unwrap();
    assert!(
        pos("c_seven_eighths") < pos("c_half_plus_quarter")
            && pos("c_half_plus_quarter") < pos("c_five_eighths"),
        "unexpected order: {:?}",
        rep_a.entries.iter().map(|e| &e.construct_id).collect::<Vec<_>>()
    );

    // Part B: force unreduced denominators to overflow `u128` while `lcm` fits.
    // Both `a_sevens` (21 lines of k=7, exact `3`) and `b_nines` (27 lines of
    // k=9, exact `3`) share `k = 6, 12, ..., 180` (`30` lines whose unreduced
    // product exceeds `2^128` while `lcm` fits in `u64`). Under exact rational
    // equality, `"a_sevens"` sorts first by name; under `f64` fallback,
    // repeated `1/9` rounds upward while `1/7` rounds downward, putting
    // `"b_nines"` ahead of `"a_sevens"`.
    let mut fns_b = Vec::new();
    let mut line_b = 1u32;
    for copy in 0..21u32 {
        let mut set = vec![String::from("a_sevens")];
        for p in 0..6 {
            set.push(format!("zz_a7_{copy:02}_{p}"));
        }
        let refs: Vec<&str> = set.iter().map(String::as_str).collect();
        fns_b.push(fn_record(&format!("b::a7_{line_b}"), line_b, &refs));
        line_b += 1;
    }
    for copy in 0..27u32 {
        let mut set = vec![String::from("b_nines")];
        for p in 0..8 {
            set.push(format!("zz_b9_{copy:02}_{p}"));
        }
        let refs: Vec<&str> = set.iter().map(String::as_str).collect();
        fns_b.push(fn_record(&format!("b::b9_{line_b}"), line_b, &refs));
        line_b += 1;
    }

    for m in 1..=30usize {
        let k = 6 * m;
        let mut shared = vec![String::from("a_sevens"), String::from("b_nines")];
        for p in 0..(k - 2) {
            shared.push(format!("00_s_{k:03}_{p}"));
        }
        let refs: Vec<&str> = shared.iter().map(String::as_str).collect();
        fns_b.push(fn_record(&format!("b::shared_{line_b}"), line_b, &refs));
        line_b += 1;
    }

    let rep_b = compute_line_dedup_pareto(&[minimal_report("b", fns_b)]);
    let pos_a = rep_b.entries.iter().position(|e| e.construct_id == "a_sevens").unwrap();
    let pos_b = rep_b.entries.iter().position(|e| e.construct_id == "b_nines").unwrap();
    assert!(
        pos_a < pos_b,
        "expected exact rational tiebreak to put a_sevens before b_nines, got {pos_a} vs {pos_b}"
    );
}
