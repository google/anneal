// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `TaxonomyRegistry`, `finalize_crate_report`,
//! `select_attributed_lines`, `classify_unsafe_site`, and
//! `compute_line_dedup_pareto`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_corpus_scan::{
    AtomicSubcode, COMPOSITE_PARENTS, MAX_ACTIONABLE_BUNDLES, MacroOrigin, RawFunctionInput,
    RawUnsafeOp, SYNTHETIC_BLOCKER_IDS, ScanMetadata, TaxonomyRegistry, UnsafeOpClass,
    UnsafeSupportKind, classify_unsafe_site, compute_line_dedup_pareto, finalize_crate_report,
    select_attributed_lines,
};

fn raw_fn(
    def_index: u32,
    def_path: &str,
    file: &str,
    lines: &[u32],
    blockers: &[&str],
    callees: &[u32],
) -> RawFunctionInput {
    RawFunctionInput {
        def_index,
        def_path: def_path.to_owned(),
        direct_blockers: blockers.iter().map(|s| (*s).to_owned()).collect(),
        local_arg_lines: lines.iter().map(|&l| (file.to_owned(), l)).collect(),
        callees: callees.iter().copied().collect(),
        ..Default::default()
    }
}

fn meta(crate_name: &str, tax_ver: &str) -> ScanMetadata {
    ScanMetadata {
        crate_name: crate_name.to_owned(),
        taxonomy_version: tax_ver.to_owned(),
        ..Default::default()
    }
}

#[test]
fn taxonomy_registry_rejections_and_checked_in_invariants() {
    assert!(TaxonomyRegistry::from_json_str("{not valid json").is_err());

    let reg = TaxonomyRegistry::checked_in().expect("checked-in taxonomy must parse");
    for c in &reg.constructs {
        assert!(
            reg.categories.contains_key(&c.primary_category),
            "unknown primary_category `{}` on `{}`",
            c.primary_category,
            c.id
        );
        for sec in &c.secondary_categories {
            assert!(reg.categories.contains_key(sec), "unknown secondary `{sec}` on `{}`", c.id);
        }
        for sub in &c.atomic_subcodes {
            assert!(
                reg.categories.contains_key(&sub.category),
                "unknown subcode category `{}` on `{}`",
                sub.category,
                sub.sub_id
            );
        }
        assert_eq!(
            c.admissible_for_coverage,
            c.status == "SUPPORTED_END_TO_END",
            "admissible/status mismatch on `{}`",
            c.id
        );
        assert_eq!(
            c.atomic_subcodes.is_empty(),
            !COMPOSITE_PARENTS.contains(&c.id.as_str()),
            "composite/subcode mismatch on `{}`",
            c.id
        );
    }

    let mut bad_schema = reg.clone();
    bad_schema.schema = "anneal-taxonomy/v2".to_owned();
    let err =
        TaxonomyRegistry::from_json_str(&serde_json::to_string(&bad_schema).unwrap()).unwrap_err();
    assert!(err.contains("unexpected taxonomy schema"), "{err}");

    let mut off_by_one = reg.clone();
    off_by_one.total_constructs += 1;
    let err =
        TaxonomyRegistry::from_json_str(&serde_json::to_string(&off_by_one).unwrap()).unwrap_err();
    assert!(err.contains("total_constructs mismatch"), "{err}");

    // Duplicate subcode across two constructs fails closed.
    let mut dup_sub = reg.clone();
    dup_sub.constructs.truncate(2);
    dup_sub.total_constructs = 2;
    let sub_sample = AtomicSubcode {
        sub_id: "shared_sub_id".to_owned(),
        category: "unsafe_ops".to_owned(),
        unsafe_class: "none".to_owned(),
        oracle_coverage: "RUSTC_ONLY".to_owned(),
        desc: "d".to_owned(),
    };
    dup_sub.constructs[0].atomic_subcodes = vec![sub_sample.clone()];
    dup_sub.constructs[1].atomic_subcodes = vec![sub_sample];
    let err =
        TaxonomyRegistry::from_json_str(&serde_json::to_string(&dup_sub).unwrap()).unwrap_err();
    assert!(err.contains("duplicate taxonomy subcode id"), "{err}");

    // Subcode colliding with a top-level construct id fails closed.
    let mut top_collision = reg;
    top_collision.constructs.truncate(2);
    top_collision.total_constructs = 2;
    top_collision.constructs[0].atomic_subcodes.clear();
    top_collision.constructs[1].atomic_subcodes = vec![AtomicSubcode {
        sub_id: top_collision.constructs[0].id.clone(),
        category: "unsafe_ops".to_owned(),
        unsafe_class: "none".to_owned(),
        oracle_coverage: "RUSTC_ONLY".to_owned(),
        desc: "d".to_owned(),
    }];
    let err = TaxonomyRegistry::from_json_str(&serde_json::to_string(&top_collision).unwrap())
        .unwrap_err();
    assert!(err.contains("duplicate taxonomy subcode id"), "{err}");
}

#[test]
fn finalize_closure_cycles_callee_dup_out_dir_and_classify_unsafe_site() {
    // Empty raw_fns sets zero_fn_crate and preserves explicit taxonomy_version.
    let empty_rep = finalize_crate_report(meta("empty_crate", "custom-0.9"), &[], None);
    assert!(empty_rep.zero_fn_crate);
    assert_eq!(empty_rep.taxonomy_version, "custom-0.9");
    assert!(!empty_rep.unit_level_blockers.contains(&"taxonomy_version_mismatch".to_owned()));
    assert_eq!(
        (empty_rep.scanned_loc, empty_rep.direct_admitted_loc, empty_rep.transitive_admitted_loc),
        (0, 0, 0)
    );
    assert!(empty_rep.functions.is_empty());

    // select_attributed_lines prefers non-empty local_arg_lines, else callsite.
    let loc_lines = BTreeSet::from([("src/a.rs".to_owned(), 10)]);
    let call_lines = BTreeSet::from([("src/a.rs".to_owned(), 20)]);
    assert_eq!(select_attributed_lines(&loc_lines, &call_lines), loc_lines);
    assert_eq!(select_attributed_lines(&BTreeSet::new(), &call_lines), call_lines);

    // 3-hop + cyclic safe graph terminates cleanly with sorted callees.
    let mut cyc_a = raw_fn(1, "c::a", "src/lib.rs", &[1], &[], &[2, 1]);
    cyc_a.out_dir_lines =
        BTreeSet::from([("target/out.rs".to_owned(), 5), ("target/out.rs".to_owned(), 6)]);
    let mut cyc_b = raw_fn(2, "c::b", "src/lib.rs", &[2], &[], &[3]);
    cyc_b.out_dir_lines = BTreeSet::from([("target/out.rs".to_owned(), 5)]);
    let cyc_c = raw_fn(3, "c::c", "src/lib.rs", &[3], &[], &[1, 2]);
    let cyc_rep = finalize_crate_report(meta("c", "1.0.0"), &[cyc_c, cyc_b, cyc_a], None);
    assert_eq!(cyc_rep.out_dir_generated_loc, 2);
    assert_eq!((cyc_rep.scanned_loc, cyc_rep.transitive_admitted_loc), (3, 3));
    let all_three = vec!["c::a", "c::b", "c::c"];
    assert_eq!(cyc_rep.functions[0].intra_crate_callees, all_three);
    assert_eq!(cyc_rep.functions[1].intra_crate_callees, all_three);
    assert_eq!(cyc_rep.functions[2].intra_crate_callees, all_three);

    // 3-hop blocker propagation: caller -> mid1 -> mid2 -> leaf("ty_floats").
    let prop_rep = finalize_crate_report(
        meta("p", ""),
        &[
            raw_fn(10, "p::caller", "src/lib.rs", &[10], &[], &[11]),
            raw_fn(11, "p::mid1", "src/lib.rs", &[11], &[], &[12]),
            raw_fn(12, "p::mid2", "src/lib.rs", &[12], &[], &[13]),
            raw_fn(13, "p::leaf", "src/lib.rs", &[13], &["ty_floats"], &[]),
        ],
        None,
    );
    let caller_rec = prop_rep.functions.iter().find(|f| f.def_path == "p::caller").unwrap();
    assert!(caller_rec.direct_admissible);
    assert!(!caller_rec.transitive_admissible);
    assert_eq!(caller_rec.transitive_blockers, vec!["ty_floats"]);

    // `duplicate_def_index` on callee propagates along with sibling blockers.
    let dup_rep = finalize_crate_report(
        meta("d", ""),
        &[
            raw_fn(1, "d::caller", "src/lib.rs", &[1], &[], &[20]),
            raw_fn(20, "d::dup_a", "src/lib.rs", &[2], &["ty_floats"], &[]),
            raw_fn(20, "d::dup_b", "src/lib.rs", &[3], &["ty_union"], &[]),
        ],
        None,
    );
    let d_caller = dup_rep.functions.iter().find(|f| f.def_path == "d::caller").unwrap();
    assert_eq!(d_caller.transitive_blockers, vec!["duplicate_def_index", "ty_floats", "ty_union"]);

    // `classify_unsafe_site` rejects wrong `UnsafeOpClass` and keeps origin.
    let reg = TaxonomyRegistry::checked_in().unwrap();
    for (op_class_id, construct_id, origin) in [
        (UnsafeOpClass::InlineAsm, "ty_raw_ptr_single_level", MacroOrigin::LocalMacro),
        (UnsafeOpClass::RawPtrDeref, "cast_ptr_to_ptr", MacroOrigin::ExternalMacro),
        (UnsafeOpClass::RawPtrDeref, "item_unsafe_fn_entry", MacroOrigin::Desugaring),
    ] {
        let site = classify_unsafe_site(
            &RawUnsafeOp { op_class_id, construct_id: construct_id.to_owned(), origin },
            true,
            Some(&reg),
        );
        assert_eq!(site.modeled_or_assumed, UnsafeSupportKind::Unsupported);
        assert_eq!(site.origin, origin);
    }
}

#[test]
fn pareto_key_separation_line_merging_bundle_bounds_and_mixed_synthetic() {
    // Same (file, line) in two crates and two files in one crate stay distinct.
    let c1 = finalize_crate_report(
        meta("crate_one", ""),
        &[
            raw_fn(1, "c1::a", "src/lib.rs", &[10], &["B_A"], &[]),
            raw_fn(2, "c1::b", "src/other.rs", &[10], &["B_A"], &[]),
        ],
        None,
    );
    let c2 = finalize_crate_report(
        meta("crate_two", ""),
        &[raw_fn(1, "c2::a", "src/lib.rs", &[10], &["B_A"], &[])],
        None,
    );
    let sep = compute_line_dedup_pareto(&[c1, c2]);
    assert_eq!(sep.total_blocked_loc, 3);
    assert_eq!(sep.entries.len(), 1);
    assert_eq!((sep.entries[0].sole_blocker_loc, sep.entries[0].occurrence_loc), (3, 3));

    // Same crate + same (file, line) merges {A} + {B} into {A, B} (sole == 0).
    let merged_rep = finalize_crate_report(
        meta("m", ""),
        &[
            raw_fn(1, "m::f1", "src/lib.rs", &[20], &["A"], &[]),
            raw_fn(2, "m::f2", "src/lib.rs", &[20], &["B"], &[]),
        ],
        None,
    );
    let merged = compute_line_dedup_pareto(&[merged_rep]);
    assert_eq!(merged.total_blocked_loc, 1);
    assert!(merged.entries.iter().all(|e| e.sole_blocker_loc == 0 && e.occurrence_loc == 1));
    assert_eq!(merged.actionable_bundles.len(), 1);
    assert_eq!(merged.actionable_bundles[0].construct_ids, vec!["A", "B"]);

    // 12 coupled size-2 bundles (capped at MAX_ACTIONABLE_BUNDLES = 10) plus
    // one k = 5 line (excluded from actionable_bundles, jumped by greedy).
    let mut bundle_fns: Vec<RawFunctionInput> = (0..12)
        .map(|i| {
            raw_fn(
                i as u32,
                &format!("b::p{i}"),
                "src/lib.rs",
                &[100 + i as u32],
                &[&format!("P{i:02}a"), &format!("P{i:02}b")],
                &[],
            )
        })
        .collect();
    bundle_fns.push(raw_fn(
        99,
        "b::big5",
        "src/lib.rs",
        &[200],
        &["K1", "K2", "K3", "K4", "K5"],
        &[],
    ));
    let b_rep = finalize_crate_report(meta("b", ""), &bundle_fns, None);
    let b_pareto = compute_line_dedup_pareto(&[b_rep]);
    assert_eq!(b_pareto.actionable_bundles.len(), MAX_ACTIONABLE_BUNDLES);
    assert!(b_pareto.actionable_bundles.iter().all(|b| (2..=4).contains(&b.construct_ids.len())));
    assert!(
        b_pareto
            .greedy_sequence
            .iter()
            .any(|s| s.is_bundle && s.construct_ids == vec!["K1", "K2", "K3", "K4", "K5"])
    );

    // Mixed crate_gate_native_libs + SYNTHETIC_BLOCKER_IDS counts as real
    // blocked LOC (not synthetic_only) and strips synthetic IDs from entries.
    let mut mix_meta = meta("mix", "");
    mix_meta.unit_level_blockers.insert("crate_gate_native_libs".to_owned());
    let mix_rep = finalize_crate_report(
        mix_meta,
        &[raw_fn(1, "mix::unresolved", "src/lib.rs", &[30], &[], &[999])],
        None,
    );
    let mix_pareto = compute_line_dedup_pareto(&[mix_rep]);
    assert_eq!((mix_pareto.total_blocked_loc, mix_pareto.synthetic_only_blocked_loc), (1, 0));
    assert_eq!(mix_pareto.entries.len(), 1);
    assert_eq!(mix_pareto.entries[0].construct_id, "crate_gate_native_libs");
    for syn in SYNTHETIC_BLOCKER_IDS {
        assert!(!mix_pareto.entries.iter().any(|e| e.construct_id == *syn));
    }
}
