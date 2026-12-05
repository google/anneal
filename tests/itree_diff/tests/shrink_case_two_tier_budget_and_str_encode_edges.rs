// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Integration tests for `shrink_case_two_tier_with_budget` (budget bounds,
//! two-tier caching/counters, Pass 1..6 reductions) and `encode_str_field`.

use std::{
    cell::Cell,
    collections::{BTreeMap, VecDeque},
    time::Duration,
};

use anneal_itree_diff::{
    fuzzer::FuzzArithOp,
    outcome::IntKind,
    shrink::{
        FastLegStrategy, HandleId, ShrinkBudget, ShrinkHelper, ShrinkHelperOp, ShrinkInput,
        ShrinkStep, ShrinkableCase, canonical_shrinkable_case_skeleton_hash,
        shrink_case_two_tier_with_budget,
    },
    trace_observer::{EnvAction, EnvSchedule},
};

fn base_case() -> ShrinkableCase {
    ShrinkableCase {
        name: "case".to_owned(),
        scalar_width: IntKind::U32,
        inputs: Vec::new(),
        struct_fields: Vec::new(),
        slice_len: None,
        slice_align: 1,
        helpers: Vec::new(),
        steps: Vec::new(),
        env_schedule: EnvSchedule::default(),
        return_local: 0,
    }
}

fn ok_budget(max_evals: usize) -> ShrinkBudget {
    ShrinkBudget { max_evals, max_duration: Duration::from_secs(30) }
}

fn sched_global(n: usize) -> EnvSchedule {
    let global = (0..n).map(|i| EnvAction::ReturnBytes(vec![i as u8 + 1])).collect();
    EnvSchedule { global, per_callee: BTreeMap::new() }
}

fn helper(helper_id: usize, multiplier: u64, addend: u64) -> ShrinkHelper {
    ShrinkHelper { helper_id, multiplier, addend, op: ShrinkHelperOp::AffineMulAdd }
}

fn hcall(helper_id: usize, dst_local: usize) -> ShrinkStep {
    ShrinkStep::HelperCall {
        dst_local,
        helper_id,
        block_id: helper_id + 1,
        bias: 2,
        rhs_local: None,
    }
}

#[test]
fn two_tier_budget_cache_def_use_and_fast_leg_edges() {
    let c0 = base_case();
    let r_zero = shrink_case_two_tier_with_budget(
        &c0,
        ok_budget(0),
        FastLegStrategy::FullFourWay,
        |_| true,
        |_| true,
    );
    assert!(!r_zero.succeeded && r_zero.budget_exhausted && !r_zero.is_one_minimal);
    assert!(!r_zero.converged_1_minimal && r_zero.predicate_evaluations == 0);

    let r_fail = shrink_case_two_tier_with_budget(
        &c0,
        ok_budget(16),
        FastLegStrategy::FullFourWay,
        |_| true,
        |_| false,
    );
    assert!(!r_fail.succeeded && !r_fail.budget_exhausted && !r_fail.is_one_minimal);
    assert_eq!((r_fail.predicate_evaluations, r_fail.pass_stats.full_oracle_evaluations), (1, 1));
    assert_eq!(r_fail.pass_stats.fast_leg_evaluations, 0);

    // Budget exhaustion mid-Pass 1 stops before Pass 2 removes steps.
    let mut c_tight = base_case();
    c_tight.env_schedule = sched_global(2);
    c_tight.steps = vec![ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Add, imm: 1 }];
    let r_tight = shrink_case_two_tier_with_budget(
        &c_tight,
        ok_budget(2),
        FastLegStrategy::FullFourWay,
        |_| true,
        |c| !c.env_schedule.is_empty(),
    );
    assert!(r_tight.budget_exhausted && !r_tight.is_one_minimal && !r_tight.converged_1_minimal);
    assert_eq!(r_tight.predicate_evaluations, 2);
    assert_eq!(r_tight.minimized.steps.len(), 1);

    // Two-tier fast-leg short-circuiting, def-use skipping, and cache reuse.
    let mut c_two = base_case();
    c_two.env_schedule = sched_global(2);
    c_two.steps = vec![
        ShrinkStep::Alloc { handle: HandleId(0), size: 8, align: 1, local_id: 1 },
        ShrinkStep::ArithImm { dst_local: 2, op: FuzzArithOp::Add, imm: 1 },
        ShrinkStep::UseHandle { handle: HandleId(0), offset: 0, len: 4, align: 1, local_id: 1 },
    ];
    let fast_calls = Cell::new(0usize);
    let full_calls = Cell::new(0usize);
    let r_two = shrink_case_two_tier_with_budget(
        &c_two,
        ok_budget(128),
        FastLegStrategy::MiriUbFirst,
        |c| {
            fast_calls.set(fast_calls.get() + 1);
            c.steps.len() >= 2 && matches!(c.steps.last(), Some(ShrinkStep::UseHandle { .. }))
        },
        |c| {
            full_calls.set(full_calls.get() + 1);
            c.steps.len() >= 2
                && !c.env_schedule.is_empty()
                && matches!(c.steps.last(), Some(ShrinkStep::UseHandle { .. }))
        },
    );
    assert!(r_two.succeeded && r_two.is_one_minimal && !r_two.budget_exhausted);
    assert_eq!(r_two.minimized.steps.len(), 2);
    assert_eq!(r_two.pass_stats.schedule_ddmin_reductions, 1);
    assert_eq!(r_two.pass_stats.def_use_filter_skips, 21);
    assert_eq!(r_two.pass_stats.fast_leg_strategy, FastLegStrategy::MiriUbFirst);
    assert!(r_two.pass_stats.fast_leg_evaluations >= 1);
    assert_eq!(r_two.pass_stats.fast_leg_evaluations, fast_calls.get());
    assert!(r_two.pass_stats.fast_leg_rejections >= 1);
    assert_eq!(r_two.pass_stats.full_oracle_evaluations, full_calls.get());
    assert!(r_two.pass_stats.full_oracle_evaluations < r_two.predicate_evaluations);

    // seen == 0 must skip fast_leg_check even under MiriUbFirst.
    let r_seen0 = shrink_case_two_tier_with_budget(
        &c0,
        ok_budget(8),
        FastLegStrategy::MiriUbFirst,
        |_| false,
        |_| true,
    );
    assert!(r_seen0.succeeded && r_seen0.is_one_minimal);
    assert_eq!(r_seen0.pass_stats.fast_leg_rejections, r_seen0.pass_stats.fast_leg_evaluations);

    let full_only = shrink_case_two_tier_with_budget(
        &c_two,
        ok_budget(128),
        FastLegStrategy::FullFourWay,
        |_| panic!("fast_leg_check must not run for FullFourWay"),
        |c| matches!(c.steps.last(), Some(ShrinkStep::UseHandle { .. })),
    );
    assert_eq!(full_only.pass_stats.fast_leg_strategy, FastLegStrategy::FullFourWay);
    assert_eq!(full_only.pass_stats.fast_leg_evaluations, 0);
    assert_eq!(full_only.pass_stats.fast_leg_rejections, 0);
}

#[test]
fn helper_prune_and_input_type_layout_narrowing_edges() {
    let mut c = base_case();
    c.scalar_width = IntKind::U64;
    c.inputs = vec![
        ShrinkInput { local_id: 1, width: IntKind::U32, value: 7, align_hint: None },
        ShrinkInput { local_id: 2, width: IntKind::U64, value: 0x1_0005, align_hint: Some(16) },
    ];
    c.helpers = vec![helper(0, 20, 15), helper(1, 20, 15)];
    c.steps = vec![hcall(0, 1), hcall(1, 2)];

    let r = shrink_case_two_tier_with_budget(
        &c,
        ok_budget(512),
        FastLegStrategy::FullFourWay,
        |_| true,
        |cand| {
            let has_in2 = cand.inputs.iter().any(|i| {
                i.local_id == 2
                    && i.width.bit_width() >= 8
                    && (i.value & 0xff) == 5
                    && i.align_hint.is_some_and(|a| a >= 4)
            });
            let has_h1 =
                cand.helpers.iter().any(|h| h.helper_id == 1 && h.multiplier >= 3 && h.addend >= 5);
            let has_step1 =
                cand.steps.iter().any(|s| matches!(s, ShrinkStep::HelperCall { helper_id: 1, .. }));
            cand.scalar_width.bit_width() >= 16 && has_in2 && has_h1 && has_step1
        },
    );
    assert!(r.succeeded && r.is_one_minimal && r.converged_1_minimal && !r.budget_exhausted);
    assert_eq!(r.minimized.scalar_width, IntKind::U16);
    assert_eq!(r.minimized.inputs.len(), 1);
    assert_eq!(
        (
            r.minimized.inputs[0].width,
            r.minimized.inputs[0].value,
            r.minimized.inputs[0].align_hint
        ),
        (IntKind::U8, 5, Some(4))
    );
    assert_eq!(r.minimized.helpers.len(), 1);
    assert_eq!(
        (
            r.minimized.helpers[0].helper_id,
            r.minimized.helpers[0].multiplier,
            r.minimized.helpers[0].addend
        ),
        (1, 3, 5)
    );
    assert_eq!(r.pass_stats.call_cfg_collapse_reductions, 1);
    assert_eq!(r.pass_stats.type_layout_narrow_reductions, 7);
    assert_eq!(r.pass_stats.stride_diff_proxy_reductions, 3);

    // Unused helpers are retained if oracle rejects helper pruning.
    let mut c_keep = base_case();
    c_keep.helpers = vec![helper(0, 1, 0), helper(1, 1, 0)];
    c_keep.steps = vec![ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Add, imm: 1 }];
    let r_keep = shrink_case_two_tier_with_budget(
        &c_keep,
        ok_budget(128),
        FastLegStrategy::FullFourWay,
        |_| true,
        |cand| cand.helpers.len() == 2 && !cand.steps.is_empty(),
    );
    assert_eq!(r_keep.minimized.helpers.len(), 2);
    assert_eq!(r_keep.pass_stats.call_cfg_collapse_reductions, 0);

    // Dropping Some(align_hint) to None when predicate permits it.
    let mut c_drop_align = base_case();
    c_drop_align.scalar_width = IntKind::U8;
    c_drop_align.inputs =
        vec![ShrinkInput { local_id: 1, width: IntKind::U8, value: 0, align_hint: Some(8) }];
    let r_drop = shrink_case_two_tier_with_budget(
        &c_drop_align,
        ok_budget(64),
        FastLegStrategy::FullFourWay,
        |_| true,
        |cand| cand.inputs.len() == 1,
    );
    assert_eq!(r_drop.minimized.inputs[0].align_hint, None);
    assert_eq!(r_drop.pass_stats.type_layout_narrow_reductions, 1);
}

#[test]
fn struct_fields_slice_align_len_and_input_value_narrowing_edges() {
    let mut c = base_case();
    c.scalar_width = IntKind::U8;
    c.struct_fields = vec![IntKind::U64, IntKind::U32];
    c.slice_align = 8;
    c.slice_len = Some(16);

    let r = shrink_case_two_tier_with_budget(
        &c,
        ok_budget(256),
        FastLegStrategy::FullFourWay,
        |_| true,
        |cand| {
            cand.struct_fields.first().is_some_and(|w| w.bit_width() >= 16)
                && cand.slice_align >= 4
                && cand.slice_len.is_some_and(|n| n >= 8)
        },
    );
    assert!(r.succeeded && r.is_one_minimal && !r.budget_exhausted);
    assert_eq!(r.minimized.struct_fields, vec![IntKind::U16]);
    assert_eq!((r.minimized.slice_align, r.minimized.slice_len), (4, Some(8)));
    assert_eq!(r.pass_stats.type_layout_narrow_reductions, 5);

    // Dropping slice_len to None increments type_layout_narrow_reductions.
    let mut c_sdrop = base_case();
    c_sdrop.scalar_width = IntKind::U8;
    c_sdrop.slice_len = Some(4);
    let r_sdrop = shrink_case_two_tier_with_budget(
        &c_sdrop,
        ok_budget(32),
        FastLegStrategy::FullFourWay,
        |_| true,
        |_| true,
    );
    assert_eq!(r_sdrop.minimized.slice_len, None);
    assert_eq!(r_sdrop.pass_stats.type_layout_narrow_reductions, 1);

    // Dropping slice_len to None and narrowing input value with align_hint.
    let mut c2 = base_case();
    c2.scalar_width = IntKind::U8;
    c2.slice_len = Some(12);
    c2.inputs =
        vec![ShrinkInput { local_id: 1, width: IntKind::U64, value: 100, align_hint: Some(8) }];
    let r2 = shrink_case_two_tier_with_budget(
        &c2,
        ok_budget(256),
        FastLegStrategy::FullFourWay,
        |_| true,
        |cand| {
            cand.inputs.first().is_some_and(|i| {
                i.value >= 16 && i.width.bit_width() >= 16 && i.align_hint == Some(8)
            })
        },
    );
    assert_eq!(r2.minimized.slice_len, None);
    assert_eq!(r2.minimized.inputs[0].value, 16);
    assert_eq!(r2.pass_stats.type_layout_narrow_reductions, 3);
    assert_eq!(r2.pass_stats.stride_diff_proxy_reductions, 1);

    // Irreducible inputs/struct_fields/helpers/slice_align/slice_len(0).
    let mut c3 = base_case();
    c3.scalar_width = IntKind::U8;
    c3.inputs = vec![ShrinkInput { local_id: 0, width: IntKind::U8, value: 0, align_hint: None }];
    c3.struct_fields = vec![IntKind::U8];
    c3.helpers = vec![helper(0, 0, 0)];
    c3.slice_len = Some(0);
    let r3 = shrink_case_two_tier_with_budget(
        &c3,
        ok_budget(64),
        FastLegStrategy::FullFourWay,
        |_| true,
        |cand| {
            cand.inputs.len() == 1
                && cand.struct_fields.len() == 1
                && cand.helpers.len() == 1
                && cand.slice_len.is_some()
        },
    );
    assert_eq!(r3.minimized.slice_len, Some(0));
    assert_eq!(r3.pass_stats.type_layout_narrow_reductions, 0);
    assert_eq!(r3.pass_stats.stride_diff_proxy_reductions, 0);
}

#[test]
fn alpha_rename_convergence_and_encode_str_field_key_edges() {
    let mut c = base_case();
    c.scalar_width = IntKind::U8;
    c.return_local = 9;
    c.steps = vec![
        ShrinkStep::Alloc { handle: HandleId(5), size: 8, align: 1, local_id: 9 },
        ShrinkStep::UseHandle { handle: HandleId(5), offset: 0, len: 4, align: 1, local_id: 9 },
    ];
    let r = shrink_case_two_tier_with_budget(
        &c,
        ok_budget(128),
        FastLegStrategy::FullFourWay,
        |_| true,
        |cand| {
            matches!(
                cand.steps.as_slice(),
                [ShrinkStep::Alloc { .. }, ShrinkStep::UseHandle { .. }]
            )
        },
    );
    assert!(r.succeeded && r.is_one_minimal && !r.budget_exhausted);
    assert_eq!(r.pass_stats.alpha_rename_applied, 1);
    assert_eq!(r.minimized.return_local, 0);
    assert_eq!(
        r.minimized.steps[0],
        ShrinkStep::Alloc { handle: HandleId(0), size: 0, align: 1, local_id: 0 }
    );

    // encode_str_field separates equal-, unequal-, and prefix-collision keys.
    let case_with_callees = |names: &[&str]| {
        let mut sc = base_case();
        for name in names {
            sc.env_schedule.per_callee.insert((*name).to_owned(), VecDeque::new());
        }
        canonical_shrinkable_case_skeleton_hash(&sc)
    };
    assert_ne!(case_with_callees(&["foo"]), case_with_callees(&["bar"]));
    assert_ne!(case_with_callees(&["callee_a"]), case_with_callees(&["callee_bb"]));
    assert_ne!(case_with_callees(&["a", "b"]), case_with_callees(&["a:;b"]));
}
