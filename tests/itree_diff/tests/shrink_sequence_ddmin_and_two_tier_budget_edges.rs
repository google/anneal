// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use std::{cell::Cell, time::Duration};

use anneal_itree_diff::{
    fuzzer::{FuzzArithOp, FuzzProgram, FuzzStep},
    shrink::{
        FastLegStrategy, ShrinkBudget, shrink_fuzz_program_two_tier_with_budget,
        shrink_sequence_1_minimal,
    },
};

fn program(steps: Vec<FuzzStep>) -> FuzzProgram {
    FuzzProgram { seed: 44, index: 3, input_x: 0, input_y: 0, steps, applied_mutators: Vec::new() }
}

fn add(imm: u32) -> FuzzStep {
    FuzzStep::ArithImm { op: FuzzArithOp::Add, imm }
}

fn shrink_full(
    prog: &FuzzProgram,
    pred: impl Fn(&FuzzProgram) -> bool,
) -> anneal_itree_diff::shrink::ProgramShrinkResult {
    shrink_fuzz_program_two_tier_with_budget(
        prog,
        ShrinkBudget::default(),
        FastLegStrategy::FullFourWay,
        &pred,
        &pred,
    )
}

#[test]
fn sequence_ddmin_empty_failing_and_short_circuit() {
    let empty_calls = Cell::new(0usize);
    let empty = shrink_sequence_1_minimal::<u32, _>(&[], |slice| {
        empty_calls.set(empty_calls.get() + 1);
        slice.is_empty()
    });
    assert_eq!(empty.original_len, 0);
    assert!(empty.minimized.is_empty());
    assert!(empty.succeeded);
    assert!(empty.is_one_minimal);
    assert_eq!(empty.predicate_evaluations, 1);
    assert_eq!(empty.predicate_evaluations, empty_calls.get());

    let fail_calls = Cell::new(0usize);
    let failed = shrink_sequence_1_minimal(&[1u32, 2, 3], |_| {
        fail_calls.set(fail_calls.get() + 1);
        false
    });
    assert_eq!(failed.original_len, 3);
    assert_eq!(failed.minimized, vec![1, 2, 3]);
    assert!(!failed.succeeded);
    assert!(!failed.is_one_minimal);
    assert_eq!(failed.predicate_evaluations, 1);
    assert_eq!(failed.predicate_evaluations, fail_calls.get());

    let fast_calls = Cell::new(0usize);
    let fast = shrink_sequence_1_minimal(&[1u32, 2, 3], |_| {
        fast_calls.set(fast_calls.get() + 1);
        true
    });
    assert!(fast.minimized.is_empty());
    assert!(fast.succeeded);
    assert!(fast.is_one_minimal);
    assert_eq!(fast.predicate_evaluations, 2);
    assert_eq!(fast.predicate_evaluations, fast_calls.get());

    let one_calls = Cell::new(0usize);
    let one = shrink_sequence_1_minimal(&[42u32], |slice| {
        one_calls.set(one_calls.get() + 1);
        slice == [42]
    });
    assert_eq!(one.minimized, vec![42]);
    assert!(one.succeeded);
    assert!(one.is_one_minimal);
    assert_eq!(one.predicate_evaluations, 3);
    assert_eq!(one.predicate_evaluations, one_calls.get());

    // A 2-element irreducible slice runs initial (1), empty (1), Pass A (2),
    // Pass B (2), and the final fixpoint sweep (2) for 8 total checks.
    let two_calls = Cell::new(0usize);
    let two = shrink_sequence_1_minimal(&[10u32, 20], |slice| {
        two_calls.set(two_calls.get() + 1);
        slice == [10, 20]
    });
    assert_eq!(two.minimized, vec![10, 20]);
    assert!(two.succeeded);
    assert!(two.is_one_minimal);
    assert_eq!(two.predicate_evaluations, 8);
    assert_eq!(two.predicate_evaluations, two_calls.get());
}

#[test]
fn sequence_ddmin_pass_a_partition_halving_and_bounds() {
    let seq8: Vec<u32> = (0..8).collect();

    let left_calls = Cell::new(0usize);
    let left = shrink_sequence_1_minimal(&seq8, |slice| {
        left_calls.set(left_calls.get() + 1);
        slice == seq8.as_slice() || slice == [0, 1, 2, 3]
    });
    assert_eq!(left.minimized, vec![0, 1, 2, 3]);
    assert_eq!(left.predicate_evaluations, 19);
    assert_eq!(left.predicate_evaluations, left_calls.get());

    let right_calls = Cell::new(0usize);
    let right = shrink_sequence_1_minimal(&seq8, |slice| {
        right_calls.set(right_calls.get() + 1);
        slice == seq8.as_slice() || slice == [4, 5, 6, 7]
    });
    assert_eq!(right.minimized, vec![4, 5, 6, 7]);
    assert_eq!(right.predicate_evaluations, 20);
    assert_eq!(right.predicate_evaluations, right_calls.get());

    // Binary partitioning isolates [14, 15] in 16 elements well under the
    // linear fixpoint sweep cost.
    let seq16: Vec<u32> = (0..16).collect();
    let tail_calls = Cell::new(0usize);
    let tail = shrink_sequence_1_minimal(&seq16, |slice| {
        tail_calls.set(tail_calls.get() + 1);
        slice.contains(&14) && slice.contains(&15)
    });
    assert_eq!(tail.minimized, vec![14, 15]);
    assert!(tail.is_one_minimal);
    assert!(tail.predicate_evaluations <= 14);
    assert_eq!(tail.predicate_evaluations, tail_calls.get());
}

#[test]
fn sequence_ddmin_pass_b_complements_and_granularity_steps() {
    let seq8: Vec<u32> = (0..8).collect();

    // Pass B at granularity 4 drops [4, 5] at index 2 to isolate the 6-element
    // complement without single-element fixpoint reachability.
    let mid_drop_calls = Cell::new(0usize);
    let mid_drop = shrink_sequence_1_minimal(&seq8, |slice| {
        mid_drop_calls.set(mid_drop_calls.get() + 1);
        slice == seq8.as_slice() || slice == [0, 1, 2, 3, 6, 7]
    });
    assert_eq!(mid_drop.minimized, vec![0, 1, 2, 3, 6, 7]);
    assert_eq!(mid_drop.predicate_evaluations, mid_drop_calls.get());

    // Pass B at granularity 4 on 11 elements drops [0, 1], setting
    // n = (4 - 1).max(2) = 3 so Pass A at length 9, granularity 3 probes [3..6]
    // ([5, 6, 7]), where end + start == len (6 + 3 == 9). Gate [5, 6, 7] on
    // having accepted Pass B's [2..11] first because [5..8] matches granularity
    // 4's earlier Pass A chunk on the 11-element input.
    let seq11: Vec<u32> = (0..11).collect();
    let mut unlocked_after_pass_b = false;
    let chain_calls = Cell::new(0usize);
    let chain = shrink_sequence_1_minimal(&seq11, |slice| {
        chain_calls.set(chain_calls.get() + 1);
        if slice == seq11.as_slice() {
            return true;
        }
        if slice == [2, 3, 4, 5, 6, 7, 8, 9, 10] {
            unlocked_after_pass_b = true;
            return true;
        }
        unlocked_after_pass_b && slice == [5, 6, 7]
    });
    assert_eq!(chain.minimized, vec![5, 6, 7]);
    assert_eq!(chain.predicate_evaluations, chain_calls.get());

    // Doubling granularity from 4 to 8 on 12 elements hits [1, 2] before any
    // intermediate +2 step to granularity 6.
    let seq12: Vec<u32> = (0..12).collect();
    let double_calls = Cell::new(0usize);
    let doubled = shrink_sequence_1_minimal(&seq12, |slice| {
        double_calls.set(double_calls.get() + 1);
        slice == seq12.as_slice() || slice == [1, 2]
    });
    assert_eq!(doubled.minimized, vec![1, 2]);
    assert!(doubled.predicate_evaluations <= 24);
    assert_eq!(doubled.predicate_evaluations, double_calls.get());
}

#[test]
fn two_tier_budget_zero_and_loop_arith_pass_counters() {
    let init = program(vec![FuzzStep::ArithImm { op: FuzzArithOp::Sub, imm: 3 }]);

    let zero_evals = shrink_fuzz_program_two_tier_with_budget(
        &init,
        ShrinkBudget { max_evals: 0, max_duration: Duration::from_secs(10) },
        FastLegStrategy::FullFourWay,
        |_| true,
        |_| true,
    );
    assert!(zero_evals.budget_exhausted);
    assert!(!zero_evals.succeeded);
    assert!(!zero_evals.is_one_minimal);
    assert!(!zero_evals.converged_1_minimal);
    assert_eq!(zero_evals.predicate_evaluations, 0);

    let zero_dur = shrink_fuzz_program_two_tier_with_budget(
        &init,
        ShrinkBudget { max_evals: 32, max_duration: Duration::ZERO },
        FastLegStrategy::FullFourWay,
        |_| true,
        |_| true,
    );
    assert!(zero_dur.budget_exhausted);
    assert!(!zero_dur.succeeded);
    assert!(!zero_dur.is_one_minimal);
    assert_eq!(zero_dur.predicate_evaluations, 0);

    // BoundedLoop with iters == 1 skips the iters > 1 reduction candidate so
    // call_cfg_collapse_reductions stays 0 when ArithImm replacement fails.
    let loop_one = program(vec![FuzzStep::BoundedLoop { iters: 1, step_imm: 5 }]);
    let loop_one_res = shrink_fuzz_program_two_tier_with_budget(
        &loop_one,
        ShrinkBudget::default(),
        FastLegStrategy::MiriAndRustcFirst,
        |p| matches!(p.steps.as_slice(), [FuzzStep::BoundedLoop { .. }]),
        |p| matches!(p.steps.as_slice(), [FuzzStep::BoundedLoop { .. }]),
    );
    assert!(loop_one_res.succeeded);
    assert_eq!(loop_one_res.minimized.steps, vec![FuzzStep::BoundedLoop { iters: 1, step_imm: 0 }]);
    assert_eq!(loop_one_res.pass_stats.call_cfg_collapse_reductions, 0);

    // BoundedLoop with iters == 4 collapses to iters == 1 once and records 1.
    let loop_four = program(vec![FuzzStep::BoundedLoop { iters: 4, step_imm: 5 }]);
    let loop_four_res = shrink_fuzz_program_two_tier_with_budget(
        &loop_four,
        ShrinkBudget::default(),
        FastLegStrategy::MiriAndRustcFirst,
        |p| matches!(p.steps.as_slice(), [FuzzStep::BoundedLoop { .. }]),
        |p| matches!(p.steps.as_slice(), [FuzzStep::BoundedLoop { .. }]),
    );
    assert_eq!(
        loop_four_res.minimized.steps,
        vec![FuzzStep::BoundedLoop { iters: 1, step_imm: 0 }]
    );
    assert_eq!(loop_four_res.pass_stats.call_cfg_collapse_reductions, 1);

    // ArithImm with Add must not be re-normalized or counted in Pass 4, and
    // FullFourWay must not invoke fast_leg_check after the initial evaluation.
    let add_only = program(vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 5 }]);
    let add_res = shrink_fuzz_program_two_tier_with_budget(
        &add_only,
        ShrinkBudget::default(),
        FastLegStrategy::FullFourWay,
        |_| false,
        |p| !p.steps.is_empty(),
    );
    assert_eq!(add_res.minimized.steps, vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 0 }]);
    assert_eq!(add_res.pass_stats.type_layout_narrow_reductions, 0);
    assert_eq!(add_res.pass_stats.fast_leg_evaluations, 0);

    // Non-Add ArithImm normalizes in Pass 4 when Add preserves the predicate.
    let xor_step = program(vec![FuzzStep::ArithImm { op: FuzzArithOp::Xor, imm: 5 }]);
    let xor_res = shrink_full(&xor_step, |p| !p.steps.is_empty());
    assert_eq!(xor_res.minimized.steps, vec![add(0)]);
    assert_eq!(xor_res.pass_stats.type_layout_narrow_reductions, 1);

    // Pass 4 rejects Add(8), then Pass 5 shrinks Sub(8) -> Sub(0) and directly
    // normalizes Sub(0) -> Add(0) inside Pass 5 so Pass 4 never counts it.
    let sub_eight = program(vec![FuzzStep::ArithImm { op: FuzzArithOp::Sub, imm: 8 }]);
    let sub_res = shrink_full(&sub_eight, |p| match p.steps.as_slice() {
        [FuzzStep::ArithImm { op, imm }] => (*op == FuzzArithOp::Sub && *imm == 8) || *imm == 0,
        _ => false,
    });
    assert_eq!(sub_res.minimized.steps, vec![add(0)]);
    assert_eq!(sub_res.pass_stats.type_layout_narrow_reductions, 0);
}

#[test]
fn two_tier_fast_leg_budget_and_counter_accounting() {
    let init = program(vec![add(5), add(5)]);
    let fast_calls = Cell::new(0usize);
    let full_calls = Cell::new(0usize);

    // Reject [5, 5], short slices, and imm < 2 in fast_leg_check so:
    // - seen == 0 bypasses fast_leg_check;
    // - seen > 0 uses fast_leg_check under non-FullFourWay strategies;
    // - fast/full evaluation and rejection counters increment accurately;
    // - max_evals == 6 halts step 1 after step 0 shrinks to imm == 2.
    let res = shrink_fuzz_program_two_tier_with_budget(
        &init,
        ShrinkBudget { max_evals: 6, max_duration: Duration::from_secs(60) },
        FastLegStrategy::MiriUbFirst,
        |p| {
            fast_calls.set(fast_calls.get() + 1);
            p.steps != init.steps
                && matches!(
                    p.steps.as_slice(),
                    [FuzzStep::ArithImm { imm: a, .. }, FuzzStep::ArithImm { imm: b, .. }]
                        if *a >= 2 && *b >= 2
                )
        },
        |p| {
            full_calls.set(full_calls.get() + 1);
            matches!(
                p.steps.as_slice(),
                [FuzzStep::ArithImm { imm: a, .. }, FuzzStep::ArithImm { imm: b, .. }]
                    if *a >= 2 && *b >= 2
            )
        },
    );

    assert!(res.succeeded);
    assert!(res.budget_exhausted);
    assert!(!res.is_one_minimal);
    assert!(!res.converged_1_minimal);
    assert_eq!(res.minimized.steps, vec![add(2), add(5)]);
    assert_eq!(res.predicate_evaluations, 6);
    assert_eq!(res.pass_stats.fast_leg_strategy, FastLegStrategy::MiriUbFirst);
    assert_eq!(res.pass_stats.fast_leg_evaluations, 5);
    assert_eq!(res.pass_stats.fast_leg_evaluations, fast_calls.get());
    assert_eq!(res.pass_stats.fast_leg_rejections, 4);
    assert_eq!(res.pass_stats.full_oracle_evaluations, 2);
    assert_eq!(res.pass_stats.full_oracle_evaluations, full_calls.get());
}

#[test]
fn two_tier_pass_stats_ddmin_scalar_alpha_and_multi_round_loop() {
    // Pass 1 (schedule_ddmin_reductions) + Pass 2 (step_ddmin_reductions: 5->2)
    // + Pass 5 (stride_diff_proxy_reductions on coupled inputs + 1 step).
    let multi = FuzzProgram {
        seed: 44,
        index: 4,
        input_x: 8,
        input_y: 8,
        steps: vec![FuzzStep::UnwindProbe { trigger_unwind: true }, add(5), add(5), add(5), add(5)],
        applied_mutators: Vec::new(),
    };
    let multi_res = shrink_full(&multi, |p| {
        p.input_x >= 1
            && p.input_y >= 1
            && matches!(p.steps.first(), Some(FuzzStep::UnwindProbe { .. }))
            && matches!(p.steps.last(), Some(FuzzStep::ArithImm { .. }))
    });
    assert!(multi_res.is_one_minimal);
    assert_eq!(multi_res.minimized.input_x, 1);
    assert_eq!(multi_res.minimized.input_y, 1);
    assert_eq!(
        multi_res.minimized.steps,
        vec![FuzzStep::UnwindProbe { trigger_unwind: false }, add(0)]
    );
    assert_eq!(multi_res.pass_stats.schedule_ddmin_reductions, 1);
    assert_eq!(multi_res.pass_stats.step_ddmin_reductions, 3);
    assert_eq!(multi_res.pass_stats.stride_diff_proxy_reductions, 2);

    // Zero coupled-input change keeps stride_diff_proxy_reductions at 0, while
    // Pass 6 canonicalizing callee_idx 4 -> 1 unlocks Pass 2 in round 2.
    let helper_prog = program(vec![FuzzStep::HelperCall { callee_idx: 4, bias: 0 }, add(0)]);
    let helper_res = shrink_full(&helper_prog, |p| {
        p.steps == helper_prog.steps
            || p.steps == [FuzzStep::HelperCall { callee_idx: 1, bias: 0 }, add(0)]
            || p.steps == [FuzzStep::HelperCall { callee_idx: 1, bias: 0 }]
    });
    assert!(helper_res.is_one_minimal);
    assert_eq!(helper_res.minimized.steps, vec![FuzzStep::HelperCall { callee_idx: 1, bias: 0 }]);
    assert_eq!(helper_res.pass_stats.alpha_rename_applied, 1);
    assert_eq!(helper_res.pass_stats.stride_diff_proxy_reductions, 0);

    // Canonical helper index (1) must not re-trigger alpha_rename_applied.
    let canon_prog = program(vec![FuzzStep::HelperCall { callee_idx: 1, bias: 0 }]);
    let canon_res = shrink_full(&canon_prog, |p| p.steps == canon_prog.steps);
    assert_eq!(canon_res.pass_stats.alpha_rename_applied, 0);
}
