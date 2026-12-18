// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Boundary and fixed-point coverage for `smaller_u32_stride_candidates`,
//! `shrink_u32_non_monotonic`, helper canonicalization, and two-tier shrinking.

use std::{cell::Cell, time::Duration};

use anneal_itree_diff::{
    fuzzer::{FuzzArithOp, FuzzProgram, FuzzStep, MutatorKind},
    shrink::{
        FastLegStrategy, ShrinkBudget, shrink_fuzz_program_two_tier_with_budget,
        shrink_fuzz_program_with_budget, shrink_u32_non_monotonic, shrink_u32_stride_non_monotonic,
        smaller_u32_candidates, smaller_u32_stride_candidates,
    },
};

fn base_program(steps: Vec<FuzzStep>, input_x: u32, input_y: u32) -> FuzzProgram {
    FuzzProgram {
        seed: 42,
        index: 7,
        input_x,
        input_y,
        steps,
        applied_mutators: vec![MutatorKind::CallBoundaryOutliner],
    }
}

fn assert_strict_sorted_unique(v: u32, cands: &[u32]) {
    for &c in cands {
        assert!(c < v, "candidate {c} is not strictly smaller than {v}");
    }
    for win in cands.windows(2) {
        assert!(win[0] < win[1], "candidates for {v} not strictly ascending: {win:?}");
    }
}

#[test]
fn smaller_u32_stride_candidates_covers_all_buckets_and_strict_bounds() {
    assert!(smaller_u32_stride_candidates(0, None).is_empty());
    assert!(smaller_u32_stride_candidates(0, Some(8)).is_empty());
    assert_eq!(smaller_u32_stride_candidates(1, None), vec![0]);

    // Small constants 0..=12 (`small < v`): 10 in `c13` is unique to `small`.
    let c13 = smaller_u32_candidates(13);
    assert_strict_sorted_unique(13, &c13);
    for expected in [0, 10, 11, 12] {
        assert!(c13.contains(&expected), "missing small {expected} in {c13:?}");
    }
    assert!(!c13.contains(&13));

    // Powers of two (`pow = 1 << k < v`) and masks (`pow - 1 < v`).
    let c100 = smaller_u32_stride_candidates(100, None);
    assert_strict_sorted_unique(100, &c100);
    for expected in [15, 32, 63, 64] {
        assert!(c100.contains(&expected), "missing {expected} in {c100:?}");
    }

    // Single-bit clears: `(v & pow) != 0` pushes `v & !pow`.
    let c_bits = smaller_u32_stride_candidates(0x0001_0101, None);
    assert_strict_sorted_unique(0x0001_0101, &c_bits);
    assert!(c_bits.contains(&0x0001_0100));
    assert!(c_bits.contains(&0x0001_0001));
    assert!(c_bits.contains(&0x0000_0101));

    // Eighths `(v * num) / 8` for num in 1..=7.
    let c1000 = smaller_u32_stride_candidates(1000, None);
    assert_strict_sorted_unique(1000, &c1000);
    for frac in [125, 250, 375, 500, 625, 750, 875] {
        assert!(c1000.contains(&frac), "missing eighth {frac} in {c1000:?}");
    }

    // Decimal quotients `v / 100` and `v / 10`.
    let c_dec = smaller_u32_stride_candidates(12_300, None);
    assert_strict_sorted_unique(12_300, &c_dec);
    assert!(c_dec.contains(&123));
    assert!(c_dec.contains(&1_230));

    // Byte masks (`0xFF`, `0xFFFF`, `0x00FF_FFFF`) and shifts (`>> 8/16/24`).
    let c_word = smaller_u32_stride_candidates(0x1234_5678, None);
    assert_strict_sorted_unique(0x1234_5678, &c_word);
    for expected in [0x78, 0x5678, 0x0034_5678, 0x0012_3456, 0x1234, 0x12] {
        assert!(c_word.contains(&expected), "missing byte-slice {expected:#x}");
    }
    let c_distinct = smaller_u32_stride_candidates(0x0102_0304, None);
    assert_strict_sorted_unique(0x0102_0304, &c_distinct);
    for expected in [0x04, 0x0304, 0x0002_0304, 0x0001_0203, 0x0102, 0x01] {
        assert!(c_distinct.contains(&expected), "missing byte-slice {expected:#x}");
    }

    // Immediate predecessors: `23` for `v = 24` comes strictly from `v - 1`
    // (15/19/21/22 in `c23` overlap mask and single-bit-clear buckets).
    let c23 = smaller_u32_candidates(23);
    assert_strict_sorted_unique(23, &c23);
    for sub in [15, 19, 21, 22] {
        assert!(c23.contains(&sub), "missing predecessor {sub}");
    }
    let c24 = smaller_u32_candidates(24);
    assert_strict_sorted_unique(24, &c24);
    assert!(c24.contains(&23), "missing predecessor 23 in {c24:?}");

    // Explicit alignment strides: 48 in (108, Some(12)) isolates `half_stride`;
    // 20 and 40 in (140, Some(20)) isolate `a < v` and `two_a < v`.
    let c108_a12 = smaller_u32_stride_candidates(108, Some(12));
    assert_strict_sorted_unique(108, &c108_a12);
    for expected in [12, 24, 48, 96] {
        assert!(c108_a12.contains(&expected), "missing stride-12 candidate {expected}");
    }
    let c140_a20 = smaller_u32_stride_candidates(140, Some(20));
    assert_strict_sorted_unique(140, &c140_a20);
    for expected in [20, 40, 60, 120] {
        assert!(c140_a20.contains(&expected), "missing stride-20 candidate {expected}");
    }

    // Overflowing `align * 2` (`0x8000_0000`) does not panic and stays `< v`.
    let c_big = smaller_u32_stride_candidates(0x8000_0000, Some(0x8000_0000));
    assert_strict_sorted_unique(0x8000_0000, &c_big);

    // Strict `< v` retention check on `0x1234`.
    let c_strict = smaller_u32_stride_candidates(0x1234, Some(4));
    assert_strict_sorted_unique(0x1234, &c_strict);
}

#[test]
fn shrink_u32_non_monotonic_handles_zero_and_non_monotonic_islands() {
    assert_eq!(shrink_u32_non_monotonic(0, |_| true), 0);

    let calls = Cell::new(0usize);
    let min_zero = shrink_u32_non_monotonic(10, |_| {
        calls.set(calls.get() + 1);
        assert!(calls.get() <= 200, "unexpected extra evaluations");
        true
    });
    assert_eq!(min_zero, 0);

    // Non-monotonic island at 3: smaller candidates (0, 1, 2) fail before 3.
    let min_island = shrink_u32_non_monotonic(10, |v| v == 10 || v == 3);
    assert_eq!(min_island, 3);

    // Stuck at initial value when all strictly smaller candidates return false.
    assert_eq!(shrink_u32_non_monotonic(10, |v| v == 10), 10);

    // Alignment-preserving stride narrowing from 60 with `align = Some(12)`.
    let min_aligned = shrink_u32_stride_non_monotonic(60, Some(12), |v| v >= 24 && v % 12 == 0);
    assert_eq!(min_aligned, 24);
}

#[test]
fn shrink_fuzz_program_canonicalizes_helpers_and_exercises_two_tier_passes() {
    // Helper index `3` canonicalizes via `callee_idx %= 3` to `0`, NOT `1` or
    // `6` (`/= 3` or `+= 3`).
    let helper_prog = base_program(vec![FuzzStep::HelperCall { callee_idx: 3, bias: 1 }], 0, 0);
    let helper_res = shrink_fuzz_program_with_budget(&helper_prog, ShrinkBudget::default(), |p| {
        matches!(
            p.steps.as_slice(),
            [FuzzStep::HelperCall { callee_idx, bias: 1 }] if *callee_idx != 1
        )
    });
    assert!(helper_res.succeeded);
    assert!(helper_res.is_one_minimal);
    assert!(helper_res.converged_1_minimal);
    assert!(!helper_res.budget_exhausted);
    assert_eq!(helper_res.minimized.steps, vec![FuzzStep::HelperCall { callee_idx: 0, bias: 1 }]);
    assert_eq!(helper_res.pass_stats.alpha_rename_applied, 1);

    // Zero evaluation budget and zero duration budget both fail closed at once.
    for budget in [
        ShrinkBudget { max_evals: 0, max_duration: Duration::from_secs(10) },
        ShrinkBudget { max_evals: 8, max_duration: Duration::ZERO },
    ] {
        let zero_res = shrink_fuzz_program_two_tier_with_budget(
            &helper_prog,
            budget,
            FastLegStrategy::MiriAndRustcFirst,
            |_| unreachable!("fast leg must not run when budget is exhausted"),
            |_| unreachable!("full leg must not run when budget is exhausted"),
        );
        assert!(!zero_res.succeeded);
        assert!(!zero_res.is_one_minimal);
        assert!(zero_res.budget_exhausted);
        assert_eq!(zero_res.predicate_evaluations, 0);
        assert_eq!(zero_res.pass_stats.fast_leg_strategy, FastLegStrategy::MiriAndRustcFirst);
    }

    // Initial full oracle returning false short-circuits without shrinking.
    let fail_init = shrink_fuzz_program_two_tier_with_budget(
        &helper_prog,
        ShrinkBudget::default(),
        FastLegStrategy::MiriUbFirst,
        |_| true,
        |_| false,
    );
    assert!(!fail_init.succeeded);
    assert!(!fail_init.is_one_minimal);
    assert!(!fail_init.budget_exhausted);
    assert_eq!(fail_init.predicate_evaluations, 1);
    assert_eq!(fail_init.pass_stats.full_oracle_evaluations, 1);
    assert_eq!(fail_init.pass_stats.fast_leg_evaluations, 0);

    // Full multi-pass two-tier shrink exercising fast-leg rejections, full-leg
    // confirmations, step deletion, op normalization, and paired narrowing.
    let rich_prog = base_program(
        vec![
            FuzzStep::UnwindProbe { trigger_unwind: true },
            FuzzStep::BoundedLoop { iters: 3, step_imm: 5 },
            FuzzStep::ArithImm { op: FuzzArithOp::Xor, imm: 20 },
            FuzzStep::BranchMix { then_imm: 10, else_imm: 4 },
            FuzzStep::PaddedRoundTrip { tag_byte: 9 },
        ],
        24,
        12,
    );
    let fast_calls = Cell::new(0usize);
    let full_calls = Cell::new(0usize);
    let rich_res = shrink_fuzz_program_two_tier_with_budget(
        &rich_prog,
        ShrinkBudget { max_evals: 512, max_duration: Duration::from_secs(30) },
        FastLegStrategy::MiriAndRustcFirst,
        |p| {
            fast_calls.set(fast_calls.get() + 1);
            p.steps.iter().any(|s| matches!(s, FuzzStep::ArithImm { .. }))
        },
        |p| {
            full_calls.set(full_calls.get() + 1);
            let has_arith =
                p.steps.iter().any(|s| matches!(s, FuzzStep::ArithImm { imm, .. } if *imm >= 4));
            has_arith && p.input_x >= 8 && p.input_y >= 4
        },
    );
    assert!(rich_res.succeeded);
    assert!(rich_res.is_one_minimal);
    assert!(rich_res.converged_1_minimal);
    assert!(!rich_res.budget_exhausted);
    assert_eq!(rich_res.minimized.input_x, 8);
    assert_eq!(rich_res.minimized.input_y, 4);
    assert_eq!(rich_res.minimized.steps, vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 4 }]);
    assert_eq!(rich_res.minimized_steps, 1);
    assert_eq!(rich_res.original_steps, 5);
    assert!(rich_res.pass_stats.fast_leg_evaluations > 0);
    assert!(rich_res.pass_stats.fast_leg_rejections > 0);
    assert_eq!(rich_res.pass_stats.fast_leg_evaluations, fast_calls.get());
    assert_eq!(rich_res.pass_stats.full_oracle_evaluations, full_calls.get());
    assert_eq!(rich_res.pass_stats.final_full_confirmations, 1);
    assert_eq!(rich_res.pass_stats.step_ddmin_reductions, 4);
    assert_eq!(rich_res.pass_stats.type_layout_narrow_reductions, 1);
    assert_eq!(rich_res.pass_stats.stride_diff_proxy_reductions, 2);

    // Exercise Pass 1 (`UnwindProbe`), Pass 3 (`BoundedLoop` collapse to 1
    // iter and `iters == 0` guard), and Pass 5 op fallback to `Add`.
    let loop_prog = base_program(
        vec![
            FuzzStep::UnwindProbe { trigger_unwind: true },
            FuzzStep::BoundedLoop { iters: 3, step_imm: 5 },
            FuzzStep::ArithImm { op: FuzzArithOp::Sub, imm: 20 },
        ],
        0,
        0,
    );
    let loop_res = shrink_fuzz_program_two_tier_with_budget(
        &loop_prog,
        ShrinkBudget { max_evals: 512, max_duration: Duration::from_secs(30) },
        FastLegStrategy::FullFourWay,
        |_| true,
        |p| {
            let loop_ok =
                p.steps.iter().any(|s| matches!(s, FuzzStep::BoundedLoop { iters: 0 | 1 | 3, .. }));
            let has_unwind = p.steps.iter().any(|s| matches!(s, FuzzStep::UnwindProbe { .. }));
            let arith_ok = p.steps.iter().any(|s| match *s {
                FuzzStep::ArithImm { op: FuzzArithOp::Sub, imm } => imm >= 4,
                FuzzStep::ArithImm { op: FuzzArithOp::Add, imm } => imm == 4,
                _ => false,
            });
            loop_ok && has_unwind && arith_ok
        },
    );
    assert!(loop_res.succeeded);
    assert!(loop_res.is_one_minimal);
    assert!(!loop_res.budget_exhausted);
    assert_eq!(loop_res.pass_stats.schedule_ddmin_reductions, 1);
    assert_eq!(loop_res.pass_stats.call_cfg_collapse_reductions, 1);
    assert_eq!(
        loop_res.minimized.steps,
        vec![
            FuzzStep::UnwindProbe { trigger_unwind: false },
            FuzzStep::BoundedLoop { iters: 1, step_imm: 0 },
            FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 4 },
        ]
    );
}

#[test]
fn shrink_fuzz_program_two_tier_hits_budget_exhaustion_cleanly() {
    let prog = base_program(
        vec![
            FuzzStep::UnwindProbe { trigger_unwind: true },
            FuzzStep::BoundedLoop { iters: 4, step_imm: 9 },
            FuzzStep::ArithImm { op: FuzzArithOp::Sub, imm: 25 },
        ],
        40,
        20,
    );
    let capped = shrink_fuzz_program_two_tier_with_budget(
        &prog,
        ShrinkBudget { max_evals: 4, max_duration: Duration::from_secs(30) },
        FastLegStrategy::RustcDualFirst,
        |p| !p.steps.is_empty(),
        |p| !p.steps.is_empty(),
    );
    assert!(capped.succeeded);
    assert!(!capped.is_one_minimal);
    assert!(!capped.converged_1_minimal);
    assert!(capped.budget_exhausted);
    assert_eq!(capped.predicate_evaluations, 4);
    assert_eq!(capped.pass_stats.fast_leg_strategy, FastLegStrategy::RustcDualFirst);
    assert_eq!(capped.pass_stats.final_full_confirmations, 0);
}
