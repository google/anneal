// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use anneal_itree_diff::{
    fuzzer::FuzzArithOp,
    outcome::IntKind,
    shrink::{
        BoundedLoopInduction, FastLegStrategy, HandleId, ShrinkBudget, ShrinkHelper,
        ShrinkHelperOp, ShrinkStep, ShrinkableCase, ShrinkableCaseResult,
        shrink_case_two_tier_with_budget,
    },
    trace_observer::EnvSchedule,
};

fn make_case(helpers: Vec<ShrinkHelper>, steps: Vec<ShrinkStep>) -> ShrinkableCase {
    ShrinkableCase {
        name: "scalar_edge".to_string(),
        scalar_width: IntKind::U8,
        inputs: Vec::new(),
        struct_fields: Vec::new(),
        slice_len: None,
        slice_align: 1,
        helpers,
        steps,
        env_schedule: EnvSchedule::default(),
        return_local: 0,
    }
}

fn shrink_full(
    case: &ShrinkableCase,
    pred: impl Fn(&ShrinkableCase) -> bool,
) -> ShrinkableCaseResult {
    shrink_case_two_tier_with_budget(
        case,
        ShrinkBudget::default(),
        FastLegStrategy::FullFourWay,
        &pred,
        &pred,
    )
}

fn shrink_steps(
    steps: Vec<ShrinkStep>,
    pred: impl Fn(&ShrinkableCase) -> bool,
) -> ShrinkableCaseResult {
    shrink_full(&make_case(Vec::new(), steps), pred)
}

fn alloc0(size: u32, align: u32) -> ShrinkStep {
    ShrinkStep::Alloc { handle: HandleId(0), size, align, local_id: 0 }
}

fn pair_step(offset: u32, len: u32, align: u32) -> ShrinkStep {
    ShrinkStep::PairOffsetLen { offset, len, align, local_id: 0 }
}

fn split_step(mid: u32, len: u32, align: u32) -> ShrinkStep {
    ShrinkStep::SplitAt { left: HandleId(1), right: HandleId(2), src: HandleId(0), mid, len, align }
}

fn padded(tag_byte: u8) -> ShrinkStep {
    ShrinkStep::PaddedRoundTrip { local_id: 0, tag_byte }
}

fn has_padded_ge5(body: &[ShrinkStep]) -> bool {
    matches!(body, [ShrinkStep::PaddedRoundTrip { tag_byte, .. }] if *tag_byte >= 5)
}

fn bloop(iters: u32, induction: Option<BoundedLoopInduction>, body: Vec<ShrinkStep>) -> ShrinkStep {
    ShrinkStep::BoundedLoop { block_id: 0, iters, induction, body }
}

fn branch(taken_then: bool, dynamic_even_cond: bool, then_steps: Vec<ShrinkStep>) -> ShrinkStep {
    ShrinkStep::BranchMix {
        block_id: 0,
        cond_local: 0,
        taken_then,
        dynamic_even_cond,
        then_steps,
        else_steps: Vec::new(),
    }
}

#[test]
fn shrink_step_scalars_handle_layout_and_pair_arms() {
    // PairOffsetLen narrows align 4 -> 2 and (offset, len) (8, 8) -> (4, 4).
    let pair_pred = |c: &ShrinkableCase| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::PairOffsetLen { offset, len, align, .. }]
                if *offset >= 4 && *len >= 4 && *align >= 2
        )
    };
    let pair_res = shrink_steps(vec![pair_step(8, 8, 4)], pair_pred);
    assert!(pair_res.is_one_minimal);
    assert_eq!(pair_res.minimized.steps, vec![pair_step(4, 4, 2)]);
    assert_eq!(pair_res.pass_stats.stride_diff_proxy_reductions, 2);

    // Already minimal PairOffsetLen must not increment stride reductions.
    let min_pair_res = shrink_steps(pair_res.minimized.steps, pair_pred);
    assert_eq!(min_pair_res.pass_stats.stride_diff_proxy_reductions, 0);

    // SplitAt narrows align 4 -> 2 and (mid, len) (8, 16) -> (4, 8).
    let split_res = shrink_steps(vec![alloc0(16, 4), split_step(8, 16, 4)], |c| {
        matches!(
            c.steps.as_slice(),
            [
                ShrinkStep::Alloc { size: 16, align: 4, .. },
                ShrinkStep::SplitAt { mid, len, align, .. },
            ] if *mid >= 4 && *len >= 8 && *align >= 2
        )
    });
    assert_eq!(split_res.minimized.steps[1], split_step(4, 8, 2));
    assert_eq!(split_res.pass_stats.stride_diff_proxy_reductions, 2);

    // UseHandle narrows align 4 -> 2 and (offset, len) (8, 8) -> (4, 4).
    let use_case = vec![
        alloc0(16, 4),
        ShrinkStep::UseHandle { handle: HandleId(0), offset: 8, len: 8, align: 4, local_id: 0 },
    ];
    let use_res = shrink_steps(use_case, |c| {
        matches!(
            c.steps.as_slice(),
            [
                ShrinkStep::Alloc { size: 16, align: 4, .. },
                ShrinkStep::UseHandle { offset, len, align, .. },
            ] if *offset >= 4 && *len >= 4 && *align >= 2
        )
    });
    assert_eq!(
        use_res.minimized.steps[1],
        ShrinkStep::UseHandle { handle: HandleId(0), offset: 4, len: 4, align: 2, local_id: 0 }
    );
    assert_eq!(use_res.pass_stats.stride_diff_proxy_reductions, 2);

    // Alloc narrows align 4 -> 2 and size 16 -> 8; Borrow flips mutable.
    let alloc_res = shrink_steps(vec![alloc0(16, 4)], |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::Alloc { size, align, .. }] if *size >= 8 && *align >= 2
        )
    });
    assert_eq!(alloc_res.minimized.steps, vec![alloc0(8, 2)]);
    assert_eq!(alloc_res.pass_stats.stride_diff_proxy_reductions, 2);

    let borrow_case = vec![
        alloc0(8, 2),
        ShrinkStep::Borrow { dst: HandleId(1), src: HandleId(0), mutable: true, local_id: 1 },
    ];
    let borrow_res = shrink_steps(borrow_case, |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::Alloc { size: 8, align: 2, .. }, ShrinkStep::Borrow { .. }]
        )
    });
    assert_eq!(
        borrow_res.minimized.steps[1],
        ShrinkStep::Borrow { dst: HandleId(1), src: HandleId(0), mutable: false, local_id: 1 }
    );
    assert_eq!(borrow_res.pass_stats.stride_diff_proxy_reductions, 1);
}

#[test]
fn shrink_step_scalars_arith_helper_padded_and_xor_arms() {
    // ArithImm covers combined op+imm shrink, op-only Xor->Add, and imm-only.
    let arith_both = shrink_steps(
        vec![ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Xor, imm: 10 }],
        |c| matches!(c.steps.as_slice(), [ShrinkStep::ArithImm { imm, .. }] if *imm >= 3),
    );
    assert_eq!(
        arith_both.minimized.steps,
        vec![ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Add, imm: 3 }]
    );
    assert_eq!(arith_both.pass_stats.stride_diff_proxy_reductions, 1);

    let arith_op = shrink_steps(
        vec![ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Xor, imm: 3 }],
        |c| matches!(c.steps.as_slice(), [ShrinkStep::ArithImm { imm: 3, .. }]),
    );
    assert_eq!(
        arith_op.minimized.steps,
        vec![ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Add, imm: 3 }]
    );
    assert_eq!(arith_op.pass_stats.stride_diff_proxy_reductions, 1);

    let arith_imm = shrink_steps(
        vec![ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Add, imm: 10 }],
        |c| matches!(c.steps.as_slice(), [ShrinkStep::ArithImm { imm, .. }] if *imm >= 3),
    );
    assert_eq!(
        arith_imm.minimized.steps,
        vec![ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Add, imm: 3 }]
    );
    assert_eq!(arith_imm.pass_stats.stride_diff_proxy_reductions, 1);

    // HelperCall clears rhs_local Some(1) -> None and narrows bias 10 -> 3.
    let helpers = vec![ShrinkHelper {
        helper_id: 0,
        multiplier: 0,
        addend: 0,
        op: ShrinkHelperOp::AffineMulAdd,
    }];
    let helper_case = make_case(
        helpers,
        vec![ShrinkStep::HelperCall {
            dst_local: 0,
            helper_id: 0,
            block_id: 0,
            bias: 10,
            rhs_local: Some(1),
        }],
    );
    let helper_res = shrink_full(
        &helper_case,
        |c| matches!(c.steps.as_slice(), [ShrinkStep::HelperCall { bias, .. }] if *bias >= 3),
    );
    assert_eq!(
        helper_res.minimized.steps,
        vec![ShrinkStep::HelperCall {
            dst_local: 0,
            helper_id: 0,
            block_id: 0,
            bias: 3,
            rhs_local: None,
        }]
    );
    assert_eq!(helper_res.pass_stats.stride_diff_proxy_reductions, 2);

    let padded_res = shrink_steps(vec![padded(40)], |c| has_padded_ge5(&c.steps));
    assert_eq!(padded_res.minimized.steps, vec![padded(5)]);
    assert_eq!(padded_res.pass_stats.stride_diff_proxy_reductions, 1);

    let xor_res = shrink_steps(
        vec![ShrinkStep::XorLocalImm { dst_local: 1, rhs_local: 2, xor_imm: 20 }],
        |c| match c.steps.as_slice() {
            [ShrinkStep::XorLocalImm { xor_imm, .. }] => *xor_imm >= 5,
            _ => false,
        },
    );
    assert_eq!(
        xor_res.minimized.steps,
        vec![ShrinkStep::XorLocalImm { dst_local: 1, rhs_local: 2, xor_imm: 5 }]
    );
    assert_eq!(xor_res.pass_stats.stride_diff_proxy_reductions, 1);
}

#[test]
fn shrink_step_scalars_bounded_loop_iters_induction_and_body() {
    let arith_zero = ShrinkStep::ArithImm { dst_local: 0, op: FuzzArithOp::Add, imm: 0 };

    // Narrows iters 4 -> 2 with zero def-use filter skips (ci == 0 gated).
    let iters_res = shrink_steps(vec![bloop(4, None, vec![arith_zero.clone()])], |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::BoundedLoop { iters, body, .. }] if *iters >= 2 && !body.is_empty()
        )
    });
    assert_eq!(iters_res.minimized.steps, vec![bloop(2, None, vec![arith_zero.clone()])]);
    assert_eq!(iters_res.pass_stats.def_use_filter_skips, 0);
    assert_eq!(iters_res.pass_stats.stride_diff_proxy_reductions, 1);

    // Non-empty body drops induction -> None without re-materializing mul.
    let ind = Some(BoundedLoopInduction { dst_local: 0, step_mul: 10, addend: 6 });
    let clear_res =
        shrink_steps(vec![bloop(1, ind, vec![arith_zero.clone()])], |c| match c.steps.as_slice() {
            [ShrinkStep::BoundedLoop { iters: 1, body, .. }] => !body.is_empty(),
            _ => false,
        });
    assert_eq!(clear_res.minimized.steps, vec![bloop(1, None, vec![arith_zero])]);
    assert_eq!(clear_res.pass_stats.stride_diff_proxy_reductions, 1);

    // Empty body preserves induction when optional, and narrows mul/addend.
    let small_ind = Some(BoundedLoopInduction { dst_local: 0, step_mul: 1, addend: 1 });
    let keep_steps = vec![bloop(1, small_ind, Vec::new())];
    let keep_res = shrink_steps(keep_steps.clone(), |c| match c.steps.as_slice() {
        [ShrinkStep::BoundedLoop { iters: 1, induction, body, .. }] if body.is_empty() => {
            induction.is_none_or(|i| i.step_mul == 1 && i.addend == 1)
        }
        _ => false,
    });
    assert_eq!(keep_res.minimized.steps, keep_steps);
    assert_eq!(keep_res.pass_stats.stride_diff_proxy_reductions, 0);

    let narrow_res = shrink_steps(vec![bloop(1, ind, Vec::new())], |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::BoundedLoop { iters: 1, induction: Some(i), body, .. }]
                if body.is_empty() && i.step_mul >= 3 && i.addend >= 2
        )
    });
    let expected_ind = Some(BoundedLoopInduction { dst_local: 0, step_mul: 3, addend: 2 });
    assert_eq!(narrow_res.minimized.steps, vec![bloop(1, expected_ind, Vec::new())]);
    assert_eq!(narrow_res.pass_stats.stride_diff_proxy_reductions, 2);

    // BoundedLoop recurses into child body steps.
    let body_res = shrink_steps(vec![bloop(1, None, vec![padded(40)])], |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::BoundedLoop { iters: 1, induction: None, body, .. }]
                if has_padded_ge5(body)
        )
    });
    assert_eq!(body_res.minimized.steps, vec![bloop(1, None, vec![padded(5)])]);
    assert_eq!(body_res.pass_stats.stride_diff_proxy_reductions, 1);
}

#[test]
fn shrink_step_scalars_unwind_branch_mix_and_wrapper_children() {
    let unwind = vec![ShrinkStep::UnwindProbe {
        callee: "h0".to_string(),
        dst_local: 0,
        trigger_unwind: true,
        block_id: 0,
    }];
    let unwind_res =
        shrink_steps(unwind, |c| matches!(c.steps.as_slice(), [ShrinkStep::UnwindProbe { .. }]));
    assert_eq!(
        unwind_res.minimized.steps,
        vec![ShrinkStep::UnwindProbe {
            callee: "h0".to_string(),
            dst_local: 0,
            trigger_unwind: false,
            block_id: 0,
        }]
    );
    assert_eq!(unwind_res.pass_stats.stride_diff_proxy_reductions, 1);

    // BranchMix clears dynamic_even_cond and recurses into then_steps children.
    let dyn_res =
        shrink_steps(vec![branch(true, true, vec![padded(40)])], |c| match c.steps.as_slice() {
            [ShrinkStep::BranchMix { then_steps, .. }] => has_padded_ge5(then_steps),
            _ => false,
        });
    assert_eq!(dyn_res.minimized.steps, vec![branch(false, false, vec![padded(5)])]);
    assert_eq!(dyn_res.pass_stats.stride_diff_proxy_reductions, 2);

    // Static BranchMix collapses taken_then true -> false, and skips false.
    let static_res = shrink_steps(vec![branch(true, false, Vec::new())], |c| {
        matches!(c.steps.as_slice(), [ShrinkStep::BranchMix { dynamic_even_cond: false, .. }])
    });
    assert_eq!(static_res.minimized.steps, vec![branch(false, false, Vec::new())]);
    assert_eq!(static_res.pass_stats.stride_diff_proxy_reductions, 1);

    let static_false_res = shrink_full(&static_res.minimized, |c| {
        matches!(c.steps.as_slice(), [ShrinkStep::BranchMix { dynamic_even_cond: false, .. }])
    });
    assert_eq!(static_false_res.pass_stats.stride_diff_proxy_reductions, 0);

    // DropGuardWrapper and IfFalseDecoy both recurse into child step lists.
    let drop_res = shrink_steps(
        vec![ShrinkStep::DropGuardWrapper { local_id: 0, body: vec![padded(40)] }],
        |c| match c.steps.as_slice() {
            [ShrinkStep::DropGuardWrapper { body, .. }] => has_padded_ge5(body),
            _ => false,
        },
    );
    assert_eq!(
        drop_res.minimized.steps,
        vec![ShrinkStep::DropGuardWrapper { local_id: 0, body: vec![padded(5)] }]
    );
    assert_eq!(drop_res.pass_stats.stride_diff_proxy_reductions, 1);

    let decoy_res =
        shrink_steps(vec![ShrinkStep::IfFalseDecoy { block_id: 0, body: vec![padded(40)] }], |c| {
            match c.steps.as_slice() {
                [ShrinkStep::IfFalseDecoy { body, .. }] => has_padded_ge5(body),
                _ => false,
            }
        });
    assert_eq!(
        decoy_res.minimized.steps,
        vec![ShrinkStep::IfFalseDecoy { block_id: 0, body: vec![padded(5)] }]
    );
    assert_eq!(decoy_res.pass_stats.stride_diff_proxy_reductions, 1);
}
