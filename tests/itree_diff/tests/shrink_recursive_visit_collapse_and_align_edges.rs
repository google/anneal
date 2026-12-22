// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for recursive step visiting, CFG/call collapse, budgeted `u64`
//! narrowing, and power-of-two alignment narrowing in `ShrinkableCase`.

#![forbid(unsafe_code)]

use std::time::Duration;

use anneal_itree_diff::{
    fuzzer::FuzzArithOp,
    outcome::IntKind,
    shrink::{
        BoundedLoopInduction, FastLegStrategy, HandleId, ShrinkBudget, ShrinkHelper,
        ShrinkHelperOp, ShrinkInput, ShrinkStep, ShrinkableCase, ShrinkableCaseResult,
        shrink_case_two_tier_with_budget,
    },
    trace_observer::EnvSchedule,
};

fn arith(dst_local: usize, imm: u64) -> ShrinkStep {
    ShrinkStep::ArithImm { dst_local, op: FuzzArithOp::Add, imm }
}

fn base_case(steps: Vec<ShrinkStep>, helpers: Vec<ShrinkHelper>) -> ShrinkableCase {
    ShrinkableCase {
        name: "visit_collapse_case".into(),
        scalar_width: IntKind::U32,
        inputs: vec![ShrinkInput { local_id: 1, width: IntKind::U32, value: 7, align_hint: None }],
        struct_fields: Vec::new(),
        slice_len: None,
        slice_align: 1,
        helpers,
        steps,
        env_schedule: EnvSchedule::default(),
        return_local: 0,
    }
}

fn run_shrink(
    case: &ShrinkableCase,
    mut pred: impl FnMut(&ShrinkableCase) -> bool,
) -> ShrinkableCaseResult {
    let budget = ShrinkBudget { max_evals: 512, max_duration: Duration::from_secs(5) };
    shrink_case_two_tier_with_budget(
        case,
        budget,
        FastLegStrategy::FullFourWay,
        |_| true,
        |c| pred(c),
    )
}

#[test]
fn recursive_visitor_shrinks_branch_loop_decoy_and_drop_children() {
    // 1. BranchMix retains then_steps=[ArithImm(10)] and empties else_steps.
    let bm = ShrinkStep::BranchMix {
        block_id: 1,
        cond_local: 1,
        taken_then: true,
        dynamic_even_cond: true,
        then_steps: vec![arith(0, 10)],
        else_steps: vec![arith(0, 1), arith(0, 2)],
    };
    let res_bm = run_shrink(&base_case(vec![bm], Vec::new()), |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::BranchMix { then_steps, .. }] if then_steps.contains(&arith(0, 10))
        )
    });
    assert!(res_bm.succeeded && res_bm.is_one_minimal);
    assert_eq!(res_bm.pass_stats.step_ddmin_reductions, 2);
    match &res_bm.minimized.steps[0] {
        ShrinkStep::BranchMix { else_steps, .. } => assert!(else_steps.is_empty()),
        other => panic!("expected BranchMix, got {other:?}"),
    }

    // 2. BoundedLoop (iters=1) shrinks inner body from 2 steps to 1 step.
    let bl = ShrinkStep::BoundedLoop {
        block_id: 2,
        iters: 1,
        induction: None,
        body: vec![arith(0, 1), arith(0, 2)],
    };
    let res_bl = run_shrink(&base_case(vec![bl], Vec::new()), |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::BoundedLoop { iters: 1, body, .. }] if body.contains(&arith(0, 2))
        )
    });
    assert_eq!(res_bl.pass_stats.step_ddmin_reductions, 1);
    match &res_bl.minimized.steps[0] {
        ShrinkStep::BoundedLoop { body, .. } => assert_eq!(body, &[arith(0, 2)]),
        other => panic!("expected BoundedLoop, got {other:?}"),
    }

    // 3. IfFalseDecoy shrinks its inner body while wrapper stays required.
    let decoy = ShrinkStep::IfFalseDecoy { block_id: 3, body: vec![arith(0, 1), arith(0, 7)] };
    let res_decoy = run_shrink(&base_case(vec![decoy], Vec::new()), |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::IfFalseDecoy { body, .. }] if body.contains(&arith(0, 7))
        )
    });
    assert_eq!(res_decoy.pass_stats.step_ddmin_reductions, 1);
    match &res_decoy.minimized.steps[0] {
        ShrinkStep::IfFalseDecoy { body, .. } => assert_eq!(body, &[arith(0, 7)]),
        other => panic!("expected IfFalseDecoy, got {other:?}"),
    }

    // 4. DropGuardWrapper shrinks its inner body when wrapper stays required.
    let drop_w = ShrinkStep::DropGuardWrapper { local_id: 0, body: vec![arith(0, 1), arith(0, 7)] };
    let res_drop = run_shrink(&base_case(vec![drop_w], Vec::new()), |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::DropGuardWrapper { body, .. }] if body.contains(&arith(0, 7))
        )
    });
    assert_eq!(res_drop.pass_stats.step_ddmin_reductions, 1);
    match &res_drop.minimized.steps[0] {
        ShrinkStep::DropGuardWrapper { body, .. } => assert_eq!(body, &[arith(0, 7)]),
        other => panic!("expected DropGuardWrapper, got {other:?}"),
    }
}

#[test]
fn step_ddmin_and_cfg_collapse_reduction_accounting_edges() {
    // Pass 2 reduces 3 steps to 1 step and records exact delta (3 - 1 == 2).
    let res_ddmin =
        run_shrink(&base_case(vec![arith(0, 1), arith(0, 2), arith(0, 3)], Vec::new()), |c| {
            c.steps.contains(&arith(0, 3))
        });
    assert_eq!(res_ddmin.minimized.steps, vec![arith(0, 3)]);
    assert_eq!(res_ddmin.pass_stats.step_ddmin_reductions, 2);

    // HelperCall collapses into ArithImm { dst_local: 3, imm: 9 }.
    let helper =
        ShrinkHelper { helper_id: 0, multiplier: 1, addend: 9, op: ShrinkHelperOp::AffineMulAdd };
    let call = ShrinkStep::HelperCall {
        dst_local: 3,
        helper_id: 0,
        block_id: 1,
        bias: 9,
        rhs_local: None,
    };
    let res_call = run_shrink(&base_case(vec![call], vec![helper]), |c| {
        c.steps.iter().any(|s| {
            matches!(
                s,
                ShrinkStep::HelperCall { dst_local: 3, bias: 9, .. }
                    | ShrinkStep::ArithImm { dst_local: 3, imm: 9, .. }
            )
        })
    });
    assert_eq!(res_call.minimized.steps, vec![arith(3, 9)]);
    assert!(res_call.minimized.helpers.is_empty());
    assert_eq!(res_call.pass_stats.call_cfg_collapse_reductions, 2);

    // BranchMix tries then_steps when taken_then=true, else_steps otherwise.
    let bm = ShrinkStep::BranchMix {
        block_id: 1,
        cond_local: 1,
        taken_then: true,
        dynamic_even_cond: false,
        then_steps: vec![arith(0, 5)],
        else_steps: vec![arith(2, 5)],
    };
    let res_bm = run_shrink(&base_case(vec![bm], Vec::new()), |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::BranchMix { taken_then: true, then_steps, else_steps, .. }]
                if then_steps == &[arith(0, 5)] && else_steps == &[arith(2, 5)]
        ) || c.steps == [arith(0, 5)]
            || c.steps == [arith(2, 5)]
    });
    assert_eq!(res_bm.minimized.steps, vec![arith(0, 5)]);
    assert_eq!(res_bm.pass_stats.call_cfg_collapse_reductions, 1);

    let bm_else = ShrinkStep::BranchMix {
        block_id: 1,
        cond_local: 1,
        taken_then: false,
        dynamic_even_cond: false,
        then_steps: vec![arith(0, 5)],
        else_steps: vec![arith(2, 5)],
    };
    let res_bm_else = run_shrink(&base_case(vec![bm_else], Vec::new()), |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::BranchMix { taken_then: false, then_steps, else_steps, .. }]
                if then_steps == &[arith(0, 5)] && else_steps == &[arith(2, 5)]
        ) || c.steps == [arith(0, 5)]
            || c.steps == [arith(2, 5)]
    });
    assert_eq!(res_bm_else.minimized.steps, vec![arith(2, 5)]);
    assert_eq!(res_bm_else.pass_stats.call_cfg_collapse_reductions, 1);

    // Dynamic condition falls back to then-first even when taken_then=false.
    let bm_dyn = ShrinkStep::BranchMix {
        block_id: 1,
        cond_local: 1,
        taken_then: false,
        dynamic_even_cond: true,
        then_steps: vec![arith(0, 5)],
        else_steps: vec![arith(2, 5)],
    };
    let res_bm_dyn = run_shrink(&base_case(vec![bm_dyn], Vec::new()), |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::BranchMix { dynamic_even_cond: true, then_steps, else_steps, .. }]
                if then_steps == &[arith(0, 5)] && else_steps == &[arith(2, 5)]
        ) || c.steps == [arith(0, 5)]
            || c.steps == [arith(2, 5)]
    });
    assert_eq!(res_bm_dyn.minimized.steps, vec![arith(0, 5)]);
    assert_eq!(res_bm_dyn.pass_stats.call_cfg_collapse_reductions, 1);

    // BoundedLoop narrows iters 4 -> 1 when iters >= 1 is required.
    let ind = BoundedLoopInduction { dst_local: 0, step_mul: 1, addend: 5 };
    let bl = ShrinkStep::BoundedLoop {
        block_id: 2,
        iters: 4,
        induction: Some(ind),
        body: vec![arith(0, 1)],
    };
    let res_bl = run_shrink(
        &base_case(vec![bl], Vec::new()),
        |c| matches!(c.steps.as_slice(), [ShrinkStep::BoundedLoop { iters, .. }] if *iters >= 1),
    );
    assert!(matches!(
        res_bl.minimized.steps.as_slice(),
        [ShrinkStep::BoundedLoop { iters: 1, .. }]
    ));
    assert_eq!(res_bl.pass_stats.call_cfg_collapse_reductions, 1);

    // DropGuardWrapper unwraps to its inner body in Pass 3.
    let dg = ShrinkStep::DropGuardWrapper { local_id: 0, body: vec![arith(0, 5)] };
    let res_dg = run_shrink(&base_case(vec![dg], Vec::new()), |c| {
        matches!(
            c.steps.as_slice(),
            [ShrinkStep::DropGuardWrapper { body, .. }] if body == &[arith(0, 5)]
        ) || c.steps == [arith(0, 5)]
    });
    assert!(res_dg.succeeded);
    assert_eq!(res_dg.minimized.steps, vec![arith(0, 5)]);
    assert_eq!(res_dg.pass_stats.call_cfg_collapse_reductions, 1);

    // Irreducible multi-step sequence ends idx += 1 loop cleanly.
    let res_irr = run_shrink(&base_case(vec![arith(0, 5), arith(0, 6)], Vec::new()), |c| {
        c.steps == [arith(0, 5), arith(0, 6)]
    });
    assert_eq!(res_irr.minimized.steps, vec![arith(0, 5), arith(0, 6)]);
    assert_eq!(res_irr.pass_stats.call_cfg_collapse_reductions, 0);
}

#[test]
fn budgeted_u64_narrowing_and_power_of_two_align_edges() {
    // Pass 5 narrows ArithImm imm 100 -> 5 via shrink_u64_stride_budgeted.
    let res_imm = run_shrink(
        &base_case(vec![arith(0, 100)], Vec::new()),
        |c| matches!(c.steps.as_slice(), [ShrinkStep::ArithImm { imm, .. }] if *imm >= 5),
    );
    assert_eq!(res_imm.minimized.steps, vec![arith(0, 5)]);

    // Alloc align narrows 8 -> 4 when align >= 4 is required.
    let alloc8 = ShrinkStep::Alloc { handle: HandleId(0), size: 0, align: 8, local_id: 0 };
    let res_align4 = run_shrink(
        &base_case(vec![alloc8.clone()], Vec::new()),
        |c| matches!(c.steps.as_slice(), [ShrinkStep::Alloc { align, .. }] if *align >= 4),
    );
    assert!(matches!(
        res_align4.minimized.steps.as_slice(),
        [ShrinkStep::Alloc { size: 0, align: 4, .. }]
    ));

    // Tight align >= 8 must skip cand_align == align (stride_diff_proxy == 0).
    let res_align8 = run_shrink(
        &base_case(vec![alloc8], Vec::new()),
        |c| matches!(c.steps.as_slice(), [ShrinkStep::Alloc { align, .. }] if *align >= 8),
    );
    assert_eq!(res_align8.pass_stats.stride_diff_proxy_reductions, 0);
}
