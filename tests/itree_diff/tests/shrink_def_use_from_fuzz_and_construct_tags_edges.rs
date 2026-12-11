// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `anneal_itree_diff::shrink`: handle def-use checks, fuzz
//! conversion, MIR construct tag extraction, and nested unwind-callee renaming.

use anneal_itree_diff::{
    fuzzer::{FuzzProgram, FuzzStep},
    outcome::IntKind,
    shrink::{
        HandleId, MAX_SHRINKABLE_ALLOC_BYTES, MAX_SHRINKABLE_BOUNDED_LOOP_ITERS, ShrinkHelper,
        ShrinkHelperOp, ShrinkInput, ShrinkStep, ShrinkableCase, all_handles_defined_and_typed,
    },
    trace_observer::EnvSchedule,
};

fn base_helpers() -> Vec<ShrinkHelper> {
    vec![ShrinkHelper { helper_id: 0, multiplier: 1, addend: 0, op: ShrinkHelperOp::AffineMulAdd }]
}

fn alloc_step(id: usize, size: u32, align: u32) -> ShrinkStep {
    ShrinkStep::Alloc { handle: HandleId(id), size, align, local_id: 0 }
}

fn empty_case(struct_fields: Vec<IntKind>, steps: Vec<ShrinkStep>) -> ShrinkableCase {
    ShrinkableCase {
        name: "edge".to_owned(),
        scalar_width: IntKind::U32,
        inputs: vec![ShrinkInput { local_id: 0, width: IntKind::U32, value: 0, align_hint: None }],
        struct_fields,
        slice_len: None,
        slice_align: 1,
        helpers: base_helpers(),
        steps,
        env_schedule: EnvSchedule::default(),
        return_local: 0,
    }
}

#[test]
fn def_use_branch_loop_drop_guard_and_pair_offset_edges() {
    let helpers = base_helpers();
    let bad_call = ShrinkStep::HelperCall {
        dst_local: 0,
        helper_id: 99,
        block_id: 1,
        bias: 0,
        rhs_local: None,
    };

    // 1. BranchMix else validation and dynamic handle-kind join intersection.
    let bad_else = ShrinkStep::BranchMix {
        block_id: 1,
        cond_local: 0,
        taken_then: true,
        dynamic_even_cond: false,
        then_steps: Vec::new(),
        else_steps: vec![bad_call.clone()],
    };
    assert!(!all_handles_defined_and_typed(&[bad_else], &helpers));

    let mismatched_join = vec![
        alloc_step(1, 8, 4),
        ShrinkStep::BranchMix {
            block_id: 2,
            cond_local: 0,
            taken_then: false,
            dynamic_even_cond: true,
            then_steps: vec![alloc_step(0, 8, 4)],
            else_steps: vec![ShrinkStep::Borrow {
                dst: HandleId(0),
                src: HandleId(1),
                mutable: false,
                local_id: 0,
            }],
        },
        ShrinkStep::UseHandle { handle: HandleId(0), offset: 0, len: 4, align: 4, local_id: 0 },
    ];
    assert!(!all_handles_defined_and_typed(&mismatched_join, &helpers));

    let matched_join = vec![
        ShrinkStep::BranchMix {
            block_id: 2,
            cond_local: 0,
            taken_then: false,
            dynamic_even_cond: true,
            then_steps: vec![alloc_step(0, 8, 4)],
            else_steps: vec![alloc_step(0, 8, 4)],
        },
        ShrinkStep::UseHandle { handle: HandleId(0), offset: 0, len: 4, align: 4, local_id: 0 },
    ];
    assert!(all_handles_defined_and_typed(&matched_join, &helpers));

    // 2. BoundedLoop iteration bounds, single-iteration allocs, and fixpoint.
    let loop_with =
        |iters, body| vec![ShrinkStep::BoundedLoop { block_id: 1, iters, induction: None, body }];
    assert!(!all_handles_defined_and_typed(&loop_with(0, Vec::new()), &helpers));
    assert!(all_handles_defined_and_typed(&loop_with(1, Vec::new()), &helpers));
    assert!(all_handles_defined_and_typed(
        &loop_with(MAX_SHRINKABLE_BOUNDED_LOOP_ITERS, Vec::new()),
        &helpers
    ));
    assert!(!all_handles_defined_and_typed(
        &loop_with(MAX_SHRINKABLE_BOUNDED_LOOP_ITERS + 1, Vec::new()),
        &helpers
    ));
    assert!(!all_handles_defined_and_typed(&loop_with(1, vec![bad_call.clone()]), &helpers));
    assert!(all_handles_defined_and_typed(&loop_with(1, vec![alloc_step(0, 8, 4)]), &helpers));
    assert!(!all_handles_defined_and_typed(&loop_with(2, vec![alloc_step(0, 8, 4)]), &helpers));

    let may_only_change = ShrinkStep::BranchMix {
        block_id: 2,
        cond_local: 0,
        taken_then: false,
        dynamic_even_cond: true,
        then_steps: vec![alloc_step(0, 8, 4)],
        else_steps: Vec::new(),
    };
    assert!(!all_handles_defined_and_typed(&loop_with(2, vec![may_only_change]), &helpers));

    // 3. IfFalseDecoy, DropGuardWrapper, and PairOffsetLen bounds.
    assert!(!all_handles_defined_and_typed(
        &[ShrinkStep::IfFalseDecoy { block_id: 1, body: vec![bad_call.clone()] }],
        &helpers
    ));
    assert!(all_handles_defined_and_typed(
        &[ShrinkStep::IfFalseDecoy { block_id: 1, body: Vec::new() }],
        &helpers
    ));
    assert!(!all_handles_defined_and_typed(
        &[ShrinkStep::DropGuardWrapper { local_id: 0, body: vec![bad_call] }],
        &helpers
    ));
    assert!(all_handles_defined_and_typed(
        &[ShrinkStep::DropGuardWrapper { local_id: 0, body: Vec::new() }],
        &helpers
    ));
    let use_h0 =
        ShrinkStep::UseHandle { handle: HandleId(0), offset: 0, len: 4, align: 4, local_id: 0 };
    assert!(!all_handles_defined_and_typed(
        &[
            ShrinkStep::IfFalseDecoy { block_id: 1, body: vec![alloc_step(0, 8, 4)] },
            use_h0.clone(),
        ],
        &helpers
    ));
    assert!(all_handles_defined_and_typed(
        &[ShrinkStep::DropGuardWrapper { local_id: 0, body: vec![alloc_step(0, 8, 4)] }, use_h0],
        &helpers
    ));
    assert!(!all_handles_defined_and_typed(
        &[ShrinkStep::PairOffsetLen { offset: 0, len: 1, align: 3, local_id: 0 }],
        &helpers
    ));
    assert!(!all_handles_defined_and_typed(
        &[ShrinkStep::PairOffsetLen { offset: 2, len: 1, align: 4, local_id: 0 }],
        &helpers
    ));
    assert!(all_handles_defined_and_typed(
        &[ShrinkStep::PairOffsetLen { offset: 4, len: 1, align: 4, local_id: 0 }],
        &helpers
    ));
    assert!(all_handles_defined_and_typed(
        &[ShrinkStep::PairOffsetLen {
            offset: 0,
            len: MAX_SHRINKABLE_ALLOC_BYTES,
            align: 1,
            local_id: 0,
        }],
        &helpers
    ));
    assert!(!all_handles_defined_and_typed(
        &[ShrinkStep::PairOffsetLen {
            offset: 0,
            len: MAX_SHRINKABLE_ALLOC_BYTES + 1,
            align: 1,
            local_id: 0,
        }],
        &helpers
    ));
}

#[test]
fn from_fuzz_program_helper_ids_and_block_id_strides() {
    let prog = FuzzProgram {
        seed: 7,
        index: 2,
        input_x: 11,
        input_y: 23,
        steps: vec![
            FuzzStep::HelperCall { callee_idx: 2, bias: 5 },
            FuzzStep::HelperCall { callee_idx: 1, bias: 6 },
            FuzzStep::BranchMix { then_imm: 1, else_imm: 2 },
            FuzzStep::BoundedLoop { iters: 2, step_imm: 3 },
            FuzzStep::UnwindProbe { trigger_unwind: false },
            FuzzStep::HelperCall { callee_idx: 0, bias: 7 },
            FuzzStep::HelperCall { callee_idx: 4, bias: 8 },
        ],
        applied_mutators: Vec::new(),
    };
    let case = ShrinkableCase::from_fuzz_program(&prog, None);
    let helper_ids_and_blocks: Vec<(usize, usize)> = case
        .steps
        .iter()
        .filter_map(|step| match step {
            ShrinkStep::HelperCall { helper_id, block_id, .. } => Some((*helper_id, *block_id)),
            _ => None,
        })
        .collect();
    assert_eq!(helper_ids_and_blocks, vec![(2, 1), (1, 2), (0, 12), (1, 13)]);

    let cfg_blocks: Vec<usize> = case
        .steps
        .iter()
        .filter_map(|step| match step {
            ShrinkStep::BranchMix { block_id, .. }
            | ShrinkStep::BoundedLoop { block_id, .. }
            | ShrinkStep::UnwindProbe { block_id, .. } => Some(*block_id),
            _ => None,
        })
        .collect();
    assert_eq!(cfg_blocks, vec![3, 6, 9]);
    assert!(matches!(case.steps.last(), Some(ShrinkStep::XorLocalImm { xor_imm: 0xA5A5, .. })));
}

#[test]
fn construct_tags_and_alpha_rename_unwind_probe_callees() {
    let with_struct = empty_case(vec![IntKind::U32], Vec::new()).extract_mir_construct_tags();
    assert!(with_struct.contains(&"type:width:u32".to_owned()));
    assert!(with_struct.contains(&"type:repr_c_struct".to_owned()));

    let without_struct = empty_case(Vec::new(), Vec::new()).extract_mir_construct_tags();
    assert!(without_struct.contains(&"type:width:u32".to_owned()));
    assert!(!without_struct.contains(&"type:repr_c_struct".to_owned()));

    // Nested UnwindProbe callees matching `h<id>` must reserve helper IDs.
    let probe = |name: &str, block_id| ShrinkStep::UnwindProbe {
        callee: name.to_owned(),
        dst_local: 0,
        trigger_unwind: false,
        block_id,
    };
    let nested = empty_case(
        Vec::new(),
        vec![
            ShrinkStep::BoundedLoop {
                block_id: 10,
                iters: 1,
                induction: None,
                body: vec![probe("h0", 11)],
            },
            ShrinkStep::IfFalseDecoy { block_id: 12, body: vec![probe("h1", 13)] },
            ShrinkStep::DropGuardWrapper { local_id: 0, body: vec![probe("h2", 14)] },
            ShrinkStep::BranchMix {
                block_id: 15,
                cond_local: 0,
                taken_then: true,
                dynamic_even_cond: false,
                then_steps: vec![probe("h3", 16)],
                else_steps: vec![probe("h4", 17)],
            },
            ShrinkStep::HelperCall {
                dst_local: 0,
                helper_id: 0,
                block_id: 18,
                bias: 1,
                rhs_local: None,
            },
        ],
    );
    let renamed = nested.canonical_alpha_renamed();
    assert_eq!(
        renamed.steps.last(),
        Some(&ShrinkStep::HelperCall {
            dst_local: 0,
            helper_id: 5,
            block_id: 8,
            bias: 1,
            rhs_local: None,
        })
    );
}
