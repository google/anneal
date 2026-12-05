// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Pure-Rust integration tests for `DeterministicRng::next_u32`,
//! `PaddingPerturber` masking, multi-block Lean MIR caller/inlined lowering,
//! and `generate_fuzz_batch` operation coverage.

use anneal_itree_diff::{
    fuzzer::{
        DeterministicRng, FuzzArithOp, FuzzProgram, FuzzStep, MutatorKind, generate_fuzz_batch,
    },
    shrink::render_standalone_mir_lean,
    spec::LeanProgramSpec,
};

fn base_program(steps: Vec<FuzzStep>) -> FuzzProgram {
    FuzzProgram { seed: 1, index: 0, input_x: 3, input_y: 5, steps, applied_mutators: Vec::new() }
}

#[test]
fn deterministic_rng_high_word_and_padding_perturber_mask() {
    let expected_u64 = DeterministicRng::new(1).next_u64();
    let expected_high_word = (expected_u64 >> 32) as u32;
    assert!(
        expected_high_word > 1,
        "seed 1 high word {expected_high_word} must distinguish 0/1 fallbacks",
    );
    let actual_high_word = DeterministicRng::new(1).next_u32();
    assert_eq!(
        actual_high_word, expected_high_word,
        "next_u32 must return upper 32 bits of next_u64",
    );

    let expected_tag = (DeterministicRng::new(7).next_u32() & 0xFF) as u8;
    assert_ne!(
        expected_tag, 0xFF,
        "seed 7 low byte must not equal 0xFF so mask weakening is observable",
    );
    let mut program = base_program(Vec::new());
    let mut rng = DeterministicRng::new(7);
    program.apply_mutator(MutatorKind::PaddingPerturber, &mut rng);
    assert_eq!(
        program.steps,
        vec![FuzzStep::PaddedRoundTrip { tag_byte: expected_tag }],
        "PaddingPerturber must mask tag_byte to low 8 bits",
    );
}

#[test]
fn lean_caller_lowering_multi_block_branch_loop_call_and_unwind_indices() {
    let branch_loop_program = base_program(vec![
        FuzzStep::BranchMix { then_imm: 3, else_imm: 7 },
        FuzzStep::BoundedLoop { iters: 2, step_imm: 5 },
    ]);
    let branch_loop_case = branch_loop_program.to_trace_test_case();
    let LeanProgramSpec::MultiCallWithCapturedCallees {
        caller_lean_body: branch_loop_body, ..
    } = branch_loop_case.lean_program_spec
    else {
        panic!("expected MultiCallWithCapturedCallees for branch-loop case");
    };

    // BranchMix starts at block 0 -> then=1, else=2, join=3.
    assert!(
        branch_loop_body.contains(
            "terminator := .switchInt (.copy \u{27E8}5, []\u{27E9}) \
             \u{27E8}[(BitVec.ofNat 128 0, 1)], 2\u{27E9}",
        ),
        "expected BranchMix switchInt targets (1, 2) in caller body:\n{branch_loop_body}",
    );
    assert_eq!(
        branch_loop_body.matches("terminator := .goto 3").count(),
        2,
        "expected both BranchMix arms to jump to join_bb=3:\n{branch_loop_body}",
    );

    // BoundedLoop starts after 3 blocks -> header=4, body=5, exit=6.
    assert!(
        branch_loop_body.contains("terminator := .goto 4"),
        "expected BoundedLoop entry/body goto header_bb=4:\n{branch_loop_body}",
    );
    assert!(
        branch_loop_body.contains(
            "terminator := .switchInt (.copy \u{27E8}7, []\u{27E9}) \
             \u{27E8}[(BitVec.ofNat 128 0, 6)], 5\u{27E9}",
        ),
        "expected BoundedLoop header switchInt exit=6, body=5:\n{branch_loop_body}",
    );

    let call_unwind_program = base_program(vec![
        FuzzStep::BranchMix { then_imm: 3, else_imm: 7 },
        FuzzStep::HelperCall { callee_idx: 2, bias: 11 },
        FuzzStep::UnwindProbe { trigger_unwind: false },
    ]);
    let call_unwind_case = call_unwind_program.to_trace_test_case();
    let LeanProgramSpec::MultiCallWithCapturedCallees {
        caller_lean_body: call_unwind_body, ..
    } = call_unwind_case.lean_program_spec
    else {
        panic!("expected MultiCallWithCapturedCallees for call-unwind case");
    };

    // HelperCall starts at blocks=3 -> callee_def_id=1+(2%3)=3, next_bb=4.
    assert!(
        call_unwind_body.contains(
            "terminator := .call 3 [\
             .copy \u{27E8}3, []\u{27E9}, .copy \u{27E8}5, []\u{27E9}] \
             \u{27E8}3, []\u{27E9} (some 4) .continue_",
        ),
        "expected HelperCall callee_def_id=3 and return target some 4:\n{call_unwind_body}",
    );

    // Non-unwinding probe starts at blocks=4 -> resume=5, cleanup=6, after=7.
    assert!(
        call_unwind_body.contains(
            "terminator := .call 5 [\
             .copy \u{27E8}3, []\u{27E9}, \
             .constant \u{27E8}.int .i32 false, .scalar (BitVec.ofNat 128 0)\u{27E9}] \
             \u{27E8}3, []\u{27E9} (some 5) (.cleanup 6)",
        ),
        "expected UnwindProbe resume=5 and cleanup=6:\n{call_unwind_body}",
    );
    assert!(
        call_unwind_body.contains("{ statements := [], terminator := .goto 7 }"),
        "expected UnwindProbe resume stub goto after_bb=7:\n{call_unwind_body}",
    );
}

#[test]
fn lean_inlined_body_helper_branch_targets_at_nonzero_block_offset() {
    let program = base_program(vec![
        FuzzStep::BranchMix { then_imm: 3, else_imm: 7 },
        FuzzStep::HelperCall { callee_idx: 2, bias: 11 },
    ]);
    let standalone_lean = render_standalone_mir_lean(&program, None, "id");
    let (_, inlined_section) = standalone_lean
        .split_once("def reproInlinedCaller")
        .expect("standalone Lean bundle must include reproInlinedCaller");

    // Helper 2 inline expansion starts at blocks=3 -> then=4, else=5, join=6.
    assert!(
        inlined_section.contains(
            "terminator := .switchInt (.copy \u{27E8}7, []\u{27E9}) \
             \u{27E8}[(BitVec.ofNat 128 0, 5)], 4\u{27E9}",
        ),
        "expected inlined helper 2 switchInt targets (else=5, then=4):\n{inlined_section}",
    );
    assert_eq!(
        inlined_section.matches("terminator := .goto 6").count(),
        2,
        "expected both inlined helper 2 arms to jump to join_bb=6:\n{inlined_section}",
    );
}

#[test]
fn generate_fuzz_batch_covers_all_arith_op_variants() {
    let batch = generate_fuzz_batch(1, 32);
    assert_eq!(batch.len(), 32, "batch count must match requested size");

    let mut observed_ops = Vec::new();
    for program in &batch {
        program.validate().expect("generated batch program must pass validate()");
        for step in &program.steps {
            if let FuzzStep::ArithImm { op, .. } = step
                && !observed_ops.contains(op)
            {
                observed_ops.push(*op);
            }
        }
    }

    for expected_op in [
        FuzzArithOp::Add,
        FuzzArithOp::Sub,
        FuzzArithOp::Xor,
        FuzzArithOp::BitOr,
        FuzzArithOp::BitAndMask,
    ] {
        assert!(
            observed_ops.contains(&expected_op),
            "batch(seed=1, count=32) missed ArithImm variant {expected_op:?}: {observed_ops:?}",
        );
    }
}
