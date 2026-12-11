// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Integration tests for `anneal_itree_diff::fuzzer` covering
//! `DeterministicRng`, `FuzzArithOp::lean_binop`, `FuzzProgram` validation,
//! generation, and structured mutators, plus pure-Rust and Lean lowering in
//! `to_trace_test_case` and `render_standalone_mir_lean`.

use std::collections::BTreeSet;

use anneal_itree_diff::{
    fuzzer::{
        DeterministicRng, FuzzArithOp, FuzzProgram, FuzzStep, MAX_FUZZ_PROGRAM_STEPS, MutatorKind,
        generate_fuzz_batch,
    },
    shrink::render_standalone_mir_lean,
    spec::{ExpectedCaseClass, LeanProgramSpec},
    trace_observer::EnvAction,
};

fn base_prog(steps: Vec<FuzzStep>, applied_mutators: Vec<MutatorKind>) -> FuzzProgram {
    FuzzProgram { seed: 42, index: 1, input_x: 11, input_y: 23, steps, applied_mutators }
}

#[test]
fn deterministic_rng_gen_range_and_gen_bool_match_splitmix_contract() {
    let mut rng_kat = DeterministicRng::new(1);
    assert_eq!(rng_kat.next_u64(), 0xE99F_F867_DBF6_82C9);

    let mut rng = DeterministicRng::new(1);
    let mut rng_fresh = DeterministicRng::new(1);
    assert_eq!(rng.gen_range(0), 0);
    assert_eq!(rng.next_u64(), rng_fresh.next_u64());
    let draws: Vec<usize> = (0..5).map(|_| rng.gen_range(10)).collect();
    assert!(draws.iter().all(|&v| v < 10));
    assert!(draws.iter().any(|&v| v > 0), "expected non-zero draw in {draws:?}");

    let mut r_bool = DeterministicRng::new(1);
    let mut r_raw = DeterministicRng::new(1);
    let mut saw_true = false;
    let mut saw_false = false;
    for _ in 0..8 {
        let got = r_bool.gen_bool();
        let expected = (r_raw.next_u64() & 1) == 1;
        assert_eq!(got, expected);
        saw_true |= got;
        saw_false |= !got;
    }
    assert!(saw_true && saw_false);
}

#[test]
fn fuzz_program_validate_enforces_exact_step_and_mutator_bounds() {
    let ok_steps =
        vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 1 }; MAX_FUZZ_PROGRAM_STEPS];
    let ok_muts = vec![MutatorKind::PaddingPerturber; MAX_FUZZ_PROGRAM_STEPS];
    base_prog(ok_steps.clone(), ok_muts.clone())
        .validate()
        .expect("32 steps and 32 mutators must validate");

    let mut too_many_steps = ok_steps.clone();
    too_many_steps.push(FuzzStep::ArithImm { op: FuzzArithOp::Sub, imm: 2 });
    let err_steps = base_prog(too_many_steps, vec![]).validate().expect_err("33 steps must fail");
    assert!(err_steps.contains("step count 33"), "err={err_steps}");

    let mut too_many_muts = ok_muts;
    too_many_muts.push(MutatorKind::BranchLoopWeaver);
    let err_muts = base_prog(vec![], too_many_muts).validate().expect_err("33 mutators must fail");
    assert!(err_muts.contains("applied_mutators count 33"), "err={err_muts}");

    for iters in [1, 4] {
        base_prog(vec![FuzzStep::BoundedLoop { iters, step_imm: 1 }], vec![])
            .validate()
            .expect("boundary loop iters must validate");
    }
    base_prog(vec![FuzzStep::HelperCall { callee_idx: 2, bias: 1 }], vec![])
        .validate()
        .expect("max valid callee_idx=2 must validate");

    let bad_loop0 = base_prog(vec![FuzzStep::BoundedLoop { iters: 0, step_imm: 1 }], vec![])
        .validate()
        .expect_err("iters=0 must fail");
    assert!(bad_loop0.contains("BoundedLoop iters=0"), "err={bad_loop0}");

    let bad_loop5 = base_prog(vec![FuzzStep::BoundedLoop { iters: 5, step_imm: 1 }], vec![])
        .validate()
        .expect_err("iters=5 must fail");
    assert!(bad_loop5.contains("BoundedLoop iters=5"), "err={bad_loop5}");

    let bad_callee = base_prog(vec![FuzzStep::HelperCall { callee_idx: 3, bias: 1 }], vec![])
        .validate()
        .expect_err("callee_idx=3 must fail");
    assert!(bad_callee.contains("callee_idx=3"), "err={bad_callee}");
}

#[test]
fn generate_fuzz_batch_and_mutators_cover_bounds_and_secondary_diversity() {
    let mut single_rng = DeterministicRng::new(7);
    let p_pad = FuzzProgram::generate(7, 2, &mut single_rng);
    assert!(
        p_pad.steps.iter().any(|s| matches!(s, FuzzStep::ArithImm { .. })),
        "expected ArithImm step in {:?}",
        p_pad.steps
    );

    let batch = generate_fuzz_batch(1, 30);
    let mut secondaries = BTreeSet::new();
    let mut non_fixed_offset = false;
    let mut saw_three_arith = false;
    for (idx, p) in batch.iter().enumerate() {
        p.validate().expect("generated program must validate");
        assert!((1..=2).contains(&p.applied_mutators.len()));
        assert_eq!(p.applied_mutators[0], MutatorKind::ALL[idx % MutatorKind::ALL.len()]);
        if p.applied_mutators[0] == MutatorKind::UnwindCleanupInjector {
            assert_eq!(
                p.applied_mutators.len(),
                2,
                "idx={idx} with UnwindCleanupInjector primary must add a secondary mutator"
            );
        }
        if let Some(&sec) = p.applied_mutators.get(1) {
            assert_ne!(sec, p.applied_mutators[0]);
            assert_ne!(sec, MutatorKind::UnwindCleanupInjector);
            if sec != MutatorKind::ALL[(idx + 1) % MutatorKind::ALL.len()] {
                non_fixed_offset = true;
            }
            secondaries.insert(format!("{sec:?}"));
        }
        if !p.applied_mutators.contains(&MutatorKind::CallBoundaryOutliner) {
            assert!(p.steps.iter().any(|s| matches!(s, FuzzStep::ArithImm { .. })));
        }
        let arith_count = p.steps.iter().filter(|s| matches!(s, FuzzStep::ArithImm { .. })).count();
        saw_three_arith |= arith_count == 3;
        for step in &p.steps {
            if let FuzzStep::ArithImm { imm, .. } = step {
                assert!((1..=256).contains(imm), "imm={imm}");
            }
        }
    }
    assert!(saw_three_arith, "expected at least one program with 3 ArithImm steps");
    assert!(secondaries.len() >= 4, "expected secondary diversity, got {secondaries:?}");
    assert!(non_fixed_offset, "secondary mutator must vary with RNG");

    let mut rng_out = DeterministicRng::new(9);
    for _ in 0..10 {
        let mut p = base_prog(vec![], vec![]);
        p.apply_mutator(MutatorKind::CallBoundaryOutliner, &mut rng_out);
        assert!(p.has_helper_calls());
        let Some(FuzzStep::HelperCall { callee_idx, bias }) = p.steps.first() else {
            panic!("expected HelperCall");
        };
        assert!(*callee_idx < 3 && (1..=128).contains(bias), "bias={bias}");
    }
    let mut p_replace = base_prog(
        vec![
            FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 10 },
            FuzzStep::ArithImm { op: FuzzArithOp::Sub, imm: 20 },
        ],
        vec![],
    );
    p_replace.apply_mutator(MutatorKind::CallBoundaryOutliner, &mut rng_out);
    assert_eq!(p_replace.steps.len(), 2);
    assert!(matches!(p_replace.steps[0], FuzzStep::HelperCall { .. }));
    assert!(matches!(p_replace.steps[1], FuzzStep::ArithImm { op: FuzzArithOp::Sub, imm: 20 }));

    let mut rng_bl = DeterministicRng::new(13);
    let (mut saw_branch, mut saw_loop) = (false, false);
    for _ in 0..20 {
        let mut p = base_prog(vec![], vec![]);
        p.apply_mutator(MutatorKind::BranchLoopWeaver, &mut rng_bl);
        match p.steps.first() {
            Some(FuzzStep::BranchMix { then_imm, else_imm }) => {
                assert!((3..=66).contains(then_imm) && (7..=70).contains(else_imm));
                saw_branch = true;
            }
            Some(FuzzStep::BoundedLoop { iters, step_imm }) => {
                assert!((1..=4).contains(iters) && (1..=32).contains(step_imm));
                saw_loop = true;
            }
            other => panic!("unexpected step {other:?}"),
        }
    }
    assert!(saw_branch && saw_loop);

    let mut rng_mc = DeterministicRng::new(17);
    let mut chain_lens = BTreeSet::new();
    for _ in 0..16 {
        let mut p = base_prog(vec![], vec![]);
        p.apply_mutator(MutatorKind::MultiCallChainMutator, &mut rng_mc);
        assert!((2..=3).contains(&p.steps.len()), "len={}", p.steps.len());
        chain_lens.insert(p.steps.len());
        for s in &p.steps {
            let FuzzStep::HelperCall { bias, .. } = s else { panic!("expected HelperCall") };
            assert!((1..=64).contains(bias), "bias={bias}");
        }
    }
    assert_eq!(chain_lens.len(), 2, "expected both chain lengths 2 and 3: {chain_lens:?}");
}

#[test]
fn arith_lowering_inlined_rust_and_lean_bodies_match_semantics() {
    let arith_prog = base_prog(
        vec![
            FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 1 },
            FuzzStep::ArithImm { op: FuzzArithOp::Sub, imm: 2 },
            FuzzStep::ArithImm { op: FuzzArithOp::Xor, imm: 3 },
            FuzzStep::ArithImm { op: FuzzArithOp::BitOr, imm: 4 },
            FuzzStep::ArithImm { op: FuzzArithOp::BitAndMask, imm: 5 },
        ],
        vec![],
    );
    assert!(!arith_prog.has_helper_calls());
    let arith_tc = arith_prog.to_trace_test_case();
    let LeanProgramSpec::MultiCallWithCapturedCallees { caller_lean_body, .. } =
        &arith_tc.lean_program_spec
    else {
        panic!("expected MultiCallWithCapturedCallees");
    };
    let mut prev_pos = 0usize;
    for (op, imm) in
        [(".add", 1u32), (".sub", 2), (".bitXor", 3), (".bitOr", 4), (".bitAnd", 65535)]
    {
        let stmt = format!(
            ".binaryOp {op} (.copy \u{27E8}3, []\u{27E9}) \
             (.constant \u{27E8}.int .i32 false, .scalar (BitVec.ofNat 128 {imm})\u{27E9})"
        );
        let pos = caller_lean_body
            .find(&stmt)
            .unwrap_or_else(|| panic!("missing `{stmt}` in {caller_lean_body}"));
        assert!(pos >= prev_pos, "out-of-order `{stmt}` at {pos} < {prev_pos}");
        prev_pos = pos;
    }

    let bitor_only = base_prog(vec![FuzzStep::ArithImm { op: FuzzArithOp::BitOr, imm: 5 }], vec![]);
    let LeanProgramSpec::MultiCallWithCapturedCallees { caller_lean_body: bitor_lean, .. } =
        &bitor_only.to_trace_test_case().lean_program_spec
    else {
        panic!("expected MultiCallWithCapturedCallees");
    };
    assert!(!bitor_lean.contains("65535"), "unexpected mask in {bitor_lean}");

    let mut unwind_prog = base_prog(vec![FuzzStep::UnwindProbe { trigger_unwind: true }], vec![]);
    unwind_prog.index = 0;
    let unwind_tc = unwind_prog.to_trace_test_case();
    assert!(unwind_tc.metamorphic_inlined_twin.is_none());
    assert_eq!(unwind_tc.expected_class, ExpectedCaseClass::Unwind);
    let LeanProgramSpec::MultiCallWithCapturedCallees {
        caller_lean_body: unwind_body,
        external_callees,
        ..
    } = &unwind_tc.lean_program_spec
    else {
        panic!("expected MultiCallWithCapturedCallees");
    };
    assert_eq!(external_callees, &vec!["fuzz_ext_unwind".to_owned()]);
    let actions =
        unwind_tc.env_schedule.per_callee.get("fuzz_ext_unwind").expect("fuzz_ext_unwind schedule");
    assert_eq!(actions.len(), 1);
    assert_eq!(
        actions.front(),
        Some(&EnvAction::Unwind { message: "fuzz injected unwind".to_owned() })
    );
    assert!(unwind_body.contains(".call 4 "), "missing unwind call in {unwind_body}");
    assert!(unwind_body.contains("(.cleanup 2)"), "missing cleanup target in {unwind_body}");

    let full_prog = base_prog(
        vec![
            FuzzStep::HelperCall { callee_idx: 0, bias: 5 },
            FuzzStep::HelperCall { callee_idx: 1, bias: 7 },
            FuzzStep::UnwindProbe { trigger_unwind: false },
        ],
        vec![MutatorKind::MultiCallChainMutator],
    );
    assert!(full_prog.has_helper_calls());
    let full_tc = full_prog.to_trace_test_case();
    assert_eq!(full_tc.expected_class, ExpectedCaseClass::Agree);
    let twin = full_tc.metamorphic_inlined_twin.expect("non-unwinding twin");
    assert!(twin.pure_rust_source.contains("^ arg_1) + 17u32;"), "src={}", twin.pure_rust_source);
    assert!(twin.pure_rust_source.contains("acc = acc + 1u32;"), "src={}", twin.pure_rust_source);

    let standalone = render_standalone_mir_lean(&full_prog, None, "test_skel");
    let start = standalone.find("def reproInlinedCaller").expect("reproInlinedCaller");
    let end = standalone.find("def reproInlinedProgram").expect("reproInlinedProgram");
    let inlined_section = &standalone[start..end];
    for needle in [
        "(BitVec.ofNat 128 3)",
        "(BitVec.ofNat 128 17)",
        ".binaryOp .add (.copy \u{27E8}3, []\u{27E9}) \
         (.constant \u{27E8}.int .i32 false, .scalar (BitVec.ofNat 128 1)\u{27E9})",
    ] {
        assert!(inlined_section.contains(needle), "missing `{needle}` in {inlined_section}");
    }
}
