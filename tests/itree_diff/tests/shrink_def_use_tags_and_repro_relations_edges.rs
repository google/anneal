// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `ShrinkableCase` serde defaults, handle
//! def-use/bounds checks, construct tag extraction, nested helper pruning,
//! pinned metamorphic reproducer headers, and recursive handle collection.

#![forbid(unsafe_code)]

use std::time::Duration;

use anneal_itree_diff::{
    fuzzer::{FuzzArithOp, FuzzProgram, FuzzStep},
    outcome::{IntKind, TraceVerdict},
    shrink::{
        HandleId, MAX_SHRINKABLE_ALLOC_BYTES, ProgramShrinkResult, ShrinkBudget,
        ShrinkFailureSignature, ShrinkHelper, ShrinkHelperOp, ShrinkPassStats, ShrinkStep,
        ShrinkableCase, WitnessArtifact, all_handles_defined_and_typed,
        extract_fuzz_program_construct_tags, extract_fuzz_program_construct_tags_with_schedule,
        render_standalone_fuzz_repro_rs_for_relations, render_standalone_fuzz_repro_rs_with_mode,
        render_standalone_shrinkable_repro_rs, shrink_case_with_budget,
    },
    trace_observer::{EnvAction, EnvSchedule},
};

fn base_case(steps: Vec<ShrinkStep>, helpers: Vec<ShrinkHelper>) -> ShrinkableCase {
    ShrinkableCase {
        name: "case".into(),
        scalar_width: IntKind::U32,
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

fn alloc_step(handle: usize, size: u32, align: u32) -> ShrinkStep {
    ShrinkStep::Alloc { handle: HandleId(handle), size, align, local_id: 0 }
}

fn split_step(left: usize, right: usize, src: usize, mid: u32, len: u32, align: u32) -> ShrinkStep {
    ShrinkStep::SplitAt {
        left: HandleId(left),
        right: HandleId(right),
        src: HandleId(src),
        mid,
        len,
        align,
    }
}

fn use_step(handle: usize, offset: u32, len: u32, align: u32) -> ShrinkStep {
    ShrinkStep::UseHandle { handle: HandleId(handle), offset, len, align, local_id: 0 }
}

fn helper_def(helper_id: usize) -> ShrinkHelper {
    ShrinkHelper { helper_id, multiplier: 1, addend: 0, op: ShrinkHelperOp::AffineMulAdd }
}

#[test]
fn shrinkable_case_serde_default_and_handle_def_use_boundaries() {
    let raw_json = r#"{"name":"d","scalar_width":"u32","inputs":[],"steps":[],"return_local":0}"#;
    let parsed: ShrinkableCase = serde_json::from_str(raw_json).expect("deserialize case");
    assert_eq!(parsed.slice_align, 1, "omitted slice_align defaults to 1");

    // `Alloc`: alignment, duplicate handle, and MAX_SHRINKABLE_ALLOC_BYTES.
    assert!(!all_handles_defined_and_typed(&[alloc_step(0, 8, 0)], &[]), "Alloc align=0 must fail");
    assert!(
        !all_handles_defined_and_typed(&[alloc_step(0, 8, 3)], &[]),
        "Alloc non-power-of-two align=3 must fail"
    );
    assert!(
        !all_handles_defined_and_typed(&[alloc_step(0, MAX_SHRINKABLE_ALLOC_BYTES + 1, 4)], &[]),
        "Alloc size > MAX_SHRINKABLE_ALLOC_BYTES must fail"
    );
    assert!(
        !all_handles_defined_and_typed(&[alloc_step(0, 8, 4), alloc_step(0, 8, 4)], &[]),
        "Alloc duplicate handle must fail"
    );
    assert!(
        all_handles_defined_and_typed(&[alloc_step(0, MAX_SHRINKABLE_ALLOC_BYTES, 4)], &[]),
        "Alloc size == MAX_SHRINKABLE_ALLOC_BYTES must succeed"
    );

    // `SplitAt`: alignment, distinct outputs, collisions, and mid == len.
    assert!(
        !all_handles_defined_and_typed(&[alloc_step(0, 8, 4), split_step(1, 2, 0, 4, 8, 0)], &[]),
        "SplitAt align=0 must fail"
    );
    assert!(
        !all_handles_defined_and_typed(&[alloc_step(0, 8, 4), split_step(1, 2, 0, 3, 6, 3)], &[]),
        "SplitAt align=3 with mid%3==0 must fail"
    );
    assert!(
        !all_handles_defined_and_typed(&[alloc_step(0, 8, 4), split_step(1, 1, 0, 4, 8, 4)], &[]),
        "SplitAt left == right must fail"
    );
    assert!(
        !all_handles_defined_and_typed(
            &[alloc_step(0, 8, 4), alloc_step(9, 8, 4), split_step(9, 2, 0, 4, 8, 4)],
            &[]
        ),
        "SplitAt colliding left handle must fail"
    );
    assert!(
        !all_handles_defined_and_typed(
            &[alloc_step(0, 8, 4), alloc_step(9, 8, 4), split_step(1, 9, 0, 4, 8, 4)],
            &[]
        ),
        "SplitAt colliding right handle must fail"
    );
    assert!(
        all_handles_defined_and_typed(&[alloc_step(0, 8, 4), split_step(1, 2, 0, 8, 8, 4)], &[]),
        "SplitAt mid == len == 8 must succeed"
    );

    // `UseHandle`: right slice length `len - mid` and alignment checks.
    assert!(
        all_handles_defined_and_typed(
            &[alloc_step(0, 8, 4), split_step(1, 2, 0, 4, 8, 4), use_step(2, 0, 4, 4)],
            &[]
        ),
        "UseHandle on right slice with exact len - mid = 4 must succeed"
    );
    assert!(
        !all_handles_defined_and_typed(
            &[alloc_step(0, 8, 4), split_step(1, 2, 0, 4, 8, 4), use_step(2, 0, 5, 4)],
            &[]
        ),
        "UseHandle on right slice exceeding len - mid = 4 must fail"
    );
    assert!(
        !all_handles_defined_and_typed(&[alloc_step(0, 8, 4), use_step(0, 0, 4, 0)], &[]),
        "UseHandle align=0 must fail"
    );
    assert!(
        !all_handles_defined_and_typed(&[alloc_step(0, 8, 4), use_step(0, 0, 4, 3)], &[]),
        "UseHandle align=3 must fail"
    );
}

#[test]
fn construct_tags_and_nested_helper_pruning_edges() {
    let mut sched = EnvSchedule::default();
    sched.push_global(EnvAction::ReturnBytes(vec![1]));
    sched.push_global(EnvAction::Abort { reason: "stop".into() });
    sched.push_callee("ext", EnvAction::Unwind { message: "boom".into() });

    let mut case = base_case(
        vec![
            alloc_step(0, 8, 4),
            ShrinkStep::ArithImm { dst_local: 0, op: FuzzArithOp::Add, imm: 1 },
        ],
        Vec::new(),
    );
    case.env_schedule = sched;
    let case_tags = case.extract_mir_construct_tags();
    for expected in
        ["v2:alloc", "assign:binop:add", "sched:return_bytes", "sched:unwind", "sched:abort"]
    {
        assert!(case_tags.iter().any(|t| t == expected), "missing ShrinkableCase tag `{expected}`");
    }

    let prog = FuzzProgram {
        seed: 1,
        index: 0,
        input_x: 2,
        input_y: 3,
        steps: vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 5 }],
        applied_mutators: Vec::new(),
    };
    let prog_tags = extract_fuzz_program_construct_tags(&prog);
    for expected in ["type:width:u32", "assign:binop:add"] {
        assert!(prog_tags.iter().any(|t| t == expected), "missing FuzzProgram tag `{expected}`");
    }
    let mut abort_sched = EnvSchedule::default();
    abort_sched.push_global(EnvAction::Abort { reason: "halt".into() });
    let sched_tags = extract_fuzz_program_construct_tags_with_schedule(&prog, Some(&abort_sched));
    for expected in ["type:width:u32", "assign:binop:add", "sched:abort"] {
        assert!(
            sched_tags.iter().any(|t| t == expected),
            "missing scheduled FuzzProgram tag `{expected}`"
        );
    }

    // Pass 3 helper pruning must preserve helpers in BranchMix (then/else) and
    // DropGuardWrapper without triggering def_use_filter_skips, while pruning
    // genuinely unused helper 99.
    let call_step = |helper_id| ShrinkStep::HelperCall {
        dst_local: 0,
        helper_id,
        block_id: helper_id,
        bias: 0,
        rhs_local: None,
    };
    let helper_case = base_case(
        vec![
            ShrinkStep::BranchMix {
                block_id: 10,
                cond_local: 0,
                taken_then: true,
                dynamic_even_cond: true,
                then_steps: vec![call_step(0)],
                else_steps: vec![call_step(1)],
            },
            ShrinkStep::DropGuardWrapper { local_id: 0, body: vec![call_step(2)] },
        ],
        vec![helper_def(0), helper_def(1), helper_def(2), helper_def(99)],
    );
    let budget = ShrinkBudget { max_evals: 256, max_duration: Duration::from_secs(10) };
    let shrunk = shrink_case_with_budget(&helper_case, budget, |cand| {
        matches!(
            cand.steps.as_slice(),
            [
                ShrinkStep::BranchMix { then_steps, else_steps, .. },
                ShrinkStep::DropGuardWrapper { body, .. },
            ] if matches!(then_steps.as_slice(), [ShrinkStep::HelperCall { helper_id: 0, .. }])
                && matches!(else_steps.as_slice(), [ShrinkStep::HelperCall { helper_id: 1, .. }])
                && matches!(body.as_slice(), [ShrinkStep::HelperCall { helper_id: 2, .. }])
        )
    });
    let kept_ids: Vec<usize> = shrunk.minimized.helpers.iter().map(|h| h.helper_id).collect();
    assert_eq!(kept_ids, vec![0, 1, 2], "Pass 3 must keep {{0,1,2}} and prune 99");
    assert_eq!(
        shrunk.pass_stats.def_use_filter_skips, 0,
        "Pass 3 must not attempt invalid pruning of nested helpers"
    );
}

fn dummy_program() -> FuzzProgram {
    FuzzProgram {
        seed: 7,
        index: 0,
        input_x: 1,
        input_y: 2,
        steps: Vec::new(),
        applied_mutators: Vec::new(),
    }
}

fn dummy_sig(
    mismatch_category: &'static str,
    spine_relation: Option<&str>,
) -> ShrinkFailureSignature {
    ShrinkFailureSignature {
        verdict_kind: "unsound_accept",
        ref_outcome_kind: "returned",
        lean_outcome_kind: "returned",
        mismatch_category,
        ref_ub_class: None,
        lean_ub_class: None,
        lean_fault_site_kind: "returned".into(),
        metamorphic_relations: Vec::new(),
        metamorphic_leg_kinds: String::new(),
        spine_relation: spine_relation.map(str::to_owned),
    }
}

fn dummy_shrink_result(prog: &FuzzProgram) -> ProgramShrinkResult {
    ProgramShrinkResult {
        original: prog.clone(),
        minimized: prog.clone(),
        original_steps: 0,
        minimized_steps: 0,
        predicate_evaluations: 1,
        succeeded: true,
        is_one_minimal: true,
        budget_exhausted: false,
        converged_1_minimal: true,
        pass_stats: ShrinkPassStats::default(),
    }
}

#[test]
fn pinned_metamorphic_relations_and_fuzz_repro_compare_opt() {
    let prog = dummy_program();
    let shrink = dummy_shrink_result(&prog);
    let base_verdict = TraceVerdict::UnsoundAccept { detail: "plain".into() };
    let base_wit =
        WitnessArtifact::from_shrink("c", base_verdict.clone(), base_verdict, shrink.clone());

    for (cat, spine, expect_cmp, label) in [
        ("rustc_o0_o2", None, true, "rustc_o0_o2 category"),
        ("other", None, false, "other category"),
        ("spine_mismatch", Some("rustc_o0_vs_o2"), true, "spine_mismatch rustc_o0_vs_o2"),
        ("spine_mismatch", Some("miri_vs_lean"), false, "spine_mismatch miri_vs_lean"),
    ] {
        let wit = base_wit.clone().with_signature(dummy_sig(cat, spine));
        assert_eq!(
            wit.reproducer_rust_source.contains("// Compare (O0 vs O2):"),
            expect_cmp,
            "{label}: compare-opt header mismatch"
        );
    }

    let un = |detail: &str| TraceVerdict::UnsoundAccept { detail: detail.into() };
    let te =
        |detail: &str| TraceVerdict::ToolError { authority: "m".into(), detail: detail.into() };
    for (verdict, expect_cmp, label) in [
        (un("metamorphic_duality: original multi-call rustc O0 vs O2 mismatch"), true, "UA meta"),
        (te("metamorphic_duality: original multi-call rustc O0 vs O2 mismatch"), true, "TE meta"),
        (te("original multi-call rustc O0 vs O2 mismatch"), false, "TE non-meta"),
        (un("rustc O0 vs O2"), true, "UA rustc O0 vs O2"),
        (un("rustc-O0 vs rustc-O2"), true, "UA rustc-O0 vs rustc-O2"),
        (un("rustc_o0_vs_o2"), true, "UA rustc_o0_vs_o2"),
    ] {
        let wit = WitnessArtifact::from_shrink("c", verdict.clone(), verdict, shrink.clone());
        assert_eq!(
            wit.reproducer_rust_source.contains("// Compare (O0 vs O2):"),
            expect_cmp,
            "{label}: compare-opt header mismatch"
        );
    }

    let with_mode = render_standalone_fuzz_repro_rs_with_mode(&prog, None, "id", false);
    assert!(with_mode.contains("fn main()"), "with_mode emits fn main()");
    assert!(with_mode.contains("pub use subject::*;"), "with_mode re-exports subject");

    for (rels, expect_cmp, label) in [
        (&["called_rustc_o0_vs_o2"][..], true, "called_rustc_o0_vs_o2"),
        (&["inlined_rustc_o0_vs_o2"][..], true, "inlined_rustc_o0_vs_o2"),
        (&["miri_vs_lean"][..], false, "miri_vs_lean"),
    ] {
        let owned: Vec<String> = rels.iter().map(|s| (*s).to_owned()).collect();
        let src = render_standalone_fuzz_repro_rs_for_relations(&prog, None, "id", false, &owned);
        assert_eq!(
            src.contains("// Compare (O0 vs O2):"),
            expect_cmp,
            "{label}: compare-opt header mismatch"
        );
    }
}

#[test]
fn shrinkable_repro_collects_nested_handles_recursively() {
    let case = base_case(
        vec![
            ShrinkStep::Borrow {
                dst: HandleId(10),
                src: HandleId(11),
                mutable: false,
                local_id: 0,
            },
            split_step(12, 13, 14, 2, 4, 2),
            ShrinkStep::BranchMix {
                block_id: 0,
                cond_local: 0,
                taken_then: true,
                dynamic_even_cond: false,
                then_steps: vec![alloc_step(15, 4, 2)],
                else_steps: vec![alloc_step(16, 4, 2)],
            },
            ShrinkStep::DropGuardWrapper { local_id: 0, body: vec![alloc_step(17, 4, 2)] },
        ],
        Vec::new(),
    );
    let rendered = render_standalone_shrinkable_repro_rs(&case, "hnd");
    for id in 10..=17 {
        let decl = format!("let mut hnd_{id} = ReproHandle::default();");
        assert!(rendered.contains(&decl), "missing recursive handle declaration `{decl}`");
    }
}
