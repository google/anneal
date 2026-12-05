// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Pure-Rust integration tests for `ShrinkableCase` standalone Rust rendering,
//! ZST/typed alignment reads, `DropGuardWrapper` watch cells, and
//! `render_standalone_mir_lean` schedule emission.

use std::collections::{BTreeMap, VecDeque};

use anneal_itree_diff::{
    fuzzer::{FuzzArithOp, FuzzProgram, FuzzStep},
    outcome::IntKind,
    shrink::{
        BoundedLoopInduction, HandleId, ShrinkFailureSignature, ShrinkHelper, ShrinkHelperOp,
        ShrinkInput, ShrinkStep, ShrinkableCase, render_standalone_mir_lean,
        render_standalone_shrinkable_repro_rs, render_standalone_shrinkable_repro_rs_for_signature,
    },
    trace_observer::{EnvAction, EnvSchedule},
};

fn base_case() -> ShrinkableCase {
    ShrinkableCase {
        name: "repro".to_owned(),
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

fn sig_for(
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
        lean_fault_site_kind: "returned".to_owned(),
        metamorphic_relations: Vec::new(),
        metamorphic_leg_kinds: String::new(),
        spine_relation: spine_relation.map(str::to_owned),
    }
}

fn up(callee: &str, block_id: usize, dst_local: usize, trigger_unwind: bool) -> ShrinkStep {
    ShrinkStep::UnwindProbe { callee: callee.to_owned(), block_id, dst_local, trigger_unwind }
}

#[test]
fn repro_rs_signature_gate_opt_compare_and_struct_slice_edges() {
    let mut plain = base_case();
    plain.steps = vec![ShrinkStep::ArithImm { dst_local: 0, op: FuzzArithOp::Add, imm: 1 }];
    let plain_rs = render_standalone_shrinkable_repro_rs(&plain, "id0");
    assert!(plain_rs.contains("fn main() {"));
    assert!(!plain_rs.contains("anneal_rt"));
    assert!(!plain_rs.contains("--compare-opt"));
    assert!(!plain_rs.contains("ReproRetainedStruct"));
    assert!(!plain_rs.contains("_top_slice_ptr"));

    for s in [sig_for("rustc_o0_o2", None), sig_for("spine_mismatch", Some("rustc_o0_vs_o2"))] {
        let opt_rs = render_standalone_shrinkable_repro_rs_for_signature(&plain, "id1", Some(&s));
        assert!(opt_rs.contains("Compare (O0 vs O2): ./repro_id1 --compare-opt ./repro_id1_o2"));
        assert!(opt_rs.contains("fn run_shrinkable_subject() {"));
        assert!(opt_rs.contains("compare_shrinkable_opt_peer"));
        assert!(opt_rs.contains("anneal_rt::reset_schedules()"));
    }

    let miri_spine = sig_for("spine_mismatch", Some("miri_vs_rustc_o0"));
    let non_opt_rs =
        render_standalone_shrinkable_repro_rs_for_signature(&plain, "id2", Some(&miri_spine));
    assert!(non_opt_rs.contains("fn main() {"));
    assert!(non_opt_rs.contains("anneal_rt::finish_json("));
    assert!(!non_opt_rs.contains("--compare-opt"));
    assert!(!non_opt_rs.contains("compare_shrinkable_opt_peer"));

    // Struct fields + slice_len / slice_align typed & ZST volatile reads.
    let mut layout_case = base_case();
    layout_case.struct_fields = vec![IntKind::U8, IntKind::U32];
    layout_case.slice_len = Some(16);
    layout_case.slice_align = 16;
    let layout_rs = render_standalone_shrinkable_repro_rs(&layout_case, "lay");
    assert!(layout_rs.contains("struct ReproRetainedStruct {"));
    assert!(layout_rs.contains("f0: u8,"));
    assert!(layout_rs.contains("f1: u32,"));
    assert!(layout_rs.contains("as *const u128"));
    assert!(layout_rs.contains("as *const ZstAlign16"));
    assert!(layout_rs.contains("for _bi_top in 0.._slice_top.len()"));

    // Boundary combinations for emit_zst_and_typed_align_reads_named.
    for (len, align, typed, zst, loop_expected) in [
        (64, 64, Some("*const u128"), Some("*const ZstAlign64"), true),
        (64, 4, Some("*const u32"), Some("*const ZstAlign4"), true),
        (32, 32, Some("*const u128"), Some("*const ZstAlign32"), true),
        (16, 8, Some("*const u64"), Some("*const ZstAlign8"), true),
        (8, 8, Some("*const u64"), Some("*const ZstAlign8"), true),
        (8, 2, Some("*const u16"), Some("*const ZstAlign2"), true),
        (4, 4, Some("*const u32"), Some("*const ZstAlign4"), true),
        (2, 2, Some("*const u16"), Some("*const ZstAlign2"), true),
        (1, 1, None, None, true),
        (0, 64, None, Some("*const ZstAlign64"), false),
    ] {
        let mut sc = base_case();
        sc.slice_len = Some(len);
        sc.slice_align = align;
        let rs = render_standalone_shrinkable_repro_rs(&sc, "zst");
        for pat in ["*const u128", "*const u64", "*const u32", "*const u16"] {
            assert_eq!(rs.contains(pat), typed == Some(pat), "len={len} align={align} {pat}");
        }
        for pat in [
            "*const ZstAlign64",
            "*const ZstAlign32",
            "*const ZstAlign16",
            "*const ZstAlign8",
            "*const ZstAlign4",
            "*const ZstAlign2",
        ] {
            let marker = format!("core::ptr::read_volatile(_top_slice_ptr as {pat})");
            assert_eq!(rs.contains(&marker), zst == Some(pat), "len={len} align={align} {pat}");
        }
        assert_eq!(rs.contains("for _bi_top in 0.._slice_top.len()"), loop_expected);
    }
}

#[test]
fn repro_rs_observable_calls_callee_naming_and_helpers_edges() {
    let hcall = ShrinkStep::HelperCall {
        dst_local: 0,
        helper_id: 0,
        block_id: 1,
        bias: 3,
        rhs_local: None,
    };
    let uprobe = up("u0", 1, 0, false);

    // Nested observable calls trigger anneal_rt even without a schedule.
    for wrap in [
        ShrinkStep::BranchMix {
            block_id: 1,
            cond_local: 0,
            taken_then: true,
            dynamic_even_cond: false,
            then_steps: vec![hcall.clone()],
            else_steps: Vec::new(),
        },
        ShrinkStep::BranchMix {
            block_id: 1,
            cond_local: 0,
            taken_then: true,
            dynamic_even_cond: false,
            then_steps: Vec::new(),
            else_steps: vec![hcall.clone()],
        },
        ShrinkStep::BoundedLoop {
            block_id: 1,
            iters: 1,
            induction: None,
            body: vec![uprobe.clone()],
        },
        ShrinkStep::IfFalseDecoy { block_id: 1, body: vec![hcall.clone()] },
        ShrinkStep::DropGuardWrapper { local_id: 0, body: vec![uprobe.clone()] },
    ] {
        let mut sc = base_case();
        sc.steps = vec![wrap];
        let rs = render_standalone_shrinkable_repro_rs(&sc, "nest");
        assert!(rs.contains("anneal_rt::handle_scheduled_call("));
    }

    // All three ShrinkHelperOp forms and single- vs dual-width callee names.
    let mut sc = base_case();
    sc.inputs = vec![
        ShrinkInput { local_id: 1, width: IntKind::U32, value: 1, align_hint: None },
        ShrinkInput { local_id: 2, width: IntKind::U64, value: 2, align_hint: None },
    ];
    sc.helpers = vec![
        ShrinkHelper { helper_id: 0, multiplier: 5, addend: 7, op: ShrinkHelperOp::AffineMulAdd },
        ShrinkHelper { helper_id: 1, multiplier: 0, addend: 9, op: ShrinkHelperOp::BitXorAdd },
        ShrinkHelper { helper_id: 2, multiplier: 3, addend: 4, op: ShrinkHelperOp::AbsDiffBranch },
    ];
    sc.env_schedule.per_callee.insert("fuzz_helper_0".to_owned(), VecDeque::new());
    sc.steps = vec![
        ShrinkStep::HelperCall {
            dst_local: 1,
            helper_id: 0,
            block_id: 1,
            bias: 2,
            rhs_local: Some(2),
        },
        ShrinkStep::HelperCall {
            dst_local: 2,
            helper_id: 0,
            block_id: 2,
            bias: 5,
            rhs_local: None,
        },
        ShrinkStep::HelperCall {
            dst_local: 1,
            helper_id: 1,
            block_id: 3,
            bias: 1,
            rhs_local: None,
        },
        up("ext_s", 4, 1, true),
        up("ext_d", 5, 1, false),
        up("ext_d", 6, 2, true),
    ];
    let rs = render_standalone_shrinkable_repro_rs(&sc, "callees");
    assert!(rs.contains("a.wrapping_mul(5u64).wrapping_add(b).wrapping_add(7u64)"));
    assert!(rs.contains("(a ^ b).wrapping_add(9u64)"));
    assert!(rs.contains("if a >= b { a.wrapping_sub(b).wrapping_add(3u64) } else"));
    assert!(rs.contains("\"fuzz_helper_0_u32\""));
    assert!(rs.contains("\"fuzz_helper_0_u64\""));
    assert!(rs.contains("\"h1\""));
    assert!(!rs.contains("\"h1_u32\""));
    assert!(rs.contains("l2.wrapping_add(2u128 as u64) as u64"));
    assert!(rs.contains("\"ext_s\""));
    assert!(rs.contains("\"ext_d_u32\""));
    assert!(rs.contains("\"ext_d_u64\""));
    assert!(rs.contains("let _unw_trig_3: u32 = 1u32;"));
    assert!(rs.contains("let _unw_trig_4: u32 = 0u32;"));
}

#[test]
fn repro_rs_handles_steps_locals_and_drop_guard_watch_edges() {
    let mut sc = base_case();
    sc.inputs = vec![
        ShrinkInput { local_id: 1, width: IntKind::U32, value: 4, align_hint: None },
        ShrinkInput { local_id: 2, width: IntKind::U64, value: 8, align_hint: None },
    ];
    sc.helpers = vec![ShrinkHelper {
        helper_id: 0,
        multiplier: 1,
        addend: 2,
        op: ShrinkHelperOp::BitXorAdd,
    }];
    sc.steps = vec![
        ShrinkStep::Alloc { handle: HandleId(0), size: 16, align: 4, local_id: 1 },
        ShrinkStep::Borrow { dst: HandleId(1), src: HandleId(0), mutable: true, local_id: 1 },
        ShrinkStep::Borrow { dst: HandleId(2), src: HandleId(0), mutable: false, local_id: 1 },
        ShrinkStep::SplitAt {
            left: HandleId(3),
            right: HandleId(4),
            src: HandleId(0),
            mid: 8,
            len: 16,
            align: 2,
        },
        ShrinkStep::UseHandle { handle: HandleId(3), offset: 4, len: 4, align: 8, local_id: 1 },
        ShrinkStep::DropGuardWrapper {
            local_id: 1,
            body: vec![
                ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Add, imm: 1 },
                ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Sub, imm: 2 },
                ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Xor, imm: 3 },
                ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::BitOr, imm: 4 },
                ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::BitAndMask, imm: 5 },
                ShrinkStep::PaddedRoundTrip { local_id: 1, tag_byte: 9 },
                ShrinkStep::PairOffsetLen { offset: 2, len: 4, align: 4, local_id: 1 },
                ShrinkStep::XorLocalImm { dst_local: 1, rhs_local: 3, xor_imm: 6 },
                ShrinkStep::XorLocalImm { dst_local: 2, rhs_local: 1, xor_imm: 7 },
                ShrinkStep::HelperCall {
                    dst_local: 1,
                    helper_id: 0,
                    block_id: 1,
                    bias: 1,
                    rhs_local: None,
                },
                up("u", 7, 1, true),
                ShrinkStep::BoundedLoop {
                    block_id: 2,
                    iters: 2,
                    induction: Some(BoundedLoopInduction { dst_local: 1, step_mul: 2, addend: 1 }),
                    body: vec![ShrinkStep::IfFalseDecoy {
                        block_id: 3,
                        body: vec![ShrinkStep::ArithImm {
                            dst_local: 4,
                            op: FuzzArithOp::Add,
                            imm: 1,
                        }],
                    }],
                },
            ],
        },
        ShrinkStep::BranchMix {
            block_id: 4,
            cond_local: 5,
            taken_then: false,
            dynamic_even_cond: true,
            then_steps: vec![ShrinkStep::ArithImm { dst_local: 9, op: FuzzArithOp::Add, imm: 99 }],
            else_steps: vec![ShrinkStep::PairOffsetLen {
                offset: 0,
                len: 2,
                align: 2,
                local_id: 6,
            }],
        },
        ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Add, imm: 11 },
        ShrinkStep::BoundedLoop {
            block_id: 7,
            iters: 1,
            induction: Some(BoundedLoopInduction { dst_local: 10, step_mul: 1, addend: 2 }),
            body: Vec::new(),
        },
        ShrinkStep::BranchMix {
            block_id: 5,
            cond_local: 5,
            taken_then: true,
            dynamic_even_cond: false,
            then_steps: Vec::new(),
            else_steps: Vec::new(),
        },
        ShrinkStep::HelperCall {
            dst_local: 7,
            helper_id: 0,
            block_id: 6,
            bias: 1,
            rhs_local: Some(8),
        },
    ];
    let rs = render_standalone_shrinkable_repro_rs(&sc, "steps");
    // Unlisted locals referenced in steps & nested blocks must be initialized.
    for lid in [3usize, 4, 5, 6, 7, 8, 9, 10] {
        assert!(rs.contains(&format!("let mut l{lid}: u32 = ")), "missing l{lid}");
    }
    assert!(rs.contains("from_raw_parts_mut(hnd_0.ptr, hnd_0.len)"));
    assert!(rs.contains("from_raw_parts(hnd_0.ptr, hnd_0.len)"));
    assert!(rs.contains("get_unchecked(..(8usize))"));
    assert!(rs.contains("as *const ZstAlign8"));
    assert!(rs.contains("& (0xFFFFu128 as u32))"));
    assert!(rs.contains("ReproPadded { tag: 9u8"));
    assert!(rs.contains("l3 ^ (6u128 as u32)"));
    assert!(rs.contains("(l1 as u64) ^ (7u128 as u64)"));
    assert!(rs.contains("(l5 & (1u128 as u32)) == (0u128 as u32)"));
    assert!(rs.contains("if true {"));
    assert!(rs.contains("if false {"));
    // 11 in-guard writes to l1 + 1 close sync; post-guard ArithImm pops watch.
    assert_eq!(rs.matches("_drop_cell_5.set(l1);").count(), 12);
}

#[test]
fn mir_lean_schedule_encoding_and_fuzz_helper_edges() {
    let prog = FuzzProgram {
        seed: 7,
        index: 1,
        input_x: 11,
        input_y: 22,
        steps: vec![
            FuzzStep::HelperCall { callee_idx: 0, bias: 1 },
            FuzzStep::HelperCall { callee_idx: 1, bias: 2 },
            FuzzStep::HelperCall { callee_idx: 2, bias: 3 },
            FuzzStep::UnwindProbe { trigger_unwind: true },
        ],
        applied_mutators: Vec::new(),
    };

    let mut per_callee = BTreeMap::new();
    per_callee.insert("idle_callee".to_owned(), VecDeque::new());
    per_callee.insert(
        "fuzz_helper_0".to_owned(),
        VecDeque::from([EnvAction::ReturnBytes(vec![1, 2, 3, 4])]),
    );
    let sched =
        EnvSchedule { global: VecDeque::from([EnvAction::ReturnBytes(vec![9, 8])]), per_callee };

    let lean = render_standalone_mir_lean(&prog, Some(&sched), "abcdef123456");
    assert!(lean.contains("-- EnvSchedule:"));
    assert!(lean.contains("identity := \"fuzz_helper_0\""));
    assert!(lean.contains("identity := \"fuzz_helper_1\""));
    assert!(lean.contains("identity := \"fuzz_helper_2\""));
    assert!(lean.contains("identity := \"fuzz_ext_unwind\""));
    assert!(lean.contains("identity := \"fuzz_ext_probe\""));
    let ext_line = lean
        .lines()
        .find(|l| l.starts_with("def reproExternalCallees"))
        .expect("reproExternalCallees line");
    assert!(ext_line.contains("\"*\"") && ext_line.contains("\"fuzz_ext_unwind\""));
    assert!(ext_line.contains("\"fuzz_helper_0\"") && !ext_line.contains("idle_callee"));
    assert!(lean.contains("\\\"per_callee\\\":{"));

    let plain_prog =
        FuzzProgram { steps: vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 1 }], ..prog };
    let lean_plain = render_standalone_mir_lean(&plain_prog, None, "001122334455");
    assert!(!lean_plain.contains("-- EnvSchedule:"));
    assert!(lean_plain.contains("def reproExternalCallees : List String := []"));
}
