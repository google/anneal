// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case unit tests for standalone `ShrinkableCase` Lean MIR lowering,
//! step validation, callee width scheduling, and external callee rendering.

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use anneal_itree_diff::{
    fuzzer::FuzzArithOp,
    outcome::IntKind,
    shrink::{
        BoundedLoopInduction, HandleId, ShrinkHelper, ShrinkHelperOp, ShrinkInput, ShrinkStep,
        ShrinkableCase, render_standalone_shrinkable_mir_lean,
    },
    trace_observer::{EnvAction, EnvSchedule},
};

fn inp(local_id: usize, width: IntKind, value: u128) -> ShrinkInput {
    ShrinkInput { local_id, width, value, align_hint: None }
}

fn hlpr(helper_id: usize, op: ShrinkHelperOp) -> ShrinkHelper {
    ShrinkHelper { helper_id, multiplier: 3, addend: 7, op }
}

fn mk_case(
    inputs: Vec<ShrinkInput>,
    helpers: Vec<ShrinkHelper>,
    steps: Vec<ShrinkStep>,
    env_schedule: EnvSchedule,
    return_local: usize,
) -> ShrinkableCase {
    ShrinkableCase {
        name: "lowering_edge".to_string(),
        scalar_width: IntKind::U64,
        inputs,
        struct_fields: Vec::new(),
        slice_len: None,
        slice_align: 1,
        helpers,
        steps,
        env_schedule,
        return_local,
    }
}

fn ok_lean(case: &ShrinkableCase) -> String {
    render_standalone_shrinkable_mir_lean(case, "hash01").expect("expected Lean lowering to pass")
}

fn err_lean(case: &ShrinkableCase) -> String {
    render_standalone_shrinkable_mir_lean(case, "hash01").expect_err("expected Lean lowering error")
}

fn hcall(dst_local: usize, helper_id: usize, rhs_local: Option<usize>) -> ShrinkStep {
    ShrinkStep::HelperCall { dst_local, helper_id, block_id: 0, bias: 5, rhs_local }
}

fn uprobe(callee: &str, dst_local: usize, trigger_unwind: bool) -> ShrinkStep {
    ShrinkStep::UnwindProbe { callee: callee.to_string(), dst_local, trigger_unwind, block_id: 0 }
}

fn bmix(cond_local: usize, then_steps: Vec<ShrinkStep>, else_steps: Vec<ShrinkStep>) -> ShrinkStep {
    ShrinkStep::BranchMix {
        block_id: 0,
        cond_local,
        taken_then: true,
        dynamic_even_cond: false,
        then_steps,
        else_steps,
    }
}

fn cp(id: usize) -> String {
    format!(".copy \u{27e8}{id}, []\u{27e9}")
}

fn kn(body: &str) -> String {
    format!("\u{27e8}{body}\u{27e9}")
}

#[test]
fn rejects_unlowerable_structures_and_invalid_inputs() {
    let base = || mk_case(vec![inp(1, IntKind::U64, 1)], vec![], vec![], EnvSchedule::default(), 1);
    let mut bad_struct = base();
    bad_struct.struct_fields.push(IntKind::U32);
    assert!(err_lean(&bad_struct).contains("struct_fields"));

    let mut bad_slice = base();
    bad_slice.slice_len = Some(4);
    assert!(err_lean(&bad_slice).contains("slice_len"));

    let mut bad_align = base();
    bad_align.inputs[0].align_hint = Some(8);
    assert!(err_lean(&bad_align).contains("align_hint"));

    let bad_h = mk_case(
        vec![inp(1, IntKind::U64, 1)],
        vec![],
        vec![hcall(1, 99, None)],
        EnvSchedule::default(),
        1,
    );
    assert!(err_lean(&bad_h).contains("static handle/helper validation"));

    let dup = mk_case(
        vec![inp(1, IntKind::U64, 1), inp(1, IntKind::U32, 2)],
        vec![],
        vec![],
        EnvSchedule::default(),
        1,
    );
    assert!(err_lean(&dup).contains("duplicate input local_id 1"));

    let guard = ShrinkStep::DropGuardWrapper { local_id: 1, body: Vec::new() };
    let pad = ShrinkStep::PaddedRoundTrip { local_id: 1, tag_byte: 1 };
    let alloc = ShrinkStep::Alloc { handle: HandleId(1), size: 8, align: 4, local_id: 1 };
    let trig = uprobe("trig", 1, true);
    let bloop = |body| ShrinkStep::BoundedLoop { block_id: 0, iters: 1, induction: None, body };
    for (step, expected) in [
        (guard.clone(), "`DropGuardWrapper`"),
        (bmix(1, vec![guard], vec![]), "`DropGuardWrapper`"),
        (bmix(1, vec![], vec![pad]), "`PaddedRoundTrip`"),
        (bloop(vec![alloc]), "`Alloc`"),
        (
            ShrinkStep::IfFalseDecoy { block_id: 0, body: vec![trig] },
            "`UnwindProbe(trigger_unwind)`",
        ),
    ] {
        let c =
            mk_case(vec![inp(1, IntKind::U64, 1)], vec![], vec![step], EnvSchedule::default(), 1);
        let err = err_lean(&c);
        assert!(err.contains(expected), "unexpected `{err}` for {expected}");
    }
}

#[test]
fn rejects_conflicting_and_unreachable_schedules() {
    let ins = vec![inp(1, IntKind::U64, 5)];
    let hs = vec![hlpr(1, ShrinkHelperOp::AffineMulAdd)];

    let mut only_a = EnvSchedule::default();
    only_a.push_callee("fuzz_helper_1", EnvAction::ReturnBytes(vec![1]));
    let ok_a = ok_lean(&mk_case(ins.clone(), hs.clone(), vec![hcall(1, 1, None)], only_a, 1));
    assert!(ok_a.contains("identity := \"fuzz_helper_1\""));

    let mut conflict = EnvSchedule::default();
    conflict.push_callee("fuzz_helper_1", EnvAction::ReturnBytes(vec![1]));
    conflict.push_callee("h1", EnvAction::ReturnBytes(vec![2]));
    let e_conf = err_lean(&mk_case(ins.clone(), hs.clone(), vec![hcall(1, 1, None)], conflict, 1));
    assert!(e_conf.contains("mixes conflicting `fuzz_helper_1` and `h1` schedule keys"));

    let mut empty_unused = EnvSchedule::default();
    empty_unused.per_callee.insert("fuzz_helper_1".to_string(), VecDeque::new());
    let ok_empty = ok_lean(&mk_case(ins.clone(), hs.clone(), vec![], empty_unused, 1));
    assert!(ok_empty.contains("def reproExternalCallees : List String := []"));

    let mut unreach = EnvSchedule::default();
    unreach.push_callee("h99", EnvAction::ReturnBytes(vec![3]));
    assert!(
        err_lean(&mk_case(ins.clone(), vec![], vec![], unreach, 1))
            .contains("unreachable callee `h99`")
    );

    let mut glob = EnvSchedule::default();
    glob.push_global(EnvAction::ReturnBytes(vec![4]));
    assert!(
        err_lean(&mk_case(ins.clone(), vec![], vec![], glob.clone(), 1))
            .contains("non-empty global queue")
    );

    let ok_gh = ok_lean(&mk_case(ins.clone(), hs, vec![hcall(1, 1, None)], glob.clone(), 1));
    assert!(ok_gh.contains("def reproExternalCallees : List String := [\"*\"]\n"));

    let ok_gu = ok_lean(&mk_case(ins, vec![], vec![uprobe("u0", 1, false)], glob, 1));
    assert!(ok_gu.contains("def reproExternalCallees : List String := [\"*\"]\n"));
}

#[test]
fn enforces_loop_reachability_and_multi_width_schedule_rules() {
    let hs = vec![hlpr(1, ShrinkHelperOp::BitXorAdd)];
    let mut sched_h1 = EnvSchedule::default();
    sched_h1.push_callee("h1", EnvAction::ReturnBytes(vec![1]));

    let bloop = ShrinkStep::BoundedLoop {
        block_id: 0,
        iters: 1,
        induction: None,
        body: vec![hcall(1, 1, None)],
    };
    let ok_loop = ok_lean(&mk_case(
        vec![inp(1, IntKind::U64, 1)],
        hs.clone(),
        vec![bloop],
        sched_h1.clone(),
        1,
    ));
    assert!(ok_loop.contains("identity := \"h1\""));

    let m_steps = vec![hcall(1, 1, None), hcall(2, 1, None)];
    let m_ins = vec![inp(1, IntKind::U32, 3), inp(2, IntKind::U64, 4)];
    let ok_mh =
        ok_lean(&mk_case(m_ins.clone(), hs.clone(), m_steps.clone(), EnvSchedule::default(), 2));
    assert!(ok_mh.contains("identity := \"h1_u32\"") && ok_mh.contains("identity := \"h1_u64\""));
    assert!(
        err_lean(&mk_case(m_ins.clone(), hs, m_steps, sched_h1, 2))
            .contains("scheduled helper `h1` at multiple integer widths")
    );

    let mut sched_u = EnvSchedule::default();
    sched_u.push_callee("probe_u", EnvAction::ReturnBytes(vec![7]));
    let ok_su = ok_lean(&mk_case(
        vec![inp(1, IntKind::U32, 1)],
        vec![],
        vec![uprobe("probe_u", 1, false)],
        sched_u.clone(),
        1,
    ));
    assert!(ok_su.contains("identity := \"probe_u\""));

    let mu_steps = vec![uprobe("probe_u", 1, false), uprobe("probe_u", 2, false)];
    let ok_mu =
        ok_lean(&mk_case(m_ins.clone(), vec![], mu_steps.clone(), EnvSchedule::default(), 2));
    assert!(
        ok_mu.contains("identity := \"probe_u_u32\"")
            && ok_mu.contains("identity := \"probe_u_u64\"")
    );
    assert!(
        err_lean(&mk_case(m_ins, vec![], mu_steps, sched_u, 2))
            .contains("scheduled unwind probe `probe_u` at multiple integer widths")
    );
}

#[test]
fn lowers_input_slots_arith_ops_and_xor_local_widths() {
    let inputs = vec![inp(10, IntKind::I32, 9), inp(20, IntKind::U64, 15)];
    let steps = vec![
        ShrinkStep::ArithImm { dst_local: 10, op: FuzzArithOp::BitAndMask, imm: 3 },
        ShrinkStep::ArithImm { dst_local: 20, op: FuzzArithOp::Add, imm: 4 },
        ShrinkStep::XorLocalImm { dst_local: 20, rhs_local: 20, xor_imm: 5 },
        ShrinkStep::XorLocalImm { dst_local: 20, rhs_local: 10, xor_imm: 6 },
    ];
    let lean = ok_lean(&mk_case(inputs, vec![], steps, EnvSchedule::default(), 20));
    assert!(lean.contains("locals := [.int .i64 false, .int .i32 true, .int .i64 false"));
    assert!(
        lean.contains(&format!(".binaryOp .bitAnd ({}) (.constant \u{27e8}.int .i32 true", cp(1)))
    );
    let c4 = kn(".int .i64 false, .scalar (BitVec.ofNat 128 4)");
    assert!(lean.contains(&format!(".binaryOp .add ({}) (.constant {c4})", cp(2))));
    assert!(lean.contains(&format!(".binaryOp .bitXor ({})", cp(2))));
    assert!(lean.contains(&format!(".cast .intToInt ({}) (.int .i64 false)", cp(1))));
    assert!(lean.contains(&format!(".assign {} (.use ({}))", kn("0, []"), cp(2))));
}

#[test]
fn lowers_multi_helper_calls_width_casts_and_loop_induction() {
    let inputs = vec![
        inp(1, IntKind::U64, 10),
        inp(2, IntKind::U32, 20),
        inp(3, IntKind::U64, 30),
        inp(4, IntKind::U32, 40),
    ];
    let helpers = vec![
        hlpr(1, ShrinkHelperOp::AffineMulAdd),
        hlpr(2, ShrinkHelperOp::BitXorAdd),
        hlpr(3, ShrinkHelperOp::AbsDiffBranch),
    ];
    let steps = vec![hcall(1, 1, Some(3)), hcall(2, 2, Some(4)), hcall(1, 3, None)];
    let lean = ok_lean(&mk_case(inputs, helpers, steps, EnvSchedule::default(), 1));
    assert!(lean.contains(&format!(".call 1 [{}, .copy \u{27e8}", cp(1))));
    assert!(lean.contains("(some 1) .continue_"));
    assert!(lean.contains("(some 2) .continue_") && lean.contains("(some 3) .continue_"));
    assert!(lean.contains(".call 2 [.copy \u{27e8}"));
    let c5 = kn(".int .i64 false, .scalar (BitVec.ofNat 128 5)");
    assert!(lean.contains(&format!(".call 3 [{}, .constant {c5}]", cp(1))));
    assert!(lean.contains(&format!(".assign {} (.use ({}))", kn("0, []"), cp(3))));
    let cast3 = format!(".cast .intToInt ({}) (.int .i32 false)", cp(3));
    assert!(lean.contains(&format!(".assign {} ({cast3})", kn("0, []"))));
    assert!(lean.contains(&format!(".cast .intToInt ({}) (.int .i64 false)", cp(2))));

    let u64_rhs = ok_lean(&mk_case(
        vec![inp(1, IntKind::U64, 1), inp(2, IntKind::U64, 2)],
        vec![hlpr(1, ShrinkHelperOp::AffineMulAdd)],
        vec![hcall(1, 1, Some(2))],
        EnvSchedule::default(),
        1,
    ));
    assert!(!u64_rhs.contains(".cast .intToInt"));
    let u32_rhs = ok_lean(&mk_case(
        vec![inp(1, IntKind::U64, 1), inp(2, IntKind::U32, 2)],
        vec![hlpr(1, ShrinkHelperOp::AffineMulAdd)],
        vec![hcall(1, 1, Some(2))],
        EnvSchedule::default(),
        1,
    ));
    assert!(u32_rhs.contains(".cast .intToInt"));

    for (w, expect_cast) in [(IntKind::U32, false), (IntKind::U64, true)] {
        let ind = BoundedLoopInduction { dst_local: 1, step_mul: 2, addend: 1 };
        let step =
            ShrinkStep::BoundedLoop { block_id: 0, iters: 2, induction: Some(ind), body: vec![] };
        let lean_l =
            ok_lean(&mk_case(vec![inp(1, w, 1)], vec![], vec![step], EnvSchedule::default(), 1));
        assert!(lean_l.contains("terminator := .goto 1"));
        assert_eq!(
            lean_l.contains(&format!(".cast .intToInt ({}) (.int .i64 false)", cp(2))),
            expect_cast
        );
    }
}

#[test]
fn lowers_unwind_probes_across_cfg_duplicates_and_collisions() {
    let inputs = vec![inp(1, IntKind::U64, 11)];
    let helpers = vec![hlpr(1, ShrinkHelperOp::AffineMulAdd)];
    let steps = vec![
        hcall(1, 1, None),
        uprobe("u_top", 1, false),
        uprobe("u_top", 1, false),
        bmix(1, vec![uprobe("u_branch", 1, false)], vec![]),
        ShrinkStep::BoundedLoop {
            block_id: 0,
            iters: 1,
            induction: None,
            body: vec![uprobe("u_loop", 1, false)],
        },
    ];
    let solo_u = ok_lean(&mk_case(
        inputs.clone(),
        vec![],
        vec![uprobe("u_solo", 1, false)],
        EnvSchedule::default(),
        1,
    ));
    assert!(solo_u.contains("(some 1) (.cleanup 2)") && solo_u.contains("terminator := .goto 3"));

    let lean = ok_lean(&mk_case(inputs.clone(), helpers.clone(), steps, EnvSchedule::default(), 1));
    let c0 = kn(".int .i32 false, .scalar (BitVec.ofNat 128 0)");
    assert!(lean.contains(&format!(".call 2 [{}, .constant {c0}]", cp(1))));
    assert!(lean.contains(&format!(".call 4 [{}", cp(1))));
    assert!(lean.contains("(some 2) (.cleanup 3)") && lean.contains("terminator := .goto 4"));
    assert!(lean.contains("cleanup := true") && lean.contains("terminator := .unwindResume"));
    for ident in ["h1", "u_branch", "u_loop", "u_top"] {
        assert!(lean.contains(&format!("identity := \"{ident}\"")), "missing `{ident}`");
    }

    let e_entry = mk_case(
        inputs.clone(),
        vec![],
        vec![uprobe("repro_shrinkable_entry", 1, false)],
        EnvSchedule::default(),
        1,
    );
    assert!(err_lean(&e_entry).contains("collides with program body identity"));

    let e_helper =
        mk_case(inputs, helpers, vec![uprobe("h1", 1, false)], EnvSchedule::default(), 1);
    assert!(err_lean(&e_helper).contains("unwind callee `h1` collides"));
}

#[test]
fn renders_external_callees_from_non_empty_schedule_queues_only() {
    let inputs = vec![inp(1, IntKind::U64, 2)];
    let helpers = vec![hlpr(1, ShrinkHelperOp::AffineMulAdd), hlpr(2, ShrinkHelperOp::BitXorAdd)];
    let steps = vec![hcall(1, 1, None), hcall(1, 2, None)];

    let mut sched = EnvSchedule::default();
    sched.push_callee("h1", EnvAction::ReturnBytes(vec![9]));
    sched.per_callee.insert("h2".to_string(), VecDeque::new());
    let lean = ok_lean(&mk_case(inputs, helpers, steps, sched, 1));
    assert!(lean.contains("def reproExternalCallees : List String := [\"h1\"]\n"));
}
