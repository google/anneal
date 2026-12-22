// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust lifecycle, eviction, split-routing, and SCB post-patch replay
//! edge tests for [`BugRegistry`].

#![forbid(unsafe_code)]

use std::collections::HashMap;

use anneal_itree_diff::{
    CaseReport,
    dedup::{
        BugBucket, BugRegistry, BugStatus, CanonicalBugFingerprint, DedupRecordOutcome,
        MAX_WITNESSES_PER_BUG, ScbReplayVerdict,
    },
    fuzzer::{FuzzArithOp, FuzzProgram, FuzzStep},
    outcome::{
        AuthorityRunResult, CallerFrameLaw, IntKind, TerminalOutcome, TraceVal, TraceVerdict,
        compute_boundary_mem_digest,
    },
    rustc_runner::RustcDualResult,
    shrink::{
        ProgramShrinkResult, ShrinkFailureSignature, ShrinkInput, ShrinkPassStats, ShrinkStep,
        ShrinkableCase, WitnessArtifact, canonical_fuzz_program_skeleton_hash,
    },
    spec::{CaseCategory, ExpectedCaseClass},
    trace_observer::ObservableSpine,
};

fn sha(ch: char) -> String {
    ch.to_string().repeat(40)
}

fn mk_auth(name: &str, outcome: TerminalOutcome) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: name.to_string(),
        outcome,
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        entry_mem_digest: None,
        post_only_mem_digest: false,
        elapsed_ms: 1,
        raw_diagnostics: String::new(),
        tool_error: None,
    }
}

fn mk_report(case_id: &str) -> CaseReport {
    let miri_detail = "Undefined Behavior: Tree Borrows: write access at alloc1 is forbidden";
    CaseReport {
        case_id: case_id.to_string(),
        category: CaseCategory::FuzzGenerated,
        expected_class: ExpectedCaseClass::Agree,
        verdict: TraceVerdict::UnsoundAccept {
            detail: "miri detected UB while lean accepted".to_string(),
        },
        expectation_violation: None,
        rustc_dual: RustcDualResult::skipped_for_ub("ub"),
        miri: Some(mk_auth("miri", TerminalOutcome::FaultUb { detail: miri_detail.to_string() })),
        lean: Some(mk_auth(
            "lean-compositional-itree",
            TerminalOutcome::Returned {
                ret: TraceVal::u32(7),
                mem_digest: compute_boundary_mem_digest(&[]),
            },
        )),
        lean_strict_probe: None,
        mir_eval: None,
        metamorphic: None,
    }
}

fn mk_ops(bits: &[bool]) -> FuzzProgram {
    let steps = bits
        .iter()
        .map(|&s| FuzzStep::ArithImm {
            op: if s { FuzzArithOp::Sub } else { FuzzArithOp::Add },
            imm: 1,
        })
        .collect();
    FuzzProgram { seed: 1, index: 0, input_x: 3, input_y: 5, steps, applied_mutators: Vec::new() }
}

fn mk_arith(n: usize) -> FuzzProgram {
    mk_ops(&vec![false; n])
}

fn mk_wit(id: &str, prog: FuzzProgram) -> WitnessArtifact {
    let rep = mk_report(id);
    let shrink = ProgramShrinkResult {
        original: prog.clone(),
        minimized: prog,
        original_steps: 1,
        minimized_steps: 1,
        predicate_evaluations: 5,
        succeeded: true,
        is_one_minimal: true,
        converged_1_minimal: true,
        budget_exhausted: false,
        pass_stats: ShrinkPassStats::default(),
    };
    let sig = ShrinkFailureSignature::from_case_report(&rep);
    let mut wit = WitnessArtifact::from_shrink(id, rep.verdict.clone(), rep.verdict, shrink);
    wit.signature = sig;
    wit
}

fn rec(reg: &mut BugRegistry, w: &WitnessArtifact, cid: &str, sc: &str) -> DedupRecordOutcome {
    let s = sha('1');
    reg.record_witness(w, &mk_report(cid), sc, sc != "unstable_only", "mir_v1_itree", &s, None)
}

fn expect_new(out: DedupRecordOutcome) -> String {
    let DedupRecordOutcome::NewBug { bug_id, .. } = out else { panic!("expected NewBug: {out:?}") };
    bug_id
}

fn expect_att(out: DedupRecordOutcome, expected_id: &str) {
    let DedupRecordOutcome::NewSkeletonAttached { ref bug_id, .. } = out else {
        panic!("expected NewSkeletonAttached({expected_id}), got {out:?}");
    };
    assert_eq!(bug_id, expected_id);
}

fn ins(reg: &mut BugRegistry, src: &str, new_id: String, idx: Option<usize>) {
    let mut b = reg.buckets[src].clone();
    b.bug_id = new_id.clone();
    if let Some(i) = idx {
        b.witnesses = vec![b.witnesses[i].clone()];
        b.repro_case_id = b.witnesses[0].repro_case_id.clone();
    }
    reg.buckets.insert(new_id, b);
}

fn rec_sc(
    name: &str,
    align_hint: Option<u32>,
    wit: &WitnessArtifact,
) -> (BugRegistry, DedupRecordOutcome) {
    let mut reg = BugRegistry::new("google/zerocopy");
    let rep = mk_report(name);
    let sc = ShrinkableCase {
        name: name.to_string(),
        scalar_width: IntKind::U32,
        inputs: vec![ShrinkInput { local_id: 1, width: IntKind::U32, value: 9, align_hint }],
        struct_fields: Vec::new(),
        slice_len: None,
        slice_align: 1,
        helpers: Vec::new(),
        steps: vec![ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Add, imm: 1 }],
        env_schedule: Default::default(),
        return_local: 1,
    };
    let sig = wit.signature.as_ref().expect("sig");
    let rub = Some(RustcDualResult::skipped_for_ub("ub"));
    let (m, l, s) = (rep.miri.as_ref(), rep.lean.as_ref(), &sha('1'));
    let out = reg.record_shrinkable_case(
        &sc,
        sig,
        rub.as_ref(),
        m,
        l,
        "main",
        true,
        "mir_v1_itree",
        s,
        3,
        true,
    );
    (reg, out)
}

fn seed_k8(main_idx: Option<usize>) -> (BugRegistry, String) {
    let mut reg = BugRegistry::new("google/zerocopy");
    let mut bid = String::new();
    for idx in 0..MAX_WITNESSES_PER_BUG {
        let cid = format!("k_{idx}");
        let sc = if main_idx == Some(idx) { "main" } else { "unstable_only" };
        if let DedupRecordOutcome::NewBug { bug_id, .. } =
            rec(&mut reg, &mk_wit(&cid, mk_arith(idx + 1)), &cid, sc)
        {
            bid = bug_id;
        }
    }
    (reg, bid)
}

fn split_skels(reg: &mut BugRegistry, root: &str, skels: &[&str]) -> Vec<BugBucket> {
    let ScbReplayVerdict::Split { split_bugs, .. } = reg
        .classify_post_patch_replay(root, &sha('2'), |w| {
            skels.contains(&w.minimized_skeleton_hash.as_str())
        })
        .expect("split")
    else {
        panic!("expected Split");
    };
    split_bugs
}

fn find_prefix6_collision_pair() -> (FuzzProgram, FuzzProgram) {
    let mut seen: HashMap<String, (FuzzProgram, String)> = HashMap::new();
    for code in 1..65_535u32 {
        let bits: Vec<bool> = (0..16).map(|k| ((code >> k) & 1) == 1).collect();
        let cand = mk_ops(&bits);
        let skel = canonical_fuzz_program_skeleton_hash(&cand, None);
        let p6 = skel[..6].to_string();
        if let Some((prev_p, prev_skel)) = seen.get(&p6) {
            if prev_skel != &skel {
                return (prev_p.clone(), cand);
            }
        } else {
            seen.insert(p6, (cand, skel));
        }
    }
    unreachable!("expected 6-hex prefix collision within 65535 programs")
}

#[test]
fn fingerprint_admission_gates_and_signature_shape_edges() {
    let rep = mk_report("fp_case");
    let wit = mk_wit("fp_case", mk_arith(1));
    let fp =
        CanonicalBugFingerprint::from_1_minimal_witness(&wit, &rep, "main", "mir_v1_itree", None)
            .expect("valid fingerprint");
    assert_eq!(fp.repro_case_id(), format!("repro_{}", fp.minimized_skeleton_hash));

    for (m, c, e) in [(false, true, false), (true, false, false), (true, true, true)] {
        let mut reg = BugRegistry::new("google/zerocopy");
        let mut w = mk_wit("g", mk_arith(1));
        (w.shrink.is_one_minimal, w.shrink.converged_1_minimal, w.shrink.budget_exhausted) =
            (m, c, e);
        assert!(matches!(
            rec(&mut reg, &w, "g", "main"),
            DedupRecordOutcome::Provisional { ref reason }
                if reason.contains("deferred to provisional queue")
        ));
    }

    let (mut reg_ok, ok_out) = rec_sc("sc_ok", None, &wit);
    let bug_id = expect_new(ok_out);
    for (name, hint, needle) in [
        ("sc_pow2", Some(4), "align_hint pointer metadata"),
        ("sc_zero", Some(0), "duplicate input local_id or invalid align_hint"),
        ("sc_nonpow2", Some(3), "duplicate input local_id or invalid align_hint"),
    ] {
        assert!(matches!(
            rec_sc(name, hint, &wit).1,
            DedupRecordOutcome::Provisional { ref reason } if reason.contains(needle)
        ));
    }

    let w_sig = &mut reg_ok.buckets.get_mut(&bug_id).expect("b").witnesses[0].signature;
    w_sig.ref_outcome_kind = "bogus";
    assert!(reg_ok.to_known_bug_records().unwrap_err().contains("invalid outcome_kind"));
    let w_sig = &mut reg_ok.buckets.get_mut(&bug_id).expect("b").witnesses[0].signature;
    w_sig.ref_outcome_kind = "fault_ub";
    w_sig.mismatch_category = "terminal_outcome_mismatch";
    w_sig.metamorphic_leg_kinds = "called_o0=returned".to_string();
    assert!(reg_ok.to_known_bug_records().unwrap_err().contains("metamorphic relation metadata"));
}

#[test]
fn bucket_identity_and_scope_preserving_eviction_edges() {
    let mut reg = BugRegistry::new("google/zerocopy");
    let w0 = mk_wit("b_0", mk_arith(1));
    let bug_id = expect_new(rec(&mut reg, &w0, "b_0", "main"));
    let _ = rec(&mut reg, &mk_wit("b_1", mk_arith(2)), "b_1", "main");
    assert_eq!(reg.buckets[&bug_id].branch_scope, "main");
    assert_eq!(reg.buckets[&bug_id].hit_count, 2);
    reg.to_known_bug_records().expect("two main witnesses preserve main scope");

    for bad_mid in ["abc", "ABC123"] {
        let mut h = reg.clone();
        let mut bucket = h.buckets.remove(&bug_id).expect("bucket");
        bucket.bug_id =
            format!("{bug_id}-resplit-{bad_mid}-resplit-{}", w0.minimized_skeleton_hash);
        h.buckets.insert(bucket.bug_id.clone(), bucket);
        assert!(h.to_known_bug_records().unwrap_err().contains("intermediate resplit"));
    }

    let b = reg.buckets.get_mut(&bug_id).expect("bucket");
    b.branch_scope = "both".to_string();
    b.primary_fingerprint.branch_scope = "both".to_string();
    assert!(reg.to_known_bug_records().unwrap_err().contains("retained witness scope union"));

    // Reopening Fixed K=8 keeps the sole "main" witness at slot 0, 1, or 7.
    for main_slot in [0, 1, 7] {
        let (mut fixed_reg, fbid) = seed_k8(Some(main_slot));
        let main_repro = fixed_reg.buckets[&fbid].witnesses[main_slot].repro_case_id.clone();
        assert!(matches!(
            fixed_reg.classify_post_patch_replay(&fbid, &sha('2'), |_| false).expect("fix"),
            ScbReplayVerdict::AllFixed { .. }
        ));
        expect_att(rec(&mut fixed_reg, &mk_wit("f_8", mk_arith(9)), "f_8", "unstable_only"), &fbid);
        let fb = &fixed_reg.buckets[&fbid];
        assert!(fb.exposed_on_main && fb.status == BugStatus::Open && fb.fixed_sha.is_empty());
        assert_eq!(
            (fb.branch_scope.as_str(), fb.hit_count),
            ("both", MAX_WITNESSES_PER_BUG as u64 + 1)
        );
        assert!(fb.witnesses.iter().any(|w| w.repro_case_id == main_repro));
        fixed_reg.to_known_bug_records().expect("reopened bucket retains main witness");
    }

    // Widening Open K=8 protects bucket.repro_case_id even at slot 7.
    let (mut open_reg, obid) = seed_k8(None);
    let last_repro = open_reg.buckets[&obid].witnesses[7].repro_case_id.clone();
    open_reg.buckets.get_mut(&obid).expect("open").repro_case_id = last_repro.clone();
    expect_att(rec(&mut open_reg, &mk_wit("o_8", mk_arith(9)), "o_8", "main"), &obid);
    assert_eq!(open_reg.buckets[&obid].branch_scope, "both");
    assert!(open_reg.buckets[&obid].witnesses.iter().any(|w| w.repro_case_id == last_repro));
}

#[test]
fn split_routing_and_post_patch_replay_collision_edges() {
    let (p_col_a, p_col_b) = find_prefix6_collision_pair();
    let mut reg = BugRegistry::new("google/zerocopy");
    let mut w_hi = mk_wit("s_hi", mk_ops(&[false, true]));
    w_hi.shrink.predicate_evaluations = 99;
    let w_a = mk_wit("s_a", p_col_a);
    let w_b = mk_wit("s_b", p_col_b);
    let (skel_a, skel_b) =
        (w_a.minimized_skeleton_hash.clone(), w_b.minimized_skeleton_hash.clone());
    assert!(skel_a[..6] == skel_b[..6] && skel_a != skel_b);

    let root_id = expect_new(rec(&mut reg, &w_hi, "s_hi", "main"));
    let w_lo = mk_wit("s_lo", mk_ops(&[false, true, false]));
    expect_att(rec(&mut reg, &w_lo, "s_lo", "main"), &root_id);
    expect_att(rec(&mut reg, &w_a, "s_a", "main"), &root_id);
    expect_att(rec(&mut reg, &w_b, "s_b", "main"), &root_id);

    let splits = split_skels(&mut reg, &root_id, &[&skel_a, &skel_b]);
    assert_eq!(splits.len(), 2);
    assert!(splits.iter().all(|b| b.bug_id.len() == root_id.len() + 1 + skel_a.len()));
    assert!(reg.buckets[&root_id].summary.contains("evals=99"));

    let child_a = format!("{root_id}-{skel_a}");
    let dup = rec(&mut reg, &w_a, "s_a", "main");
    assert!(
        matches!(dup, DedupRecordOutcome::DuplicateHit { ref bug_id, .. } if bug_id == &child_a)
    );

    // Pre-existing non-descendant bucket at <root>-<s_new[..6]> forces full-id.
    let w_new = mk_wit("s_new", mk_ops(&[false, true, false, true]));
    let s_new = w_new.minimized_skeleton_hash.clone();
    ins(&mut reg, &child_a, format!("{root_id}-{}", &s_new[..6]), None);
    let exp_full = format!("{root_id}-{s_new}");
    assert_eq!(expect_new(rec(&mut reg, &w_new, "s_new", "main")), exp_full);
    assert!(reg.buckets[&root_id].split_children.contains(&exp_full));

    // Pre-existing split child missing from split_children gets registered.
    let w_att = mk_wit("s_att", mk_ops(&[false, true, false, false]));
    let s_att = w_att.minimized_skeleton_hash.clone();
    let att_full = format!("{root_id}-{s_att}");
    ins(&mut reg, &child_a, format!("{root_id}-{}", &s_att[..6]), None);
    ins(&mut reg, &child_a, att_full.clone(), None);
    expect_att(rec(&mut reg, &w_att, "s_att", "main"), &att_full);
    assert!(reg.buckets[&root_id].split_children.contains(&att_full));

    // Reopened Open root with split_children routes unseen skeleton to UseRoot.
    reg.buckets.get_mut(&root_id).expect("root").status = BugStatus::Open;
    let w_open = mk_wit("s_open", mk_ops(&[false, true, true, true]));
    expect_att(rec(&mut reg, &w_open, "s_open", "main"), &root_id);
}

#[test]
fn post_patch_replay_candidate_blocking_and_resplit_suffix_edges() {
    let w1 = mk_wit("c_1", mk_arith(2));
    let s1 = w1.minimized_skeleton_hash.clone();
    let mut base_reg = BugRegistry::new("google/zerocopy");
    let root_id = expect_new(rec(&mut base_reg, &mk_wit("c_0", mk_arith(1)), "c_0", "main"));
    expect_att(rec(&mut base_reg, &w1, "c_1", "main"), &root_id);

    let (p6_id, full_id) = (format!("{root_id}-{}", &s1[..6]), format!("{root_id}-{s1}"));

    for (idx, exp_id) in [(1, &p6_id), (0, &full_id)] {
        let mut r = base_reg.clone();
        ins(&mut r, &root_id, p6_id.clone(), Some(idx));
        assert_eq!(&split_skels(&mut r, &root_id, &[&s1])[0].bug_id, exp_id);
    }

    let mut resplit_reg = base_reg;
    for blk in [p6_id, full_id, format!("{root_id}-resplit-{s1}")] {
        ins(&mut resplit_reg, &root_id, blk.clone(), Some(1));
        let b = resplit_reg.buckets.get_mut(&blk).expect("blk");
        b.status = BugStatus::Fixed;
        b.fixed_sha = sha('9');
    }
    let got = &split_skels(&mut resplit_reg, &root_id, &[&s1])[0].bug_id;
    assert_eq!(got, &format!("{root_id}-resplit-{s1}-1"));
}
