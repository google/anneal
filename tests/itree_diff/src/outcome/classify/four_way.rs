// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! 4-way differential classification across execution authorities.

use super::*;

/// Classify a 4-way differential run across `rustc -O0`, `rustc -O2`, `miri`,
/// `lean`, and optional `anneal-mir-eval`.
///
/// Enforces:
/// 1. When Miri reports `FaultUb` (or when `rustc_skipped_for_ub` is set),
///    native `rustc` results/errors are never consulted as UB ground truth.
/// 2. When `miri` is `None`, `TraceVerdict::Agree` is NEVER returned; clean
///    non-Miri runs classify as `TraceVerdict::DegradedNoMiri`.
/// 3. When `lean` is `None`, `TraceVerdict::Agree` is NEVER returned; clean
///    Miri-backed runs without Lean classify as `TraceVerdict::DegradedNoLean`.
#[allow(clippy::too_many_arguments)]
pub fn classify_four_way(
    rustc_o0: &AuthorityRunResult,
    rustc_o2: &AuthorityRunResult,
    miri: Option<&AuthorityRunResult>,
    lean: Option<&AuthorityRunResult>,
    mir_eval: Option<&AuthorityRunResult>,
    spine_mode: SpineCompareMode,
    disclosed_gap: Option<&DisclosedGapSpec>,
) -> TraceVerdict {
    classify_four_way_with_ub_guard(
        rustc_o0,
        rustc_o2,
        false,
        miri,
        lean,
        mir_eval,
        spine_mode,
        disclosed_gap,
    )
}

/// Full 4-way classifier accepting `rustc_skipped_for_ub` (set when Miri was
/// unavailable on a known `expected_ub` case so host `rustc` was intentionally
/// not executed on undefined behavior).
#[allow(clippy::too_many_arguments)]
pub fn classify_four_way_with_ub_guard(
    rustc_o0: &AuthorityRunResult,
    rustc_o2: &AuthorityRunResult,
    rustc_skipped_for_ub: bool,
    miri: Option<&AuthorityRunResult>,
    lean: Option<&AuthorityRunResult>,
    mir_eval: Option<&AuthorityRunResult>,
    spine_mode: SpineCompareMode,
    disclosed_gap: Option<&DisclosedGapSpec>,
) -> TraceVerdict {
    let miri_reports_ub =
        miri.is_some_and(|m| matches!(m.outcome, TerminalOutcome::FaultUb { .. }));
    let ignore_host_rustc = miri_reports_ub || rustc_skipped_for_ub;

    // 1. Check tool errors on non-ignored legs (never downgrade ToolError).
    let checked_for_tool_err: [Option<&AuthorityRunResult>; 5] = [
        if ignore_host_rustc { None } else { Some(rustc_o0) },
        if ignore_host_rustc { None } else { Some(rustc_o2) },
        miri,
        lean,
        mir_eval,
    ];
    for auth in checked_for_tool_err.into_iter().flatten() {
        if let Some(detail) = &auth.tool_error {
            return TraceVerdict::ToolError {
                authority: auth.authority.clone(),
                detail: detail.clone(),
            };
        }
    }

    // 2. Caller-frame preservation law check on every non-UB accepting run.
    let checked_for_frame: [Option<&AuthorityRunResult>; 5] = [
        if ignore_host_rustc { None } else { Some(rustc_o0) },
        if ignore_host_rustc { None } else { Some(rustc_o2) },
        miri,
        lean,
        mir_eval,
    ];
    for auth in checked_for_frame.into_iter().flatten() {
        if auth.outcome.is_accepting() && !auth.caller_frame_law.is_satisfied() {
            return TraceVerdict::UnsoundAccept {
                detail: format!(
                    "{} violated CallerFrameLaw: {:?}",
                    auth.authority, auth.caller_frame_law.violations
                ),
            };
        }
    }

    // 3. When host rustc ran on defined-behavior inputs, require O0 == O2.
    if !ignore_host_rustc {
        if !rustc_o0.outcome.semantically_eq(&rustc_o2.outcome) {
            return TraceVerdict::UnsoundAccept {
                detail: format!(
                    "rustc O0 vs O2 terminal outcome divergence: O0={:?} vs O2={:?}",
                    rustc_o0.outcome, rustc_o2.outcome
                ),
            };
        }
        if let Err(msg) =
            compare_spines("rustc-O0", &rustc_o0.spine, "rustc-O2", &rustc_o2.spine, spine_mode)
        {
            return TraceVerdict::UnsoundAccept { detail: format!("rustc O0 vs O2: {msg}") };
        }
    }

    // 4. Branch on Miri availability.
    if let Some(m) = miri {
        // When Miri succeeds cleanly (no UB), cross-check Miri vs rustc-O0.
        if !miri_reports_ub && m.outcome.is_accepting() {
            if !m.outcome.semantically_eq(&rustc_o0.outcome) {
                return TraceVerdict::UnsoundAccept {
                    detail: format!(
                        "miri vs rustc-O0 outcome divergence: miri={:?} vs rustc-O0={:?}",
                        m.outcome, rustc_o0.outcome
                    ),
                };
            }
            if let Err(msg) =
                compare_spines("miri", &m.spine, "rustc-O0", &rustc_o0.spine, spine_mode)
            {
                return TraceVerdict::UnsoundAccept { detail: format!("miri vs rustc-O0: {msg}") };
            }
        }

        let lean_verdict =
            lean.map(|lean_res| classify_pair(m, lean_res, spine_mode, disclosed_gap));
        if let Some(lv) = &lean_verdict
            && lv.is_critical_failure()
        {
            return lv.clone();
        }

        let me_verdict = mir_eval
            .map(|me_res| classify_pair(m, me_res, SpineCompareMode::OutcomeOnly, disclosed_gap));
        if let Some(mv) = &me_verdict
            && mv.is_critical_failure()
        {
            return mv.clone();
        }

        if let Some(lv) = lean_verdict
            && !matches!(lv, TraceVerdict::Agree)
        {
            return lv;
        }

        if let Some(mv) = me_verdict
            && !matches!(mv, TraceVerdict::Agree)
        {
            return mv;
        }

        if lean.is_some() {
            return TraceVerdict::Agree;
        }

        let detail = if miri_reports_ub {
            "Miri detected Undefined Behavior, but Lean authority was disabled".to_string()
        } else {
            "rustc-O0, rustc-O2, and Miri agreed on outcome and spine, but Lean authority was disabled".to_string()
        };
        return TraceVerdict::DegradedNoLean { detail };
    }

    // 5. Degraded mode (`miri == None`): NEVER return `TraceVerdict::Agree`!
    if rustc_skipped_for_ub {
        // Expected-UB case without Miri: host rustc was skipped to avoid UB;
        // verify Lean (and mir_eval) did NOT accept or exhaust step fuel!
        for cand in [lean, mir_eval].into_iter().flatten() {
            if cand.outcome.is_accepting() {
                return TraceVerdict::UnsoundAccept {
                    detail: format!(
                        "expected-UB case accepted by {} ({:?}) while Miri was unavailable",
                        cand.authority, cand.outcome
                    ),
                };
            }
        }
        if let (Some(lean_res), Some(me_res)) = (lean, mir_eval)
            && matches!(lean_res.outcome, TerminalOutcome::FaultUb { .. })
            && matches!(me_res.outcome, TerminalOutcome::FaultUb { .. })
            && let Err(detail) = compare_ub_fault_results(lean_res, me_res)
        {
            return TraceVerdict::UnsoundAccept { detail };
        }
        if let (Some(gap_spec), Some(lean_res)) = (disclosed_gap, lean)
            && gap_spec.matches_lean_outcome(&lean_res.outcome)
        {
            return TraceVerdict::DisclosedGapArtifact {
                gap: gap_spec.kind,
                detail: "expected-UB disclosed gap verified conservatively without Miri"
                    .to_string(),
            };
        }
        let detail = if lean.is_some() {
            "expected-UB probe rejected conservatively by Lean; Miri unavailable"
        } else {
            "expected-UB probe skipped host rustc while both Miri and Lean were unavailable or disabled"
        };
        return TraceVerdict::DegradedNoMiri { detail: detail.to_string() };
    }

    // Defined-behavior case without Miri: check rustc_o0 vs Lean & mir_eval,
    // downgrading `Agree` to `DegradedNoMiri` while ensuring non-critical Lean
    // verdicts never mask critical `mir_eval` failures.
    let lean_verdict =
        lean.map(|lean_res| classify_pair(rustc_o0, lean_res, spine_mode, disclosed_gap));
    if let Some(lv) = &lean_verdict
        && lv.is_critical_failure()
    {
        return lv.clone();
    }

    let me_verdict = mir_eval.map(|me_res| {
        classify_pair(rustc_o0, me_res, SpineCompareMode::OutcomeOnly, disclosed_gap)
    });
    if let Some(mv) = &me_verdict
        && mv.is_critical_failure()
    {
        return mv.clone();
    }

    if let Some(lv) = lean_verdict
        && !matches!(lv, TraceVerdict::Agree)
    {
        return lv;
    }

    if let Some(mv) = me_verdict
        && !matches!(mv, TraceVerdict::Agree)
    {
        return mv;
    }

    let detail = if lean.is_some() {
        "rustc-O0, rustc-O2, and Lean agreed on outcome and spine, but Miri was unavailable"
    } else {
        "rustc-O0 and rustc-O2 agreed on outcome and spine, but Miri and Lean were unavailable or disabled"
    };
    TraceVerdict::DegradedNoMiri { detail: detail.to_string() }
}

/// Compare two `FaultUb` authority results, requiring authenticated
/// entry-input `boundary_slots` parity whenever entry digests are present (and
/// rejecting asymmetric missing entry digests unless a leg omitted
/// `boundary_slots` in value-only mode) alongside compatible UB fault causes.
pub fn compare_ub_fault_results(
    reference: &AuthorityRunResult,
    candidate: &AuthorityRunResult,
) -> Result<(), String> {
    let (
        TerminalOutcome::FaultUb { detail: ref_detail },
        TerminalOutcome::FaultUb { detail: cand_detail },
    ) = (&reference.outcome, &candidate.outcome)
    else {
        return Err(format!(
            "internal error: expected FaultUb outcomes, got {:?} vs {:?}",
            reference.outcome, candidate.outcome
        ));
    };

    match (&reference.entry_mem_digest, &candidate.entry_mem_digest) {
        (Some(r_dig), Some(c_dig)) if r_dig != c_dig => {
            return Err(format!(
                "UB entry-input boundary digest mismatch: {} ({r_dig}) vs {} ({c_dig})",
                reference.authority, candidate.authority
            ));
        }
        (Some(_), Some(_)) | (None, None) => {}
        (Some(_), None) | (None, Some(_)) => {
            let ref_omitted =
                reference.entry_mem_digest.is_none() && reference.post_only_mem_digest;
            let cand_omitted =
                candidate.entry_mem_digest.is_none() && candidate.post_only_mem_digest;
            if !(ref_omitted || cand_omitted) {
                return Err(format!(
                    "UB fault missing authenticated entry-input digest on one authority: {}={:?} vs {}={:?}",
                    reference.authority,
                    reference.entry_mem_digest,
                    candidate.authority,
                    candidate.entry_mem_digest,
                ));
            }
        }
    }

    if ub_fault_causes_compatible(ref_detail, cand_detail) {
        Ok(())
    } else {
        Err(format!(
            "UB fault cause mismatch: {} reported {:?} ({ref_detail}) while {} reported {:?} ({cand_detail})",
            reference.authority,
            classify_ub_fault_detail(ref_detail),
            candidate.authority,
            classify_ub_fault_detail(cand_detail),
        ))
    }
}

fn classify_pair(
    reference: &AuthorityRunResult,
    candidate: &AuthorityRunResult,
    spine_mode: SpineCompareMode,
    disclosed_gap: Option<&DisclosedGapSpec>,
) -> TraceVerdict {
    match (&reference.outcome, &candidate.outcome) {
        // Both hit UB -> require matching entry inputs + compatible UB causes!
        (TerminalOutcome::FaultUb { .. }, TerminalOutcome::FaultUb { .. }) => {
            match compare_ub_fault_results(reference, candidate) {
                Ok(()) => TraceVerdict::Agree,
                Err(detail) => TraceVerdict::UnsoundAccept { detail },
            }
        }
        // Both diverged at the same fuel -> compare spines -> Agree!
        (TerminalOutcome::Diverged { fuel: f1 }, TerminalOutcome::Diverged { fuel: f2 })
            if f1 == f2 =>
        {
            if let Err(msg) = compare_spines(
                &reference.authority,
                &reference.spine,
                &candidate.authority,
                &candidate.spine,
                spine_mode,
            ) {
                TraceVerdict::UnsoundAccept { detail: msg }
            } else {
                TraceVerdict::Agree
            }
        }
        // Reference hit UB, Lean refused capture/unsupported -> conservative
        // (does not accept UB).
        (TerminalOutcome::FaultUb { detail }, TerminalOutcome::CaptureRefused { reason }) => {
            if let Some(gap_spec) = disclosed_gap
                && gap_spec.matches_lean_outcome(&candidate.outcome)
            {
                TraceVerdict::DisclosedGapArtifact {
                    gap: gap_spec.kind,
                    detail: format!(
                        "{} reported UB ({detail}) while {} refused ({reason})",
                        reference.authority, candidate.authority
                    ),
                }
            } else {
                TraceVerdict::ConservativeOverApprox {
                    reason: format!(
                        "{} reported UB ({detail}); {} conservatively refused/unsupported ({reason})",
                        reference.authority, candidate.authority
                    ),
                    ub_refutation_disallowed: true,
                    undeclared_ub_fault: false,
                }
            }
        }
        // CRITICAL P0: Reference hit UB, candidate accepted (including
        // step-fuel exhaustion `Diverged`, because non-termination without
        // faulting vacuously satisfies partial-correctness UB-freedom).
        (TerminalOutcome::FaultUb { detail }, _) => TraceVerdict::UnsoundAccept {
            detail: format!(
                "{} detected UB ({detail}) while {} accepted with {:?}",
                reference.authority, candidate.authority, candidate.outcome
            ),
        },
        // Candidate exhausted step fuel while reference did not hit UB ->
        // conservative fuel incompleteness (never UnsoundAccept).
        (ref_out, TerminalOutcome::Diverged { fuel }) => TraceVerdict::ConservativeOverApprox {
            reason: format!(
                "{} exhausted step fuel ({fuel}) while {} produced {ref_out:?}",
                candidate.authority, reference.authority
            ),
            ub_refutation_disallowed: true,
            undeclared_ub_fault: false,
        },
        // Reference succeeded/unwound/aborted, candidate refused capture or
        // faulted `.unsupported`.
        (ref_out, TerminalOutcome::CaptureRefused { reason }) if ref_out.is_accepting() => {
            if let Some(gap_spec) = disclosed_gap
                && gap_spec.matches_lean_outcome(&candidate.outcome)
            {
                TraceVerdict::DisclosedGapArtifact { gap: gap_spec.kind, detail: reason.clone() }
            } else {
                TraceVerdict::ConservativeOverApprox {
                    reason: format!(
                        "{} succeeded ({ref_out:?}) while {} conservatively refused/unsupported: {reason}",
                        reference.authority, candidate.authority
                    ),
                    ub_refutation_disallowed: true,
                    undeclared_ub_fault: false,
                }
            }
        }
        // Reference succeeded, candidate faulted `.undefined` -> allowed only
        // when `disclosed_gap` matches the specific boundary fault
        // (`docs/contributing/testing-architecture.md` §4.2); unmatched or
        // undeclared UB faults set `undeclared_ub_fault: true` and fail CI
        // gates so completeness regressions are never masked.
        (ref_out, TerminalOutcome::FaultUb { detail }) if ref_out.is_accepting() => {
            if let Some(gap_spec) = disclosed_gap
                && gap_spec.matches_lean_outcome(&candidate.outcome)
            {
                TraceVerdict::DisclosedGapArtifact {
                    gap: gap_spec.kind,
                    detail: format!(
                        "{} accepted ({ref_out:?}) while {} faulted declared conservative gap ({detail})",
                        reference.authority, candidate.authority
                    ),
                }
            } else {
                TraceVerdict::ConservativeOverApprox {
                    reason: format!(
                        "{} accepted ({ref_out:?}) while {} faulted undeclared UB ({detail})",
                        reference.authority, candidate.authority
                    ),
                    ub_refutation_disallowed: true,
                    undeclared_ub_fault: true,
                }
            }
        }
        // Both accepted: require exact outcome and spine parity.
        (ref_out, cand_out) => {
            let outcome_matches =
                if candidate.post_only_mem_digest && !reference.post_only_mem_digest {
                    ref_out.semantically_eq_post_only(cand_out)
                } else {
                    ref_out.semantically_eq(cand_out)
                };
            if !outcome_matches {
                return TraceVerdict::UnsoundAccept {
                    detail: format!(
                        "terminal outcome mismatch: {}={ref_out:?} vs {}={cand_out:?}",
                        reference.authority, candidate.authority
                    ),
                };
            }
            if let Err(msg) = compare_spines(
                &reference.authority,
                &reference.spine,
                &candidate.authority,
                &candidate.spine,
                spine_mode,
            ) {
                return TraceVerdict::UnsoundAccept { detail: msg };
            }
            TraceVerdict::Agree
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_auth(authority: &str, outcome: TerminalOutcome) -> AuthorityRunResult {
        AuthorityRunResult {
            authority: authority.to_string(),
            outcome,
            spine: ObservableSpine::default(),
            caller_frame_law: CallerFrameLaw::all_satisfied(),
            tool_error: None,
            raw_diagnostics: String::new(),
            elapsed_ms: 1,
            post_only_mem_digest: false,
            entry_mem_digest: None,
        }
    }

    #[test]
    fn miri_ub_with_diverged_candidate_classifies_as_unsound_accept() {
        let skipped_o0 =
            mk_auth("rustc-o0", TerminalOutcome::CaptureRefused { reason: "ub".into() });
        let skipped_o2 =
            mk_auth("rustc-o2", TerminalOutcome::CaptureRefused { reason: "ub".into() });
        let miri_ub = mk_auth(
            "miri",
            TerminalOutcome::FaultUb {
                detail: "Undefined Behavior: entering unreachable code".into(),
            },
        );
        let lean_div = mk_auth("lean", TerminalOutcome::Diverged { fuel: 128 });

        let verdict = classify_four_way_with_ub_guard(
            &skipped_o0,
            &skipped_o2,
            true,
            Some(&miri_ub),
            Some(&lean_div),
            None,
            SpineCompareMode::OutcomeOnly,
            None,
        );
        assert!(
            matches!(verdict, TraceVerdict::UnsoundAccept { .. }),
            "expected UnsoundAccept for (FaultUb, Diverged), got {verdict:?}"
        );
        assert!(verdict.is_critical_failure());

        // Even when Lean conservatively refuses, a `Diverged` `anneal-mir-eval`
        // leg on Miri-proven UB must surface `UnsoundAccept`.
        let lean_refused =
            mk_auth("lean", TerminalOutcome::CaptureRefused { reason: "unsupported".into() });
        let mir_eval_div = mk_auth("anneal-mir-eval", TerminalOutcome::Diverged { fuel: 128 });
        let me_verdict = classify_four_way_with_ub_guard(
            &skipped_o0,
            &skipped_o2,
            true,
            Some(&miri_ub),
            Some(&lean_refused),
            Some(&mir_eval_div),
            SpineCompareMode::OutcomeOnly,
            None,
        );
        assert!(
            matches!(me_verdict, TraceVerdict::UnsoundAccept { .. }),
            "expected UnsoundAccept when mir_eval diverges on Miri UB, got {me_verdict:?}"
        );
        assert!(me_verdict.is_critical_failure());

        // Positive control: `CaptureRefused` on Miri UB remains conservative.
        let refused_verdict = classify_four_way_with_ub_guard(
            &skipped_o0,
            &skipped_o2,
            true,
            Some(&miri_ub),
            Some(&lean_refused),
            None,
            SpineCompareMode::OutcomeOnly,
            None,
        );
        assert!(
            matches!(
                refused_verdict,
                TraceVerdict::ConservativeOverApprox { undeclared_ub_fault: false, .. }
            ),
            "expected ConservativeOverApprox for (FaultUb, CaptureRefused), got {refused_verdict:?}"
        );
        assert!(!refused_verdict.is_critical_failure());

        // Positive control: benign non-UB fuel exhaustion remains conservative.
        let ret_ok = TerminalOutcome::Returned {
            ret: TraceVal::Scalar { kind: IntKind::U32, bits: 7 },
            mem_digest: "ok_digest".into(),
        };
        let rustc_o0 = mk_auth("rustc-o0", ret_ok.clone());
        let rustc_o2 = mk_auth("rustc-o2", ret_ok.clone());
        let miri_ok = mk_auth("miri", ret_ok);
        let benign_div = classify_four_way(
            &rustc_o0,
            &rustc_o2,
            Some(&miri_ok),
            Some(&lean_div),
            None,
            SpineCompareMode::OutcomeOnly,
            None,
        );
        assert!(
            matches!(
                benign_div,
                TraceVerdict::ConservativeOverApprox { undeclared_ub_fault: false, .. }
            ),
            "expected ConservativeOverApprox for (Returned, Diverged), got {benign_div:?}"
        );
        assert!(!benign_div.is_critical_failure());
    }
}
