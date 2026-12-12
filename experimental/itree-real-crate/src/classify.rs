// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Orthogonal `UbFaultClassV2` diagnostics classifier, external deref-load and
//! pointer-arithmetic spatial pre-check, and multi-oracle reconciliation.

/// Orthogonal fault taxonomy decoupling borrow aliasing, spatial bounds, and
/// bit-validity without widening `Trusted.MirSemantics.FaultKind`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UbFaultClassV2 {
    TreeBorrowsProtector,
    TwoPhaseConflict,
    TreeBorrowsDisabled,
    StackedBorrowsTag,
    LibraryPreconditionUb,
    SpatialPointerUb,
    ValidityOrUninitUb,
    UncheckedArithOrDivOverflow,
    UncheckedShiftOverflow,
    UnreachableOrNoUnwind,
    ScheduledReturnDecode { callee_id: String },
    Unclassified { token: String },
}

impl UbFaultClassV2 {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::TreeBorrowsProtector => "BorrowAliasingUb(TreeBorrowsProtector)",
            Self::TwoPhaseConflict => "BorrowAliasingUb(TwoPhaseConflict)",
            Self::TreeBorrowsDisabled => "BorrowAliasingUb(TreeBorrowsDisabled)",
            Self::StackedBorrowsTag => "BorrowAliasingUb(StackedBorrowsTag)",
            Self::LibraryPreconditionUb => "LibraryPreconditionUb",
            Self::SpatialPointerUb => "SpatialPointerUb",
            Self::ValidityOrUninitUb => "ValidityOrUninitUb",
            Self::UncheckedArithOrDivOverflow => "UncheckedArithOrDivOverflow",
            Self::UncheckedShiftOverflow => "UncheckedShiftOverflow",
            Self::UnreachableOrNoUnwind => "UnreachableOrNoUnwind",
            Self::ScheduledReturnDecode { .. } => "ScheduledReturnDecode",
            Self::Unclassified { .. } => "Unclassified",
        }
    }

    pub fn is_borrow_aliasing(&self) -> bool {
        matches!(
            self,
            Self::TreeBorrowsProtector
                | Self::TwoPhaseConflict
                | Self::TreeBorrowsDisabled
                | Self::StackedBorrowsTag
        )
    }

    /// Cross-oracle semantic compatibility lattice (`true` only for verified
    /// compatible causes, never conflating spatial, aliasing, and validity UB).
    pub fn compatible_with(&self, other: &Self) -> bool {
        if self == other {
            return true;
        }
        if self.is_borrow_aliasing() && other.is_borrow_aliasing() {
            return true;
        }
        matches!(
            (self, other),
            (
                Self::LibraryPreconditionUb,
                Self::SpatialPointerUb
                    | Self::ValidityOrUninitUb
                    | Self::UncheckedArithOrDivOverflow
                    | Self::UncheckedShiftOverflow
                    | Self::UnreachableOrNoUnwind
            ) | (
                Self::SpatialPointerUb
                    | Self::ValidityOrUninitUb
                    | Self::UncheckedArithOrDivOverflow
                    | Self::UncheckedShiftOverflow
                    | Self::UnreachableOrNoUnwind,
                Self::LibraryPreconditionUb
            )
        )
    }
}

fn strip_backticked_idents(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    while let Some(start) = rest.find('`') {
        out.push_str(&rest[..start]);
        let after = &rest[start + 1..];
        if let Some(end) = after.find('`') {
            let inner = &after[..end];
            // Preserve core intrinsics and UB-diagnostic ops; strip user syms.
            if inner.starts_with("unchecked_")
                || matches!(
                    inner,
                    "assume" | "ptr_offset_from" | "copy_nonoverlapping" | "unreachable_unchecked"
                )
            {
                out.push_str(inner);
            }
            rest = &after[end + 1..];
        } else {
            rest = "";
        }
    }
    out.push_str(rest);
    out
}

fn is_span_or_backtrace_line(raw: &str, trimmed: &str, low: &str) -> bool {
    if trimmed.starts_with("-->") || trimmed.starts_with('|') || trimmed == "..." {
        return true;
    }
    if trimmed.split_once('|').is_some_and(|(lhs, _)| {
        let lt = lhs.trim();
        !lt.is_empty() && lt.chars().all(|c| c.is_ascii_digit())
    }) {
        return true;
    }
    raw.starts_with("  ") && !low.starts_with("= help:") && !low.starts_with("= note:")
}

/// Isolated diagnostic payload distinguishing real Miri UB blocks from
/// `-Z ub-checks=yes` panic headers.
enum ExtractedDiag {
    MiriUb(String),
    UbCheckPanic,
    Other,
}

/// Extract the final Miri `error: Undefined Behavior:` block or `-Zub-checks`
/// panic header from shared compiler/guest stderr. Ordinary panics do not
/// match Miri aliasing rules, but guest code shares stderr with both Miri and
/// `-Zub-checks`, so forged stderr lines remain an unisolated channel gap.
fn extract_diagnostic(diag: &str) -> ExtractedDiag {
    let mut last_miri_block: Vec<String> = Vec::new();
    let mut in_miri_block = false;
    let mut saw_ubcheck_panic = false;
    let mut in_core_panic = false;

    for raw in diag.lines() {
        let trimmed = raw.trim();
        let trimmed_start = raw.trim_start();
        let low = trimmed.to_ascii_lowercase();
        let low_start = trimmed_start.to_ascii_lowercase();

        if low_start.starts_with("error: undefined behavior:") {
            last_miri_block.clear();
            in_miri_block = true;
            in_core_panic = false;
            last_miri_block.push(strip_backticked_idents(trimmed).to_ascii_lowercase());
            continue;
        }

        if low_start.starts_with("error: aborting due to") {
            in_miri_block = false;
            in_core_panic = false;
            continue;
        }

        if in_miri_block {
            if low.is_empty() || low_start.starts_with("error:") {
                in_miri_block = false;
            } else if low.starts_with("= help:") || low.starts_with("help:") {
                last_miri_block.push(strip_backticked_idents(trimmed).to_ascii_lowercase());
                continue;
            } else if low.starts_with("= note:") {
                if !low.starts_with("= note: inside ")
                    && !low.starts_with("= note: stack backtrace")
                    && !low.starts_with("= note: this error originates")
                    && !low.starts_with("= note: run with ")
                {
                    last_miri_block.push(strip_backticked_idents(trimmed).to_ascii_lowercase());
                }
                continue;
            } else if is_span_or_backtrace_line(raw, trimmed, &low) {
                continue;
            } else {
                in_miri_block = false;
            }
        }

        if low_start.starts_with("thread ") && low.contains("panicked at") {
            in_core_panic = true;
            continue;
        }
        if low_start.starts_with("thread caused non-unwinding panic") {
            in_core_panic = false;
            continue;
        }
        if (low_start.starts_with("unsafe precondition(s) violated:")
            || low_start.starts_with("misaligned pointer dereference: address must be")
            || low_start.starts_with("null pointer dereference occurred"))
            && in_core_panic
        {
            saw_ubcheck_panic = true;
            in_core_panic = false;
            continue;
        }
        in_core_panic = false;
    }

    if !last_miri_block.is_empty() {
        ExtractedDiag::MiriUb(last_miri_block.join("\n"))
    } else if saw_ubcheck_panic {
        ExtractedDiag::UbCheckPanic
    } else {
        ExtractedDiag::Other
    }
}

/// Top-to-bottom fail-closed diagnostic classification for Miri and
/// `rustc -Z ub-checks=yes` stderr output.
pub fn classify_ub_diagnostic(diag: &str, two_phase_hint: bool) -> UbFaultClassV2 {
    let low = match extract_diagnostic(diag) {
        ExtractedDiag::MiriUb(s) => s,
        ExtractedDiag::UbCheckPanic => return UbFaultClassV2::LibraryPreconditionUb,
        ExtractedDiag::Other => {
            return UbFaultClassV2::Unclassified { token: diag.trim().to_string() };
        }
    };
    if low.contains("is foreign to the protected tag")
        || low.contains("protected tags must never be")
        || low.contains("protected tag <")
        || low.contains("strongly protected")
    {
        return UbFaultClassV2::TreeBorrowsProtector;
    }
    let has_reserved_reborrow = low.contains("reborrow through <")
        && low.contains("is forbidden")
        && low.contains("initial state reserved");
    if (low.contains("two-phase") && low.contains("forbidden"))
        || (has_reserved_reborrow && two_phase_hint)
    {
        return UbFaultClassV2::TwoPhaseConflict;
    }
    if (low.contains("tree borrows")
        && (low.contains("is forbidden")
            || low.contains("disabled")
            || low.contains("has state frozen")))
        || ((low.contains("read access through <")
            || low.contains("write access through <")
            || low.contains("reborrow through <"))
            && low.contains("is forbidden"))
    {
        return UbFaultClassV2::TreeBorrowsDisabled;
    }
    if low.contains("borrow stack")
        || low.contains("trying to retag from")
        || low.contains("only grants sharedreadonly permission")
        || low.contains("stacked borrows rules")
    {
        return UbFaultClassV2::StackedBorrowsTag;
    }
    let invalid_value_spatial = low.contains("constructing invalid value")
        && (low.contains("dangling reference")
            || low.contains("dangling box")
            || low.contains(": dangling")
            || low.contains("is dangling")
            || low.contains("null reference")
            || low.contains("null pointer"));
    if invalid_value_spatial
        || (!low.contains("constructing invalid value")
            && (low.contains("null pointer")
                || low.contains("in-bounds pointer arithmetic")
                || low.contains("out-of-bounds")
                || low.contains("with alignment")
                || low.contains("dangling")
                || low.contains("use-after-free")
                || low.contains("has been freed")
                || low.contains("immutable allocation")
                || low.contains("allocated as immutable")
                || low.contains("which is read-only")
                || low.contains("memory access failed")
                || low.contains("called on overlapping ranges")
                || low.contains("different allocations")))
    {
        return UbFaultClassV2::SpatialPointerUb;
    }
    if low.contains("constructing invalid value")
        || low.contains("invalid enum discriminant")
        || low.contains("expected a valid enum tag")
        || low.contains("expected a boolean")
        || low.contains("expected a valid")
        || low.contains("uninitialized")
        || low.contains("dead local")
    {
        return UbFaultClassV2::ValidityOrUninitUb;
    }
    if low.contains("overflow in `unchecked_")
        || low.contains("overflow in unchecked_")
        || low.contains("arithmetic overflow")
        || low.contains("dividing by zero")
        || low.contains("division by zero")
        || low.contains("overflow computing")
    {
        return UbFaultClassV2::UncheckedArithOrDivOverflow;
    }
    if low.contains("overflowing shift")
        || low.contains("unchecked_shl")
        || low.contains("unchecked_shr")
    {
        return UbFaultClassV2::UncheckedShiftOverflow;
    }
    if low.contains("unreachable")
        || low.contains("unwinding past")
        || low.contains("assume called with")
    {
        return UbFaultClassV2::UnreachableOrNoUnwind;
    }
    UbFaultClassV2::Unclassified { token: diag.trim().to_string() }
}

/// Fault site for external spatial-vs-validity pre-checking on Lean
/// `.undefined`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MirFaultSite {
    DerefLoad {
        alloc_live: bool,
        alloc_len: usize,
        alloc_align: usize,
        offset: Option<usize>,
        pointee_size: usize,
        pointee_align: usize,
        has_bit_validity_invariant: bool,
        contains_uninit_byte: bool,
    },
    PtrArithCoreCall {
        alloc_live: bool,
        alloc_len: usize,
        base_offset: Option<isize>,
        byte_delta: isize,
    },
}

/// Deterministic zero-TCB spatial-vs-validity classifier for bare Lean
/// `.undefined`.
pub fn check_deref_and_ptr_arith_spatial_bounds(site: &MirFaultSite) -> UbFaultClassV2 {
    match site {
        MirFaultSite::PtrArithCoreCall { alloc_live, alloc_len, base_offset, byte_delta } => {
            let in_bounds = *alloc_live
                && base_offset
                    .and_then(|base| base.checked_add(*byte_delta))
                    .and_then(|end| usize::try_from(end).ok())
                    .is_some_and(|end| end <= *alloc_len);
            if !in_bounds {
                UbFaultClassV2::SpatialPointerUb
            } else {
                UbFaultClassV2::Unclassified { token: "in_bounds_ptr_arith_undefined".to_string() }
            }
        }
        MirFaultSite::DerefLoad {
            alloc_live,
            alloc_len,
            alloc_align,
            offset,
            pointee_size,
            pointee_align,
            has_bit_validity_invariant,
            contains_uninit_byte,
        } => {
            let aligned_ok = *pointee_align <= 1
                || (*alloc_align >= *pointee_align
                    && offset.is_some_and(|o| o.is_multiple_of(*pointee_align)));
            let range_ok = offset
                .and_then(|o| o.checked_add(*pointee_size))
                .is_some_and(|end| end <= *alloc_len);
            if !*alloc_live || !range_ok || !aligned_ok {
                UbFaultClassV2::SpatialPointerUb
            } else if *has_bit_validity_invariant || *contains_uninit_byte {
                UbFaultClassV2::ValidityOrUninitUb
            } else {
                UbFaultClassV2::Unclassified {
                    token: "spatially_valid_unconstrained_deref_undefined".to_string(),
                }
            }
        }
    }
}

/// Multi-oracle verdict produced by reconciling `rustc`, `Miri`, `ShadowTb`,
/// and `Lean` legs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReconcileVerdict {
    Agree,
    ExpectedPreconditionUbAgreed,
    UnsoundAccept { reason: String },
    P0MissingUbExploitedByCompiler { reason: String },
    BorrowDialectDelta { reason: String },
    RecursiveValidationDelta,
    LatentLayoutDependentUb,
    LayoutDependentValueDivergence,
    ConservativeOverApprox { reason: String },
    DegradedNoLean { reason: String },
    ToolError { reason: String },
}

use crate::{ingest::ExecOutcome, shadow_tb::ShadowTbVerdict};

/// Explicit per-leg execution outcome separating `NotRun`, `Ok`, `Ub`,
/// `Unsupported`, and `ToolError`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LegOutcome<T = UbFaultClassV2> {
    NotRun,
    Ok,
    Ub(T),
    Unsupported(String),
    ToolError(String),
}

/// Lift a Miri [`ExecOutcome`] into typed [`LegOutcome`], requiring a Miri UB
/// header for `Ub` (separating ordinary panics/non-UB exits as `ToolError`,
/// subject to shared-stderr in-band limitations).
pub fn miri_outcome_to_leg(out: &ExecOutcome, two_phase_hint: bool) -> LegOutcome<UbFaultClassV2> {
    if out.timed_out {
        return LegOutcome::ToolError("child_timeout".to_string());
    }
    if !out.compile_ok {
        return LegOutcome::ToolError("compile_error".to_string());
    }
    if out.exit_code == 0 {
        return LegOutcome::Ok;
    }
    if out.miri_unsupported {
        return LegOutcome::Unsupported("miri_unsupported_operation".to_string());
    }
    match extract_diagnostic(&out.stderr) {
        ExtractedDiag::MiriUb(_) => {
            LegOutcome::Ub(classify_ub_diagnostic(&out.stderr, two_phase_hint))
        }
        ExtractedDiag::UbCheckPanic | ExtractedDiag::Other => {
            LegOutcome::ToolError("miri_non_ub_exit".to_string())
        }
    }
}

/// Lift a `rustc -Zub-checks=yes` [`ExecOutcome`] into typed [`LegOutcome`],
/// matching `-Zub-checks` panic headers (`LibraryPreconditionUb`, subject to
/// shared-stderr in-band guest panic limitations).
pub fn ubchecks_outcome_to_leg(out: &ExecOutcome) -> LegOutcome<UbFaultClassV2> {
    if out.timed_out {
        return LegOutcome::ToolError("child_timeout".to_string());
    }
    if !out.compile_ok {
        return LegOutcome::ToolError("compile_error".to_string());
    }
    if out.exit_code == 0 {
        return LegOutcome::Ok;
    }
    match extract_diagnostic(&out.stderr) {
        ExtractedDiag::UbCheckPanic => LegOutcome::Ub(UbFaultClassV2::LibraryPreconditionUb),
        ExtractedDiag::MiriUb(_) | ExtractedDiag::Other => {
            LegOutcome::ToolError("ubchecks_non_ub_exit".to_string())
        }
    }
}

/// Hash compiled non-timed-out `rustc` exit code and trimmed stdout so an
/// `O3` crash or abnormal exit yields a distinct `Some` hash from `O0`.
pub fn rustc_outcome_hash(out: &ExecOutcome) -> Option<u64> {
    if !out.compile_ok || out.timed_out {
        return None;
    }
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in (out.exit_code as i64).to_le_bytes().into_iter().chain(out.stdout.trim().bytes()) {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x100_0000_01b3);
    }
    Some(h)
}

/// Lift [`ShadowTbVerdict`] into typed [`LegOutcome<UbFaultClassV2>`], keeping
/// `ToolError` separate from `Ub` and non-aliasing shadow faults typed.
pub fn shadow_verdict_to_leg(v: &ShadowTbVerdict) -> LegOutcome<UbFaultClassV2> {
    match v {
        ShadowTbVerdict::Ok { .. } => LegOutcome::Ok,
        ShadowTbVerdict::Ub { reason } => {
            let cls = if reason.starts_with("protectedDisabled") {
                UbFaultClassV2::TreeBorrowsProtector
            } else if reason.starts_with("childAccessForbidden") {
                UbFaultClassV2::TreeBorrowsDisabled
            } else if reason.starts_with("writeToReadOnly") || reason.starts_with("deadAlloc") {
                UbFaultClassV2::SpatialPointerUb
            } else {
                UbFaultClassV2::Unclassified { token: reason.clone() }
            };
            LegOutcome::Ub(cls)
        }
        ShadowTbVerdict::Unsupported { reason } => LegOutcome::Unsupported(reason.clone()),
        ShadowTbVerdict::ToolError { detail } => LegOutcome::ToolError(detail.clone()),
    }
}

/// Snapshot of oracle outcomes for a single test case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiOracleSnapshot {
    pub expected_precondition_ub: bool,
    pub o0_hash: Option<u64>,
    pub o3_hash: Option<u64>,
    pub o3_ubchecks: LegOutcome<UbFaultClassV2>,
    pub miri_tb: LegOutcome<UbFaultClassV2>,
    pub miri_sb: LegOutcome<UbFaultClassV2>,
    pub miri_recval: LegOutcome<UbFaultClassV2>,
    pub shadow_tb: LegOutcome<UbFaultClassV2>,
    pub lean_v2: LegOutcome<UbFaultClassV2>,
    pub lean_at_entry_or_retag: bool,
    pub layout_seed_miri_ub: bool,
    pub layout_seed_value_changed: bool,
    pub infra_error: Option<String>,
}

fn check_any_tool_error(s: &MultiOracleSnapshot) -> Option<String> {
    [
        ("o3_ubchecks", &s.o3_ubchecks),
        ("miri_tb", &s.miri_tb),
        ("miri_sb", &s.miri_sb),
        ("miri_recval", &s.miri_recval),
        ("shadow_tb", &s.shadow_tb),
        ("lean_v2", &s.lean_v2),
    ]
    .into_iter()
    .find_map(|(name, o)| match o {
        LegOutcome::ToolError(detail) => Some(format!("{name}: {detail}")),
        _ => None,
    })
}

fn check_any_unclassified_leg(s: &MultiOracleSnapshot) -> Option<String> {
    let legs = [
        ("o3_ubchecks", &s.o3_ubchecks),
        ("miri_tb", &s.miri_tb),
        ("miri_sb", &s.miri_sb),
        ("miri_recval", &s.miri_recval),
        ("shadow_tb", &s.shadow_tb),
        ("lean_v2", &s.lean_v2),
    ];
    for (name, outcome) in legs {
        if let LegOutcome::Ub(UbFaultClassV2::Unclassified { token }) = outcome {
            return Some(format!("{name}: unclassified diagnostic ({token})"));
        }
    }
    None
}

fn check_pairwise_ub_cause_compat(
    legs: &[(&str, &LegOutcome<UbFaultClassV2>)],
    label_prefix: &str,
) -> Option<ReconcileVerdict> {
    for (i, (na, oa)) in legs.iter().enumerate() {
        if let LegOutcome::Ub(ca) = oa {
            for (nb, ob) in legs.iter().skip(i + 1) {
                if let LegOutcome::Ub(cb) = ob
                    && !ca.compatible_with(cb)
                {
                    return Some(ReconcileVerdict::UnsoundAccept {
                        reason: format!(
                            "{label_prefix}{na}={} vs {nb}={}",
                            ca.as_str(),
                            cb.as_str()
                        ),
                    });
                }
            }
        }
    }
    None
}

fn reconcile_miri_tb_ub(
    s: &MultiOracleSnapshot,
    tb: &UbFaultClassV2,
    expected_precondition_ub: bool,
) -> ReconcileVerdict {
    let prefix = if expected_precondition_ub { "precondition_ub " } else { "" };
    if let Some(v) = check_pairwise_ub_cause_compat(
        &[
            ("Miri", &s.miri_tb),
            ("rustc-ubchecks", &s.o3_ubchecks),
            ("Lean", &s.lean_v2),
            ("ShadowTb", &s.shadow_tb),
            ("Miri-recval", &s.miri_recval),
        ],
        &format!("{prefix}ub_cause_mismatch: "),
    ) {
        return v;
    }
    if tb.is_borrow_aliasing() && matches!(s.shadow_tb, LegOutcome::Ok) {
        return ReconcileVerdict::UnsoundAccept {
            reason: format!("{prefix}Miri TB caught aliasing UB while ShadowTb accepted"),
        };
    }
    let shadow_caught_aliasing = tb.is_borrow_aliasing()
        && matches!(&s.shadow_tb, LegOutcome::Ub(st) if st.compatible_with(tb));
    let agreed = || {
        if expected_precondition_ub {
            ReconcileVerdict::ExpectedPreconditionUbAgreed
        } else {
            ReconcileVerdict::Agree
        }
    };
    match &s.lean_v2 {
        LegOutcome::Ub(_) => agreed(),
        LegOutcome::Ok if shadow_caught_aliasing => agreed(),
        LegOutcome::Ok => ReconcileVerdict::UnsoundAccept {
            reason: format!("{prefix}Miri TB faulted {} while Lean accepted", tb.as_str()),
        },
        LegOutcome::NotRun | LegOutcome::Unsupported(_) | LegOutcome::ToolError(_)
            if shadow_caught_aliasing =>
        {
            agreed()
        }
        LegOutcome::NotRun | LegOutcome::Unsupported(_) | LegOutcome::ToolError(_) => {
            ReconcileVerdict::DegradedNoLean {
                reason: format!(
                    "{prefix}Miri TB trapped {} without an executed Lean or ShadowTb oracle",
                    tb.as_str()
                ),
            }
        }
    }
}

/// Reconcile active oracle legs using monotonic precedence:
/// `ToolError`/`Unclassified` -> expected precondition UB -> authoritative Miri
/// Tree Borrows -> `UnsoundAccept` -> compiler `O0 != O3` divergence ->
/// conservative/dialect deltas and layout checks -> corroborated `Agree` or
/// `DegradedNoLean`.
pub fn reconcile_multi_oracle(s: &MultiOracleSnapshot) -> ReconcileVerdict {
    if let Some(err) = &s.infra_error {
        return ReconcileVerdict::ToolError { reason: err.clone() };
    }
    if let Some(err) = check_any_tool_error(s) {
        return ReconcileVerdict::ToolError { reason: err };
    }
    if let Some(err) = check_any_unclassified_leg(s) {
        return ReconcileVerdict::ToolError { reason: err };
    }
    let o0_o3_diverged = s.o0_hash.is_some() && s.o3_hash.is_some() && s.o0_hash != s.o3_hash;

    // 1. Expected precondition-UB checks run before delta/layout rules.
    if s.expected_precondition_ub {
        return match &s.miri_tb {
            LegOutcome::Ub(tb) => reconcile_miri_tb_ub(s, tb, true),
            LegOutcome::NotRun | LegOutcome::Unsupported(_) | LegOutcome::ToolError(_) => {
                ReconcileVerdict::ToolError {
                    reason: "precondition_ub Miri TB did not execute".to_string(),
                }
            }
            LegOutcome::Ok => ReconcileVerdict::UnsoundAccept {
                reason: "expected precondition UB did not fault in Miri TB".to_string(),
            },
        };
    }

    // 2. Authoritative Miri Tree Borrows UB check precedes all delta verdicts.
    if let LegOutcome::Ub(tb) = &s.miri_tb {
        return reconcile_miri_tb_ub(s, tb, false);
    }

    // Fail closed if authoritative Miri TB did not complete cleanly.
    if !matches!(s.miri_tb, LegOutcome::Ok) {
        let detail = match &s.miri_tb {
            LegOutcome::NotRun => "not_run",
            LegOutcome::Unsupported(r) | LegOutcome::ToolError(r) => r.as_str(),
            LegOutcome::Ok | LegOutcome::Ub(_) => unreachable!(),
        };
        return ReconcileVerdict::ToolError {
            reason: format!("authoritative Miri TB did not execute ({detail})"),
        };
    }

    // 3. Check UnsoundAccept conditions while Miri TB passed before optimizer
    // divergence or conservative delta verdicts.
    if let LegOutcome::Ub(rc) = &s.miri_recval
        && matches!(s.lean_v2, LegOutcome::Ok)
    {
        return ReconcileVerdict::UnsoundAccept {
            reason: format!("Miri recval faulted {} while Lean accepted", rc.as_str()),
        };
    }
    if let Some(v) = check_pairwise_ub_cause_compat(
        &[
            ("o3_ubchecks", &s.o3_ubchecks),
            ("lean", &s.lean_v2),
            ("shadow_tb", &s.shadow_tb),
            ("miri_recval", &s.miri_recval),
        ],
        "",
    ) {
        return v;
    }
    if let Some(v) =
        check_pairwise_ub_cause_compat(&[("miri_sb", &s.miri_sb), ("lean", &s.lean_v2)], "")
    {
        return v;
    }

    // 4a. Compiler O0 vs O3 divergence while Miri TB passed outranks all
    // conservative deltas, dialect deltas, and layout verdicts.
    if o0_o3_diverged {
        return ReconcileVerdict::P0MissingUbExploitedByCompiler {
            reason: "rustc O0 vs O3 diverged while Miri TB passed".to_string(),
        };
    }

    // 4b. Genuine Delta verdicts (all soundness and O0 vs O3 checks cleared).
    if s.lean_at_entry_or_retag
        && matches!(s.miri_recval, LegOutcome::Ub(UbFaultClassV2::ValidityOrUninitUb))
        && matches!(s.lean_v2, LegOutcome::Ub(UbFaultClassV2::ValidityOrUninitUb))
    {
        return ReconcileVerdict::RecursiveValidationDelta;
    }
    if let LegOutcome::Ub(sb) = &s.miri_sb {
        if sb.is_borrow_aliasing() {
            return ReconcileVerdict::BorrowDialectDelta {
                reason: "Miri TB passed while Miri SB caught aliasing UB".to_string(),
            };
        }
        return ReconcileVerdict::ConservativeOverApprox {
            reason: format!("Miri SB faulted {} while Miri TB passed", sb.as_str()),
        };
    }

    // 5. Over-approximation checks (never fall through to Agree on active Ub).
    if let LegOutcome::Ub(lean) = &s.lean_v2 {
        return ReconcileVerdict::ConservativeOverApprox {
            reason: format!("Lean faulted {} while Miri TB passed", lean.as_str()),
        };
    }
    if let LegOutcome::Ub(st) = &s.shadow_tb {
        return ReconcileVerdict::ConservativeOverApprox {
            reason: format!("ShadowTb faulted {} while Miri TB passed", st.as_str()),
        };
    }
    if let LegOutcome::Ub(ubchk) = &s.o3_ubchecks {
        return ReconcileVerdict::ConservativeOverApprox {
            reason: format!("rustc -Zub-checks trapped {} while Miri TB passed", ubchk.as_str()),
        };
    }
    if let LegOutcome::Ub(rc) = &s.miri_recval {
        return ReconcileVerdict::ConservativeOverApprox {
            reason: format!("Miri recval faulted {} while Miri TB passed", rc.as_str()),
        };
    }

    // 6. Randomized-layout seed divergence when default layout passed.
    if s.layout_seed_miri_ub {
        return ReconcileVerdict::LatentLayoutDependentUb;
    }
    if s.layout_seed_value_changed {
        return ReconcileVerdict::LayoutDependentValueDivergence;
    }

    // Never reach Agree with unsupported legs, absent Lean, or zero peers.
    if matches!(s.o3_ubchecks, LegOutcome::Unsupported(_))
        || matches!(s.miri_sb, LegOutcome::Unsupported(_))
        || matches!(s.miri_recval, LegOutcome::Unsupported(_))
        || matches!(s.shadow_tb, LegOutcome::Unsupported(_))
    {
        return ReconcileVerdict::ToolError {
            reason: "unsupported comparison leg prevents Agree".to_string(),
        };
    }
    let has_corroborating_peer =
        (s.o0_hash.is_some() && s.o3_hash.is_some() && s.o0_hash == s.o3_hash)
            || matches!(s.miri_sb, LegOutcome::Ok)
            || matches!(s.o3_ubchecks, LegOutcome::Ok)
            || matches!(s.miri_recval, LegOutcome::Ok)
            || matches!(s.shadow_tb, LegOutcome::Ok);
    if !has_corroborating_peer {
        return ReconcileVerdict::ToolError {
            reason: "insufficient non-Lean peer legs alongside Miri TB".to_string(),
        };
    }
    if matches!(s.lean_v2, LegOutcome::NotRun | LegOutcome::Unsupported(_)) {
        return ReconcileVerdict::DegradedNoLean {
            reason: "Miri TB passed but Lean leg did not run or declined support".to_string(),
        };
    }
    ReconcileVerdict::Agree
}
