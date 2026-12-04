// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Canonical Undefined Behavior fault classification for Anneal's
//! differential test suites (re-exported by `tests/itree_diff` and available
//! to other test crates under `tests/`).
//!
//! Lives outside `trusted/` so trusted proof code does not depend on
//! human-readable UB diagnostic strings, while test authorities share one
//! canonical classifier and compatibility relation.

use std::{fmt, str::FromStr};

use serde::{Deserialize, Serialize};

/// Normalized Undefined Behavior cause category used to verify that two
/// authorities reporting `FaultUb` faulted for compatible semantic reasons
/// (preventing an earlier unrelated UB in Miri from silently matching a later
/// UB in Lean or `anneal-mir-eval`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UbFaultClass {
    /// Invalid scheduled boundary return payload (`ReturnBytes` bit pattern or
    /// byte length rejected before resuming caller).
    ScheduledReturnDecode,
    /// Execution entered `unreachable_unchecked` or
    /// `TerminatorKind.unreachable`, unwound into `UnwindAction.unreachable`
    /// or a `nounwind` frame, or returned from a diverging `!` call.
    UnreachableOrNoUnwind,
    /// Unchecked shift overflow (`unchecked_shl` / `unchecked_shr` /
    /// `.shlUnchecked` / `.shrUnchecked`).
    UncheckedShiftOverflow,
    /// Unchecked integer arithmetic overflow (`unchecked_add`/`sub`/`mul`) or
    /// division/remainder UB (division by zero or `MIN / -1`).
    UncheckedArithOrDivOverflow,
    /// Pointer dereference, alignment, null, out-of-bounds, provenance,
    /// deallocation, or borrow-stack / Tree Borrows violation.
    PointerOrMemoryAccess,
    /// Invalid scalar/enum/bool/char bit pattern, uninitialized read, or dead
    /// local access outside scheduled return decoding.
    InvalidValueOrUninit,
    /// Uncategorized / synthetic UB diagnostic.
    Unclassified,
}

impl UbFaultClass {
    /// All canonical variants in declaration order (the six classified UB
    /// fault classes plus [`UbFaultClass::Unclassified`]).
    pub const ALL: [Self; 7] = [
        Self::ScheduledReturnDecode,
        Self::UnreachableOrNoUnwind,
        Self::UncheckedShiftOverflow,
        Self::UncheckedArithOrDivOverflow,
        Self::PointerOrMemoryAccess,
        Self::InvalidValueOrUninit,
        Self::Unclassified,
    ];

    /// Return the canonical `snake_case` wire identifier matching Serde
    /// serialization and [`FromStr`].
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ScheduledReturnDecode => "scheduled_return_decode",
            Self::UnreachableOrNoUnwind => "unreachable_or_no_unwind",
            Self::UncheckedShiftOverflow => "unchecked_shift_overflow",
            Self::UncheckedArithOrDivOverflow => "unchecked_arith_or_div_overflow",
            Self::PointerOrMemoryAccess => "pointer_or_memory_access",
            Self::InvalidValueOrUninit => "invalid_value_or_uninit",
            Self::Unclassified => "unclassified",
        }
    }

    /// Return `true` for the six classified UB categories and `false` for
    /// [`UbFaultClass::Unclassified`].
    pub const fn is_classified(self) -> bool {
        !matches!(self, Self::Unclassified)
    }
}

impl fmt::Display for UbFaultClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Error returned when parsing a string into [`UbFaultClass`] fails.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseUbFaultClassError {
    input: String,
}

impl ParseUbFaultClassError {
    /// Return the unrecognized input string.
    pub fn input(&self) -> &str {
        &self.input
    }
}

impl fmt::Display for ParseUbFaultClassError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "unknown UbFaultClass `{}`", self.input)
    }
}

impl std::error::Error for ParseUbFaultClassError {}

impl FromStr for UbFaultClass {
    type Err = ParseUbFaultClassError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "scheduled_return_decode" => Ok(Self::ScheduledReturnDecode),
            "unreachable_or_no_unwind" => Ok(Self::UnreachableOrNoUnwind),
            "unchecked_shift_overflow" => Ok(Self::UncheckedShiftOverflow),
            "unchecked_arith_or_div_overflow" => Ok(Self::UncheckedArithOrDivOverflow),
            "pointer_or_memory_access" => Ok(Self::PointerOrMemoryAccess),
            "invalid_value_or_uninit" => Ok(Self::InvalidValueOrUninit),
            "unclassified" => Ok(Self::Unclassified),
            _ => Err(ParseUbFaultClassError { input: s.to_owned() }),
        }
    }
}

fn extract_rust_scheduled_decode_callee(detail: &str) -> Option<&str> {
    if let Some(rest) = detail.strip_prefix("callee `")
        && let Some((callee, reason)) = rest.split_once("` scheduled ReturnBytes invalid: ")
        && !callee.is_empty()
        && !reason.trim().is_empty()
    {
        return Some(callee);
    }
    None
}

/// Return `true` only when `detail` matches the standalone Rust/Miri harness
/// `anneal_rt::ScheduleDecodeFailed` message emitted on zero-exit
/// `ANNEAL_ITREE_TRACE_JSON` `fault_ub` output.
pub fn is_rust_scheduled_return_decode_fault(detail: &str) -> bool {
    extract_rust_scheduled_decode_callee(detail).is_some()
}

fn extract_scheduled_decode_callee(detail: &str) -> Option<&str> {
    if let Some(callee) = extract_rust_scheduled_decode_callee(detail) {
        return Some(callee);
    }
    if let Some(callee) = detail.strip_prefix("invalid scheduled ReturnBytes for ") {
        let trimmed = callee.trim();
        if !trimmed.is_empty() {
            return Some(trimmed);
        }
    }
    None
}

/// Normalize a Miri, Lean `ITreeDriver`, `anneal-mir-eval`, or standalone Rust
/// harness `FaultUb` diagnostic into a canonical [`UbFaultClass`].
pub fn classify_ub_fault_detail(detail: &str) -> UbFaultClass {
    let lower = detail.to_ascii_lowercase();
    if lower.contains("scheduled returnbytes") {
        UbFaultClass::ScheduledReturnDecode
    } else if lower.contains("unreachable")
        || lower.contains("does not allow unwinding")
        || lower.contains("from diverging call")
    {
        UbFaultClass::UnreachableOrNoUnwind
    } else if lower.contains("overflowing shift")
        || lower.contains("unchecked_shl")
        || lower.contains("unchecked_shr")
        || lower.contains("unchecked shift")
        || lower.contains("shift overflow")
    {
        UbFaultClass::UncheckedShiftOverflow
    } else if lower.contains("unchecked_add")
        || lower.contains("unchecked_sub")
        || lower.contains("unchecked_mul")
        || lower.contains("unchecked arithmetic")
        || lower.contains("unchecked signed arithmetic")
        || lower.contains("unchecked unsigned arithmetic")
        || lower.contains("overflowing arithmetic")
        || lower.contains("division by zero")
        || lower.contains("dividing by zero")
        || lower.contains("remainder by zero")
        || lower.contains("divisor of zero")
        || lower.contains("division or remainder")
        || lower.contains("min / -1")
        || lower.contains("overflow in signed")
    {
        UbFaultClass::UncheckedArithOrDivOverflow
    } else if lower.contains("dereferencing pointer")
        || lower.contains("pointer dereference")
        || lower.contains("pointer arithmetic")
        || lower.contains("pointer or memory access")
        || lower.contains("memory access")
        || lower.contains("memory read")
        || lower.contains("memory write")
        || lower.contains("misaligned")
        || lower.contains("with alignment")
        || lower.contains("null pointer")
        || lower.contains("dangling")
        || lower.contains("use-after-free")
        || lower.contains("deallocating")
        || lower.contains("immutable allocation")
        || lower.contains("out-of-bounds")
        || lower.contains("borrow stack")
        || lower.contains("tree borrows")
        || lower.contains("is forbidden")
        || lower.contains("copy_nonoverlapping")
        || lower.contains("overlapping memory copy")
    {
        UbFaultClass::PointerOrMemoryAccess
    } else if lower.contains("constructing invalid value")
        || lower.contains("using uninitialized")
        || lower.contains("uninitialized")
        || lower.contains("dead local")
        || lower.contains("dead _0")
        || lower.contains("dead destination")
        || lower.contains("entry argument bit-validity")
        || lower.contains("invalid boolean")
        || lower.contains("invalid char")
        || lower.contains("surrogate")
        || lower.contains("invalid ordering")
        || lower.contains("invalid fieldless enum")
        || lower.contains("invalid tag")
        || lower.contains("invalid discriminant")
        || lower.contains("invalid value")
        || lower.contains("validation failure")
        || lower.contains("writeplace undefined")
        || lower.contains("call argument eval undefined")
        || lower.contains("assert condition undefined")
    {
        UbFaultClass::InvalidValueOrUninit
    } else {
        UbFaultClass::Unclassified
    }
}

/// Return `true` only when two `FaultUb` diagnostics denote compatible UB
/// fault causes (matching [`UbFaultClass`] and, for `ScheduledReturnDecode`,
/// matching callee identity whenever both diagnostics name a callee;
/// `Unclassified` strings match only identical non-empty synthetic tokens and
/// never match a classified UB category).
pub fn ub_fault_causes_compatible(ref_detail: &str, cand_detail: &str) -> bool {
    let c1 = classify_ub_fault_detail(ref_detail);
    let c2 = classify_ub_fault_detail(cand_detail);
    match (c1, c2) {
        (UbFaultClass::Unclassified, UbFaultClass::Unclassified) => {
            let t1 = ref_detail.trim();
            !t1.is_empty() && t1 == cand_detail.trim()
        }
        (UbFaultClass::ScheduledReturnDecode, UbFaultClass::ScheduledReturnDecode) => {
            if let (Some(cal1), Some(cal2)) = (
                extract_scheduled_decode_callee(ref_detail),
                extract_scheduled_decode_callee(cand_detail),
            ) {
                cal1 == cal2
            } else {
                true
            }
        }
        (a, b) if a.is_classified() && b.is_classified() => a == b,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn display_from_str_and_serde_round_trip_match() {
        let mut classified_count = 0usize;
        for variant in UbFaultClass::ALL {
            let wire = variant.as_str();
            assert_eq!(variant.to_string(), wire);
            assert_eq!(wire.parse::<UbFaultClass>(), Ok(variant));
            let json = serde_json::to_string(&variant).expect("serialize UbFaultClass");
            assert_eq!(json, format!("\"{wire}\""));
            let back: UbFaultClass = serde_json::from_str(&json).expect("deserialize UbFaultClass");
            assert_eq!(back, variant);
            if variant.is_classified() {
                classified_count += 1;
            }
        }
        assert_eq!(classified_count, 6);
        assert!(!UbFaultClass::Unclassified.is_classified());
    }

    #[test]
    fn from_str_rejects_unknown_and_non_canonical_inputs() {
        for bad in ["", "ScheduledReturnDecode", "unreachable_or_nounwind", "other"] {
            let err = bad.parse::<UbFaultClass>().expect_err("must reject non-canonical token");
            assert_eq!(err.input(), bad);
            assert!(err.to_string().contains(bad));
        }
    }

    #[test]
    fn classify_all_six_classes_and_unclassified() {
        assert_eq!(
            classify_ub_fault_detail("callee `foo` scheduled ReturnBytes invalid: bad bool"),
            UbFaultClass::ScheduledReturnDecode
        );
        assert_eq!(
            classify_ub_fault_detail("entering unreachable code"),
            UbFaultClass::UnreachableOrNoUnwind
        );
        assert_eq!(
            classify_ub_fault_detail("overflowing shift by 64 in unchecked_shl"),
            UbFaultClass::UncheckedShiftOverflow
        );
        assert_eq!(
            classify_ub_fault_detail("arithmetic overflow in unchecked_add"),
            UbFaultClass::UncheckedArithOrDivOverflow
        );
        assert_eq!(
            classify_ub_fault_detail("dereferencing pointer failed: out-of-bounds memory access"),
            UbFaultClass::PointerOrMemoryAccess
        );
        assert_eq!(
            classify_ub_fault_detail("constructing invalid value: encountered 0x02 for bool"),
            UbFaultClass::InvalidValueOrUninit
        );
        assert_eq!(
            classify_ub_fault_detail("synthetic custom ub token"),
            UbFaultClass::Unclassified
        );
    }

    #[test]
    fn rust_scheduled_return_decode_detection_requires_non_empty_callee_and_reason() {
        assert!(is_rust_scheduled_return_decode_fault(
            "callee `bar` scheduled ReturnBytes invalid: byte 0x02"
        ));
        assert!(!is_rust_scheduled_return_decode_fault(
            "callee `` scheduled ReturnBytes invalid: byte 0x02"
        ));
        assert!(!is_rust_scheduled_return_decode_fault(
            "callee `bar` scheduled ReturnBytes invalid:   "
        ));
        assert!(!is_rust_scheduled_return_decode_fault("invalid scheduled ReturnBytes for bar"));
    }

    #[test]
    fn ub_fault_causes_compatible_enforces_class_callee_and_unclassified_rules() {
        // Matching classified classes across different authority phrasings.
        assert!(ub_fault_causes_compatible(
            "dereferencing pointer failed: dangling",
            "use-after-free in memory read"
        ));
        // Distinct classified classes never match.
        assert!(!ub_fault_causes_compatible(
            "entering unreachable code",
            "division by zero in rem"
        ));
        // ScheduledReturnDecode checks callee identity when both name one.
        assert!(ub_fault_causes_compatible(
            "callee `f` scheduled ReturnBytes invalid: bad tag",
            "invalid scheduled ReturnBytes for f"
        ));
        assert!(!ub_fault_causes_compatible(
            "callee `f` scheduled ReturnBytes invalid: bad tag",
            "invalid scheduled ReturnBytes for g"
        ));
        // Generic ScheduledReturnDecode without callee still matches.
        assert!(ub_fault_causes_compatible(
            "callee `f` scheduled ReturnBytes invalid: bad tag",
            "scheduled ReturnBytes error"
        ));
        // Unclassified matches only identical non-empty trimmed tokens.
        assert!(ub_fault_causes_compatible("  tok_a ", "tok_a"));
        assert!(!ub_fault_causes_compatible("tok_a", "tok_b"));
        assert!(!ub_fault_causes_compatible("   ", "   "));
        assert!(!ub_fault_causes_compatible("tok_a", "entering unreachable code"));
    }
}
