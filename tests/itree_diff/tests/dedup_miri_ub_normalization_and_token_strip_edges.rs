// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for `normalize_miri_ub_cause` sub-cause classification and
//! volatile token stripping in `anneal_itree_diff::dedup`.

#![forbid(unsafe_code)]

use anneal_itree_diff::{
    dedup::normalize_miri_ub_cause,
    outcome::{AuthorityRunResult, CallerFrameLaw, TerminalOutcome, TraceVal},
    trace_observer::ObservableSpine,
};

fn miri_fault(detail: &str) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: "miri".to_string(),
        outcome: TerminalOutcome::FaultUb { detail: detail.to_string() },
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 0,
        post_only_mem_digest: false,
        entry_mem_digest: None,
    }
}

fn norm(detail: &str) -> String {
    normalize_miri_ub_cause(Some(&miri_fault(detail)))
}

fn assert_cause(detail: &str, expected: &str) {
    assert_eq!(norm(detail), expected, "unexpected cause for `{detail}`");
}

fn generic_digest(detail: &str) -> String {
    let got = norm(detail);
    let rest = got
        .strip_prefix("unclassified:generic:")
        .unwrap_or_else(|| panic!("expected unclassified:generic:<hex>, got `{got}`"));
    assert_eq!(rest.len(), 12, "digest must be 12 hex chars: `{got}`");
    assert!(rest.bytes().all(|b| b.is_ascii_hexdigit()), "non-hex digest `{got}`");
    rest.to_string()
}

#[test]
fn miri_ub_cause_sub_classifications_and_non_fault_inputs() {
    assert_eq!(normalize_miri_ub_cause(None), "none");
    let ret = AuthorityRunResult {
        authority: "miri".to_string(),
        outcome: TerminalOutcome::Returned { ret: TraceVal::Unit, mem_digest: String::new() },
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 0,
        post_only_mem_digest: false,
        entry_mem_digest: None,
    };
    assert_eq!(normalize_miri_ub_cause(Some(&ret)), "none");

    // Tree Borrows and Stacked Borrows aliasing sub-causes.
    assert_cause(
        "Tree Borrows: write access through disabled pointer",
        "pointer_or_memory_access:tree_borrows_disabled_write",
    );
    assert_cause(
        "Tree Borrows: read access through disabled pointer",
        "pointer_or_memory_access:tree_borrows_disabled_read",
    );
    assert_cause(
        "Tree Borrows: permission violation",
        "pointer_or_memory_access:tree_borrows_forbidden",
    );
    assert_cause("borrow stack violation", "pointer_or_memory_access:stacked_borrows_forbidden");

    // Pointer, alignment, immutability, uninit, and scalar validity sub-causes.
    assert_cause(
        "memory use-after-free detected",
        "pointer_or_memory_access:dangling_or_use_after_free",
    );
    assert_cause(
        "dangling pointer dereference",
        "pointer_or_memory_access:dangling_or_use_after_free",
    );
    assert_cause("out-of-bounds pointer use", "pointer_or_memory_access:out_of_bounds");
    assert_cause("null pointer dereference", "pointer_or_memory_access:null_pointer_deref");
    assert_cause(
        "pointer with alignment 4 required",
        "pointer_or_memory_access:misaligned_pointer",
    );
    assert_cause("misaligned memory access", "pointer_or_memory_access:misaligned_pointer");
    assert_cause("writing to immutable allocation", "pointer_or_memory_access:write_to_immutable");
    assert_cause("using uninitialized data", "invalid_value_or_uninit:uninitialized_value");
    assert_cause("invalid boolean value", "invalid_value_or_uninit:invalid_bool");
    assert_cause(
        "constructing invalid value: expected a bool",
        "invalid_value_or_uninit:invalid_bool",
    );
    assert_cause("encountered surrogate code point", "invalid_value_or_uninit:invalid_char");
    assert_cause("invalid char value", "invalid_value_or_uninit:invalid_char");
    assert_cause(
        "constructing invalid value: encountered invalid enum tag",
        "invalid_value_or_uninit:invalid_discriminant",
    );
    assert_cause("invalid discriminant", "invalid_value_or_uninit:invalid_discriminant");

    // Non-bool "constructing invalid value" falls through to generic digest.
    let non_bool = norm("constructing invalid value: expected u8");
    assert!(
        non_bool.starts_with("invalid_value_or_uninit:generic:"),
        "expected invalid_value_or_uninit:generic:<hex>, got `{non_bool}`"
    );

    // Shift, unchecked arithmetic, division, remainder, and control sub-causes.
    assert_cause(
        "call to unchecked_shl failed",
        "unchecked_shift_overflow:unchecked_shift_overflow",
    );
    assert_cause(
        "call to unchecked_shr failed",
        "unchecked_shift_overflow:unchecked_shift_overflow",
    );
    assert_cause("overflowing shift in miri", "unchecked_shift_overflow:unchecked_shift_overflow");
    assert_cause(
        "call to unchecked_sub failed",
        "unchecked_arith_or_div_overflow:unchecked_sub_overflow",
    );
    assert_cause(
        "call to unchecked_add failed",
        "unchecked_arith_or_div_overflow:unchecked_add_overflow",
    );
    assert_cause(
        "call to unchecked_mul failed",
        "unchecked_arith_or_div_overflow:unchecked_mul_overflow",
    );
    assert_cause("dividing by zero in integer op", "unchecked_arith_or_div_overflow:div_by_zero");
    assert_cause("division by zero", "unchecked_arith_or_div_overflow:div_by_zero");
    assert_cause("divisor of zero in rem", "unchecked_arith_or_div_overflow:rem_by_zero");
    assert_cause("remainder by zero", "unchecked_arith_or_div_overflow:rem_by_zero");
    assert_cause(
        "overflow in signed division",
        "unchecked_arith_or_div_overflow:signed_div_overflow",
    );
    assert_cause("min / -1 overflow", "unchecked_arith_or_div_overflow:signed_div_overflow");
    assert_cause("entering unreachable code", "unreachable_or_nounwind:unreachable_entered");
    assert_cause(
        "callee `f` scheduled ReturnBytes invalid: x",
        "scheduled_return_decode:scheduled_return_decode",
    );
}

#[test]
fn volatile_alloc_and_offset_token_stripping_positive_and_negative() {
    // Equivalent alloc<id> tokens at EOF, delimiter, and index 0 collapse.
    assert_eq!(generic_digest("fault at alloc12 end"), generic_digest("fault at alloc999 end"));
    assert_eq!(generic_digest("fault at alloc7"), generic_digest("fault at alloc42"));
    assert_eq!(generic_digest("fault at alloc0!"), generic_digest("fault at alloc9!"));
    assert_eq!(generic_digest("alloc12 end"), generic_digest("alloc99 end"));

    // Identifier boundaries prevent stripping prefixed or suffixed tokens.
    assert_ne!(generic_digest("fault at xalloc12 end"), generic_digest("fault at xalloc99 end"));
    assert_ne!(generic_digest("fault at _alloc12 end"), generic_digest("fault at _alloc99 end"));
    assert_ne!(generic_digest("fault at alloc end"), generic_digest("fault at alloc0 end"));
    assert_ne!(
        generic_digest("fault at alloc12foo end"),
        generic_digest("fault at alloc99foo end")
    );
    assert_ne!(
        generic_digest("fault at alloc12_foo end"),
        generic_digest("fault at alloc99_foo end")
    );

    // Offset +<n> collapses decimal offsets, while +0x collapses via 0x<hex>.
    assert_eq!(generic_digest("fault at alloc1+8"), generic_digest("fault at alloc2+64"));
    assert_eq!(generic_digest("fault at alloc1+8 end"), generic_digest("fault at alloc2+64 end"));
    assert_eq!(generic_digest("fault at alloc1+0x8"), generic_digest("fault at alloc2+0x9"));
    assert_ne!(generic_digest("fault at alloc1+0x8"), generic_digest("fault at alloc1+8"));
    assert_ne!(generic_digest("fault at alloc1+"), generic_digest("fault at alloc1+0"));
    assert_ne!(generic_digest("fault at alloc1+ end"), generic_digest("fault at alloc1+0 end"));
    assert_ne!(generic_digest("fault at alloc1-8"), generic_digest("fault at alloc1-9"));
    assert_ne!(generic_digest("fault at alloc1+8a end"), generic_digest("fault at alloc1+9a end"));
    assert_ne!(
        generic_digest("fault at alloc1+8_a end"),
        generic_digest("fault at alloc1+9_a end")
    );
}

#[test]
fn volatile_hex_token_stripping_positive_and_negative() {
    assert_eq!(generic_digest("fault at 0x1a2b"), generic_digest("fault at 0xdeadbeef"));
    assert_eq!(generic_digest("fault at 0x0 end"), generic_digest("fault at 0xff end"));

    assert_ne!(generic_digest("fault at 0x end"), generic_digest("fault at 0x0 end"));
    assert_ne!(generic_digest("fault at foo0x1a end"), generic_digest("fault at foo0x2b end"));
    assert_ne!(generic_digest("fault at _0x1a end"), generic_digest("fault at _0x2b end"));
    assert_ne!(generic_digest("fault at 0x1ag end"), generic_digest("fault at 0x2bg end"));
    assert_ne!(generic_digest("fault at 0x1a_ end"), generic_digest("fault at 0x2b_ end"));
}
