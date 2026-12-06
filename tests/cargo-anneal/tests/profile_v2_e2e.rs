// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end Profile v2 (`mirProfileVersion = 2`) verification regressions.
//!
//! Exercises real `cargo-anneal verify` with `anneal-rustc-capture` and the
//! pinned Lean toolchain across verbatim `zerocopy` byte-slice operations, raw
//! pointer loads and stores, `-Coverflow-checks=yes` arithmetic, fixed-size
//! arrays and slice/vec indexing, mutable slice patterns and `.rodata` ZST
//! references, structs, enums, traits, `Vec`/`Box` heap allocation contracts,
//! `core` library contracts and scalar trap twins, `--panic abort` semantics,
//! and fail-closed negative rejections.
//!
//! Implementations live in domain submodules under `tests/profile_v2_e2e/`,
//! sharing harness helpers in `profile_v2_e2e/common.rs`. Thin `#[test]`
//! wrappers stay in this crate root so every test keeps its unprefixed name
//! for `nextest` filters, `--exact` invocations, and CI shard duration-weight
//! digests, with zero `ci/` edits.

#[path = "profile_v2_e2e/alloc_and_heap.rs"]
mod alloc_and_heap;
#[path = "profile_v2_e2e/arrays_and_indexing.rs"]
mod arrays_and_indexing;
#[path = "profile_v2_e2e/common.rs"]
mod common;
#[path = "profile_v2_e2e/core_contracts.rs"]
mod core_contracts;
#[path = "profile_v2_e2e/core_scalar_ops.rs"]
mod core_scalar_ops;
#[path = "profile_v2_e2e/ebpf_assert.rs"]
mod ebpf_assert;
#[path = "profile_v2_e2e/enums_and_traits.rs"]
mod enums_and_traits;
#[path = "profile_v2_e2e/mut_slices_and_rodata.rs"]
mod mut_slices_and_rodata;
#[path = "profile_v2_e2e/overflow.rs"]
mod overflow;
#[path = "profile_v2_e2e/panic_abort.rs"]
mod panic_abort;
#[path = "profile_v2_e2e/raw_ptr.rs"]
mod raw_ptr;
#[path = "profile_v2_e2e/structs_and_aggregates.rs"]
mod structs_and_aggregates;
#[path = "profile_v2_e2e/zerocopy.rs"]
mod zerocopy;

#[test]
fn verifies_profile_v2_vec_and_box_contracts_and_rejects_missing_cap_bound() {
    alloc_and_heap::verifies_profile_v2_vec_and_box_contracts_and_rejects_missing_cap_bound();
}

#[test]
fn verifies_profile_v2_vec_drop_glue_and_rejects_live_buffer() {
    alloc_and_heap::verifies_profile_v2_vec_drop_glue_and_rejects_live_buffer();
}

#[test]
fn verifies_profile_v2_heap_field_structs_and_rejects_wrong_len() {
    alloc_and_heap::verifies_profile_v2_heap_field_structs_and_rejects_wrong_len();
}

#[test]
fn verifies_profile_v2_vec_of_padded_enum_deref_and_rejects_wrong_len() {
    alloc_and_heap::verifies_profile_v2_vec_of_padded_enum_deref_and_rejects_wrong_len();
}

#[test]
fn verifies_profile_v2_box_clone_and_rejects_wrong_bytes() {
    alloc_and_heap::verifies_profile_v2_box_clone_and_rejects_wrong_bytes();
}

#[test]
fn verifies_profile_v2_arrays() {
    arrays_and_indexing::verifies_profile_v2_arrays();
}

#[test]
fn rejects_profile_v2_arrays_wrong_le_order() {
    arrays_and_indexing::rejects_profile_v2_arrays_wrong_le_order();
}

#[test]
fn rejects_profile_v2_arrays_wrong_repeat_len() {
    arrays_and_indexing::rejects_profile_v2_arrays_wrong_repeat_len();
}

#[test]
fn rejects_profile_v2_arrays_wrong_tag_eq() {
    arrays_and_indexing::rejects_profile_v2_arrays_wrong_tag_eq();
}

#[test]
fn rejects_profile_v2_arrays_wrong_rodata_pattern() {
    arrays_and_indexing::rejects_profile_v2_arrays_wrong_rodata_pattern();
}

#[test]
fn verifies_array_index_range_and_range_from_twins() {
    arrays_and_indexing::verifies_array_index_range_and_range_from_twins();
}

#[test]
fn verifies_slice_and_vec_index_panic_twins() {
    arrays_and_indexing::verifies_slice_and_vec_index_panic_twins();
}

#[test]
fn verifies_profile_v2_slice_struct_copy_and_rejects_wrong_oob() {
    arrays_and_indexing::verifies_profile_v2_slice_struct_copy_and_rejects_wrong_oob();
}

#[cfg(unix)]
#[test]
fn expect_proof_failed_rejects_resource_limit_reasons() {
    common::expect_proof_failed_rejects_resource_limit_reasons();
}

#[test]
fn verifies_core_contracts_and_rejects_missing_preconditions() {
    core_contracts::verifies_core_contracts_and_rejects_missing_preconditions();
}

#[test]
fn verifies_profile_v2_sysroot_arith() {
    core_contracts::verifies_profile_v2_sysroot_arith();
}

#[test]
fn verifies_core_scalar_ops_and_trap_twins() {
    core_scalar_ops::verifies_core_scalar_ops_and_trap_twins();
}

#[test]
fn verifies_ebpf_assert_aborts_under_panic_abort_and_const_div_stays_v1() {
    ebpf_assert::verifies_ebpf_assert_aborts_under_panic_abort_and_const_div_stays_v1();
}

#[test]
fn verifies_sharded_call_ne_binds_partial_eq_eq() {
    enums_and_traits::verifies_sharded_call_ne_binds_partial_eq_eq();
}

#[test]
fn verifies_profile_v2_default_partial_eq_and_ordering() {
    enums_and_traits::verifies_profile_v2_default_partial_eq_and_ordering();
}

#[test]
fn verifies_profile_v2_payload_enum_and_rejects_wrong_variant() {
    enums_and_traits::verifies_profile_v2_payload_enum_and_rejects_wrong_variant();
}

#[test]
fn verifies_profile_v2_question_mark_and_rejects_wrong_break() {
    enums_and_traits::verifies_profile_v2_question_mark_and_rejects_wrong_break();
}

#[test]
fn verifies_profile_v2_reference_partial_eq_and_rejects_negation() {
    enums_and_traits::verifies_profile_v2_reference_partial_eq_and_rejects_negation();
}

#[test]
fn verifies_profile_v2_fieldless_enum_and_rejects_wrong_variant() {
    enums_and_traits::verifies_profile_v2_fieldless_enum_and_rejects_wrong_variant();
}

#[test]
fn verifies_profile_v2_moved_enum_discr_and_rejects_wrong_return() {
    enums_and_traits::verifies_profile_v2_moved_enum_discr_and_rejects_wrong_return();
}

#[test]
fn verifies_safe_mut_slice_pattern_via_fake_ptr_metadata() {
    mut_slices_and_rodata::verifies_safe_mut_slice_pattern_via_fake_ptr_metadata();
}

#[test]
fn verifies_split_at_mut_abort_and_disjoint() {
    mut_slices_and_rodata::verifies_split_at_mut_abort_and_disjoint();
}

#[test]
fn verifies_zero_sized_mut_refs_to_rodata_and_rejects_nonzero_readonly_mut_refs() {
    mut_slices_and_rodata::verifies_zero_sized_mut_refs_to_rodata_and_rejects_nonzero_readonly_mut_refs();
}

#[test]
fn verifies_overflow_checked_guarded_add_under_panic_abort() {
    overflow::verifies_overflow_checked_guarded_add_under_panic_abort();
}

#[test]
fn verifies_overflow_checked_guarded_add_under_panic_unwind() {
    overflow::verifies_overflow_checked_guarded_add_under_panic_unwind();
}

#[test]
fn verifies_wrapping_add_without_overflow_checks() {
    overflow::verifies_wrapping_add_without_overflow_checks();
}

#[test]
fn rejects_wrapping_add_proof_with_overflow_checks() {
    overflow::rejects_wrapping_add_proof_with_overflow_checks();
}

#[test]
fn verifies_panic_abort_div_ceil_and_rejects_panic_unwind() {
    panic_abort::verifies_panic_abort_div_ceil_and_rejects_panic_unwind();
}

#[test]
fn verifies_raw_pointer_load_and_store() {
    raw_ptr::verifies_raw_pointer_load_and_store();
}

#[test]
fn rejects_raw_pointer_load_missing_alignment() {
    raw_ptr::rejects_raw_pointer_load_missing_alignment();
}

#[test]
fn rejects_raw_pointer_load_allowing_null() {
    raw_ptr::rejects_raw_pointer_load_allowing_null();
}

#[test]
fn rejects_raw_pointer_store_without_mutability() {
    raw_ptr::rejects_raw_pointer_store_without_mutability();
}

#[test]
fn refuses_slice_from_raw_parts_mixing_refs_and_raw_ptrs() {
    raw_ptr::refuses_slice_from_raw_parts_mixing_refs_and_raw_ptrs();
}

#[test]
fn refuses_dangling_stack_ref_mixing_refs_and_raw_ptrs() {
    raw_ptr::refuses_dangling_stack_ref_mixing_refs_and_raw_ptrs();
}

#[test]
fn refuses_const_to_mut_raw_ptr_cast() {
    raw_ptr::refuses_const_to_mut_raw_ptr_cast();
}

#[test]
fn verifies_bundled_profile_v2_example() {
    raw_ptr::verifies_bundled_profile_v2_example();
}

#[test]
fn verifies_profile_v2_structs_index_and_calls() {
    structs_and_aggregates::verifies_profile_v2_structs_index_and_calls();
}

#[test]
fn rejects_profile_v2_structs_declaration_order_offset() {
    structs_and_aggregates::rejects_profile_v2_structs_declaration_order_offset();
}

#[test]
fn rejects_profile_v2_structs_inverted_ne() {
    structs_and_aggregates::rejects_profile_v2_structs_inverted_ne();
}

#[test]
fn refuses_profile_v2_structs_custom_drop_and_generic() {
    structs_and_aggregates::refuses_profile_v2_structs_custom_drop_and_generic();
}

#[test]
fn verifies_profile_v2_no_drop_glue_drop() {
    structs_and_aggregates::verifies_profile_v2_no_drop_glue_drop();
}

#[test]
fn verifies_profile_v2_unit_aggregate() {
    structs_and_aggregates::verifies_profile_v2_unit_aggregate();
}

#[test]
fn verifies_profile_v2_recursive_memory_id_and_rejects_wrong_field() {
    structs_and_aggregates::verifies_profile_v2_recursive_memory_id_and_rejects_wrong_field();
}

#[test]
fn verifies_profile_v2_recursive_struct_aggregate_and_rejects_wrong_field() {
    structs_and_aggregates::verifies_profile_v2_recursive_struct_aggregate_and_rejects_wrong_field(
    );
}

#[test]
fn verifies_verbatim_zerocopy_split_at_unchecked() {
    zerocopy::verifies_verbatim_zerocopy_split_at_unchecked();
}

#[test]
fn rejects_verbatim_zerocopy_split_at_unchecked_missing_bounds() {
    zerocopy::rejects_verbatim_zerocopy_split_at_unchecked_missing_bounds();
}

#[test]
fn refuses_verbatim_zerocopy_split_at_unchecked_mut_slice() {
    zerocopy::refuses_verbatim_zerocopy_split_at_unchecked_mut_slice();
}

#[test]
fn verifies_verbatim_zerocopy_into_byte_slice_via_v2_symexec() {
    zerocopy::verifies_verbatim_zerocopy_into_byte_slice_via_v2_symexec();
}

#[test]
fn rejects_verbatim_zerocopy_into_byte_slice_wrong_return_via_v2_symexec() {
    zerocopy::rejects_verbatim_zerocopy_into_byte_slice_wrong_return_via_v2_symexec();
}
