// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::body::*;
use super::rvalues::*;
use super::serialize::*;
use super::terminators::*;
use super::types::*;

mod body_places;
mod calls_terminators;
mod core_calls;
mod fake_address_of;
mod profile_v2;
mod types_layout;

fn u8_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::I8, signed: false })
}

fn u32_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::I32, signed: false })
}

fn usize_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::Isize, signed: false })
}

/// A struct type with layout id `id`, built directly so that tests can
/// form fields that `StructTy::try_new` would reject.
fn raw_struct(id: u32, size: usize, field_offsets: Vec<usize>, fields: Vec<Ty>) -> Ty {
    Ty::Struct(StructTy {
        layout: StructLayout { id, size, align_log2: 3, field_offsets },
        fields,
        synthetic: None,
        instance_def: None,
    })
}

/// `struct Node { id: u64, parent: Option<Box<Node>> }` as layout id `7`.
fn rec_node(field_offsets: Vec<usize>) -> Ty {
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let parent = Ty::Option {
        elem: Box::new(Ty::Box { pointee: Box::new(Ty::RecSelf { id: 7 }) }),
    };
    Ty::RecAdt { id: 7, defn: Box::new(raw_struct(7, 16, field_offsets, vec![u64_ty, parent])) }
}

/// `struct Pair { a: u8, b: u32 }` with `rustc`'s reordered layout
/// (`b` at offset 0, `a` at offset 4).
fn pair_ty() -> Ty {
    Ty::Struct(StructTy::try_new(77, 8, 2, vec![4, 0], vec![u8_ty(), u32_ty()]).unwrap())
}

fn place(local: u32, projection: Vec<PlaceElem>) -> Place {
    Place { local, projection }
}

fn single_block_body(
    arg_count: usize,
    locals: Vec<Ty>,
    statements: Vec<Statement>,
    terminator: Terminator,
    identity: &str,
) -> Result<Body, String> {
    let mut blocks = vec![Block { statements, terminator, cleanup: false }];
    if !matches!(blocks[0].terminator, Terminator::Ret) {
        blocks.push(Block { statements: vec![], terminator: Terminator::Ret, cleanup: false });
    }
    Body::try_new(arg_count, false, locals, blocks, identity.into())
}

// Pinned at `ir::tests::<name>` because `ci/guard_mutation/extract_ir.toml`
// invokes these unit tests by exact fully-qualified libtest path.
#[test]
fn niche_option_handle_layout_check_enforces_tag_niche_and_payload_offset() {
    types_layout::check_niche_option_handle_layout_check_enforces_tag_niche_and_payload_offset();
}

#[test]
fn retag_guard_refuses_erasing_an_effective_retag() {
    body_places::check_retag_guard_refuses_erasing_an_effective_retag();
}

#[test]
fn place_mention_guard_checks_local_bounds_and_sizedness() {
    body_places::check_place_mention_guard_checks_local_bounds_and_sizedness();
}

#[test]
fn core_scalar_slice_and_size_of_signature_guards() {
    core_calls::check_core_scalar_slice_and_size_of_signature_guards();
}
