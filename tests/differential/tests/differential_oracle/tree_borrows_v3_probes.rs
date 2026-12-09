// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri (`-Zmiri-tree-borrows`) + Lean `evalStepTbWith` (`decide +kernel`)
//! differential probes for Profile v3 Tree Borrows
//! (`--experimental-tree-borrows`, `mirProfileVersion = 3`):
//!
//! 1. `Reserved -> Active -> Disabled` and `Active -> Frozen` state transitions
//!    (both positive reads/writes and negative UB invalidations).
//! 2. Sibling borrow invalidation (foreign write while sibling is `Reserved` or
//!    `Active`, plus positive shared-read and disjoint-field sibling borrows).
//! 3. Two-phase borrows (safe method-call two-phase borrow positive control and
//!    foreign-write-before-activation negative UB probe).
//! 4. `FnEntry`/`FnExit` protectors (valid protected child write, foreign write
//!    to protected `&mut` and `&`, foreign read + child write on protected
//!    `&mut`, and dealloc-while-protected UB).
//! 5. `Box` / `Unique` retags (positive `Box<u8>` `FnEntry`/`UseRetag` and
//!    negative aliased `Box`/`Box` and `Box`/`&` entry UB).
//! 6. Raw-pointer derived-tag invalidation against `evalStepTbWith` (positive
//!    derived writes & shared-to-raw reads; negative disabled-parent raw
//!    deref, sibling-disabled raw write, and write through `*mut` cast from
//!    `&u8`).

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery, LeanVal, LegOutcome,
        ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case, observed_to_leg, ptr_arg,
    render_lean_query_literal, scalar_val, width_str,
};

const BATCH_LEAN_TB_PREAMBLE: &str = "\
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execProgTb :
    Nat → Program → TbProgramMeta → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _, _ => none
  | n + 1, p, progMeta, s =>
    match evalStepTbWith p progMeta 0 s with
    | .step s' => execProgTb n p progMeta s'
    | other => some other

private noncomputable def runCaseTb (p : Program) (q : Query) :
    Option (StepResult StateTb TerminalOut) :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => some (.fault .unsupported)
  | some body =>
    if !BodyStaticAdmittedTb p body then some (.fault .unsupported)
    else match initStateTbWith p { bodyMeta := [] } q with
    | .error k => some (.fault k)
    | .ok s0 => execProgTb 256 p { bodyMeta := [] } s0

private noncomputable def isScalarTb (w : IntWidth) (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isTupleLastScalarTb (w : IntWidth) (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .tuple vs =>
      match vs.getLast? with
      | some (.scalar sv) =>
        IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
      | _ => false
    | _ => false
  | _ => false

private noncomputable def isUbTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .undefined) => true
  | _ => false

private noncomputable def isUnsupportedTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
";

const TB_V3_PROBE_DEFS: &str = r#"
pub struct Counter {
    pub val: u8,
}

impl Counter {
    #[inline(never)]
    pub fn add(&mut self, delta: u8) -> u8 {
        self.val = self.val.wrapping_add(delta);
        self.val
    }
}

#[inline(never)]
fn bump_raw_u8(p: *mut u8, delta: u8) -> u8 {
    unsafe {
        *p = (*p).wrapping_add(delta);
        *p
    }
}

#[inline(never)]
fn prot_child_write_disjoint(r: &mut u8, q: *mut u8, v: u8) -> u8 {
    *r = (*r).wrapping_add(v);
    unsafe {
        *q = (*q).wrapping_add(1);
    }
    (*r).wrapping_add(unsafe { *q })
}

#[inline(never)]
fn prot_foreign_write_mut(r: &mut u8, p: *mut u8) -> u8 {
    let _ = r;
    unsafe {
        *p = 99;
    }
    1
}

#[inline(never)]
fn prot_foreign_write_shared(r: &u8, p: *mut u8) -> u8 {
    let _ = r;
    unsafe {
        *p = 99;
    }
    1
}

#[inline(never)]
fn prot_foreign_read_then_child_write(r: &mut u8, p: *const u8) -> u8 {
    let v = unsafe { *p };
    *r = v.wrapping_add(1);
    *r
}

// --- 1. Reserved -> Active -> Disabled / Frozen transitions ---

pub fn tb_reserved_foreign_read_then_activate_ok(init: u8, delta: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    let before = unsafe { *p };
    *r = before.wrapping_add(delta);
    *r
}

pub fn tb_active_to_frozen_then_read_ok(init: u8, next_val: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    *r = next_val;
    let obs = unsafe { *p };
    (*r).wrapping_add(obs)
}

pub fn tb_active_to_frozen_then_write_ub(init: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    *r = 10;
    let _obs = unsafe { *p };
    *r = 20;
    *r
}

pub fn tb_active_to_disabled_by_foreign_write_ub(init: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    *r = 10;
    unsafe {
        *p = 20;
    }
    *r
}

pub fn tb_reserved_to_disabled_by_foreign_write_ub(init: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    unsafe {
        *p = 20;
    }
    *r
}

// --- 2. Sibling borrow invalidation ---

pub fn tb_sibling_write_invalidates_reserved_ub(init: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r1: &mut u8 = unsafe { &mut *p };
    let r2: &mut u8 = unsafe { &mut *p };
    *r1 = 11;
    *r2
}

pub fn tb_sibling_write_invalidates_active_ub(init: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r1: &mut u8 = unsafe { &mut *p };
    *r1 = 11;
    let r2: &mut u8 = unsafe { &mut *p };
    *r2 = 22;
    *r1
}

pub fn tb_sibling_shared_reads_ok(init: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r1: &u8 = unsafe { &*p };
    let r2: &u8 = unsafe { &*p };
    (*r1).wrapping_add(*r2)
}

pub fn tb_sibling_disjoint_fields_ok(a: u8, b: u8) -> u8 {
    let mut pair = (a, b);
    let p: *mut (u8, u8) = &raw mut pair;
    let r0: &mut u8 = unsafe { &mut (*p).0 };
    let r1: &mut u8 = unsafe { &mut (*p).1 };
    *r0 = (*r0).wrapping_add(1);
    *r1 = (*r1).wrapping_add(2);
    (*r0).wrapping_add(*r1)
}

// --- 3. Two-phase borrows ---

pub fn tb_two_phase_method_borrow_ok(init: u8) -> u8 {
    let mut c = Counter { val: init };
    c.add(c.val)
}

pub fn tb_two_phase_foreign_write_ub(init: u8) -> u8 {
    let mut c = Counter { val: init };
    let p: *mut u8 = &raw mut c.val;
    c.add(bump_raw_u8(p, 5))
}

// --- 4. FnEntry / FnExit protectors ---

pub fn tb_protector_child_write_ok(a: u8, b: u8) -> u8 {
    let mut x = a;
    let mut y = b;
    let q: *mut u8 = &raw mut y;
    prot_child_write_disjoint(&mut x, q, 3)
}

pub fn tb_protector_foreign_write_mut_ub(init: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    prot_foreign_write_mut(r, p)
}

pub fn tb_protector_foreign_write_shared_ub(init: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r: &u8 = unsafe { &*p };
    prot_foreign_write_shared(r, p)
}

pub fn tb_protector_foreign_read_then_write_ub(init: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    prot_foreign_read_then_child_write(r, p as *const u8)
}

pub fn tb_protector_dealloc_box_shared_ub(r: &u8, b: Box<u8>) -> u8 {
    let _ = r;
    let _owned = b;
    1
}

pub fn tb_protector_dealloc_box_mut_ub(r: &mut u8, b: Box<u8>) -> u8 {
    let _ = r;
    let _owned = b;
    1
}

// --- 5. Box / Unique retags ---

#[inline(never)]
fn box_retag_callee(b: Box<u8>) -> Box<u8> {
    b
}

pub fn tb_box_retag_pass_through_ok(b: Box<u8>, tag: u8) -> (Box<u8>, u8) {
    let b2 = box_retag_callee(b);
    (b2, tag)
}

pub fn tb_box_two_args(a: Box<u8>, b: Box<u8>, tag: u8) -> (Box<u8>, Box<u8>, u8) {
    let a2 = box_retag_callee(a);
    let b2 = box_retag_callee(b);
    (a2, b2, tag)
}

pub fn tb_box_and_shared_ref(b: Box<u8>, r: &u8) -> (Box<u8>, u8) {
    let b2 = box_retag_callee(b);
    let v = *r;
    (b2, v)
}

pub fn tb_box_and_mut_ref(b: Box<u8>, r: &mut u8) -> (Box<u8>, u8) {
    let b2 = box_retag_callee(b);
    *r = (*r).wrapping_add(1);
    let v = *r;
    (b2, v)
}

// --- 6. Raw-pointer derived-tag invalidation ---

pub fn tb_raw_ptr_derived_from_mut_ref_ok(init: u8, delta: u8) -> u8 {
    let mut x = init;
    let r: &mut u8 = &mut x;
    let p: *mut u8 = &raw mut *r;
    unsafe {
        *p = (*p).wrapping_add(delta);
        *p
    }
}

pub fn tb_raw_ptr_derived_from_disabled_ref_ub(init: u8) -> u8 {
    let mut x = init;
    let base: *mut u8 = &raw mut x;
    let r: &mut u8 = unsafe { &mut *base };
    let p: *mut u8 = &raw mut *r;
    *r = 10;
    unsafe {
        *base = 20;
        *p
    }
}

pub fn tb_raw_ptr_derived_from_shared_ref_read_ok(init: u8) -> u8 {
    let x = init;
    let r: &u8 = &x;
    let p: *mut u8 = (r as *const u8) as *mut u8;
    unsafe { *p }
}

#[allow(invalid_reference_casting)]
pub fn tb_raw_ptr_derived_from_shared_ref_write_ub(init: u8) -> u8 {
    let x = init;
    let r: &u8 = &x;
    let p: *mut u8 = (r as *const u8) as *mut u8;
    unsafe {
        *p = 99;
        *p
    }
}

pub fn tb_raw_ptr_sibling_disabled_write_ub(init: u8) -> u8 {
    let mut x = init;
    let base: *mut u8 = &raw mut x;
    let r1: &mut u8 = unsafe { &mut *base };
    let p1: *mut u8 = &raw mut *r1;
    let r2: &mut u8 = unsafe { &mut *base };
    *r2 = 77;
    unsafe {
        *p1 = 88;
    }
    *r2
}

#[inline(never)]
fn prot_nested_outer_ok(r: &mut u8, delta: u8) -> u8 {
    let p: *mut u8 = &raw mut *r;
    let r2: &mut u8 = unsafe { &mut *p };
    let mut y: u8 = 1;
    let q: *mut u8 = &raw mut y;
    prot_child_write_disjoint(r2, q, delta)
}

#[inline(never)]
fn prot_nested_outer_ub(r: &mut u8) -> u8 {
    let p: *mut u8 = &raw mut *r;
    let r2: &mut u8 = unsafe { &mut *p };
    // `r2` is protected in the inner frame; `p` is `r2`'s parent (foreign to
    // `r2`), so writing `*p` inside `prot_foreign_write_mut` violates the inner
    // `FnEntry` protector.
    prot_foreign_write_mut(r2, p)
}

pub fn tb_nested_protector_child_write_ok(init: u8) -> u8 {
    let mut x = init;
    prot_nested_outer_ok(&mut x, 5)
}

pub fn tb_nested_protector_foreign_write_ub(init: u8) -> u8 {
    let mut x = init;
    prot_nested_outer_ub(&mut x)
}

pub fn tb_sibling_same_field_write_ub(a: u8, b: u8) -> u8 {
    let mut pair = (a, b);
    let p: *mut (u8, u8) = &raw mut pair;
    let r0a: &mut u8 = unsafe { &mut (*p).0 };
    let r0b: &mut u8 = unsafe { &mut (*p).0 };
    *r0a = 11;
    *r0b = 22;
    *r0a
}

pub fn tb_slice_split_at_mut_disjoint_ok(a: u8, b: u8, c: u8) -> u8 {
    let mut arr = [a, b, c];
    let (left, right) = arr.split_at_mut(1);
    left[0] = left[0].wrapping_add(1);
    right[1] = right[1].wrapping_add(2);
    left[0].wrapping_add(right[1])
}

pub fn tb_slice_sibling_reborrow_write_ub(a: u8, b: u8) -> u8 {
    let mut arr = [a, b];
    let p: *mut [u8; 2] = &raw mut arr;
    let s1: &mut [u8] = unsafe { &mut *p };
    let s2: &mut [u8] = unsafe { &mut *p };
    s1[0] = 5;
    s2[0] = 6;
    s1[0]
}

pub fn tb_reborrow_child_write_preserves_parent_raw_ok(init: u8) -> u8 {
    let mut x = init;
    let r1: &mut u8 = &mut x;
    let q: *mut u8 = &raw mut *r1;
    // Reborrowing `r1` into `r2` creates a child tag under `r1` (`q`'s tag);
    // writing `*r2 = 77` is a local access to parent `q`, keeping `q` valid.
    let r2: &mut u8 = r1;
    *r2 = 77;
    unsafe { *q }
}

pub fn tb_parent_write_disables_child_reborrow_raw_ub(init: u8) -> u8 {
    let mut x = init;
    let r1: &mut u8 = &mut x;
    let r2: &mut u8 = &mut *r1;
    let q: *mut u8 = &raw mut *r2;
    // Writing through parent `r1` is a foreign write to child `r2` (and `q`),
    // disabling `q` so dereferencing `*q` is UB under Tree Borrows.
    *r1 = 77;
    unsafe { *q }
}
"#;

const TB_V3_MIRI_WRAPPERS: &str = r#"
pub fn miri_reserved_foreign_read_then_activate_ok() -> u8 {
    tb_reserved_foreign_read_then_activate_ok(core::hint::black_box(15), core::hint::black_box(27))
}

pub fn miri_active_to_frozen_then_read_ok() -> u8 {
    tb_active_to_frozen_then_read_ok(core::hint::black_box(5), core::hint::black_box(21))
}

pub fn miri_active_to_frozen_then_write_ub() -> u8 {
    tb_active_to_frozen_then_write_ub(core::hint::black_box(5))
}

pub fn miri_active_to_disabled_by_foreign_write_ub() -> u8 {
    tb_active_to_disabled_by_foreign_write_ub(core::hint::black_box(5))
}

pub fn miri_reserved_to_disabled_by_foreign_write_ub() -> u8 {
    tb_reserved_to_disabled_by_foreign_write_ub(core::hint::black_box(5))
}

pub fn miri_sibling_write_invalidates_reserved_ub() -> u8 {
    tb_sibling_write_invalidates_reserved_ub(core::hint::black_box(5))
}

pub fn miri_sibling_write_invalidates_active_ub() -> u8 {
    tb_sibling_write_invalidates_active_ub(core::hint::black_box(5))
}

pub fn miri_sibling_shared_reads_ok() -> u8 {
    tb_sibling_shared_reads_ok(core::hint::black_box(21))
}

pub fn miri_sibling_disjoint_fields_ok() -> u8 {
    tb_sibling_disjoint_fields_ok(core::hint::black_box(10), core::hint::black_box(20))
}

pub fn miri_two_phase_method_borrow_ok() -> u8 {
    tb_two_phase_method_borrow_ok(core::hint::black_box(19))
}

pub fn miri_two_phase_foreign_write_ub() -> u8 {
    tb_two_phase_foreign_write_ub(core::hint::black_box(19))
}

pub fn miri_protector_child_write_ok() -> u8 {
    tb_protector_child_write_ok(core::hint::black_box(10), core::hint::black_box(20))
}

pub fn miri_protector_foreign_write_mut_ub() -> u8 {
    tb_protector_foreign_write_mut_ub(core::hint::black_box(5))
}

pub fn miri_protector_foreign_write_shared_ub() -> u8 {
    tb_protector_foreign_write_shared_ub(core::hint::black_box(5))
}

pub fn miri_protector_foreign_read_then_write_ub() -> u8 {
    tb_protector_foreign_read_then_write_ub(core::hint::black_box(5))
}

pub fn miri_protector_dealloc_box_shared_ub() -> u8 {
    let b = Box::new(core::hint::black_box(7u8));
    let p: *mut u8 = Box::into_raw(b);
    let r: &u8 = unsafe { &*p };
    let b2: Box<u8> = unsafe { Box::from_raw(p) };
    tb_protector_dealloc_box_shared_ub(core::hint::black_box(r), core::hint::black_box(b2))
}

pub fn miri_protector_dealloc_box_mut_ub() -> u8 {
    let b = Box::new(core::hint::black_box(7u8));
    let p: *mut u8 = Box::into_raw(b);
    let r: &mut u8 = unsafe { &mut *p };
    let b2: Box<u8> = unsafe { Box::from_raw(p) };
    tb_protector_dealloc_box_mut_ub(core::hint::black_box(r), core::hint::black_box(b2))
}

pub fn miri_box_retag_pass_through_ok() -> u8 {
    let b = Box::new(core::hint::black_box(12u8));
    let (_b_out, v) = tb_box_retag_pass_through_ok(core::hint::black_box(b), core::hint::black_box(42));
    v
}

pub fn miri_box_two_args_disjoint_ok() -> u8 {
    let a = Box::new(core::hint::black_box(1u8));
    let b = Box::new(core::hint::black_box(2u8));
    let (_a_out, _b_out, v) =
        tb_box_two_args(core::hint::black_box(a), core::hint::black_box(b), core::hint::black_box(30));
    v
}

pub fn miri_box_two_args_aliased_ub() -> u8 {
    let b = Box::new(core::hint::black_box(5u8));
    let p: *mut u8 = Box::into_raw(b);
    let a: Box<u8> = unsafe { Box::from_raw(p) };
    let b2: Box<u8> = unsafe { Box::from_raw(p) };
    let (a_out, b_out, v) =
        tb_box_two_args(core::hint::black_box(a), core::hint::black_box(b2), core::hint::black_box(30));
    core::mem::forget(b_out);
    drop(a_out);
    v
}

pub fn miri_box_and_shared_ref_disjoint_ok() -> u8 {
    let b = Box::new(core::hint::black_box(10u8));
    let x: u8 = core::hint::black_box(32);
    let (_b_out, v) = tb_box_and_shared_ref(core::hint::black_box(b), core::hint::black_box(&x));
    v
}

pub fn miri_box_and_shared_ref_aliased_ub() -> u8 {
    let b = Box::new(core::hint::black_box(10u8));
    let p: *mut u8 = Box::into_raw(b);
    let r: &u8 = unsafe { &*p };
    let b2: Box<u8> = unsafe { Box::from_raw(p) };
    let (b_out, v) = tb_box_and_shared_ref(core::hint::black_box(b2), core::hint::black_box(r));
    drop(b_out);
    v
}

pub fn miri_box_and_mut_ref_disjoint_ok() -> u8 {
    let b = Box::new(core::hint::black_box(10u8));
    let mut x: u8 = core::hint::black_box(41);
    let (_b_out, v) = tb_box_and_mut_ref(core::hint::black_box(b), core::hint::black_box(&mut x));
    v
}

pub fn miri_box_and_mut_ref_aliased_ub() -> u8 {
    let b = Box::new(core::hint::black_box(10u8));
    let p: *mut u8 = Box::into_raw(b);
    let r: &mut u8 = unsafe { &mut *p };
    let b2: Box<u8> = unsafe { Box::from_raw(p) };
    let (b_out, v) = tb_box_and_mut_ref(core::hint::black_box(b2), core::hint::black_box(r));
    drop(b_out);
    v
}

pub fn miri_raw_ptr_derived_from_mut_ref_ok() -> u8 {
    tb_raw_ptr_derived_from_mut_ref_ok(core::hint::black_box(11), core::hint::black_box(31))
}

pub fn miri_raw_ptr_derived_from_disabled_ref_ub() -> u8 {
    tb_raw_ptr_derived_from_disabled_ref_ub(core::hint::black_box(5))
}

pub fn miri_raw_ptr_derived_from_shared_ref_read_ok() -> u8 {
    tb_raw_ptr_derived_from_shared_ref_read_ok(core::hint::black_box(73))
}

pub fn miri_raw_ptr_derived_from_shared_ref_write_ub() -> u8 {
    tb_raw_ptr_derived_from_shared_ref_write_ub(core::hint::black_box(73))
}

pub fn miri_raw_ptr_sibling_disabled_write_ub() -> u8 {
    tb_raw_ptr_sibling_disabled_write_ub(core::hint::black_box(5))
}

pub fn miri_nested_protector_child_write_ok() -> u8 {
    tb_nested_protector_child_write_ok(core::hint::black_box(35))
}

pub fn miri_nested_protector_foreign_write_ub() -> u8 {
    tb_nested_protector_foreign_write_ub(core::hint::black_box(5))
}

pub fn miri_sibling_same_field_write_ub() -> u8 {
    tb_sibling_same_field_write_ub(core::hint::black_box(10), core::hint::black_box(20))
}

pub fn miri_slice_split_at_mut_disjoint_ok() -> u8 {
    tb_slice_split_at_mut_disjoint_ok(
        core::hint::black_box(10),
        core::hint::black_box(20),
        core::hint::black_box(30),
    )
}

pub fn miri_slice_sibling_reborrow_write_ub() -> u8 {
    tb_slice_sibling_reborrow_write_ub(core::hint::black_box(10), core::hint::black_box(20))
}

pub fn miri_reborrow_child_write_preserves_parent_raw_ok() -> u8 {
    tb_reborrow_child_write_preserves_parent_raw_ok(core::hint::black_box(5))
}

pub fn miri_parent_write_disables_child_reborrow_raw_ub() -> u8 {
    tb_parent_write_disables_child_reborrow_raw_ub(core::hint::black_box(5))
}
"#;

fn s_u8(v: u8) -> LeanVal {
    scalar_val(LeanIntWidth::I8, u128::from(v))
}

fn box_u8_arg(alloc_id: u64) -> LeanVal {
    LeanVal::BoxPtr {
        ptr: LeanPtrVal { alloc_id: Some(alloc_id), offset_bytes: 0, width: LeanIntWidth::Isize },
        len: None,
    }
}

fn alloc_u8(id: u64, mutability: LeanMutability, value: u8) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 0,
        mutability,
        bytes: le_bytes_with_prov(&[value], None),
        live: true,
    }
}

#[derive(Clone, Copy)]
enum TbProbeKind {
    /// Miri returns `u8`; Lean `evalStepTbWith` returns `.scalar u8`.
    OkU8(u8),
    /// Miri returns `u8` (extracted from tuple); Lean `evalStepTbWith` returns
    /// a tuple whose last field is `.scalar u8`.
    OkTupleLastU8(u8),
    /// Both Miri (`-Zmiri-tree-borrows`) and Lean `evalStepTbWith` fault UB.
    Ub,
    /// Miri (`-Zmiri-tree-borrows`) permits two untouched `Reserved` aliasing
    /// `Box` / `&` arguments when no write occurs, while Anneal's
    /// `initStateTbWith` conservatively rejects aliasing `Box` entry spans
    /// (`spansPairwiseDisjoint` + `implicitWrites = true`) as `.undefined`.
    ConservativeUbOkU8(u8),
}

#[test]
fn tree_borrows_v3_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-tb-v3-")
        .tempdir()
        .expect("create tree_borrows_v3 differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("tb_v3_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("tree_borrows_v3.rs");
    fs::write(&src_path, TB_V3_PROBE_DEFS).expect("write tree_borrows_v3.rs");

    let selected = [
        "tb_reserved_foreign_read_then_activate_ok",
        "tb_active_to_frozen_then_read_ok",
        "tb_active_to_frozen_then_write_ub",
        "tb_active_to_disabled_by_foreign_write_ub",
        "tb_reserved_to_disabled_by_foreign_write_ub",
        "tb_sibling_write_invalidates_reserved_ub",
        "tb_sibling_write_invalidates_active_ub",
        "tb_sibling_shared_reads_ok",
        "tb_sibling_disjoint_fields_ok",
        "tb_two_phase_method_borrow_ok",
        "tb_two_phase_foreign_write_ub",
        "tb_protector_child_write_ok",
        "tb_protector_foreign_write_mut_ub",
        "tb_protector_foreign_write_shared_ub",
        "tb_protector_foreign_read_then_write_ub",
        "tb_protector_dealloc_box_shared_ub",
        "tb_protector_dealloc_box_mut_ub",
        "tb_box_retag_pass_through_ok",
        "tb_box_two_args",
        "tb_box_and_shared_ref",
        "tb_box_and_mut_ref",
        "tb_raw_ptr_derived_from_mut_ref_ok",
        "tb_raw_ptr_derived_from_disabled_ref_ub",
        "tb_raw_ptr_derived_from_shared_ref_read_ok",
        "tb_raw_ptr_derived_from_shared_ref_write_ub",
        "tb_raw_ptr_sibling_disabled_write_ub",
        "tb_nested_protector_child_write_ok",
        "tb_nested_protector_foreign_write_ub",
        "tb_sibling_same_field_write_ub",
        "tb_slice_split_at_mut_disjoint_ok",
        "tb_slice_sibling_reborrow_write_ub",
        "tb_reborrow_child_write_preserves_parent_raw_ok",
        "tb_parent_write_disables_child_reborrow_raw_ub",
    ];
    let compiled = env.capture_and_compile_tb_v3(&cap_dir, "tree_borrows_v3", &src_path, &selected);

    let q1 = |v: u8| LeanQuery { args: vec![s_u8(v)], caller_mem: vec![] };
    let q2 = |a: u8, b: u8| LeanQuery { args: vec![s_u8(a), s_u8(b)], caller_mem: vec![] };
    let q3 = |a: u8, b: u8, c: u8| LeanQuery {
        args: vec![s_u8(a), s_u8(b), s_u8(c)],
        caller_mem: vec![],
    };

    let q_box_pass_ok = LeanQuery {
        args: vec![box_u8_arg(2), s_u8(42)],
        caller_mem: vec![alloc_u8(2, LeanMutability::Mut, 12)],
    };
    let q_box_two_disjoint = LeanQuery {
        args: vec![box_u8_arg(2), box_u8_arg(3), s_u8(30)],
        caller_mem: vec![alloc_u8(2, LeanMutability::Mut, 1), alloc_u8(3, LeanMutability::Mut, 2)],
    };
    let q_box_two_aliased = LeanQuery {
        args: vec![box_u8_arg(2), box_u8_arg(2), s_u8(30)],
        caller_mem: vec![alloc_u8(2, LeanMutability::Mut, 5)],
    };
    let q_box_ref_disjoint = LeanQuery {
        args: vec![box_u8_arg(2), ptr_arg(Some(3), 0)],
        caller_mem: vec![
            alloc_u8(2, LeanMutability::Mut, 10),
            alloc_u8(3, LeanMutability::Shared, 32),
        ],
    };
    let q_box_ref_aliased = LeanQuery {
        args: vec![box_u8_arg(2), ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_u8(2, LeanMutability::Mut, 10)],
    };
    let q_box_mut_ref_disjoint = LeanQuery {
        args: vec![box_u8_arg(2), ptr_arg(Some(3), 0)],
        caller_mem: vec![
            alloc_u8(2, LeanMutability::Mut, 10),
            alloc_u8(3, LeanMutability::Mut, 41),
        ],
    };
    let q_box_mut_ref_aliased = LeanQuery {
        args: vec![box_u8_arg(2), ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_u8(2, LeanMutability::Mut, 10)],
    };
    let q_prot_dealloc_box_shared = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), box_u8_arg(2)],
        caller_mem: vec![alloc_u8(2, LeanMutability::Mut, 7)],
    };
    let q_prot_dealloc_box_mut = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), box_u8_arg(2)],
        caller_mem: vec![alloc_u8(2, LeanMutability::Mut, 7)],
    };

    let probes: [(&str, &str, LeanQuery, TbProbeKind); 36] = [
        // 1. Reserved -> Active -> Disabled / Frozen
        (
            "reserved_foreign_read_then_activate_ok",
            "tb_reserved_foreign_read_then_activate_ok",
            q2(15, 27),
            TbProbeKind::OkU8(42),
        ),
        (
            "active_to_frozen_then_read_ok",
            "tb_active_to_frozen_then_read_ok",
            q2(5, 21),
            TbProbeKind::OkU8(42),
        ),
        (
            "active_to_frozen_then_write_ub",
            "tb_active_to_frozen_then_write_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        (
            "active_to_disabled_by_foreign_write_ub",
            "tb_active_to_disabled_by_foreign_write_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        (
            "reserved_to_disabled_by_foreign_write_ub",
            "tb_reserved_to_disabled_by_foreign_write_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        // 2. Sibling borrow invalidation
        (
            "sibling_write_invalidates_reserved_ub",
            "tb_sibling_write_invalidates_reserved_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        (
            "sibling_write_invalidates_active_ub",
            "tb_sibling_write_invalidates_active_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        ("sibling_shared_reads_ok", "tb_sibling_shared_reads_ok", q1(21), TbProbeKind::OkU8(42)),
        (
            "sibling_disjoint_fields_ok",
            "tb_sibling_disjoint_fields_ok",
            q2(10, 20),
            TbProbeKind::OkU8(33),
        ),
        // 3. Two-phase borrows
        (
            "two_phase_method_borrow_ok",
            "tb_two_phase_method_borrow_ok",
            q1(19),
            TbProbeKind::OkU8(38),
        ),
        ("two_phase_foreign_write_ub", "tb_two_phase_foreign_write_ub", q1(19), TbProbeKind::Ub),
        // 4. FnEntry / FnExit protectors
        (
            "protector_child_write_ok",
            "tb_protector_child_write_ok",
            q2(10, 20),
            TbProbeKind::OkU8(34),
        ),
        (
            "protector_foreign_write_mut_ub",
            "tb_protector_foreign_write_mut_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        (
            "protector_foreign_write_shared_ub",
            "tb_protector_foreign_write_shared_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        (
            "protector_foreign_read_then_write_ub",
            "tb_protector_foreign_read_then_write_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        (
            "protector_dealloc_box_shared_ub",
            "tb_protector_dealloc_box_shared_ub",
            q_prot_dealloc_box_shared,
            TbProbeKind::Ub,
        ),
        (
            "protector_dealloc_box_mut_ub",
            "tb_protector_dealloc_box_mut_ub",
            q_prot_dealloc_box_mut,
            TbProbeKind::Ub,
        ),
        // 5. Box / Unique retags
        (
            "box_retag_pass_through_ok",
            "tb_box_retag_pass_through_ok",
            q_box_pass_ok,
            TbProbeKind::OkTupleLastU8(42),
        ),
        (
            "box_two_args_disjoint_ok",
            "tb_box_two_args",
            q_box_two_disjoint,
            TbProbeKind::OkTupleLastU8(30),
        ),
        (
            "box_two_args_aliased_ub",
            "tb_box_two_args",
            q_box_two_aliased,
            TbProbeKind::ConservativeUbOkU8(30),
        ),
        (
            "box_and_shared_ref_disjoint_ok",
            "tb_box_and_shared_ref",
            q_box_ref_disjoint,
            TbProbeKind::OkTupleLastU8(32),
        ),
        (
            "box_and_shared_ref_aliased_ub",
            "tb_box_and_shared_ref",
            q_box_ref_aliased,
            TbProbeKind::ConservativeUbOkU8(10),
        ),
        (
            "box_and_mut_ref_disjoint_ok",
            "tb_box_and_mut_ref",
            q_box_mut_ref_disjoint,
            TbProbeKind::OkTupleLastU8(42),
        ),
        (
            "box_and_mut_ref_aliased_ub",
            "tb_box_and_mut_ref",
            q_box_mut_ref_aliased,
            TbProbeKind::Ub,
        ),
        // 6. Raw-pointer derived-tag invalidation
        (
            "raw_ptr_derived_from_mut_ref_ok",
            "tb_raw_ptr_derived_from_mut_ref_ok",
            q2(11, 31),
            TbProbeKind::OkU8(42),
        ),
        (
            "raw_ptr_derived_from_disabled_ref_ub",
            "tb_raw_ptr_derived_from_disabled_ref_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        (
            "raw_ptr_derived_from_shared_ref_read_ok",
            "tb_raw_ptr_derived_from_shared_ref_read_ok",
            q1(73),
            TbProbeKind::OkU8(73),
        ),
        (
            "raw_ptr_derived_from_shared_ref_write_ub",
            "tb_raw_ptr_derived_from_shared_ref_write_ub",
            q1(73),
            TbProbeKind::Ub,
        ),
        (
            "raw_ptr_sibling_disabled_write_ub",
            "tb_raw_ptr_sibling_disabled_write_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        (
            "nested_protector_child_write_ok",
            "tb_nested_protector_child_write_ok",
            q1(35),
            TbProbeKind::OkU8(42),
        ),
        (
            "nested_protector_foreign_write_ub",
            "tb_nested_protector_foreign_write_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
        (
            "sibling_same_field_write_ub",
            "tb_sibling_same_field_write_ub",
            q2(10, 20),
            TbProbeKind::Ub,
        ),
        (
            "slice_split_at_mut_disjoint_ok",
            "tb_slice_split_at_mut_disjoint_ok",
            q3(10, 20, 30),
            TbProbeKind::OkU8(43),
        ),
        (
            "slice_sibling_reborrow_write_ub",
            "tb_slice_sibling_reborrow_write_ub",
            q2(10, 20),
            TbProbeKind::Ub,
        ),
        (
            "reborrow_child_write_preserves_parent_raw_ok",
            "tb_reborrow_child_write_preserves_parent_raw_ok",
            q1(5),
            TbProbeKind::OkU8(77),
        ),
        (
            "parent_write_disables_child_reborrow_raw_ub",
            "tb_parent_write_disables_child_reborrow_raw_ub",
            q1(5),
            TbProbeKind::Ub,
        ),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_TB_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            TbProbeKind::OkU8(bits) => format!(
                "isScalarTb {} {bits} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::I8).0,
            ),
            TbProbeKind::OkTupleLastU8(bits) => format!(
                "isTupleLastScalarTb {} {bits} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::I8).0,
            ),
            TbProbeKind::Ub | TbProbeKind::ConservativeUbOkU8(_) => {
                format!("isUbTb (runCaseTb prog_{func} {q_lit})")
            }
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "TreeBorrowsV3Matrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("tree_borrows_v3_miri.rs");
    fs::write(&miri_src_path, format!("{TB_V3_PROBE_DEFS}\n{TB_V3_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                TbProbeKind::OkU8(v)
                | TbProbeKind::OkTupleLastU8(v)
                | TbProbeKind::ConservativeUbOkU8(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) }),
                ),
                TbProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri (-Zmiri-tree-borrows) batch for Tree Borrows v3 probes");

    for (id, _, _, kind) in &probes {
        let (lean_leg, intentional_conservative_ub, expected_disp) = match *kind {
            TbProbeKind::OkU8(v) | TbProbeKind::OkTupleLastU8(v) => (
                LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: IntKind::U8,
                    bits: u128::from(v),
                })),
                false,
                ThreeWayDisposition::MirrorLag,
            ),
            TbProbeKind::Ub => (
                LegOutcome::Ub("lean_kernel_tb_v3_ub".into()),
                false,
                ThreeWayDisposition::MirrorLag,
            ),
            TbProbeKind::ConservativeUbOkU8(_) => (
                LegOutcome::Ub("lean_kernel_tb_v3_conservative_ub".into()),
                true,
                ThreeWayDisposition::ConservativeUb,
            ),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        // `anneal-mir-eval` does not yet implement Profile v3 Tree Borrows, so
        // cross-check in live two-way Miri (`-Zmiri-tree-borrows`) == Lean
        // (`evalStepTbWith`, `decide +kernel`) mode (`MirrorLag` /
        // `ConservativeUb`).
        let mirror_leg = LegOutcome::Unsupported("mir_eval_tb_v3_lag".into());
        let v = classify_three_way(
            &miri_leg,
            &lean_leg,
            &mirror_leg,
            true,
            intentional_conservative_ub,
        );
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert_eq!(
            v.disposition, expected_disp,
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}
