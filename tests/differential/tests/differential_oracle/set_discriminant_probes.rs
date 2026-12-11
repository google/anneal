// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri (`-Zmiri-tree-borrows`) + Lean Profile v2 & Tree Borrows v3
//! `decide +kernel` differential probes for `StatementKind::SetDiscriminant`:
//!
//! 1. Direct-tag payload enums (`#[repr(C, u8)]`, signed `#[repr(i16)]`):
//!    in-place payload write followed by `SetDiscriminant` writes only the tag
//!    bytes and preserves payload bytes; `SetDiscriminant` on an uninitialized
//!    local followed by `Rvalue::Discriminant` succeeds without reading the
//!    uninitialized payload.
//! 2. Niche-encoded enums (`Option<NonZeroU32>`, `Option<bool>`): setting the
//!    niche variant (`None`) writes the niche value; setting the untagged
//!    variant (`Some`) validates that the in-place niche bytes decode to `Some`
//!    and faults UB (`InvalidNichedEnumVariantWritten` / uninit) otherwise.
//! 3. Single-variant and zero-sized enums (`Variants::Single`): setting
//!    variant 0 succeeds without clobbering payload bytes.
//! 4. UB negative controls: dangling/freed pointer, null pointer, misaligned
//!    base pointer (`CheckAlignMsg::BasedOn` even with 1-byte tag), read-only
//!    allocation write (`WriteToReadOnly`), and uninhabited enum variant
//!    (`UninhabitedEnumVariantWritten`) all agree `.fault .undefined` in Lean
//!    (v2 & TB v3) and UB in live Miri.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LegOutcome,
        ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, ptr_arg, render_lean_query_literal, width_str,
};

const BATCH_TB_PREAMBLE: &str = "\
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execProgTb :
    Nat → Program → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepTbWith p { bodyMeta := [] } 0 s with
    | .step s' => execProgTb n p s'
    | other => some other

private noncomputable def runCaseTb (p : Program) (q : Query) :
    Option (StepResult StateTb TerminalOut) :=
  let p3 : Program := { p with mirProfileVersion := 3 }
  match initStateTbWith p3 { bodyMeta := [] } q with
  | .error k => some (.fault k)
  | .ok s0 => execProgTb 256 p3 s0

private noncomputable def isScalarTb (w : IntWidth) (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isUbTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .undefined) => true
  | _ => false
";

const SET_DISCR_ENTRIES_LEAN: &str = r#"
import Trusted.MirAst
import Trusted.MirModel

open Trusted.MirAst

private def sdU8 : MirTy := .int .i8 false
private def sdU16 : MirTy := .int .i16 false
private def sdI16 : MirTy := .int .i16 true
private def sdU32 : MirTy := .int .i32 false
private def sdIsize : MirTy := .int .isize true
private def sdNzU32 : MirTy := .nonZero .i32 false

-- #[repr(C, u8)] enum DirectEnum { A(u32), B(u32) } (size 8, align 4, tag u8 @ 0, payload u32 @ 4)
private def sdDirectTy : MirTy :=
  .adtEnum ⟨101, 8, 2, .i8, false, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨102, 8, 2, [4]⟩ [sdU32],
     .struct_ ⟨103, 8, 2, [4]⟩ [sdU32]]

-- #[repr(i16)] enum SignedTag { Neg(u8) = -2, Pos(u8) = 300 } (size 4, align 2, tag i16 @ 0, payload u8 @ 2)
private def sdSignedTy : MirTy :=
  .adtEnum ⟨104, 4, 1, .i16, true, [65534, 300], 0, .i16, true, 65534, 300, .direct⟩
    [.struct_ ⟨105, 4, 1, [2]⟩ [sdU8],
     .struct_ ⟨106, 4, 1, [2]⟩ [sdU8]]

-- Option<NonZeroU32> (size 4, align 4, niche 0 = None, untagged 1 = Some)
private def sdOptNzTy : MirTy :=
  .adtEnum ⟨107, 4, 2, .isize, true, [0, 1], 0, .i32, false, 0, 4294967295, .niche 1 0 0 0⟩
    [.struct_ ⟨108, 4, 2, []⟩ [],
     .struct_ ⟨109, 4, 2, [0]⟩ [sdNzU32]]

-- Option<bool> (MirTy.option .bool, size 1, align 1, niche 2 = None, untagged 1 = Some)
private def sdOptBoolTy : MirTy := .option .bool

-- enum Single { Only(u32) } (Variants::Single { index: 0 }, size 4, align 4)
private def sdSingleTy : MirTy :=
  .adtEnum ⟨110, 4, 2, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨111, 4, 2, [0]⟩ [sdU32]]

-- enum ZstOnly { Only } (fieldless 1-variant ZST)
private def sdZstOnlyTy : MirTy :=
  .enum ⟨112, .isize, true, .zeroSized, [0]⟩

-- enum Uninhab { Live(u8), Dead(!) }
private def sdUninhabTy : MirTy :=
  .adtEnum ⟨113, 2, 0, .i8, false, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨114, 2, 0, [1]⟩ [sdU8],
     .struct_ ⟨115, 2, 0, [0]⟩ [.never]]

-- 0: direct_inplace_payload_preserved(p: *mut DirectEnum) -> u32
-- Sets discriminant to 1 on *p (which already holds payload 42u32 at offset 4),
-- then reads Discriminant(*p) (1) * 100 + ((*p) as B).0 (42) = 142.
private def body_direct_inplace : Body := {
  argumentCount := 1
  locals := [sdU32, .rawPtr .mut sdDirectTy, sdU8, sdU32, sdU32, sdU32]
  isUnsafe := true
  identity := "rust-path-v1::direct_inplace"
  basicBlocks := [{
    statements := [
      .setDiscriminant ⟨1, [.deref]⟩ 1,
      .assign ⟨2, []⟩ (.discriminant ⟨1, [.deref]⟩),
      .assign ⟨3, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) sdU32),
      .assign ⟨4, []⟩ (.binaryOp .mul (.copy ⟨3, []⟩)
        (.constant ⟨sdU32, .scalar (BitVec.ofNat 128 100)⟩)),
      .assign ⟨5, []⟩ (.use (.copy ⟨1, [.deref, .downcast 1, .field 0 sdU32]⟩)),
      .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨4, []⟩) (.copy ⟨5, []⟩))
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 1: direct_uninit_payload_discr_read() -> u8
-- StorageLive(_1); SetDiscriminant(_1, 1); _0 = Discriminant(_1);
private def body_direct_uninit_discr : Body := {
  argumentCount := 0
  locals := [sdU8, sdDirectTy]
  isUnsafe := false
  identity := "rust-path-v1::direct_uninit_discr"
  basicBlocks := [{
    statements := [
      .storageLive 1,
      .setDiscriminant ⟨1, []⟩ 1,
      .assign ⟨0, []⟩ (.discriminant ⟨1, []⟩),
      .storageDead 1
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 2: direct_signed_i16_tag() -> u16
-- StorageLive(_1); SetDiscriminant(_1, 0); _2 = Discriminant(_1) : i16; _0 = _2 as u16
private def body_signed_i16 : Body := {
  argumentCount := 0
  locals := [sdU16, sdSignedTy, sdI16]
  isUnsafe := false
  identity := "rust-path-v1::signed_i16"
  basicBlocks := [{
    statements := [
      .storageLive 1,
      .setDiscriminant ⟨1, []⟩ 0,
      .assign ⟨2, []⟩ (.discriminant ⟨1, []⟩),
      .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) sdU16),
      .storageDead 1
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 3: niche_opt_nz_set_none(p: *mut Option<NonZeroU32>) -> u8
-- SetDiscriminant(*p, 0); d = Discriminant(*p); return d as u8 (0)
private def body_opt_nz_set_none : Body := {
  argumentCount := 1
  locals := [sdU8, .rawPtr .mut sdOptNzTy, sdIsize]
  isUnsafe := true
  identity := "rust-path-v1::opt_nz_set_none"
  basicBlocks := [{
    statements := [
      .setDiscriminant ⟨1, [.deref]⟩ 0,
      .assign ⟨2, []⟩ (.discriminant ⟨1, [.deref]⟩),
      .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) sdU8)
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 4: niche_opt_nz_set_some(p: *mut Option<NonZeroU32>) -> u32
-- SetDiscriminant(*p, 1); validate ((*p) as Some).0 : NonZeroU32, then read *(p as *const u32) -> u32
private def body_opt_nz_set_some : Body := {
  argumentCount := 1
  locals := [sdU32, .rawPtr .mut sdOptNzTy, sdNzU32, .rawPtr .shared sdU32]
  isUnsafe := true
  identity := "rust-path-v1::opt_nz_set_some"
  basicBlocks := [{
    statements := [
      .setDiscriminant ⟨1, [.deref]⟩ 1,
      .assign ⟨2, []⟩ (.use (.copy ⟨1, [.deref, .downcast 1, .field 0 sdNzU32]⟩)),
      .assign ⟨3, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr .shared sdU32)),
      .assign ⟨0, []⟩ (.use (.copy ⟨3, [.deref]⟩))
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 5: niche_opt_nz_uninit_some_ub() -> u8
-- StorageLive(_1); SetDiscriminant(_1, 1); -> UB (uninit niche)
private def body_opt_nz_uninit_some_ub : Body := {
  argumentCount := 0
  locals := [sdU8, sdOptNzTy]
  isUnsafe := false
  identity := "rust-path-v1::opt_nz_uninit_some_ub"
  basicBlocks := [{
    statements := [
      .storageLive 1,
      .setDiscriminant ⟨1, []⟩ 1,
      .assign ⟨0, []⟩ (.use (.constant ⟨sdU8, .scalar (BitVec.ofNat 128 1)⟩)),
      .storageDead 1
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 6: niche_opt_bool_set_none(p: *mut Option<bool>) -> u8
private def body_opt_bool_set_none : Body := {
  argumentCount := 1
  locals := [sdU8, .rawPtr .mut sdOptBoolTy, sdIsize]
  isUnsafe := true
  identity := "rust-path-v1::opt_bool_set_none"
  basicBlocks := [{
    statements := [
      .setDiscriminant ⟨1, [.deref]⟩ 0,
      .assign ⟨2, []⟩ (.discriminant ⟨1, [.deref]⟩),
      .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) sdU8)
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 7: niche_opt_bool_set_some(p: *mut Option<bool>) -> u8
private def body_opt_bool_set_some : Body := {
  argumentCount := 1
  locals := [sdU8, .rawPtr .mut sdOptBoolTy, .bool, sdOptBoolTy]
  isUnsafe := true
  identity := "rust-path-v1::opt_bool_set_some"
  basicBlocks := [{
    statements := [
      .setDiscriminant ⟨1, [.deref]⟩ 1,
      .assign ⟨3, []⟩ (.use (.copy ⟨1, [.deref]⟩)),
      .assign ⟨2, []⟩ (.use (.copy ⟨3, [.downcast 1, .field 0 .bool]⟩)),
      .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) sdU8)
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 8: single_variant_noop(p: *mut Single) -> u32
private def body_single_noop : Body := {
  argumentCount := 1
  locals := [sdU32, .rawPtr .mut sdSingleTy]
  isUnsafe := true
  identity := "rust-path-v1::single_noop"
  basicBlocks := [{
    statements := [
      .setDiscriminant ⟨1, [.deref]⟩ 0,
      .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .downcast 0, .field 0 sdU32]⟩))
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 9: zst_single_enum() -> u8
private def body_zst_single : Body := {
  argumentCount := 0
  locals := [sdU8, sdZstOnlyTy]
  isUnsafe := false
  identity := "rust-path-v1::zst_single"
  basicBlocks := [{
    statements := [
      .storageLive 1,
      .setDiscriminant ⟨1, []⟩ 0,
      .assign ⟨0, []⟩ (.use (.constant ⟨sdU8, .scalar (BitVec.ofNat 128 7)⟩)),
      .storageDead 1
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 10: direct_ptr_set_only(p: *mut DirectEnum) -> u8
private def body_direct_ptr_set_only : Body := {
  argumentCount := 1
  locals := [sdU8, .rawPtr .mut sdDirectTy]
  isUnsafe := true
  identity := "rust-path-v1::direct_ptr_set_only"
  basicBlocks := [{
    statements := [
      .setDiscriminant ⟨1, [.deref]⟩ 1,
      .assign ⟨0, []⟩ (.use (.constant ⟨sdU8, .scalar (BitVec.ofNat 128 9)⟩))
    ]
    terminator := .return_
    cleanup := false
  }]
}

-- 11: uninhabited_variant_ub() -> u8
private def body_uninhabited_ub : Body := {
  argumentCount := 0
  locals := [sdU8, sdUninhabTy]
  isUnsafe := false
  identity := "rust-path-v1::uninhabited_ub"
  basicBlocks := [{
    statements := [
      .storageLive 1,
      .setDiscriminant ⟨1, []⟩ 1,
      .assign ⟨0, []⟩ (.use (.constant ⟨sdU8, .scalar (BitVec.ofNat 128 1)⟩)),
      .storageDead 1
    ]
    terminator := .return_
    cleanup := false
  }]
}

private def setDiscrProgramBase : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [
    body_direct_inplace,
    body_direct_uninit_discr,
    body_signed_i16,
    body_opt_nz_set_none,
    body_opt_nz_set_some,
    body_opt_nz_uninit_some_ub,
    body_opt_bool_set_none,
    body_opt_bool_set_some,
    body_single_noop,
    body_zst_single,
    body_direct_ptr_set_only,
    body_uninhabited_ub
  ]
}

def prog_direct_inplace : Program := { setDiscrProgramBase with entryDefId := 0 }
def prog_direct_uninit_discr : Program := { setDiscrProgramBase with entryDefId := 1 }
def prog_signed_i16 : Program := { setDiscrProgramBase with entryDefId := 2 }
def prog_opt_nz_set_none : Program := { setDiscrProgramBase with entryDefId := 3 }
def prog_opt_nz_set_some : Program := { setDiscrProgramBase with entryDefId := 4 }
def prog_opt_nz_uninit_some_ub : Program := { setDiscrProgramBase with entryDefId := 5 }
def prog_opt_bool_set_none : Program := { setDiscrProgramBase with entryDefId := 6 }
def prog_opt_bool_set_some : Program := { setDiscrProgramBase with entryDefId := 7 }
def prog_single_noop : Program := { setDiscrProgramBase with entryDefId := 8 }
def prog_zst_single : Program := { setDiscrProgramBase with entryDefId := 9 }
def prog_direct_ptr_set_only : Program := { setDiscrProgramBase with entryDefId := 10 }
def prog_uninhabited_ub : Program := { setDiscrProgramBase with entryDefId := 11 }
"#;

const SET_DISCR_MIRI_SRC: &str = r#"
#![feature(custom_mir, core_intrinsics, never_type)]
#![allow(internal_features)]

use core::intrinsics::mir::*;
use core::mem::MaybeUninit;
use core::num::NonZeroU32;

#[repr(C, u8)]
#[derive(Copy, Clone)]
pub enum DirectEnum {
    A(u32) = 0,
    B(u32) = 1,
}

#[repr(i16)]
#[derive(Copy, Clone)]
pub enum SignedTag {
    Neg(u8) = -2,
    Pos(u8) = 300,
}

#[derive(Copy, Clone)]
pub enum Single {
    Only(u32),
}

#[derive(Copy, Clone)]
pub enum ZstOnly {
    Only,
}

#[derive(Copy, Clone)]
pub enum Uninhab {
    Live(u8),
    Dead(!),
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
unsafe fn cmir_set_direct_1(p: *mut DirectEnum) {
    mir! {
        {
            SetDiscriminant(*p, 1);
            Return()
        }
    }
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn cmir_direct_uninit_discr() -> u8 {
    mir! {
        let e: DirectEnum;
        let d: u8;
        {
            StorageLive(e);
            SetDiscriminant(e, 1);
            d = Discriminant(e);
            RET = d;
            StorageDead(e);
            Return()
        }
    }
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn cmir_signed_i16() -> u16 {
    mir! {
        let s: SignedTag;
        let d: i16;
        {
            StorageLive(s);
            SetDiscriminant(s, 0);
            d = Discriminant(s);
            RET = d as u16;
            StorageDead(s);
            Return()
        }
    }
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
unsafe fn cmir_set_opt_nz_0(p: *mut Option<NonZeroU32>) {
    mir! {
        {
            SetDiscriminant(*p, 0);
            Return()
        }
    }
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
unsafe fn cmir_set_opt_nz_1(p: *mut Option<NonZeroU32>) {
    mir! {
        {
            SetDiscriminant(*p, 1);
            Return()
        }
    }
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn cmir_opt_nz_uninit_some_ub() -> u8 {
    mir! {
        let o: Option<NonZeroU32>;
        {
            StorageLive(o);
            SetDiscriminant(o, 1);
            RET = 1;
            StorageDead(o);
            Return()
        }
    }
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
unsafe fn cmir_set_opt_bool_0(p: *mut Option<bool>) {
    mir! {
        {
            SetDiscriminant(*p, 0);
            Return()
        }
    }
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
unsafe fn cmir_set_opt_bool_1(p: *mut Option<bool>) {
    mir! {
        {
            SetDiscriminant(*p, 1);
            Return()
        }
    }
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
unsafe fn cmir_set_single_0(p: *mut Single) {
    mir! {
        {
            SetDiscriminant(*p, 0);
            Return()
        }
    }
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn cmir_zst_single() -> u8 {
    mir! {
        let z: ZstOnly;
        {
            StorageLive(z);
            SetDiscriminant(z, 0);
            RET = 7;
            StorageDead(z);
            Return()
        }
    }
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn cmir_uninhabited_ub() -> u8 {
    mir! {
        let u: Uninhab;
        {
            StorageLive(u);
            SetDiscriminant(u, 1);
            RET = 1;
            StorageDead(u);
            Return()
        }
    }
}

pub fn miri_direct_inplace_payload_preserved() -> u32 {
    let mut slot = MaybeUninit::<DirectEnum>::uninit();
    unsafe {
        // Write payload 42u32 in-place at offset 4, then SetDiscriminant(_, 1).
        let base = slot.as_mut_ptr() as *mut u8;
        (base.add(4) as *mut u32).write(core::hint::black_box(42));
        cmir_set_direct_1(slot.as_mut_ptr());
        match slot.assume_init() {
            DirectEnum::A(v) => v,
            DirectEnum::B(v) => 100 + v,
        }
    }
}

pub fn miri_direct_uninit_payload_discr_read() -> u8 {
    cmir_direct_uninit_discr()
}

pub fn miri_direct_signed_i16_tag() -> u16 {
    cmir_signed_i16()
}

pub fn miri_niche_opt_nz_set_none() -> u8 {
    let mut o: Option<NonZeroU32> = core::hint::black_box(NonZeroU32::new(7));
    unsafe {
        cmir_set_opt_nz_0(&raw mut o);
    }
    match o {
        None => 0,
        Some(_) => 1,
    }
}

pub fn miri_niche_opt_nz_inplace_some_ok() -> u32 {
    let mut slot = MaybeUninit::<Option<NonZeroU32>>::uninit();
    unsafe {
        (slot.as_mut_ptr() as *mut u32).write(core::hint::black_box(7));
        cmir_set_opt_nz_1(slot.as_mut_ptr());
        match slot.assume_init() {
            Some(nz) => nz.get(),
            None => 0,
        }
    }
}

pub fn miri_niche_opt_nz_some_on_none_ub() -> u32 {
    let mut o: Option<NonZeroU32> = core::hint::black_box(None);
    unsafe {
        cmir_set_opt_nz_1(&raw mut o);
    }
    1
}

pub fn miri_niche_opt_nz_some_on_uninit_ub() -> u8 {
    cmir_opt_nz_uninit_some_ub()
}

pub fn miri_niche_opt_bool_set_none() -> u8 {
    let mut o: Option<bool> = core::hint::black_box(Some(true));
    unsafe {
        cmir_set_opt_bool_0(&raw mut o);
    }
    match o {
        None => 0,
        Some(_) => 1,
    }
}

pub fn miri_niche_opt_bool_some_ok() -> u8 {
    let mut o: Option<bool> = core::hint::black_box(Some(true));
    unsafe {
        cmir_set_opt_bool_1(&raw mut o);
    }
    match o {
        Some(true) => 1,
        Some(false) => 0,
        None => 2,
    }
}

pub fn miri_niche_opt_bool_some_on_none_ub() -> u8 {
    let mut o: Option<bool> = core::hint::black_box(None);
    unsafe {
        cmir_set_opt_bool_1(&raw mut o);
    }
    1
}

pub fn miri_single_variant_noop_ok() -> u32 {
    let mut s = core::hint::black_box(Single::Only(99));
    unsafe {
        cmir_set_single_0(&raw mut s);
    }
    match s {
        Single::Only(v) => v,
    }
}

pub fn miri_zst_single_enum_ok() -> u8 {
    cmir_zst_single()
}

#[inline(never)]
fn make_dangling_direct() -> *mut DirectEnum {
    let mut local = DirectEnum::A(1);
    &raw mut local
}

pub fn miri_ub_dangling_ptr() -> u8 {
    let p = make_dangling_direct();
    unsafe {
        cmir_set_direct_1(core::hint::black_box(p));
    }
    9
}

pub fn miri_ub_null_ptr() -> u8 {
    unsafe {
        cmir_set_direct_1(core::hint::black_box(core::ptr::null_mut()));
    }
    9
}

pub fn miri_ub_misaligned_ptr() -> u8 {
    let mut buf: [u32; 3] = core::hint::black_box([0, 0, 0]);
    let p = unsafe { (buf.as_mut_ptr() as *mut u8).add(1) as *mut DirectEnum };
    unsafe {
        cmir_set_direct_1(p);
    }
    9
}

pub fn miri_ub_readonly_alloc() -> u8 {
    static RO: DirectEnum = DirectEnum::A(5);
    let p = (&raw const RO) as *mut DirectEnum;
    unsafe {
        cmir_set_direct_1(core::hint::black_box(p));
    }
    9
}

pub fn miri_ub_uninhabited_variant() -> u8 {
    cmir_uninhabited_ub()
}
"#;

fn alloc_direct(id: u64, mutability: LeanMutability, live: bool, tag: Option<u8>, payload: u32) -> LeanAllocation {
    let mut bytes = Vec::with_capacity(12);
    bytes.push(match tag {
        Some(b) => LeanAllocByte::Init { byte: b, prov: None },
        None => LeanAllocByte::Uninit,
    });
    bytes.extend([LeanAllocByte::Uninit, LeanAllocByte::Uninit, LeanAllocByte::Uninit]);
    bytes.extend(le_bytes_with_prov(&payload.to_le_bytes(), None));
    bytes.extend([LeanAllocByte::Uninit; 4]);
    LeanAllocation { alloc_id: id, align_log2: 2, mutability, bytes, live }
}

fn alloc_u32(id: u64, val: u32) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 2,
        mutability: LeanMutability::Mut,
        bytes: le_bytes_with_prov(&val.to_le_bytes(), None),
        live: true,
    }
}

fn alloc_u8(id: u64, val: u8) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 0,
        mutability: LeanMutability::Mut,
        bytes: vec![LeanAllocByte::Init { byte: val, prov: None }],
        live: true,
    }
}

#[test]
fn set_discriminant_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-set-discriminant-")
        .tempdir()
        .expect("create set_discriminant differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let lean_dir = work_dir.join("set_discr_lean");
    let olean_dir = lean_dir.join("olean");
    fs::create_dir_all(&olean_dir).expect("create olean dir");

    let entries_lean = lean_dir.join("Entries.lean");
    fs::write(&entries_lean, SET_DISCR_ENTRIES_LEAN).expect("write Entries.lean");
    let lean_path =
        env.lean_session.lean_path_with(Some(&olean_dir)).expect("build LEAN_PATH");
    env.compile_lean_to_olean(
        &lean_dir,
        &lean_dir,
        &lean_path,
        &entries_lean,
        &olean_dir.join("Entries.olean"),
    );

    #[derive(Clone, Copy)]
    enum ProbeKind {
        OkU8(u8),
        OkU16(u16),
        OkU32(u32),
        Ub,
    }

    let q_empty = LeanQuery { args: vec![], caller_mem: vec![] };
    let q_direct_inplace = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_direct(2, LeanMutability::Mut, true, None, 42)],
    };
    let q_opt_nz_7 = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_u32(2, 7)],
    };
    let q_opt_nz_0 = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_u32(2, 0)],
    };
    let q_opt_bool_true = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_u8(2, 1)],
    };
    let q_opt_bool_none = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_u8(2, 2)],
    };
    let q_single_99 = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_u32(2, 99)],
    };
    let q_dangling = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_direct(2, LeanMutability::Mut, false, Some(0), 1)],
    };
    let q_null = LeanQuery { args: vec![ptr_arg(None, 0)], caller_mem: vec![] };
    let q_misaligned = LeanQuery {
        args: vec![ptr_arg(Some(2), 1)],
        caller_mem: vec![alloc_direct(2, LeanMutability::Mut, true, Some(0), 0)],
    };
    let q_readonly = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_direct(2, LeanMutability::Shared, true, Some(0), 5)],
    };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 17] = [
        (
            "direct_inplace_payload_preserved",
            "direct_inplace",
            q_direct_inplace,
            ProbeKind::OkU32(142),
        ),
        (
            "direct_uninit_payload_discr_read",
            "direct_uninit_discr",
            q_empty.clone(),
            ProbeKind::OkU8(1),
        ),
        (
            "direct_signed_i16_tag",
            "signed_i16",
            q_empty.clone(),
            ProbeKind::OkU16(0xFFFE),
        ),
        (
            "niche_opt_nz_set_none",
            "opt_nz_set_none",
            q_opt_nz_7.clone(),
            ProbeKind::OkU8(0),
        ),
        (
            "niche_opt_nz_inplace_some_ok",
            "opt_nz_set_some",
            q_opt_nz_7,
            ProbeKind::OkU32(7),
        ),
        (
            "niche_opt_nz_some_on_none_ub",
            "opt_nz_set_some",
            q_opt_nz_0,
            ProbeKind::Ub,
        ),
        (
            "niche_opt_nz_some_on_uninit_ub",
            "opt_nz_uninit_some_ub",
            q_empty.clone(),
            ProbeKind::Ub,
        ),
        (
            "niche_opt_bool_set_none",
            "opt_bool_set_none",
            q_opt_bool_true.clone(),
            ProbeKind::OkU8(0),
        ),
        (
            "niche_opt_bool_some_ok",
            "opt_bool_set_some",
            q_opt_bool_true,
            ProbeKind::OkU8(1),
        ),
        (
            "niche_opt_bool_some_on_none_ub",
            "opt_bool_set_some",
            q_opt_bool_none,
            ProbeKind::Ub,
        ),
        (
            "single_variant_noop_ok",
            "single_noop",
            q_single_99,
            ProbeKind::OkU32(99),
        ),
        (
            "zst_single_enum_ok",
            "zst_single",
            q_empty.clone(),
            ProbeKind::OkU8(7),
        ),
        (
            "ub_dangling_ptr",
            "direct_ptr_set_only",
            q_dangling,
            ProbeKind::Ub,
        ),
        (
            "ub_null_ptr",
            "direct_ptr_set_only",
            q_null,
            ProbeKind::Ub,
        ),
        (
            "ub_misaligned_ptr",
            "direct_ptr_set_only",
            q_misaligned,
            ProbeKind::Ub,
        ),
        (
            "ub_readonly_alloc",
            "direct_ptr_set_only",
            q_readonly,
            ProbeKind::Ub,
        ),
        (
            "ub_uninhabited_variant",
            "uninhabited_ub",
            q_empty,
            ProbeKind::Ub,
        ),
    ];

    let mut batch_v2 = format!("{BATCH_LEAN_PREAMBLE}\n");
    let mut batch_tb = format!("{BATCH_TB_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let (check_v2, check_tb) = match *kind {
            ProbeKind::OkU8(bits) => (
                format!(
                    "isScalar {} {} (runCase prog_{func} {q_lit})",
                    width_str(LeanIntWidth::I8).0,
                    bits
                ),
                format!(
                    "isScalarTb {} {} (runCaseTb prog_{func} {q_lit})",
                    width_str(LeanIntWidth::I8).0,
                    bits
                ),
            ),
            ProbeKind::OkU16(bits) => (
                format!(
                    "isScalar {} {} (runCase prog_{func} {q_lit})",
                    width_str(LeanIntWidth::I16).0,
                    bits
                ),
                format!(
                    "isScalarTb {} {} (runCaseTb prog_{func} {q_lit})",
                    width_str(LeanIntWidth::I16).0,
                    bits
                ),
            ),
            ProbeKind::OkU32(bits) => (
                format!(
                    "isScalar {} {} (runCase prog_{func} {q_lit})",
                    width_str(LeanIntWidth::I32).0,
                    bits
                ),
                format!(
                    "isScalarTb {} {} (runCaseTb prog_{func} {q_lit})",
                    width_str(LeanIntWidth::I32).0,
                    bits
                ),
            ),
            ProbeKind::Ub => (
                format!("isUb (runCase prog_{func} {q_lit})"),
                format!("isUbTb (runCaseTb prog_{func} {q_lit})"),
            ),
        };
        batch_v2.push_str(&format!("theorem case_v2_{id} : {check_v2} = true := by decide +kernel\n"));
        batch_tb.push_str(&format!("theorem case_tb_{id} : {check_tb} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&lean_dir, &lean_path, "SetDiscrV2Matrix.lean", &batch_v2);
    env.check_lean_file(&lean_dir, &lean_path, "SetDiscrTbMatrix.lean", &batch_tb);

    let miri_src_path = work_dir.join("set_discriminant_miri.rs");
    fs::write(&miri_src_path, SET_DISCR_MIRI_SRC).expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::OkU8(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) }),
                ),
                ProbeKind::OkU16(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U16, bits: u128::from(v) }),
                ),
                ProbeKind::OkU32(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for set_discriminant probes");

    for (id, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::OkU8(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::OkU16(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U16,
                bits: u128::from(v),
            })),
            ProbeKind::OkU32(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U32,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let mirror_leg = LegOutcome::Unsupported("mir_eval_set_discriminant_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert_eq!(
            v.disposition,
            ThreeWayDisposition::MirrorLag,
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}
