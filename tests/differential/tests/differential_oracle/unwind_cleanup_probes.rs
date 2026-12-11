// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri (`-Zmiri-tree-borrows`, `-Cpanic=unwind`) + Lean `decide +kernel`
//! differential probes for `T2-20c` (`UnwindAction::Cleanup`, `UnwindResume`,
//! `UnwindTerminate(InCleanup)`, composite drop unwind chains, `Box::clone`
//! unwind cleanup, `UnwindAction::Unreachable` UB, and Tree Borrows v3
//! `FnEntry` protector release across unwinds):
//!
//! 1. Profile v2 (`NoAliasingV2`, `--panic=unwind`):
//!    - Single-frame normal return vs unwind cleanup drop (`&mut u32` mutation
//!      visible in `TerminalOut.unwound.callerMem`).
//!    - Multi-frame nested unwind through callee + caller cleanup blocks.
//!    - Double-panic in cleanup (`UnwindTerminate(InCleanup)`) -> `.aborted`
//!      (preserving pre-abort mutation; Miri reports `AbnormalAbort`).
//!    - `Box::clone` unwind cleanup (`PanicClone::clone` panics -> newly
//!      allocated heap buffer retired with zero leaked allocations).
//!    - `UnwindAction::Unreachable` on unwind -> `.fault .undefined` (kernel
//!      check).
//! 2. Profile v3 Tree Borrows (`--experimental-tree-borrows`,
//!    `--panic=unwind`):
//!    - Composite drop unwind (`Pair` with `Drop`+fields where `Pair::drop`
//!      panics, `Pair.a` panics, both panic -> `.aborted`; `[Elem; 3]` where
//!      elem `0` panics -> cleanup loop drops remaining elements).
//!    - TB v3 protector held during callee's own cleanup block (UB in both
//!      live Miri and Lean) vs released on `UnwindResume` before caller's
//!      cleanup block writes through an aliased raw pointer (valid `.unwound`
//!      in both live Miri and Lean).
//!    - `core::cell::Ref` / `RefMut` dropped in cleanup block under TB v3
//!      (`BorrowRef`/`BorrowRefMut` counter restored in `unwound.callerMem`).

#![forbid(unsafe_code)]

use std::{collections::BTreeMap, fs, path::PathBuf, process::Command};

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery, LeanVal, LegOutcome,
        ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case, observed_to_leg,
    render_lean_query_literal,
};

const UNWIND_V2_LEAN_PREAMBLE: &str = "\
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execProgV2 :
    Nat → Program → State → Option (StepResult State TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepV2 p s with
    | .step s' => execProgV2 n p s'
    | other => some other

private noncomputable def runCase (p : Program) (q : Query) :
    Option (StepResult State TerminalOut) :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => some (.fault .unsupported)
  | some body =>
    if !BodyStaticAdmittedV2 p body then some (.fault .unsupported)
    else match initStateV2 p q with
    | .error k => some (.fault k)
    | .ok s0 => execProgV2 256 p s0

private noncomputable def allocHasU32 (cm : CallerMemory) (aid : AllocId) (n : Nat) : Bool :=
  match findAllocation aid cm.allocations with
  | some a =>
    match a.bytes with
    | [.init b0 none, .init b1 none, .init b2 none, .init b3 none] =>
      Nat.beq b0.toNat (n % 256) &&
      Nat.beq b1.toNat ((n / 256) % 256) &&
      Nat.beq b2.toNat ((n / 65536) % 256) &&
      Nat.beq b3.toNat ((n / 16777216) % 256)
    | _ => false
  | none => false

private noncomputable def isReturnedU32WithAlloc (retVal : Nat) (aid : AllocId) (memVal : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    (match out.ret with
     | .scalar sv => IntWidth.beq sv.width .i32 && !sv.signed && (sv.bits == BitVec.ofNat 128 retVal)
     | _ => false) &&
    allocHasU32 out.callerMem aid memVal
  | _ => false

private noncomputable def isUnwoundWithAlloc (aid : AllocId) (memVal : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.unwound cm)) => allocHasU32 cm aid memVal
  | _ => false

private noncomputable def isUnwoundWithTwoAllocs (aid1 v1 aid2 v2 : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.unwound cm)) => allocHasU32 cm aid1 v1 && allocHasU32 cm aid2 v2
  | _ => false

private noncomputable def isReturnedWithTwoAllocs (retVal aid1 v1 aid2 v2 : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    (match out.ret with
     | .scalar sv => IntWidth.beq sv.width .i32 && !sv.signed && (sv.bits == BitVec.ofNat 128 retVal)
     | _ => false) &&
    allocHasU32 out.callerMem aid1 v1 && allocHasU32 out.callerMem aid2 v2
  | _ => false

private noncomputable def isAbortedWithAlloc (aid : AllocId) (memVal : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.aborted cm)) => allocHasU32 cm aid memVal
  | _ => false

private noncomputable def isUnwoundAllocCount (expectedCount : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.unwound cm)) => Nat.beq cm.allocations.length expectedCount
  | _ => false

private noncomputable def isReturnedU32 (retVal : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width .i32 && !sv.signed && (sv.bits == BitVec.ofNat 128 retVal)
    | _ => false
  | _ => false

private noncomputable def isReturnedBoxWithAllocCount (expectedCount : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    (match out.ret with
     | .boxPtr _ _ => true
     | _ => false) &&
    Nat.beq out.callerMem.allocations.length expectedCount
  | _ => false

private noncomputable def isUnwound : Option (StepResult State TerminalOut) → Bool
  | some (.done (.unwound _)) => true
  | _ => false

private noncomputable def isAborted : Option (StepResult State TerminalOut) → Bool
  | some (.done (.aborted _)) => true
  | _ => false

private noncomputable def isUnwoundWithAllocAndCount (aid : AllocId) (memVal expectedCount : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.unwound cm)) =>
    allocHasU32 cm aid memVal && Nat.beq cm.allocations.length expectedCount
  | _ => false

private noncomputable def isUnwoundWithTwoAllocsAndCount (aid1 v1 aid2 v2 expectedCount : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.unwound cm)) =>
    allocHasU32 cm aid1 v1 && allocHasU32 cm aid2 v2 && Nat.beq cm.allocations.length expectedCount
  | _ => false
";

const UNWIND_TB_V3_LEAN_PREAMBLE: &str = "\
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execProgTb :
    Nat → Program → TbProgramMeta → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _, _ => none
  | n + 1, p, pm, s =>
    match evalStepTbWith p pm 0 s with
    | .step s' => execProgTb n p pm s'
    | other => some other

private noncomputable def runCaseTb (p : Program) (q : Query) :
    Option (StepResult StateTb TerminalOut) :=
  match initStateTbWith p Captured.tbProgramMeta q with
  | .error k => some (.fault k)
  | .ok s0 => execProgTb 256 p Captured.tbProgramMeta s0

private noncomputable def allocHasU32 (cm : CallerMemory) (aid : AllocId) (n : Nat) : Bool :=
  match findAllocation aid cm.allocations with
  | some a =>
    match a.bytes with
    | [.init b0 none, .init b1 none, .init b2 none, .init b3 none] =>
      Nat.beq b0.toNat (n % 256) &&
      Nat.beq b1.toNat ((n / 256) % 256) &&
      Nat.beq b2.toNat ((n / 65536) % 256) &&
      Nat.beq b3.toNat ((n / 16777216) % 256)
    | _ => false
  | none => false

private noncomputable def allocHasI64 (cm : CallerMemory) (aid : AllocId) (bits : Nat) : Bool :=
  match findAllocation aid cm.allocations with
  | some a =>
    match a.bytes with
    | [.init b0 none, .init b1 none, .init b2 none, .init b3 none,
       .init b4 none, .init b5 none, .init b6 none, .init b7 none] =>
      Nat.beq b0.toNat (bits % 256) &&
      Nat.beq b1.toNat ((bits / 256) % 256) &&
      Nat.beq b2.toNat ((bits / 65536) % 256) &&
      Nat.beq b3.toNat ((bits / 16777216) % 256) &&
      Nat.beq b4.toNat ((bits / 4294967296) % 256) &&
      Nat.beq b5.toNat ((bits / 1099511627776) % 256) &&
      Nat.beq b6.toNat ((bits / 281474976710656) % 256) &&
      Nat.beq b7.toNat ((bits / 72057594037927936) % 256)
    | _ => false
  | none => false

private noncomputable def isReturnedU32WithAllocTb (retVal : Nat) (aid : AllocId) (memVal : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    (match out.ret with
     | .scalar sv => IntWidth.beq sv.width .i32 && !sv.signed && (sv.bits == BitVec.ofNat 128 retVal)
     | _ => false) &&
    allocHasU32 out.callerMem aid memVal
  | _ => false

private noncomputable def isUnwoundWithAllocTb (aid : AllocId) (memVal : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.unwound cm)) => allocHasU32 cm aid memVal
  | _ => false

private noncomputable def isAbortedWithAllocTb (aid : AllocId) (memVal : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.aborted cm)) => allocHasU32 cm aid memVal
  | _ => false

private noncomputable def isUnwoundWithI64Tb (aid : AllocId) (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.unwound cm)) => allocHasI64 cm aid bits
  | _ => false

private noncomputable def isUbTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .undefined) => true
  | _ => false
";

const UNWIND_V2_SRC: &str = r#"
extern crate alloc;
use alloc::boxed::Box;

#[inline(never)]
fn trigger_panic(cond: bool) {
    if cond {
        panic!("boom");
    }
}

pub struct Leaf {
    pub trap: bool,
}

impl Drop for Leaf {
    fn drop(&mut self) {
        if self.trap {
            panic!("leaf_drop");
        }
    }
}

pub struct Pair {
    pub a: Leaf,
    pub b: Leaf,
    pub trap_self: bool,
}

impl Drop for Pair {
    fn drop(&mut self) {
        if self.trap_self {
            panic!("pair_drop");
        }
    }
}

pub struct PanicClone {
    pub tag: u32,
}

impl Clone for PanicClone {
    fn clone(&self) -> Self {
        if self.tag == 0 {
            panic!("clone_boom");
        }
        PanicClone { tag: self.tag }
    }
}

fn nested_callee(inner_log: &mut u32, should_panic: bool) {
    let _inner = Leaf { trap: false };
    *inner_log = 2;
    trigger_panic(should_panic);
}

pub fn single_frame_cleanup(log: &mut u32, should_panic: bool, trap_drop: bool) -> u32 {
    let _g = Leaf { trap: trap_drop };
    *log = 3;
    trigger_panic(should_panic);
    11
}

pub fn multi_frame_cleanup(
    inner_log: &mut u32,
    outer_log: &mut u32,
    should_panic: bool,
    trap_outer_drop: bool,
) -> u32 {
    let _outer = Leaf { trap: trap_outer_drop };
    *outer_log = 5;
    nested_callee(inner_log, should_panic);
    22
}

pub fn composite_pair_drop_unwind(trap_self: bool, trap_a: bool, trap_b: bool) -> u32 {
    {
        let _p = Pair {
            a: Leaf { trap: trap_a },
            b: Leaf { trap: trap_b },
            trap_self,
        };
    }
    31
}

pub fn composite_array_drop_unwind(trap_0: bool, trap_2: bool) -> u32 {
    {
        let _arr = [
            Leaf { trap: trap_0 },
            Leaf { trap: false },
            Leaf { trap: trap_2 },
        ];
    }
    32
}

pub fn box_clone_unwind(b: &Box<PanicClone>) -> Box<PanicClone> {
    b.clone()
}
"#;

const UNWIND_V2_MIRI_WRAPPERS: &str = r#"
pub fn miri_single_frame_normal() -> u32 {
    let mut log = core::hint::black_box(0u32);
    let r = single_frame_cleanup(&mut log, core::hint::black_box(false), core::hint::black_box(false));
    assert_eq!(log, 3);
    r
}

pub fn miri_single_frame_unwind() -> u32 {
    let mut log = core::hint::black_box(0u32);
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        single_frame_cleanup(&mut log, core::hint::black_box(true), core::hint::black_box(false))
    }));
    assert!(res.is_err());
    log
}

pub fn miri_double_panic_in_cleanup() -> u32 {
    let mut log = core::hint::black_box(0u32);
    single_frame_cleanup(&mut log, core::hint::black_box(true), core::hint::black_box(true))
}

pub fn miri_multi_frame_normal() -> u32 {
    let mut inner = core::hint::black_box(0u32);
    let mut outer = core::hint::black_box(0u32);
    let r = multi_frame_cleanup(
        &mut inner,
        &mut outer,
        core::hint::black_box(false),
        core::hint::black_box(false),
    );
    assert_eq!(inner, 2);
    assert_eq!(outer, 5);
    r
}

pub fn miri_multi_frame_unwind() -> u32 {
    let mut inner = core::hint::black_box(0u32);
    let mut outer = core::hint::black_box(0u32);
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        multi_frame_cleanup(
            &mut inner,
            &mut outer,
            core::hint::black_box(true),
            core::hint::black_box(false),
        )
    }));
    assert!(res.is_err());
    inner * 10 + outer
}

pub fn miri_multi_frame_outer_double_panic() -> u32 {
    let mut inner = core::hint::black_box(0u32);
    let mut outer = core::hint::black_box(0u32);
    multi_frame_cleanup(
        &mut inner,
        &mut outer,
        core::hint::black_box(true),
        core::hint::black_box(true),
    )
}

pub fn miri_pair_normal() -> u32 {
    composite_pair_drop_unwind(
        core::hint::black_box(false),
        core::hint::black_box(false),
        core::hint::black_box(false),
    )
}

pub fn miri_pair_self_panics() -> u32 {
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        composite_pair_drop_unwind(
            core::hint::black_box(true),
            core::hint::black_box(false),
            core::hint::black_box(false),
        )
    }));
    assert!(res.is_err());
    1
}

pub fn miri_pair_field_a_panics() -> u32 {
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        composite_pair_drop_unwind(
            core::hint::black_box(false),
            core::hint::black_box(true),
            core::hint::black_box(false),
        )
    }));
    assert!(res.is_err());
    1
}

pub fn miri_pair_double_panic_abort() -> u32 {
    composite_pair_drop_unwind(
        core::hint::black_box(true),
        core::hint::black_box(false),
        core::hint::black_box(true),
    )
}

pub fn miri_array_normal() -> u32 {
    composite_array_drop_unwind(core::hint::black_box(false), core::hint::black_box(false))
}

pub fn miri_array_elem0_panics() -> u32 {
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        composite_array_drop_unwind(core::hint::black_box(true), core::hint::black_box(false))
    }));
    assert!(res.is_err());
    1
}

pub fn miri_array_double_panic_abort() -> u32 {
    composite_array_drop_unwind(core::hint::black_box(true), core::hint::black_box(true))
}

pub fn miri_box_clone_ok() -> u32 {
    let b = alloc::boxed::Box::new(PanicClone { tag: core::hint::black_box(7) });
    box_clone_unwind(&b).tag
}

pub fn miri_box_clone_unwind() -> u32 {
    let b = alloc::boxed::Box::new(PanicClone { tag: core::hint::black_box(0) });
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        box_clone_unwind(&b)
    }));
    assert!(res.is_err());
    1
}
"#;

const UNWIND_TB_V3_SRC: &str = r#"
use core::cell::{Ref, RefMut};

#[inline(never)]
fn trigger_panic(cond: bool) {
    if cond {
        panic!("boom");
    }
}

pub struct WriteRawOnDrop {
    pub ptr: *mut u32,
    pub val: u32,
}

impl Drop for WriteRawOnDrop {
    fn drop(&mut self) {
        unsafe {
            *self.ptr = self.val;
        }
    }
}

pub struct AppendRawOnDrop {
    pub ptr: *mut u32,
    pub digit: u32,
    pub trap: bool,
}

impl Drop for AppendRawOnDrop {
    fn drop(&mut self) {
        unsafe {
            *self.ptr = (*self.ptr) * 10 + self.digit;
        }
        if self.trap {
            panic!("append_drop");
        }
    }
}

fn nested_raw_callee(log: *mut u32, should_panic: bool) {
    let _inner = AppendRawOnDrop { ptr: log, digit: 2, trap: false };
    trigger_panic(should_panic);
}

pub unsafe fn tb_multi_frame_raw_cleanup_log(log: &mut u32, should_panic: bool) -> u32 {
    let raw: *mut u32 = &raw mut *log;
    let _outer = AppendRawOnDrop { ptr: raw, digit: 5, trap: false };
    nested_raw_callee(raw, should_panic);
    22
}

fn callee_cleanup_ub(r: &mut u32, raw: *mut u32) {
    let _w = WriteRawOnDrop { ptr: raw, val: 99 };
    *r = 1;
    trigger_panic(true);
}

pub unsafe fn tb_protector_callee_cleanup_ub(x: &mut u32) -> u32 {
    let raw: *mut u32 = &raw mut *x;
    callee_cleanup_ub(unsafe { &mut *raw }, raw);
    *x
}

fn callee_panics_cleanly(r: &mut u32) {
    *r = 1;
    trigger_panic(true);
}

pub unsafe fn tb_protector_caller_cleanup_ok(x: &mut u32) -> u32 {
    let raw: *mut u32 = &raw mut *x;
    let _w = WriteRawOnDrop { ptr: raw, val: 77 };
    callee_panics_cleanly(unsafe { &mut *raw });
    *x
}

pub fn tb_unwind_cell_ref<'a>(_r: Ref<'a, u32>, should_panic: bool) {
    trigger_panic(should_panic);
}

pub fn tb_unwind_cell_ref_mut<'a>(_r: RefMut<'a, u32>, should_panic: bool) {
    trigger_panic(should_panic);
}
"#;

const UNWIND_TB_V3_MIRI_WRAPPERS: &str = r#"
pub fn miri_tb_multi_frame_raw_normal() -> u32 {
    let mut log = core::hint::black_box(0u32);
    let r = unsafe { tb_multi_frame_raw_cleanup_log(&mut log, core::hint::black_box(false)) };
    assert_eq!(log, 25);
    r
}

pub fn miri_tb_multi_frame_raw_unwind() -> u32 {
    let mut log = core::hint::black_box(0u32);
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
        tb_multi_frame_raw_cleanup_log(&mut log, core::hint::black_box(true))
    }));
    assert!(res.is_err());
    log
}

pub fn miri_tb_protector_callee_cleanup_ub() -> u32 {
    let mut x = core::hint::black_box(0u32);
    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
        tb_protector_callee_cleanup_ub(&mut x)
    }));
    x
}

pub fn miri_tb_protector_caller_cleanup_ok() -> u32 {
    let mut x = core::hint::black_box(0u32);
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
        tb_protector_caller_cleanup_ok(&mut x)
    }));
    assert!(res.is_err());
    x
}

pub fn miri_tb_unwind_cell_ref() -> u32 {
    let rc = core::cell::RefCell::new(core::hint::black_box(7u32));
    let r1 = rc.borrow();
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let r2 = rc.borrow();
        tb_unwind_cell_ref(r2, core::hint::black_box(true));
    }));
    assert!(res.is_err());
    let still_borrowed = u32::from(rc.try_borrow_mut().is_err());
    core::mem::drop(r1);
    assert!(rc.try_borrow_mut().is_ok());
    still_borrowed
}

pub fn miri_tb_unwind_cell_ref_mut() -> u32 {
    let rc = core::cell::RefCell::new(core::hint::black_box(7u32));
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let rm = rc.borrow_mut();
        tb_unwind_cell_ref_mut(rm, core::hint::black_box(true));
    }));
    assert!(res.is_err());
    u32::from(rc.try_borrow_mut().is_ok())
}
"#;

fn alloc_mut_u32(id: u64, val: u32) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 2,
        mutability: LeanMutability::Mut,
        bytes: le_bytes_with_prov(&val.to_le_bytes(), None),
        live: true,
    }
}

fn alloc_mut_isize(id: u64, val: isize) -> LeanAllocation {
    let raw = (val as i64).to_le_bytes();
    LeanAllocation {
        alloc_id: id,
        align_log2: 3,
        mutability: LeanMutability::Mut,
        bytes: le_bytes_with_prov(&raw, None),
        live: true,
    }
}

fn ptr_alloc(alloc_id: u64) -> LeanVal {
    LeanVal::Ptr(LeanPtrVal {
        alloc_id: Some(alloc_id),
        offset_bytes: 0,
        width: LeanIntWidth::Isize,
    })
}

pub(super) fn capture_and_compile_unwind(
    env: &LiveV2Env,
    cap_dir: &std::path::Path,
    crate_name: &str,
    src_path: &std::path::Path,
    selected: &[&str],
    tree_borrows: bool,
) -> (PathBuf, String) {
    let out_dir = cap_dir.join("out");
    let mut cmd = Command::new(&env.lean_session.capture_bin);
    cmd.arg("capture")
        .arg("--crate-root")
        .arg(src_path)
        .arg("--crate-name")
        .arg(crate_name)
        .arg("--target")
        .arg("x86_64-unknown-linux-gnu")
        .arg("--panic")
        .arg("unwind")
        .arg("--out-dir")
        .arg(&out_dir)
        .arg("--sysroot")
        .arg(&env.lean_session.rust_sysroot)
        .arg("--source-file")
        .arg(src_path)
        .env("PATH", &env.lean_session.child_path);
    if tree_borrows {
        cmd.arg("--experimental-tree-borrows");
    }
    if !env.lean_session.ld_library_path.is_empty() {
        cmd.env("LD_LIBRARY_PATH", &env.lean_session.ld_library_path);
    }
    for func in selected {
        cmd.arg("--select").arg(func);
    }
    let out = cmd.current_dir(cap_dir).output().expect("run unwind capture");
    assert!(
        out.status.success(),
        "{crate_name} unwind capture failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let status_json: Value = serde_json::from_slice(&out.stdout).expect("parse status JSON");
    assert_eq!(status_json["status"], "captured", "{status_json}");

    let capture_json = PathBuf::from(status_json["capture"].as_str().expect("capture JSON path"));
    let captured_lean = PathBuf::from(status_json["lean"].as_str().expect("captured Lean path"));
    let lean_out_dir = captured_lean.parent().expect("captured Lean parent").to_path_buf();
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    assert_eq!(
        cap_doc["program"]["mir_profile_version"],
        if tree_borrows { 3 } else { 2 },
        "unexpected mir_profile_version for {crate_name}"
    );
    assert_eq!(cap_doc["program"]["panic"], "unwind", "expected unwind panic strategy");

    let mut body_ids_by_fn = BTreeMap::new();
    for (idx, body) in
        cap_doc["program"]["bodies"].as_array().expect("bodies array").iter().enumerate()
    {
        let ident = body["identity"].as_str().expect("body identity");
        if let Some(short) = ident.rsplit("::").next() {
            body_ids_by_fn.insert(short.to_owned(), idx);
        }
    }

    let olean_dir = cap_dir.join(format!("olean_{crate_name}"));
    fs::create_dir_all(&olean_dir).expect("create olean dir");
    let lean_path = env.lean_session.lean_path_with(Some(&olean_dir)).expect("build LEAN_PATH");

    let shard_dir = lean_out_dir.join("Captured");
    if shard_dir.is_dir() {
        let mut shards: Vec<PathBuf> = fs::read_dir(&shard_dir)
            .expect("read Captured shard dir")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("lean"))
            .collect();
        shards.sort();
        for shard in shards {
            let stem = shard.file_stem().expect("shard stem").to_string_lossy();
            let shard_olean = olean_dir.join("Captured").join(format!("{stem}.olean"));
            env.compile_lean_to_olean(cap_dir, &lean_out_dir, &lean_path, &shard, &shard_olean);
        }
    }
    env.compile_lean_to_olean(
        cap_dir,
        &lean_out_dir,
        &lean_path,
        &captured_lean,
        &olean_dir.join("Captured.olean"),
    );

    let entries_lean = lean_out_dir.join("Entries.lean");
    let mut entries_src = String::from("import Captured\n\n");
    for func in selected {
        let body_id = body_ids_by_fn[*func];
        entries_src.push_str(&format!(
            "def prog_{func} : Trusted.MirAst.Program :=\n\
             \x20 {{ Captured.program with entryDefId := {body_id} }}\n\n"
        ));
    }
    fs::write(&entries_lean, entries_src).expect("write Entries.lean");
    env.compile_lean_to_olean(
        cap_dir,
        &lean_out_dir,
        &lean_path,
        &entries_lean,
        &olean_dir.join("Entries.olean"),
    );

    (lean_out_dir, lean_path)
}

#[test]
fn unwind_cleanup_v2_and_tb_v3_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-unwind-cleanup-")
        .tempdir()
        .expect("create unwind_cleanup differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    // -------------------------------------------------------------------------
    // Part 1: Profile v2 (`--panic=unwind`) differential probes
    // -------------------------------------------------------------------------
    let cap_v2_dir = work_dir.join("unwind_v2_cap");
    fs::create_dir_all(&cap_v2_dir).expect("create v2 capture subdir");
    let v2_src_path = cap_v2_dir.join("unwind_v2.rs");
    fs::write(&v2_src_path, UNWIND_V2_SRC).expect("write unwind_v2.rs");
    let v2_selected = [
        "single_frame_cleanup",
        "multi_frame_cleanup",
        "composite_pair_drop_unwind",
        "composite_array_drop_unwind",
        "box_clone_unwind",
    ];
    let (_v2_out_dir, v2_lean_path) = capture_and_compile_unwind(
        &env,
        &cap_v2_dir,
        "unwind_v2",
        &v2_src_path,
        &v2_selected,
        false,
    );

    let q_single = |should_panic: bool, trap_drop: bool| {
        render_lean_query_literal(&LeanQuery {
            args: vec![ptr_alloc(1), LeanVal::Bool(should_panic), LeanVal::Bool(trap_drop)],
            caller_mem: vec![alloc_mut_u32(1, 0)],
        })
    };
    let q_multi = |should_panic: bool, trap_outer_drop: bool| {
        render_lean_query_literal(&LeanQuery {
            args: vec![
                ptr_alloc(1),
                ptr_alloc(2),
                LeanVal::Bool(should_panic),
                LeanVal::Bool(trap_outer_drop),
            ],
            caller_mem: vec![alloc_mut_u32(1, 0), alloc_mut_u32(2, 0)],
        })
    };
    let q_pair = |trap_self: bool, trap_a: bool, trap_b: bool| {
        render_lean_query_literal(&LeanQuery {
            args: vec![LeanVal::Bool(trap_self), LeanVal::Bool(trap_a), LeanVal::Bool(trap_b)],
            caller_mem: vec![],
        })
    };
    let q_arr = |trap_0: bool, trap_2: bool| {
        render_lean_query_literal(&LeanQuery {
            args: vec![LeanVal::Bool(trap_0), LeanVal::Bool(trap_2)],
            caller_mem: vec![],
        })
    };
    // `b: &Box<PanicClone>`: alloc 1 holds the `Box` handle (8-byte pointer
    // to alloc 2 with provenance `some 2`), and alloc 2 holds `PanicClone`.
    let box_handle_alloc = |handle_id: u64, buf_id: u64| LeanAllocation {
        alloc_id: handle_id,
        align_log2: 3,
        mutability: LeanMutability::Shared,
        bytes: le_bytes_with_prov(&0u64.to_le_bytes(), Some(buf_id)),
        live: true,
    };
    let q_box_clone_ok = render_lean_query_literal(&LeanQuery {
        args: vec![ptr_alloc(1)],
        caller_mem: vec![box_handle_alloc(1, 2), alloc_mut_u32(2, 7)],
    });
    let q_box_clone_unwind = render_lean_query_literal(&LeanQuery {
        args: vec![ptr_alloc(1)],
        caller_mem: vec![box_handle_alloc(1, 2), alloc_mut_u32(2, 0)],
    });

    let v2_batch_basic = format!(
        "{UNWIND_V2_LEAN_PREAMBLE}\n\
         theorem case_single_frame_normal : isReturnedU32WithAlloc 11 1 3 \
           (runCase prog_single_frame_cleanup {}) = true := by decide +kernel\n\
         theorem case_single_frame_unwind : isUnwoundWithAllocAndCount 1 3 1 \
           (runCase prog_single_frame_cleanup {}) = true := by decide +kernel\n\
         theorem case_double_panic_abort : isAbortedWithAlloc 1 3 \
           (runCase prog_single_frame_cleanup {}) = true := by decide +kernel\n\
         theorem case_multi_frame_normal : isReturnedWithTwoAllocs 22 1 2 2 5 \
           (runCase prog_multi_frame_cleanup {}) = true := by decide +kernel\n\
         theorem case_multi_frame_unwind : isUnwoundWithTwoAllocsAndCount 1 2 2 5 2 \
           (runCase prog_multi_frame_cleanup {}) = true := by decide +kernel\n\
         theorem case_multi_frame_outer_double_panic : isAbortedWithAlloc 1 2 \
           (runCase prog_multi_frame_cleanup {}) = true := by decide +kernel\n",
        q_single(false, false),
        q_single(true, false),
        q_single(true, true),
        q_multi(false, false),
        q_multi(true, false),
        q_multi(true, true),
    );
    env.check_lean_file(&cap_v2_dir, &v2_lean_path, "UnwindV2Basic.lean", &v2_batch_basic);

    let v2_batch_composite = format!(
        "{UNWIND_V2_LEAN_PREAMBLE}\n\
         theorem case_pair_normal : isReturnedU32 31 \
           (runCase prog_composite_pair_drop_unwind {}) = true := by decide +kernel\n\
         theorem case_pair_self_panics : isUnwound \
           (runCase prog_composite_pair_drop_unwind {}) = true := by decide +kernel\n\
         theorem case_pair_field_a_panics : isUnwound \
           (runCase prog_composite_pair_drop_unwind {}) = true := by decide +kernel\n\
         theorem case_pair_double_panic_abort : isAborted \
           (runCase prog_composite_pair_drop_unwind {}) = true := by decide +kernel\n\
         theorem case_array_normal : isReturnedU32 32 \
           (runCase prog_composite_array_drop_unwind {}) = true := by decide +kernel\n\
         theorem case_array_elem0_panics : isUnwound \
           (runCase prog_composite_array_drop_unwind {}) = true := by decide +kernel\n\
         theorem case_array_double_panic_abort : isAborted \
           (runCase prog_composite_array_drop_unwind {}) = true := by decide +kernel\n",
        q_pair(false, false, false),
        q_pair(true, false, false),
        q_pair(false, true, false),
        q_pair(true, false, true),
        q_arr(false, false),
        q_arr(true, false),
        q_arr(true, true),
    );
    env.check_lean_file(&cap_v2_dir, &v2_lean_path, "UnwindV2Composite.lean", &v2_batch_composite);

    let v2_batch_box = format!(
        "{UNWIND_V2_LEAN_PREAMBLE}\n\
         theorem case_box_clone_ok : isReturnedBoxWithAllocCount 3 \
           (runCase prog_box_clone_unwind {q_box_clone_ok}) = true := by decide +kernel\n\
         theorem case_box_clone_unwind_no_leak : isUnwoundAllocCount 2 \
           (runCase prog_box_clone_unwind {q_box_clone_unwind}) = true := by decide +kernel\n\
         -- Probe 8: `UnwindAction.unreachable` on unwind faults `.fault .undefined`.\n\
         private noncomputable def unreachableAssertProg : Program := {{\n\
           scope := .unit, pointerWidthBits := 64, mirProfileVersion := 2,\n\
           panicStrategy := .unwind, hasLocalPanicHandler := false,\n\
           bodies := [{{\n\
             identity := \"unwind_unreachable_probe\",\n\
             argumentCount := 0, locals := [.unit],\n\
             basicBlocks := [{{\n\
               statements := [],\n\
               terminator := .assert (.constant ⟨.bool, .scalar 0⟩) true .divByZero 0 .unreachable,\n\
               cleanup := false\n\
             }}]\n\
           }}]\n\
         }}\n\
         theorem case_unwind_action_unreachable_is_ub :\n\
           (match runCase unreachableAssertProg {{ args := [] }} with\n\
            | some (.fault .undefined) => true | _ => false) = true := by decide +kernel\n",
    );
    env.check_lean_file(&cap_v2_dir, &v2_lean_path, "UnwindV2Box.lean", &v2_batch_box);

    let v2_miri_path = work_dir.join("unwind_v2_miri.rs");
    fs::write(&v2_miri_path, format!("{UNWIND_V2_SRC}\n{UNWIND_V2_MIRI_WRAPPERS}"))
        .expect("write v2 miri source");
    let v2_miri_cases = vec![
        mk_miri_case(
            "single_frame_normal",
            &v2_miri_path,
            "miri_single_frame_normal",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 11 }),
        ),
        mk_miri_case(
            "single_frame_unwind",
            &v2_miri_path,
            "miri_single_frame_unwind",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 3 }),
        ),
        mk_miri_case(
            "double_panic_in_cleanup",
            &v2_miri_path,
            "miri_double_panic_in_cleanup",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "multi_frame_normal",
            &v2_miri_path,
            "miri_multi_frame_normal",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 22 }),
        ),
        mk_miri_case(
            "multi_frame_unwind",
            &v2_miri_path,
            "miri_multi_frame_unwind",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 25 }),
        ),
        mk_miri_case(
            "multi_frame_outer_double_panic",
            &v2_miri_path,
            "miri_multi_frame_outer_double_panic",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "pair_normal",
            &v2_miri_path,
            "miri_pair_normal",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 31 }),
        ),
        mk_miri_case(
            "pair_self_panics",
            &v2_miri_path,
            "miri_pair_self_panics",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 1 }),
        ),
        mk_miri_case(
            "pair_field_a_panics",
            &v2_miri_path,
            "miri_pair_field_a_panics",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 1 }),
        ),
        mk_miri_case(
            "pair_double_panic_abort",
            &v2_miri_path,
            "miri_pair_double_panic_abort",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "array_normal",
            &v2_miri_path,
            "miri_array_normal",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 32 }),
        ),
        mk_miri_case(
            "array_elem0_panics",
            &v2_miri_path,
            "miri_array_elem0_panics",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 1 }),
        ),
        mk_miri_case(
            "array_double_panic_abort",
            &v2_miri_path,
            "miri_array_double_panic_abort",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "box_clone_ok",
            &v2_miri_path,
            "miri_box_clone_ok",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 7 }),
        ),
        mk_miri_case(
            "box_clone_unwind",
            &v2_miri_path,
            "miri_box_clone_unwind",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 1 }),
        ),
    ];
    let v2_miri_out = env.miri_session.run_cases(&v2_miri_cases).expect("run v2 unwind miri");
    for (id, expected) in [
        ("single_frame_normal", 11u32),
        ("single_frame_unwind", 3),
        ("multi_frame_normal", 22),
        ("multi_frame_unwind", 25),
        ("pair_normal", 31),
        ("pair_self_panics", 1),
        ("pair_field_a_panics", 1),
        ("array_normal", 32),
        ("array_elem0_panics", 1),
        ("box_clone_ok", 7),
        ("box_clone_unwind", 1),
    ] {
        let miri_leg = observed_to_leg(&v2_miri_out[id]);
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: IntKind::U32,
            bits: u128::from(expected),
        }));
        let mirror_leg = LegOutcome::Unsupported("mir_eval_unwind_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge && v.disposition == ThreeWayDisposition::MirrorLag,
            "v2 {id}: miri={miri_leg:?} lean={lean_leg:?} verdict={v:?}"
        );
    }
    for abort_id in [
        "double_panic_in_cleanup",
        "multi_frame_outer_double_panic",
        "pair_double_panic_abort",
        "array_double_panic_abort",
    ] {
        assert!(
            matches!(v2_miri_out[abort_id], ObservedOutcome::AbnormalAbort { .. }),
            "{abort_id}: live Miri must abort cleanly, got {:?}",
            v2_miri_out[abort_id]
        );
    }

    // -------------------------------------------------------------------------
    // Part 2: Profile v3 Tree Borrows (`--experimental-tree-borrows`,
    // `--panic=unwind`) differential probes
    // -------------------------------------------------------------------------
    let cap_v3_dir = work_dir.join("unwind_v3_cap");
    fs::create_dir_all(&cap_v3_dir).expect("create v3 capture subdir");
    let v3_src_path = cap_v3_dir.join("unwind_v3.rs");
    fs::write(&v3_src_path, UNWIND_TB_V3_SRC).expect("write unwind_v3.rs");
    let v3_selected = [
        "tb_multi_frame_raw_cleanup_log",
        "tb_protector_callee_cleanup_ub",
        "tb_protector_caller_cleanup_ok",
        "tb_unwind_cell_ref",
        "tb_unwind_cell_ref_mut",
    ];
    let (_v3_out_dir, v3_lean_path) = capture_and_compile_unwind(
        &env,
        &cap_v3_dir,
        "unwind_v3",
        &v3_src_path,
        &v3_selected,
        true,
    );

    let q_multi_raw = |should_panic: bool| {
        render_lean_query_literal(&LeanQuery {
            args: vec![ptr_alloc(1), LeanVal::Bool(should_panic)],
            caller_mem: vec![alloc_mut_u32(1, 0)],
        })
    };
    let q_x = render_lean_query_literal(&LeanQuery {
        args: vec![ptr_alloc(1)],
        caller_mem: vec![alloc_mut_u32(1, 0)],
    });
    let ref_val = LeanVal::Tuple(vec![ptr_alloc(1), LeanVal::Tuple(vec![ptr_alloc(2)])]);
    let ref_mut_val =
        LeanVal::Tuple(vec![ptr_alloc(1), LeanVal::Tuple(vec![ptr_alloc(2)]), LeanVal::Unit]);
    let q_cell_ref = render_lean_query_literal(&LeanQuery {
        args: vec![ref_val, LeanVal::Bool(true)],
        caller_mem: vec![alloc_mut_u32(1, 7), alloc_mut_isize(2, 2)],
    });
    let q_cell_ref_mut = render_lean_query_literal(&LeanQuery {
        args: vec![ref_mut_val, LeanVal::Bool(true)],
        caller_mem: vec![alloc_mut_u32(1, 7), alloc_mut_isize(2, -1)],
    });

    let v3_batch_basic = format!(
        "{UNWIND_TB_V3_LEAN_PREAMBLE}\n\
         theorem case_tb_multi_frame_raw_normal : isReturnedU32WithAllocTb 22 1 25 \
           (runCaseTb prog_tb_multi_frame_raw_cleanup_log {}) = true := by decide +kernel\n\
         theorem case_tb_multi_frame_raw_unwind : isUnwoundWithAllocTb 1 25 \
           (runCaseTb prog_tb_multi_frame_raw_cleanup_log {}) = true := by decide +kernel\n\
         theorem case_tb_protector_callee_cleanup_ub : isUbTb \
           (runCaseTb prog_tb_protector_callee_cleanup_ub {q_x}) = true := by decide +kernel\n\
         theorem case_tb_protector_caller_cleanup_ok : isUnwoundWithAllocTb 1 77 \
           (runCaseTb prog_tb_protector_caller_cleanup_ok {q_x}) = true := by decide +kernel\n",
        q_multi_raw(false),
        q_multi_raw(true),
    );
    env.check_lean_file(&cap_v3_dir, &v3_lean_path, "UnwindTbV3Basic.lean", &v3_batch_basic);

    let v3_batch_cell = format!(
        "{UNWIND_TB_V3_LEAN_PREAMBLE}\n\
         theorem case_tb_unwind_cell_ref : isUnwoundWithI64Tb 2 1 \
           (runCaseTb prog_tb_unwind_cell_ref {q_cell_ref}) = true := by decide +kernel\n\
         theorem case_tb_unwind_cell_ref_mut : isUnwoundWithI64Tb 2 0 \
           (runCaseTb prog_tb_unwind_cell_ref_mut {q_cell_ref_mut}) = true := by decide +kernel\n",
    );
    env.check_lean_file(&cap_v3_dir, &v3_lean_path, "UnwindTbV3Cell.lean", &v3_batch_cell);

    let v3_miri_path = work_dir.join("unwind_v3_miri.rs");
    fs::write(&v3_miri_path, format!("{UNWIND_TB_V3_SRC}\n{UNWIND_TB_V3_MIRI_WRAPPERS}"))
        .expect("write v3 miri source");
    let v3_miri_cases = vec![
        mk_miri_case(
            "tb_multi_frame_raw_normal",
            &v3_miri_path,
            "miri_tb_multi_frame_raw_normal",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 22 }),
        ),
        mk_miri_case(
            "tb_multi_frame_raw_unwind",
            &v3_miri_path,
            "miri_tb_multi_frame_raw_unwind",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 25 }),
        ),
        mk_miri_case(
            "tb_protector_callee_cleanup_ub",
            &v3_miri_path,
            "miri_tb_protector_callee_cleanup_ub",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "tb_protector_caller_cleanup_ok",
            &v3_miri_path,
            "miri_tb_protector_caller_cleanup_ok",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 77 }),
        ),
        mk_miri_case(
            "tb_unwind_cell_ref",
            &v3_miri_path,
            "miri_tb_unwind_cell_ref",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 1 }),
        ),
        mk_miri_case(
            "tb_unwind_cell_ref_mut",
            &v3_miri_path,
            "miri_tb_unwind_cell_ref_mut",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 1 }),
        ),
    ];
    let v3_miri_out = env.miri_session.run_cases(&v3_miri_cases).expect("run v3 unwind miri");
    for (id, expected) in [
        ("tb_multi_frame_raw_normal", 22u32),
        ("tb_multi_frame_raw_unwind", 25),
        ("tb_protector_caller_cleanup_ok", 77),
        ("tb_unwind_cell_ref", 1),
        ("tb_unwind_cell_ref_mut", 1),
    ] {
        let miri_leg = observed_to_leg(&v3_miri_out[id]);
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: IntKind::U32,
            bits: u128::from(expected),
        }));
        let mirror_leg = LegOutcome::Unsupported("mir_eval_tb_v3_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge && v.disposition == ThreeWayDisposition::MirrorLag,
            "v3 {id}: miri={miri_leg:?} lean={lean_leg:?} verdict={v:?}"
        );
    }
    assert!(
        matches!(
            v3_miri_out["tb_protector_callee_cleanup_ub"],
            ObservedOutcome::UndefinedBehavior { .. }
        ),
        "tb_protector_callee_cleanup_ub: live Miri (-Zmiri-tree-borrows) must report UB, got {:?}",
        v3_miri_out["tb_protector_callee_cleanup_ub"]
    );
}
