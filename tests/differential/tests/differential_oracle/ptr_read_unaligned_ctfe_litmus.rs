// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Profile v2 CTFE `OFFSET_IS_ADDR = false` differential litmus suite for
//! `CoreCallOp::PtrReadUnaligned`, `CoreCallOp::PtrWriteUnaligned`,
//! `CoreCallOp::PtrCopyNonoverlapping`,
//! `CoreCallOp::PtrCopyFromNonoverlapping`, and raw `Rvalue::AddressOf` over
//! pointer- and reference-bearing structs:
//! 1. Positive differential parity across live Miri, Lean `decide +kernel`,
//!    and opt-in `anneal-mir-eval --profile-v2` on concrete scalar
//!    `ptr::read_unaligned`, `ptr::write_unaligned`,
//!    `ptr::copy_nonoverlapping`, and `copy_from_nonoverlapping` over
//!    initialized plain bytes (including unaligned odd offsets and disjoint
//!    same-allocation copies).
//! 2. Negative fail-closed CTFE provenance litmus probes verifying that
//!    reading or copying provenance-bearing bytes (`anyByteHasProv`) or taking
//!    raw `AddressOf` over pointer-/reference-bearing structs fails closed as
//!    `.unsupported` in capture or Lean/mir-eval rather than stripping
//!    provenance or exposing synthetic `OFFSET_IS_ADDR = false` offsets as
//!    integers.
//! 3. Positive UB-detection litmus probes verifying uninitialized reads,
//!    out-of-bounds reads/writes, null reads, and overlapping
//!    `copy_nonoverlapping` / `copy_from_nonoverlapping` spans produce
//!    `.undefined` in Lean and opt-in `anneal-mir-eval` matching live Miri UB.

#![forbid(unsafe_code)]

use std::{collections::BTreeMap, fs, path::Path};

use anneal_differential_tests::{
    lean_v2_kernel::{
        ExpectedKernelOutcome, LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability,
        LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
        render_v2_kernel_wrapper,
    },
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, DEFAULT_FUEL, LiveV2Env, canonical_mir_value, check_lean_file_with,
    le_bytes_with_prov, mk_miri_case, observed_to_leg, ptr_arg, render_lean_query_literal,
    scalar_val, u32_alloc, width_str,
};

const IS_UNSUPPORTED_HELPER: &str = "\
private noncomputable def isUnsupported : Option (StepResult State TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
";

const RAW_OPS_V2_SRC: &str = r#"
pub unsafe fn read_unaligned_u8(p: *const u8) -> u8 { unsafe { core::ptr::read_unaligned(p) } }
pub unsafe fn read_unaligned_u32(p: *const u32) -> u32 { unsafe { core::ptr::read_unaligned(p) } }
pub unsafe fn read_unaligned_u64(p: *const u64) -> u64 { unsafe { core::ptr::read_unaligned(p) } }
pub unsafe fn read_unaligned_usize(p: *const usize) -> usize { unsafe { core::ptr::read_unaligned(p) } }

pub unsafe fn write_then_read_unaligned_u32(p: *mut u32, v: u32) -> u32 {
    unsafe { core::ptr::write_unaligned(p, v); p.read_unaligned() }
}
pub unsafe fn write_unaligned_u32_only(p: *mut u32, v: u32) -> u32 {
    unsafe { core::ptr::write_unaligned(p, v); }
    1
}
pub unsafe fn copy_nonoverlapping_u8_then_read_u32(src: *const u8, dst: *mut u8, count: usize) -> u32 {
    unsafe { core::ptr::copy_nonoverlapping(src, dst, count); (dst as *mut u32).read_unaligned() }
}
pub unsafe fn copy_from_nonoverlapping_u8_then_read_u32(src: *const u8, dst: *mut u8, count: usize) -> u32 {
    unsafe { dst.copy_from_nonoverlapping(src, count); (dst as *mut u32).read_unaligned() }
}
pub unsafe fn copy_nonoverlapping_u8_only(src: *const u8, dst: *mut u8, count: usize) -> u32 {
    unsafe { core::ptr::copy_nonoverlapping(src, dst, count); }
    1
}
pub unsafe fn copy_from_nonoverlapping_u8_only(src: *const u8, dst: *mut u8, count: usize) -> u32 {
    unsafe { dst.copy_from_nonoverlapping(src, count); }
    1
}
"#;

const RAW_OPS_MIRI_SRC: &str = r#"
use core::mem::MaybeUninit;

pub fn miri_read_unaligned_u32_odd_offset_ok() -> u32 {
    let mut buf = [0xAAu8; 8];
    buf[1..5].copy_from_slice(&0x1234_5678u32.to_le_bytes());
    unsafe { core::ptr::read_unaligned(buf.as_ptr().add(1) as *const u32) }
}
pub fn miri_read_unaligned_u64_unaligned_offset_ok() -> u64 {
    let mut buf = [0xEEu8; 12];
    buf[3..11].copy_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());
    unsafe { core::ptr::read_unaligned(buf.as_ptr().add(3) as *const u64) }
}
pub fn miri_write_then_read_unaligned_u32_odd_offset_ok() -> u32 {
    let mut buf = MaybeUninit::<[u8; 8]>::uninit();
    unsafe {
        let p = (buf.as_mut_ptr() as *mut u8).add(1) as *mut u32;
        core::ptr::write_unaligned(p, 0xCAFE_BABE);
        p.read_unaligned()
    }
}
pub fn miri_copy_nonoverlapping_u8_disjoint_allocs_ok() -> u32 {
    let mut src = [0xAAu8; 8];
    src[1..5].copy_from_slice(&0x1234_5678u32.to_le_bytes());
    let mut dst = MaybeUninit::<[u8; 8]>::uninit();
    unsafe {
        let dp = (dst.as_mut_ptr() as *mut u8).add(2);
        core::ptr::copy_nonoverlapping(src.as_ptr().add(1), dp, 4);
        dp.cast::<u32>().read_unaligned()
    }
}
pub fn miri_copy_nonoverlapping_u8_same_alloc_nonoverlapping_ok() -> u32 {
    let mut buf = [0x55u8; 8];
    buf[0..4].copy_from_slice(&0x1234_5678u32.to_le_bytes());
    unsafe {
        let p = buf.as_mut_ptr();
        core::ptr::copy_nonoverlapping(p as *const u8, p.add(4), 4);
        p.add(4).cast::<u32>().read_unaligned()
    }
}
pub fn miri_copy_from_nonoverlapping_u8_disjoint_ok() -> u32 {
    let mut src = [0xAAu8; 8];
    src[1..5].copy_from_slice(&0x1234_5678u32.to_le_bytes());
    let mut dst = MaybeUninit::<[u8; 8]>::uninit();
    unsafe {
        let dp = (dst.as_mut_ptr() as *mut u8).add(2);
        dp.copy_from_nonoverlapping(src.as_ptr().add(1), 4);
        dp.cast::<u32>().read_unaligned()
    }
}
pub fn miri_read_unaligned_usize_prov_bytes_refused() -> usize {
    let target: u32 = 0xDEAD_BEEF;
    let p: *const u32 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    unsafe { core::ptr::read_unaligned(&raw const p as *const usize) }
}
pub fn miri_read_unaligned_u8_prov_byte_refused() -> u8 {
    let target: u32 = 0xDEAD_BEEF;
    let p: *const u32 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    unsafe { core::ptr::read_unaligned(&raw const p as *const u8) }
}
pub fn miri_read_unaligned_u64_partial_prov_byte_refused() -> u64 {
    let target: u32 = 0xDEAD_BEEF;
    let p: *const u32 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    let plain = 0x1122_3344_5566_7788u64.to_le_bytes();
    let mut buf = MaybeUninit::<[u8; 8]>::uninit();
    unsafe {
        let dst = buf.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(plain.as_ptr(), dst, 7);
        core::ptr::copy_nonoverlapping((&raw const p as *const u8).add(7), dst.add(7), 1);
        core::ptr::read_unaligned(dst as *const u64)
    }
}
fn run_prov_copy_u32(use_copy_from: bool) -> u32 {
    let target: u32 = 0xDEAD_BEEF;
    let p: *const u32 = (&raw const target).with_addr(0x1234_5678);
    let plain = 0x1234_5678u32.to_le_bytes();
    let mut src = MaybeUninit::<[u8; 4]>::uninit();
    let mut dst = MaybeUninit::<[u8; 4]>::uninit();
    unsafe {
        let sp = src.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(plain.as_ptr(), sp, 4);
        core::ptr::copy_nonoverlapping((&raw const p as *const u8).add(2), sp.add(2), 1);
        let dp = dst.as_mut_ptr() as *mut u8;
        if use_copy_from { dp.copy_from_nonoverlapping(sp as *const u8, 4); }
        else { core::ptr::copy_nonoverlapping(sp as *const u8, dp, 4); }
        assert_eq!(dp.cast::<u32>().read_unaligned(), 0x1234_5678);
        1
    }
}
pub fn miri_copy_nonoverlapping_u8_prov_bytes_refused() -> u32 { run_prov_copy_u32(false) }
pub fn miri_copy_from_nonoverlapping_u8_prov_bytes_refused() -> u32 { run_prov_copy_u32(true) }
pub fn miri_read_unaligned_u32_uninit_ub() -> u32 {
    let mut buf = MaybeUninit::<[u8; 4]>::uninit();
    unsafe {
        let p = buf.as_mut_ptr() as *mut u8;
        *p = 0x78; *p.add(1) = 0x56; *p.add(2) = 0x34;
        core::ptr::read_unaligned(p as *const u32)
    }
}
pub fn miri_read_unaligned_u32_oob_ub() -> u32 {
    let arr = [1u8, 2, 3, 4];
    unsafe { core::ptr::read_unaligned(arr.as_ptr().add(2) as *const u32) }
}
pub fn miri_read_unaligned_u32_null_ub() -> u32 {
    let p: *const u32 = core::hint::black_box(core::ptr::null());
    unsafe { core::ptr::read_unaligned(p) }
}
pub fn miri_write_unaligned_u32_oob_ub() -> u32 {
    let mut arr = [0u8; 4];
    unsafe { core::ptr::write_unaligned(arr.as_mut_ptr().add(2) as *mut u32, 0x1122_3344); }
    1
}
pub fn miri_copy_nonoverlapping_u8_overlap_ub() -> u32 {
    let mut arr = [1u8, 2, 3, 4, 5, 6, 7, 8];
    unsafe {
        let p = arr.as_mut_ptr();
        core::ptr::copy_nonoverlapping(p as *const u8, p.add(2), 4);
        p.add(2).cast::<u32>().read_unaligned()
    }
}
pub fn miri_copy_nonoverlapping_u8_oob_src_ub() -> u32 {
    let src = [1u8, 2, 3, 4];
    let mut dst = [0u8; 8];
    unsafe {
        let dp = dst.as_mut_ptr();
        core::ptr::copy_nonoverlapping(src.as_ptr().add(2), dp, 4);
        dp.cast::<u32>().read_unaligned()
    }
}
pub fn miri_copy_from_nonoverlapping_u8_overlap_ub() -> u32 {
    let mut arr = [1u8, 2, 3, 4, 5, 6, 7, 8];
    unsafe {
        let p = arr.as_mut_ptr();
        p.copy_from_nonoverlapping(p.add(2) as *const u8, 4);
        p.cast::<u32>().read_unaligned()
    }
}
"#;

const STRUCT_ADDRESS_OF_CTFE_SRC: &str = r#"
#[repr(C)]
pub struct PtrView { pub head: usize, pub ptr: *const u8 }
#[repr(C)]
pub struct RefView<'a> { pub head: usize, pub r: &'a u8 }
#[repr(C)]
pub struct PlainView { pub head: usize, pub tail: usize }

pub fn leak_ptr_struct_via_read_unaligned() -> bool {
    let target: u8 = 42;
    let v = PtrView { head: 7, ptr: &raw const target };
    let head_ptr: *const usize = &raw const v.head;
    unsafe { core::ptr::read_unaligned(head_ptr.add(1)) != 0 }
}
pub fn leak_ptr_struct_via_copy_nonoverlapping() -> bool {
    let target: u8 = 42;
    let v = PtrView { head: 7, ptr: &raw const target };
    let head_ptr: *const usize = &raw const v.head;
    let mut out = [0u8; core::mem::size_of::<usize>()];
    unsafe {
        core::ptr::copy_nonoverlapping(
            head_ptr.add(1) as *const u8, &raw mut out as *mut u8, core::mem::size_of::<usize>(),
        );
    }
    usize::from_le_bytes(out) != 0
}
pub fn leak_ref_struct_via_raw_address_of() -> bool {
    let target: u8 = 42;
    let v = RefView { head: 7, r: &target };
    let head_ptr: *const usize = &raw const v.head;
    unsafe { core::ptr::read_unaligned(head_ptr.add(1)) != 0 }
}
pub fn plain_struct_raw_address_of_read_unaligned_control() -> usize {
    let v = PlainView { head: 7, tail: 0x1234_5678 };
    let head_ptr: *const usize = &raw const v.head;
    unsafe { core::ptr::read_unaligned(head_ptr.add(1)) }
}
"#;

const DIRECT_DEFENSE_IN_DEPTH_LEAN: &str = r#"
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.CoreContracts
import Trusted.MirSemantics.Step.CoreDispatchV2
import Trusted.MirSemantics.Step.RvaluesV2

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def u8Ty : MirTy := .int .i8 false
private noncomputable def usizeTy : MirTy := .int .isize false
private noncomputable def ptrU8Ty : MirTy := .rawPtr .shared u8Ty
private noncomputable def refU8Ty : MirTy := .ref .shared u8Ty
private noncomputable def ptrViewTy : MirTy := .struct_ ⟨940, 16, 3, [0, 8]⟩ [usizeTy, ptrU8Ty]
private noncomputable def refViewTy : MirTy := .struct_ ⟨941, 16, 3, [0, 8]⟩ [usizeTy, refU8Ty]
private noncomputable def plainViewTy : MirTy := .struct_ ⟨942, 16, 3, [0, 8]⟩ [usizeTy, usizeTy]

private noncomputable def syntheticMem : MemoryState :=
  { allocations :=
      [ { allocId := 1, alignLog2 := 0, mutability := .mut,
          bytes := [.init (UInt8.ofNat 42) none], live := true },
        { allocId := 2, alignLog2 := 3, mutability := .mut,
          bytes :=
            List.replicate 8 (.init (UInt8.ofNat 0) (some 1)) ++
            List.replicate 8 (.init (UInt8.ofNat 0) none),
          live := true } ],
    nextAllocId := 3 }

private noncomputable def syntheticLocals : List MirTy :=
  [.unit, ptrViewTy, .rawPtr .shared ptrViewTy, refViewTy, plainViewTy]

private noncomputable def syntheticSlots : List LocalSlot :=
  [ .immediate none,
    .immediate (some (.tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 7⟩,
                              .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩])),
    .immediate (some (.ptr ⟨some 2, UInt64.ofNat 0, .isize⟩)),
    .immediate (some (.tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 7⟩,
                              .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩])),
    .immediate (some (.tuple [.scalar ⟨.isize, false, BitVec.ofNat 128 7⟩,
                              .scalar ⟨.isize, false, BitVec.ofNat 128 9⟩])) ]

theorem address_of_ptr_view_field_fails_closed_unsupported :
    (match evalAddressOfRvalueV2 syntheticLocals syntheticSlots syntheticMem
        (.rawPtr .shared usizeTy) .shared ⟨1, [.field 0 usizeTy]⟩ with
     | .error .unsupported => true | _ => false) = true := by decide +kernel

theorem address_of_ptr_view_deref_field_fails_closed_unsupported :
    (match evalAddressOfRvalueV2 syntheticLocals syntheticSlots syntheticMem
        (.rawPtr .shared usizeTy) .shared ⟨2, [.deref, .field 0 usizeTy]⟩ with
     | .error .unsupported => true | _ => false) = true := by decide +kernel

theorem address_of_ref_view_field_fails_closed_unsupported :
    (match evalAddressOfRvalueV2 syntheticLocals syntheticSlots syntheticMem
        (.rawPtr .shared usizeTy) .shared ⟨3, [.field 0 usizeTy]⟩ with
     | .error .unsupported => true | _ => false) = true := by decide +kernel

theorem address_of_plain_view_field_admitted_control :
    (match evalAddressOfRvalueV2 syntheticLocals syntheticSlots syntheticMem
        (.rawPtr .shared usizeTy) .shared ⟨4, [.field 0 usizeTy]⟩ with
     | .ok (.ptr p, _, _) =>
       (match p.allocId with | some 3 => true | _ => false) && Nat.beq p.offsetBytes.toNat 0
     | _ => false) = true := by decide +kernel

theorem ptr_read_unaligned_prov_bytes_fails_closed_unsupported :
    (match execCoreCallOp syntheticMem (.ptrReadUnaligned .shared usizeTy)
        [(.rawPtr .shared usizeTy, .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩)] usizeTy with
     | .error .unsupported => true | _ => false) &&
    (match execCoreCallOp syntheticMem (.ptrReadUnaligned .shared u8Ty)
        [(.rawPtr .shared u8Ty, .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩)] u8Ty with
     | .error .unsupported => true | _ => false) = true := by decide +kernel

theorem ptr_copy_nonoverlapping_prov_bytes_fails_closed_unsupported :
    (match execPtrCopyNonoverlapping syntheticMem u8Ty
        ⟨some 2, UInt64.ofNat 0, .isize⟩ ⟨some 2, UInt64.ofNat 8, .isize⟩ 8 with
     | .error .unsupported => true | _ => false) = true := by decide +kernel
"#;

fn q(args: Vec<LeanVal>, caller_mem: Vec<LeanAllocation>) -> LeanQuery {
    LeanQuery { args, caller_mem }
}

fn plain_alloc(
    id: u64,
    align_log2: u32,
    mutability: LeanMutability,
    bytes: &[u8],
) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2,
        mutability,
        bytes: le_bytes_with_prov(bytes, None),
        live: true,
    }
}

fn uninit_alloc(id: u64, align_log2: u32, len: usize) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2,
        mutability: LeanMutability::Mut,
        bytes: vec![LeanAllocByte::Uninit; len],
        live: true,
    }
}

fn alloc_with_bytes(
    id: u64,
    align_log2: u32,
    mutability: LeanMutability,
    bytes: Vec<LeanAllocByte>,
) -> LeanAllocation {
    LeanAllocation { alloc_id: id, align_log2, mutability, bytes, live: true }
}

fn assert_capture_refused_with_reasons(
    env: &LiveV2Env,
    work_dir: &Path,
    src_path: &Path,
    miri_outcomes: &BTreeMap<String, ObservedOutcome>,
    probes: &[(&str, &str)],
) {
    let fns: Vec<&str> = probes.iter().map(|(f, _)| *f).collect();
    let cap_out = env.run_capture(work_dir, "struct_addressof_fail_closed", src_path, &fns);
    assert!(
        !cap_out.status.success(),
        "expected capture to fail closed on raw AddressOf over ref/ptr structs:\n{}",
        String::from_utf8_lossy(&cap_out.stdout)
    );
    let refusal_json: Value =
        serde_json::from_slice(&cap_out.stdout).expect("parse capture refusal JSON");
    assert_eq!(refusal_json["status"], "unsupported", "{refusal_json}");
    let refused_entries = refusal_json["unsupported"].as_array().expect("unsupported array");
    for &(func, needle) in probes {
        let entry = refused_entries
            .iter()
            .find(|e| e["path"].as_str().is_some_and(|p| p.ends_with(func)))
            .unwrap_or_else(|| panic!("missing {func} in unsupported: {refused_entries:?}"));
        let reason = entry["reason"].as_str().expect("string refusal reason");
        assert!(reason.contains(needle), "{func}: expected {needle:?}, got {reason:?}");
        let miri_leg = observed_to_leg(&miri_outcomes[func]);
        let refusal = LegOutcome::Unsupported("capture_refused".into());
        let v = classify_three_way(&miri_leg, &refusal, &refusal, false, false);
        assert_eq!(v.disposition, ThreeWayDisposition::UnbridgedLeanRefusal);
        assert!(!v.blocks_merge);
    }
}

pub(super) fn ptr_read_write_copy_ctfe_positive_and_ub_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-ptr-read-unaligned-")
        .tempdir()
        .expect("create ptr_read_unaligned differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("captured_ops");
    fs::create_dir_all(&cap_dir).expect("create captured_ops tempdir");

    let v2_src_path = cap_dir.join("ptr_raw_ops_v2.rs");
    fs::write(&v2_src_path, RAW_OPS_V2_SRC).expect("write ptr_raw_ops_v2.rs");
    let op_fns = [
        "read_unaligned_u8",
        "read_unaligned_u32",
        "read_unaligned_u64",
        "read_unaligned_usize",
        "write_then_read_unaligned_u32",
        "write_unaligned_u32_only",
        "copy_nonoverlapping_u8_then_read_u32",
        "copy_from_nonoverlapping_u8_then_read_u32",
        "copy_nonoverlapping_u8_only",
        "copy_from_nonoverlapping_u8_only",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "ptr_raw_ops_v2", &v2_src_path, &op_fns);

    // Pin that capture lowered all four raw-ptr `CoreCallOp` variants.
    let cap_text =
        fs::read_to_string(&compiled.capture_json).expect("read ptr_raw_ops_v2 capture.json");
    for expected_op in [
        "ptr_read_unaligned",
        "ptr_write_unaligned",
        "ptr_copy_nonoverlapping",
        "ptr_copy_from_nonoverlapping",
    ] {
        assert!(cap_text.contains(expected_op), "expected {expected_op} in capture.json");
    }

    const EXPECTED_U32: u32 = 0x1234_5678;
    const EXPECTED_WRITE_U32: u32 = 0xCAFE_BABE;
    const EXPECTED_U64: u64 = 0x1122_3344_5566_7788;

    let mut unaligned_u32_buf = [0xAAu8; 8];
    unaligned_u32_buf[1..5].copy_from_slice(&EXPECTED_U32.to_le_bytes());
    let mut unaligned_u64_buf = [0xEEu8; 12];
    unaligned_u64_buf[3..11].copy_from_slice(&EXPECTED_U64.to_le_bytes());
    let mut same_alloc_buf = [0x55u8; 8];
    same_alloc_buf[0..4].copy_from_slice(&EXPECTED_U32.to_le_bytes());
    let t3 = u32_alloc(3, 0xDEAD_BEEF);

    let s_u32 = |v: u32| scalar_val(LeanIntWidth::I32, u128::from(v));
    let s_usz = |v: u64| scalar_val(LeanIntWidth::Isize, u128::from(v));
    let p_sh = |id, al, b: &[u8]| plain_alloc(id, al, LeanMutability::Shared, b);
    let p_mt = |id, al, b: &[u8]| plain_alloc(id, al, LeanMutability::Mut, b);

    let q_read_u32_odd = q(vec![ptr_arg(Some(2), 1)], vec![p_sh(2, 0, &unaligned_u32_buf)]);
    let q_read_u64_odd = q(vec![ptr_arg(Some(2), 3)], vec![p_sh(2, 0, &unaligned_u64_buf)]);
    let q_write_read_u32_odd =
        q(vec![ptr_arg(Some(2), 1), s_u32(EXPECTED_WRITE_U32)], vec![uninit_alloc(2, 0, 8)]);
    let q_copy_disjoint = q(
        vec![ptr_arg(Some(2), 1), ptr_arg(Some(3), 2), s_usz(4)],
        vec![p_sh(2, 0, &unaligned_u32_buf), uninit_alloc(3, 0, 8)],
    );
    let q_copy_same_alloc_nonoverlap = q(
        vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 4), s_usz(4)],
        vec![p_mt(2, 0, &same_alloc_buf)],
    );

    let prov_full_bytes = le_bytes_with_prov(&EXPECTED_U64.to_le_bytes(), Some(3));
    let mut prov_partial_last = le_bytes_with_prov(&EXPECTED_U64.to_le_bytes(), None);
    prov_partial_last[7] = LeanAllocByte::Init { byte: 0x11, prov: Some(3) };
    let mut prov_copy_src = le_bytes_with_prov(&EXPECTED_U32.to_le_bytes(), None);
    prov_copy_src[2] = LeanAllocByte::Init { byte: 0x34, prov: Some(3) };

    let q_read_prov_full = q(
        vec![ptr_arg(Some(2), 0)],
        vec![alloc_with_bytes(2, 3, LeanMutability::Shared, prov_full_bytes), t3.clone()],
    );
    let q_read_prov_partial = q(
        vec![ptr_arg(Some(2), 0)],
        vec![alloc_with_bytes(2, 3, LeanMutability::Shared, prov_partial_last), t3.clone()],
    );
    let q_copy_prov = q(
        vec![ptr_arg(Some(2), 0), ptr_arg(Some(4), 0), s_usz(4)],
        vec![
            alloc_with_bytes(2, 2, LeanMutability::Shared, prov_copy_src),
            t3,
            uninit_alloc(4, 2, 4),
        ],
    );

    let mut uninit_u32 = le_bytes_with_prov(&[0x78, 0x56, 0x34], None);
    uninit_u32.push(LeanAllocByte::Uninit);
    let q_read_u32_uninit = q(
        vec![ptr_arg(Some(2), 0)],
        vec![alloc_with_bytes(2, 2, LeanMutability::Shared, uninit_u32)],
    );
    let q_read_u32_oob = q(vec![ptr_arg(Some(2), 2)], vec![p_sh(2, 2, &[1, 2, 3, 4])]);
    let q_read_u32_null = q(vec![ptr_arg(None, 0)], vec![p_sh(2, 2, &[1, 2, 3, 4])]);
    let q_write_u32_oob =
        q(vec![ptr_arg(Some(2), 2), s_u32(0x1122_3344)], vec![p_mt(2, 2, &[0, 0, 0, 0])]);
    let q_copy_overlap = q(
        vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 2), s_usz(4)],
        vec![p_mt(2, 0, &[1, 2, 3, 4, 5, 6, 7, 8])],
    );
    let q_copy_oob_src = q(
        vec![ptr_arg(Some(2), 2), ptr_arg(Some(3), 0), s_usz(4)],
        vec![p_sh(2, 0, &[1, 2, 3, 4]), p_mt(3, 0, &[0; 8])],
    );
    let q_copy_from_overlap = q(
        vec![ptr_arg(Some(2), 2), ptr_arg(Some(2), 0), s_usz(4)],
        vec![p_mt(2, 0, &[1, 2, 3, 4, 5, 6, 7, 8])],
    );

    // Exercise `render_v2_kernel_wrapper` live for `ReturnedVal`,
    // `Unsupported`, and `Ub` outcomes.
    for (name, prog, query, exp) in [
        (
            "WrapReadUnalignedOk.lean",
            "prog_read_unaligned_u32",
            &q_read_u32_odd,
            ExpectedKernelOutcome::ReturnedVal(s_u32(EXPECTED_U32)),
        ),
        (
            "WrapReadUnalignedProvRefused.lean",
            "prog_read_unaligned_usize",
            &q_read_prov_full,
            ExpectedKernelOutcome::Unsupported,
        ),
        (
            "WrapCopyOverlapUb.lean",
            "prog_copy_nonoverlapping_u8_then_read_u32",
            &q_copy_overlap,
            ExpectedKernelOutcome::Ub,
        ),
    ] {
        let src = render_v2_kernel_wrapper("Entries", prog, query, DEFAULT_FUEL, &exp)
            .expect("render Profile v2 kernel wrapper");
        env.check_lean_file(&cap_dir, &compiled.lean_path, name, &src);
    }

    #[derive(Clone, Copy)]
    enum ProbeKind {
        Ok(LeanIntWidth, IntKind, u128),
        Refusal(IntKind, u128),
        Ub,
    }
    use IntKind as K;
    use LeanIntWidth as W;
    use ProbeKind::{Ok as P, Refusal as R, Ub as U};

    let u32_ok = P(W::I32, K::U32, u128::from(EXPECTED_U32));
    let u32_wr = P(W::I32, K::U32, u128::from(EXPECTED_WRITE_U32));
    let u64_ok = P(W::I64, K::U64, u128::from(EXPECTED_U64));
    let copy_rf = R(K::U32, 1);
    let usz_rf = R(K::Usize, u128::from(EXPECTED_U64));
    let u64_rf = R(K::U64, u128::from(EXPECTED_U64));
    let cp = "copy_nonoverlapping_u8_then_read_u32";
    let cf = "copy_from_nonoverlapping_u8_then_read_u32";
    let cp_only = "copy_nonoverlapping_u8_only";
    let cf_only = "copy_from_nonoverlapping_u8_only";
    let probes: [(&str, &str, &LeanQuery, ProbeKind); 18] = [
        // Positive differential parity (6 cases).
        ("read_unaligned_u32_odd_offset_ok", "read_unaligned_u32", &q_read_u32_odd, u32_ok),
        ("read_unaligned_u64_unaligned_offset_ok", "read_unaligned_u64", &q_read_u64_odd, u64_ok),
        (
            "write_then_read_unaligned_u32_odd_offset_ok",
            "write_then_read_unaligned_u32",
            &q_write_read_u32_odd,
            u32_wr,
        ),
        ("copy_nonoverlapping_u8_disjoint_allocs_ok", cp, &q_copy_disjoint, u32_ok),
        (
            "copy_nonoverlapping_u8_same_alloc_nonoverlapping_ok",
            cp,
            &q_copy_same_alloc_nonoverlap,
            u32_ok,
        ),
        ("copy_from_nonoverlapping_u8_disjoint_ok", cf, &q_copy_disjoint, u32_ok),
        // Negative fail-closed provenance litmus probes (5 cases).
        (
            "read_unaligned_usize_prov_bytes_refused",
            "read_unaligned_usize",
            &q_read_prov_full,
            usz_rf,
        ),
        (
            "read_unaligned_u8_prov_byte_refused",
            "read_unaligned_u8",
            &q_read_prov_full,
            R(K::U8, 0x88),
        ),
        (
            "read_unaligned_u64_partial_prov_byte_refused",
            "read_unaligned_u64",
            &q_read_prov_partial,
            u64_rf,
        ),
        ("copy_nonoverlapping_u8_prov_bytes_refused", cp_only, &q_copy_prov, copy_rf),
        ("copy_from_nonoverlapping_u8_prov_bytes_refused", cf_only, &q_copy_prov, copy_rf),
        // Positive UB-detection litmus probes (7 cases).
        ("read_unaligned_u32_uninit_ub", "read_unaligned_u32", &q_read_u32_uninit, U),
        ("read_unaligned_u32_oob_ub", "read_unaligned_u32", &q_read_u32_oob, U),
        ("read_unaligned_u32_null_ub", "read_unaligned_u32", &q_read_u32_null, U),
        ("write_unaligned_u32_oob_ub", "write_unaligned_u32_only", &q_write_u32_oob, U),
        ("copy_nonoverlapping_u8_overlap_ub", cp, &q_copy_overlap, U),
        ("copy_nonoverlapping_u8_oob_src_ub", cp, &q_copy_oob_src, U),
        ("copy_from_nonoverlapping_u8_overlap_ub", cf, &q_copy_from_overlap, U),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n{IS_UNSUPPORTED_HELPER}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            P(w, _, bits) => {
                format!("isScalar {} {bits} (runCase prog_{func} {q_lit})", width_str(w).0)
            }
            R(..) => format!("isUnsupported (runCase prog_{func} {q_lit})"),
            U => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "PtrRawOpsMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("ptr_raw_ops_miri.rs");
    fs::write(&miri_src_path, RAW_OPS_MIRI_SRC).expect("write ptr_raw_ops_miri.rs");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                P(_, int_kind, bits) | R(int_kind, bits) => {
                    (Expectation::Pass, Some(MirValue::Int { int_kind, bits }))
                }
                U => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for raw-ptr CTFE probes");

    for (id, func, query, kind) in &probes {
        let (lean_leg, expected_supported) = match *kind {
            P(_, int_kind, bits) => {
                (LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind, bits })), true)
            }
            R(..) => (LegOutcome::Unsupported("lean_kernel_ctfe_prov_refusal".into()), false),
            U => (LegOutcome::Ub("lean_kernel_ub".into()), true),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let body_id = compiled.body_ids_by_fn[*func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, query)
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, expected_supported, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?} verdict={v:?}"
        );
        match *kind {
            R(int_kind, bits) => {
                assert_eq!(
                    miri_leg,
                    LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind, bits })),
                    "{id}: unexpected Miri return on CTFE refusal probe"
                );
                assert_eq!(v.disposition, ThreeWayDisposition::UnbridgedLeanRefusal);
                if env.mir_eval.is_some() {
                    assert!(
                        matches!(mirror_leg, LegOutcome::Unsupported(_)),
                        "expected anneal-mir-eval Unsupported on {id}, got {mirror_leg:?}"
                    );
                }
            }
            P(..) | U => {
                let expected_disp = if env.mir_eval.is_some() {
                    ThreeWayDisposition::Pass3Way
                } else {
                    ThreeWayDisposition::MirrorLag
                };
                assert_eq!(
                    v.disposition, expected_disp,
                    "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
                );
            }
        }
    }
}

pub(super) fn raw_address_of_ptr_and_ref_struct_ctfe_fail_closed_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-addressof-ctfe-")
        .tempdir()
        .expect("create raw AddressOf CTFE tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let plain_dir = work_dir.join("plain_control");
    fs::create_dir_all(&plain_dir).expect("create plain_control tempdir");

    let src_path = work_dir.join("struct_addressof_ctfe.rs");
    fs::write(&src_path, STRUCT_ADDRESS_OF_CTFE_SRC).expect("write struct_addressof_ctfe.rs");

    let miri_expected = [
        ("leak_ptr_struct_via_read_unaligned", MirValue::Bool { value: true }),
        ("leak_ptr_struct_via_copy_nonoverlapping", MirValue::Bool { value: true }),
        ("leak_ref_struct_via_raw_address_of", MirValue::Bool { value: true }),
        (
            "plain_struct_raw_address_of_read_unaligned_control",
            MirValue::Int { int_kind: IntKind::Usize, bits: 0x1234_5678 },
        ),
    ];
    let miri_cases: Vec<_> = miri_expected
        .iter()
        .map(|(id, ret)| mk_miri_case(id, &src_path, id, Expectation::Pass, Some(ret.clone())))
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for struct raw AddressOf CTFE probes");
    for (id, expected) in &miri_expected {
        assert_eq!(
            miri_outcomes[*id],
            ObservedOutcome::Returned { value: expected.clone() },
            "unexpected Miri outcome for {id}"
        );
    }

    // Positive control: scalar-only `PlainView` captures and passes parity.
    let compiled_plain = env.capture_and_compile_v2(
        &plain_dir,
        "plain_addressof_control",
        &src_path,
        &["plain_struct_raw_address_of_read_unaligned_control"],
    );
    let empty_q = LeanQuery::empty();
    let plain_wrap = render_v2_kernel_wrapper(
        "Entries",
        "prog_plain_struct_raw_address_of_read_unaligned_control",
        &empty_q,
        DEFAULT_FUEL,
        &ExpectedKernelOutcome::ReturnedVal(scalar_val(LeanIntWidth::Isize, 0x1234_5678)),
    )
    .expect("render PlainView positive control wrapper");
    env.check_lean_file(
        &plain_dir,
        &compiled_plain.lean_path,
        "WrapPlainAddressOfControl.lean",
        &plain_wrap,
    );
    // `anneal-mir-eval`'s `ir::Ty` does not yet deserialize `Ty::Struct`, so
    // cross-check the `PlainView` struct control in two-way Miri == Lean mode
    // (`MirrorLag`, matching `prov_str_ops_v2` in
    // `prov_scalar_and_ptr_splice_probes.rs`).
    let plain_miri =
        observed_to_leg(&miri_outcomes["plain_struct_raw_address_of_read_unaligned_control"]);
    let plain_lean = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
        int_kind: IntKind::Usize,
        bits: 0x1234_5678,
    }));
    let plain_mirror = LegOutcome::Unsupported("mir_eval_struct_ty_lag".into());
    let plain_v = classify_three_way(&plain_miri, &plain_lean, &plain_mirror, true, false);
    assert!(
        !plain_v.blocks_merge && plain_v.counts_as_lean_pass,
        "PlainView positive control blocked: miri={plain_miri:?} lean={plain_lean:?} verdict={plain_v:?}"
    );
    assert_eq!(plain_v.disposition, ThreeWayDisposition::MirrorLag);

    // Negative capture probes: raw `AddressOf` over `PtrView` and `RefView`
    // must fail closed in `anneal-rustc-capture` with exact diagnostics.
    assert_capture_refused_with_reasons(
        &env,
        &work_dir,
        &src_path,
        &miri_outcomes,
        &[
            (
                "leak_ptr_struct_via_read_unaligned",
                "Rvalue::AddressOf on a local containing pointers, references, or heap handles is unsupported",
            ),
            (
                "leak_ptr_struct_via_copy_nonoverlapping",
                "Rvalue::AddressOf on a local containing pointers, references, or heap handles is unsupported",
            ),
            ("leak_ref_struct_via_raw_address_of", "body mixes reference and raw-pointer locals"),
        ],
    );

    // Direct Lean `decide +kernel` defense-in-depth verification on synthetic
    // MIR states (proving Lean fails closed even if a body bypassed capture).
    let lean_path = env.lean_session.lean_path_with(None).expect("resolve base LEAN_PATH");
    check_lean_file_with(
        &env.lean_session.lean_bin,
        &work_dir,
        &lean_path,
        "RawAddressOfCtfeDefenseInDepth.lean",
        DIRECT_DEFENSE_IN_DEPTH_LEAN,
    );
}
