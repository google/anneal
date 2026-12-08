// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for aligned raw
//! pointer memory operations `core::ptr::{read, write, copy, swap}` and their
//! inherent pointer methods (`CoreCallOp::PtrRead`, `CoreCallOp::PtrWrite`,
//! `CoreCallOp::PtrCopy`, `CoreCallOp::PtrCopyFrom`, `CoreCallOp::PtrSwap`):
//!
//! 1. Positive differential parity across live Miri and Lean `decide +kernel`
//!    covering aligned `ptr::read` (`u32`, `bool`, and ZST `()` including
//!    aligned null), `ptr::write` into uninitialized memory, `ptr::copy` and
//!    `<*mut T>::copy_from` on disjoint, overlapping forward, overlapping
//!    backward, and zero-count regions, and `ptr::swap` on disjoint, equal
//!    (`x == y`), and partially overlapping `[u32; 3]` spans.
//! 2. Deliberate-UB probes covering unaligned, null, out-of-bounds, and invalid
//!    bit-pattern (`bool` byte `2`) accesses where both live Miri and Lean
//!    `decide +kernel` reject execution as undefined behavior.
//! 3. Direct kernel-checked `execCoreCallWithMemOutcome` theorems covering
//!    read-only allocation writes/swaps, dead allocations, byte counts
//!    exceeding `isize::MAX`, and fail-closed `.unsupported` on provenance
//!    bytes.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LeanVal,
        LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, ptr_arg, render_lean_query_literal, scalar_val, width_str,
};

const PTR_RW_COPY_SWAP_DEFS: &str = r#"
pub unsafe fn read_u32(p: *const u32) -> u32 {
    unsafe { core::ptr::read(p) }
}

pub unsafe fn read_bool_as_u32(p: *const bool) -> u32 {
    if unsafe { core::ptr::read(p) } { 1 } else { 0 }
}

pub unsafe fn read_unit_ok(p: *const ()) -> u32 {
    unsafe { core::ptr::read(p) };
    7
}

pub unsafe fn write_then_read_u32(p: *mut u32, v: u32) -> u32 {
    unsafe {
        core::ptr::write(p, v);
        p.read()
    }
}

pub unsafe fn write_u32_only(p: *mut u32, v: u32) -> u32 {
    unsafe { core::ptr::write(p, v) };
    1
}

pub unsafe fn copy_u32_and_sum(
    src: *const u32,
    dst: *mut u32,
    count: usize,
    out: *const u32,
) -> u32 {
    unsafe {
        core::ptr::copy(src, dst, count);
        let a = out.read();
        let b = out.add(1).read();
        let c = out.add(2).read();
        a.wrapping_add(b.wrapping_mul(10)).wrapping_add(c.wrapping_mul(100))
    }
}

pub unsafe fn copy_from_u32_and_sum(
    dst: *mut u32,
    src: *const u32,
    count: usize,
    out: *const u32,
) -> u32 {
    unsafe {
        dst.copy_from(src, count);
        let a = out.read();
        let b = out.add(1).read();
        let c = out.add(2).read();
        a.wrapping_add(b.wrapping_mul(10)).wrapping_add(c.wrapping_mul(100))
    }
}

pub unsafe fn copy_u32_only(src: *const u32, dst: *mut u32, count: usize) -> u32 {
    unsafe { core::ptr::copy(src, dst, count) };
    1
}

pub unsafe fn swap_u32_pair_sum(x: *mut u32, y: *mut u32) -> u32 {
    unsafe {
        core::ptr::swap(x, y);
        x.read().wrapping_mul(1000).wrapping_add(y.read())
    }
}

pub unsafe fn swap_arr3_u32_code(
    x: *mut [u32; 3],
    y: *mut [u32; 3],
    base: *const u32,
) -> u32 {
    unsafe {
        core::ptr::swap(x, y);
        let v0 = base.read();
        let v1 = base.add(1).read();
        let v2 = base.add(2).read();
        let v3 = base.add(3).read();
        v0.wrapping_mul(1000)
            .wrapping_add(v1.wrapping_mul(100))
            .wrapping_add(v2.wrapping_mul(10))
            .wrapping_add(v3)
    }
}

pub unsafe fn swap_u32_only(x: *mut u32, y: *mut u32) -> u32 {
    unsafe { core::ptr::swap(x, y) };
    1
}
"#;

const PTR_RW_COPY_SWAP_MIRI_WRAPPERS: &str = r#"
use core::mem::MaybeUninit;

pub fn miri_read_u32_ok() -> u32 {
    let x: u32 = core::hint::black_box(0x1234_5678);
    unsafe { read_u32(&raw const x) }
}

pub fn miri_read_bool_ok() -> u32 {
    let b: bool = core::hint::black_box(true);
    unsafe { read_bool_as_u32(&raw const b) }
}

pub fn miri_read_unit_null_ok() -> u32 {
    let p: *const () = core::hint::black_box(core::ptr::null());
    unsafe { read_unit_ok(p) }
}

pub fn miri_write_uninit_then_read_u32_ok() -> u32 {
    let mut slot = MaybeUninit::<u32>::uninit();
    unsafe { write_then_read_u32(slot.as_mut_ptr(), core::hint::black_box(0xCAFE_BABE)) }
}

pub fn miri_copy_overlap_forward_ok() -> u32 {
    let mut arr: [u32; 4] = core::hint::black_box([10, 20, 30, 40]);
    let p = arr.as_mut_ptr();
    unsafe { copy_u32_and_sum(p as *const u32, p.add(1), 3, p.add(1) as *const u32) }
}

pub fn miri_copy_from_overlap_backward_ok() -> u32 {
    let mut arr: [u32; 4] = core::hint::black_box([10, 20, 30, 40]);
    let p = arr.as_mut_ptr();
    unsafe { copy_from_u32_and_sum(p, p.add(1) as *const u32, 3, p as *const u32) }
}

pub fn miri_copy_zero_count_null_ok() -> u32 {
    let s: *const u32 = core::hint::black_box(core::ptr::null());
    let d: *mut u32 = core::hint::black_box(core::ptr::null_mut());
    unsafe { copy_u32_only(s, d, 0) }
}

pub fn miri_swap_disjoint_ok() -> u32 {
    let mut x: u32 = core::hint::black_box(11);
    let mut y: u32 = core::hint::black_box(22);
    unsafe { swap_u32_pair_sum(&raw mut x, &raw mut y) }
}

pub fn miri_swap_equal_ptr_ok() -> u32 {
    let mut x: u32 = core::hint::black_box(42);
    let p = &raw mut x;
    unsafe { swap_u32_pair_sum(p, p) }
}

pub fn miri_swap_overlap_arr3_ok() -> u32 {
    let mut arr: [u32; 4] = core::hint::black_box([0, 1, 2, 3]);
    let p = arr.as_mut_ptr();
    unsafe {
        swap_arr3_u32_code(
            p as *mut [u32; 3],
            p.add(1) as *mut [u32; 3],
            p as *const u32,
        )
    }
}

pub fn miri_read_u32_unaligned_ub() -> u32 {
    let arr: [u32; 2] = core::hint::black_box([0x1122_3344, 0x5566_7788]);
    let p = unsafe { (arr.as_ptr() as *const u8).add(1) as *const u32 };
    unsafe { read_u32(p) }
}

pub fn miri_read_u32_null_ub() -> u32 {
    let p: *const u32 = core::hint::black_box(core::ptr::null());
    unsafe { read_u32(p) }
}

pub fn miri_read_u32_oob_ub() -> u32 {
    let arr: [u32; 2] = core::hint::black_box([1, 2]);
    let p = unsafe { arr.as_ptr().add(2) };
    unsafe { read_u32(p) }
}

pub fn miri_read_bool_invalid_byte_ub() -> u32 {
    let b: u8 = core::hint::black_box(2);
    unsafe { read_bool_as_u32(&raw const b as *const bool) }
}

pub fn miri_write_u32_unaligned_ub() -> u32 {
    let mut arr: [u32; 2] = core::hint::black_box([0, 0]);
    let p = unsafe { (arr.as_mut_ptr() as *mut u8).add(1) as *mut u32 };
    unsafe { write_u32_only(p, 0x1122_3344) }
}

pub fn miri_write_u32_oob_ub() -> u32 {
    let mut arr: [u32; 2] = core::hint::black_box([0, 0]);
    let p = unsafe { arr.as_mut_ptr().add(2) };
    unsafe { write_u32_only(p, 0x1122_3344) }
}

pub fn miri_copy_u32_unaligned_ub() -> u32 {
    let mut arr: [u32; 4] = core::hint::black_box([1, 2, 3, 4]);
    let p = arr.as_mut_ptr();
    let bad_src = unsafe { (p as *const u8).add(1) as *const u32 };
    unsafe { copy_u32_only(bad_src, p.add(1), 1) }
}

pub fn miri_copy_u32_oob_ub() -> u32 {
    let src: [u32; 2] = core::hint::black_box([1, 2]);
    let mut dst: [u32; 2] = core::hint::black_box([0, 0]);
    unsafe { copy_u32_only(src.as_ptr().add(1), dst.as_mut_ptr(), 2) }
}

pub fn miri_swap_u32_unaligned_ub() -> u32 {
    let mut arr: [u32; 3] = core::hint::black_box([1, 2, 3]);
    let p = arr.as_mut_ptr();
    let bad_y = unsafe { (p as *mut u8).add(1) as *mut u32 };
    unsafe { swap_u32_only(p, bad_y) }
}

pub fn miri_swap_u32_oob_ub() -> u32 {
    let mut arr: [u32; 2] = core::hint::black_box([1, 2]);
    let p = arr.as_mut_ptr();
    unsafe { swap_u32_only(p, p.add(2)) }
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

fn s_usz(v: u64) -> LeanVal {
    scalar_val(LeanIntWidth::Isize, u128::from(v))
}

fn u32_slice_alloc(id: u64, mutability: LeanMutability, vals: &[u32]) -> LeanAllocation {
    let mut bytes = Vec::with_capacity(vals.len() * 4);
    for v in vals {
        bytes.extend(le_bytes_with_prov(&v.to_le_bytes(), None));
    }
    LeanAllocation { alloc_id: id, align_log2: 2, mutability, bytes, live: true }
}

fn u8_slice_alloc(id: u64, mutability: LeanMutability, vals: &[u8]) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 0,
        mutability,
        bytes: le_bytes_with_prov(vals, None),
        live: true,
    }
}

fn uninit_u32_alloc(id: u64) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 2,
        mutability: LeanMutability::Mut,
        bytes: vec![LeanAllocByte::Uninit; 4],
        live: true,
    }
}

#[test]
fn ptr_read_write_copy_swap_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-ptr-rw-copy-swap-")
        .tempdir()
        .expect("create ptr_rw_copy_swap differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("ptr_rw_copy_swap_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("ptr_rw_copy_swap_v2.rs");
    fs::write(&src_path, PTR_RW_COPY_SWAP_DEFS).expect("write ptr_rw_copy_swap_v2.rs");
    let selected = [
        "read_u32",
        "read_bool_as_u32",
        "read_unit_ok",
        "write_then_read_u32",
        "write_u32_only",
        "copy_u32_and_sum",
        "copy_from_u32_and_sum",
        "copy_u32_only",
        "swap_u32_pair_sum",
        "swap_arr3_u32_code",
        "swap_u32_only",
    ];
    let compiled =
        env.capture_and_compile_v2(&cap_dir, "ptr_rw_copy_swap_v2", &src_path, &selected);

    let cap_text =
        fs::read_to_string(&compiled.capture_json).expect("read ptr_rw_copy_swap capture.json");
    for expected_op in ["ptr_read", "ptr_write", "ptr_copy", "ptr_copy_from", "ptr_swap"] {
        assert!(cap_text.contains(expected_op), "expected {expected_op} in capture.json");
    }

    #[derive(Clone, Copy)]
    enum ProbeKind {
        Ok(u32),
        Ub,
    }

    let q = |args: Vec<LeanVal>, caller_mem: Vec<LeanAllocation>| LeanQuery { args, caller_mem };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 20] = [
        (
            "read_u32_ok",
            "read_u32",
            q(
                vec![ptr_arg(Some(2), 0)],
                vec![u32_slice_alloc(2, LeanMutability::Shared, &[0x1234_5678])],
            ),
            ProbeKind::Ok(0x1234_5678),
        ),
        (
            "read_bool_ok",
            "read_bool_as_u32",
            q(vec![ptr_arg(Some(2), 0)], vec![u8_slice_alloc(2, LeanMutability::Shared, &[1])]),
            ProbeKind::Ok(1),
        ),
        ("read_unit_null_ok", "read_unit_ok", q(vec![ptr_arg(None, 0)], vec![]), ProbeKind::Ok(7)),
        (
            "write_uninit_then_read_u32_ok",
            "write_then_read_u32",
            q(vec![ptr_arg(Some(2), 0), s_u32(0xCAFE_BABE)], vec![uninit_u32_alloc(2)]),
            ProbeKind::Ok(0xCAFE_BABE),
        ),
        (
            "copy_overlap_forward_ok",
            "copy_u32_and_sum",
            q(
                vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 4), s_usz(3), ptr_arg(Some(2), 4)],
                vec![u32_slice_alloc(2, LeanMutability::Mut, &[10, 20, 30, 40])],
            ),
            ProbeKind::Ok(3210),
        ),
        (
            "copy_from_overlap_backward_ok",
            "copy_from_u32_and_sum",
            q(
                vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 4), s_usz(3), ptr_arg(Some(2), 0)],
                vec![u32_slice_alloc(2, LeanMutability::Mut, &[10, 20, 30, 40])],
            ),
            ProbeKind::Ok(4320),
        ),
        (
            "copy_zero_count_null_ok",
            "copy_u32_only",
            q(vec![ptr_arg(None, 0), ptr_arg(None, 0), s_usz(0)], vec![]),
            ProbeKind::Ok(1),
        ),
        (
            "swap_disjoint_ok",
            "swap_u32_pair_sum",
            q(
                vec![ptr_arg(Some(2), 0), ptr_arg(Some(3), 0)],
                vec![
                    u32_slice_alloc(2, LeanMutability::Mut, &[11]),
                    u32_slice_alloc(3, LeanMutability::Mut, &[22]),
                ],
            ),
            ProbeKind::Ok(22011),
        ),
        (
            "swap_equal_ptr_ok",
            "swap_u32_pair_sum",
            q(
                vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 0)],
                vec![u32_slice_alloc(2, LeanMutability::Mut, &[42])],
            ),
            ProbeKind::Ok(42042),
        ),
        (
            "swap_overlap_arr3_ok",
            "swap_arr3_u32_code",
            q(
                vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 4), ptr_arg(Some(2), 0)],
                vec![u32_slice_alloc(2, LeanMutability::Mut, &[0, 1, 2, 3])],
            ),
            ProbeKind::Ok(1012),
        ),
        (
            "read_u32_unaligned_ub",
            "read_u32",
            q(
                vec![ptr_arg(Some(2), 1)],
                vec![u32_slice_alloc(2, LeanMutability::Shared, &[0x1122_3344, 0x5566_7788])],
            ),
            ProbeKind::Ub,
        ),
        ("read_u32_null_ub", "read_u32", q(vec![ptr_arg(None, 0)], vec![]), ProbeKind::Ub),
        (
            "read_u32_oob_ub",
            "read_u32",
            q(vec![ptr_arg(Some(2), 8)], vec![u32_slice_alloc(2, LeanMutability::Shared, &[1, 2])]),
            ProbeKind::Ub,
        ),
        (
            "read_bool_invalid_byte_ub",
            "read_bool_as_u32",
            q(vec![ptr_arg(Some(2), 0)], vec![u8_slice_alloc(2, LeanMutability::Shared, &[2])]),
            ProbeKind::Ub,
        ),
        (
            "write_u32_unaligned_ub",
            "write_u32_only",
            q(
                vec![ptr_arg(Some(2), 1), s_u32(0x1122_3344)],
                vec![u32_slice_alloc(2, LeanMutability::Mut, &[0, 0])],
            ),
            ProbeKind::Ub,
        ),
        (
            "write_u32_oob_ub",
            "write_u32_only",
            q(
                vec![ptr_arg(Some(2), 8), s_u32(0x1122_3344)],
                vec![u32_slice_alloc(2, LeanMutability::Mut, &[0, 0])],
            ),
            ProbeKind::Ub,
        ),
        (
            "copy_u32_unaligned_ub",
            "copy_u32_only",
            q(
                vec![ptr_arg(Some(2), 1), ptr_arg(Some(2), 4), s_usz(1)],
                vec![u32_slice_alloc(2, LeanMutability::Mut, &[1, 2, 3, 4])],
            ),
            ProbeKind::Ub,
        ),
        (
            "copy_u32_oob_ub",
            "copy_u32_only",
            q(
                vec![ptr_arg(Some(2), 4), ptr_arg(Some(3), 0), s_usz(2)],
                vec![
                    u32_slice_alloc(2, LeanMutability::Shared, &[1, 2]),
                    u32_slice_alloc(3, LeanMutability::Mut, &[0, 0]),
                ],
            ),
            ProbeKind::Ub,
        ),
        (
            "swap_u32_unaligned_ub",
            "swap_u32_only",
            q(
                vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 1)],
                vec![u32_slice_alloc(2, LeanMutability::Mut, &[1, 2, 3])],
            ),
            ProbeKind::Ub,
        ),
        (
            "swap_u32_oob_ub",
            "swap_u32_only",
            q(
                vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 8)],
                vec![u32_slice_alloc(2, LeanMutability::Mut, &[1, 2])],
            ),
            ProbeKind::Ub,
        ),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0,
                bits
            ),
            ProbeKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    batch_lean.push_str(
        r#"
private noncomputable def directPtrMem : MemoryState := {
  nextAllocId := 5,
  allocations := [
    { allocId := 1, alignLog2 := 2, mutability := .shared,
      bytes := [AllocByte.init (UInt8.ofNat 1) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none],
      live := true },
    { allocId := 2, alignLog2 := 2, mutability := .mut,
      bytes := [AllocByte.init (UInt8.ofNat 2) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none],
      live := true },
    { allocId := 3, alignLog2 := 2, mutability := .mut,
      bytes := [AllocByte.init (UInt8.ofNat 3) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none],
      live := false },
    { allocId := 4, alignLog2 := 0, mutability := .mut,
      bytes := [AllocByte.init (UInt8.ofNat 7) (some 2),
                AllocByte.init (UInt8.ofNat 8) none],
      live := true }
  ]
}

private theorem direct_ptr_write_readonly_ub :
    (match execCoreCallWithMemOutcome directPtrMem (.ptrWrite (.int .i32 false))
        [(.rawPtr .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩),
         (.int .i32 false, .scalar ⟨.i32, false, BitVec.ofNat 128 9⟩)] .unit with
     | .fault .undefined => true | _ => false) = true := by decide +kernel

private theorem direct_ptr_read_dead_ub :
    (match execCoreCallWithMemOutcome directPtrMem (.ptrRead .shared (.int .i32 false))
        [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 3, UInt64.ofNat 0, .isize⟩)]
        (.int .i32 false) with
     | .fault .undefined => true | _ => false) = true := by decide +kernel

private theorem direct_ptr_swap_readonly_ub :
    (match execCoreCallWithMemOutcome directPtrMem (.ptrSwap (.int .i32 false))
        [(.rawPtr .mut (.int .i32 false), .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩),
         (.rawPtr .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩)] .unit with
     | .fault .undefined => true | _ => false) = true := by decide +kernel

private theorem direct_ptr_copy_isize_max_ub :
    (match execCoreCallWithMemOutcome directPtrMem (.ptrCopy .shared (.int .i32 false))
        [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩),
         (.rawPtr .mut (.int .i32 false), .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 (Nat.pow 2 62)⟩)]
        .unit with
     | .fault .undefined => true | _ => false) = true := by decide +kernel

private theorem direct_ptr_read_copy_swap_prov_unsupported :
    (match execCoreCallWithMemOutcome directPtrMem (.ptrRead .shared (.int .i8 false))
        [(.rawPtr .shared (.int .i8 false), .ptr ⟨some 4, UInt64.ofNat 0, .isize⟩)]
        (.int .i8 false) with
     | .fault .unsupported => true | _ => false) &&
    (match execCoreCallWithMemOutcome directPtrMem (.ptrCopy .shared (.int .i8 false))
        [(.rawPtr .shared (.int .i8 false), .ptr ⟨some 4, UInt64.ofNat 0, .isize⟩),
         (.rawPtr .mut (.int .i8 false), .ptr ⟨some 4, UInt64.ofNat 1, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)] .unit with
     | .fault .unsupported => true | _ => false) &&
    (match execCoreCallWithMemOutcome directPtrMem (.ptrSwap (.int .i8 false))
        [(.rawPtr .mut (.int .i8 false), .ptr ⟨some 4, UInt64.ofNat 0, .isize⟩),
         (.rawPtr .mut (.int .i8 false), .ptr ⟨some 4, UInt64.ofNat 1, .isize⟩)] .unit with
     | .fault .unsupported => true | _ => false) = true := by decide +kernel
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "PtrRwCopySwapMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("ptr_rw_copy_swap_miri.rs");
    fs::write(&miri_src_path, format!("{PTR_RW_COPY_SWAP_DEFS}\n{PTR_RW_COPY_SWAP_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::Ok(v) => (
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
        .expect("execute live Miri batch for ptr_rw_copy_swap probes");

    for (id, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::Ok(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U32,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        // `tools/anneal-mir-eval` does not yet mirror `ptr_read`, `ptr_write`,
        // `ptr_copy`, `ptr_copy_from`, or `ptr_swap`, so the optional mirror
        // leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_ptr_rw_copy_swap_op_lag".into());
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
