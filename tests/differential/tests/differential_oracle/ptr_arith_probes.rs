// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for `core::ptr`
//! raw-pointer arithmetic methods (`offset`, `sub`, `wrapping_offset`,
//! `wrapping_add`, `wrapping_sub`, `byte_offset`, `byte_add`, `byte_sub`,
//! `wrapping_byte_offset`, `wrapping_byte_add`, `wrapping_byte_sub`):
//!
//! 1. Positive value parity across live Miri and Lean `decide +kernel` for
//!    signed/unsigned element-stride and byte-stride checked arithmetic, ZST
//!    pointer arithmetic, modular wrapping arithmetic leaving and re-entering
//!    an allocation with provenance intact, and wide `*const [u8]` /
//!    `*const str` byte-stride operations preserving length metadata.
//! 2. Deliberate-UB probes (out-of-bounds positive/negative `offset`, `sub`
//!    underflow, `sub` starting from an out-of-bounds wrapped pointer, and
//!    out-of-bounds `byte_add`/`byte_sub`) where both live Miri and Lean
//!    `decide +kernel` reject execution as undefined behavior.
//! 3. Direct kernel-checked `execCoreCallOp` theorems for `isize::MAX`
//!    overflow, null/dead-allocation faults, ZST zero-delta acceptance, and
//!    64-bit modular wrapping subtraction.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanScalarVal, LeanVal, LegOutcome, ThreeWayDisposition,
        classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const PTR_ARITH_DEFS: &str = r#"
pub fn elem_offset_and_sub(step_fwd: isize, step_back: usize) -> u32 {
    let buf: [u32; 4] = [10, 20, 30, 40];
    let p: *const u32 = (&raw const buf).cast::<u32>();
    unsafe {
        let q = p.offset(step_fwd);
        let r = q.sub(step_back);
        *r
    }
}

pub fn elem_offset_neg_mut(delta: isize) -> u32 {
    let mut buf: [u32; 4] = [11, 22, 33, 44];
    let p: *mut u32 = (&raw mut buf).cast::<u32>();
    unsafe {
        let end = p.offset(3);
        let q = end.offset(delta);
        *q = *q + 1;
        *q
    }
}

pub fn elem_wrapping_roundtrip(dist: usize) -> u32 {
    let buf: [u32; 4] = [5, 15, 25, 35];
    let p: *const u32 = (&raw const buf).cast::<u32>();
    let oob = p.wrapping_add(dist).wrapping_offset(-2);
    let back = oob.wrapping_offset(2).wrapping_sub(dist).wrapping_add(2);
    unsafe { *back }
}

pub fn byte_arith_sized_and_zst(fwd_bytes: usize, back_bytes: usize) -> u32 {
    let buf: [u32; 4] = [100, 200, 300, 400];
    let p: *const u32 = (&raw const buf).cast::<u32>();
    let z: () = ();
    let zp: *const () = &raw const z;
    unsafe {
        let _z2 = zp.sub(7).offset(-3);
        let q = p.byte_add(fwd_bytes).byte_offset(4).byte_sub(back_bytes);
        *q
    }
}

pub fn byte_arith_wide_slice_and_str(idx: usize) -> u8 {
    let buf: [u8; 4] = [7, 17, 27, 37];
    let sp: *const [u8] = &raw const buf;
    let strp: *const str = sp as *const str;
    let wrapped_sp = sp.wrapping_byte_add(64).wrapping_byte_sub(64);
    let wrapped_str = strp.wrapping_byte_offset(-32).wrapping_byte_offset(32);
    unsafe {
        let a = *(sp.byte_add(2).cast::<u8>());
        let b = (*wrapped_sp)[idx];
        let c = (*(wrapped_str.byte_offset(0) as *const [u8]))[idx];
        a.wrapping_add(b).wrapping_add(c)
    }
}

pub fn offset_oob_pos_ub(n: isize) -> u32 {
    let buf: [u32; 4] = [1, 2, 3, 4];
    let p: *const u32 = (&raw const buf).cast::<u32>();
    unsafe {
        let _q = p.offset(n);
        0
    }
}

pub fn sub_oob_underflow_ub(n: usize) -> u32 {
    let buf: [u32; 4] = [1, 2, 3, 4];
    let p: *const u32 = (&raw const buf).cast::<u32>();
    unsafe {
        let _q = p.sub(n);
        0
    }
}

pub fn sub_from_oob_wrapped_ub() -> u32 {
    let buf: [u32; 4] = [1, 2, 3, 4];
    let p: *const u32 = (&raw const buf).cast::<u32>();
    let oob = p.wrapping_add(6);
    unsafe {
        let _back = oob.sub(4);
        0
    }
}

pub fn byte_add_oob_ub(n: usize) -> u32 {
    let buf: [u32; 4] = [1, 2, 3, 4];
    let p: *const u32 = (&raw const buf).cast::<u32>();
    unsafe {
        let _q = p.byte_add(n);
        0
    }
}

pub fn byte_sub_oob_ub(n: usize) -> u32 {
    let buf: [u32; 4] = [1, 2, 3, 4];
    let p: *const u32 = (&raw const buf).cast::<u32>();
    unsafe {
        let _q = p.byte_sub(n);
        0
    }
}
"#;

const PTR_ARITH_MIRI_WRAPPERS: &str = r#"
pub fn miri_elem_offset_and_sub_ok() -> u32 {
    elem_offset_and_sub(core::hint::black_box(3), core::hint::black_box(1))
}

pub fn miri_elem_offset_neg_mut_ok() -> u32 {
    elem_offset_neg_mut(core::hint::black_box(-2))
}

pub fn miri_elem_wrapping_roundtrip_ok() -> u32 {
    elem_wrapping_roundtrip(core::hint::black_box(128))
}

pub fn miri_byte_arith_sized_and_zst_ok() -> u32 {
    byte_arith_sized_and_zst(core::hint::black_box(8), core::hint::black_box(4))
}

pub fn miri_byte_arith_wide_slice_and_str_ok() -> u8 {
    byte_arith_wide_slice_and_str(core::hint::black_box(3))
}

pub fn miri_offset_oob_pos_ub() -> u32 {
    offset_oob_pos_ub(core::hint::black_box(5))
}

pub fn miri_offset_oob_neg_ub() -> u32 {
    offset_oob_pos_ub(core::hint::black_box(-1))
}

pub fn miri_sub_oob_underflow_ub() -> u32 {
    sub_oob_underflow_ub(core::hint::black_box(1))
}

pub fn miri_sub_from_oob_wrapped_ub() -> u32 {
    sub_from_oob_wrapped_ub()
}

pub fn miri_byte_add_oob_ub() -> u32 {
    byte_add_oob_ub(core::hint::black_box(17))
}

pub fn miri_byte_sub_oob_ub() -> u32 {
    byte_sub_oob_ub(core::hint::black_box(1))
}
"#;

fn s_usize(v: usize) -> LeanVal {
    scalar_val(LeanIntWidth::Isize, v as u128)
}

fn s_isize(v: isize) -> LeanVal {
    LeanVal::Scalar(LeanScalarVal {
        width: LeanIntWidth::Isize,
        signed: true,
        bits: (v as usize) as u128,
    })
}

#[test]
fn ptr_arith_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-ptr-arith-")
        .tempdir()
        .expect("create ptr_arith differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("ptr_arith_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("ptr_arith_v2.rs");
    fs::write(&src_path, PTR_ARITH_DEFS).expect("write ptr_arith_v2.rs");
    let selected = [
        "elem_offset_and_sub",
        "elem_offset_neg_mut",
        "elem_wrapping_roundtrip",
        "byte_arith_sized_and_zst",
        "byte_arith_wide_slice_and_str",
        "offset_oob_pos_ub",
        "sub_oob_underflow_ub",
        "sub_from_oob_wrapped_ub",
        "byte_add_oob_ub",
        "byte_sub_oob_ub",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "ptr_arith_v2", &src_path, &selected);

    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for expected_op in [
        "ptr_offset",
        "ptr_sub",
        "ptr_wrapping_offset",
        "ptr_wrapping_add",
        "ptr_wrapping_sub",
        "ptr_byte_offset",
        "ptr_byte_add",
        "ptr_byte_sub",
        "ptr_wrapping_byte_offset",
        "ptr_wrapping_byte_add",
        "ptr_wrapping_byte_sub",
    ] {
        let found = bodies.iter().any(|b| {
            b["blocks"].as_array().expect("blocks array").iter().any(|blk| {
                blk["terminator"]["kind"] == "core_call"
                    && blk["terminator"]["op"]["kind"] == expected_op
            })
        });
        assert!(found, "captured bodies must emit CoreCallOp::{expected_op}");
    }

    #[derive(Clone, Copy)]
    enum ProbeKind {
        OkU32(u32),
        OkU8(u8),
        Ub,
    }

    let probes: [(&str, &str, LeanQuery, ProbeKind); 11] = [
        (
            "elem_offset_and_sub_ok",
            "elem_offset_and_sub",
            LeanQuery { args: vec![s_isize(3), s_usize(1)], caller_mem: vec![] },
            ProbeKind::OkU32(30),
        ),
        (
            "elem_offset_neg_mut_ok",
            "elem_offset_neg_mut",
            LeanQuery { args: vec![s_isize(-2)], caller_mem: vec![] },
            ProbeKind::OkU32(23),
        ),
        (
            "elem_wrapping_roundtrip_ok",
            "elem_wrapping_roundtrip",
            LeanQuery { args: vec![s_usize(128)], caller_mem: vec![] },
            ProbeKind::OkU32(25),
        ),
        (
            "byte_arith_sized_and_zst_ok",
            "byte_arith_sized_and_zst",
            LeanQuery { args: vec![s_usize(8), s_usize(4)], caller_mem: vec![] },
            ProbeKind::OkU32(300),
        ),
        (
            "byte_arith_wide_slice_and_str_ok",
            "byte_arith_wide_slice_and_str",
            LeanQuery { args: vec![s_usize(3)], caller_mem: vec![] },
            ProbeKind::OkU8(101),
        ),
        (
            "offset_oob_pos_ub",
            "offset_oob_pos_ub",
            LeanQuery { args: vec![s_isize(5)], caller_mem: vec![] },
            ProbeKind::Ub,
        ),
        (
            "offset_oob_neg_ub",
            "offset_oob_pos_ub",
            LeanQuery { args: vec![s_isize(-1)], caller_mem: vec![] },
            ProbeKind::Ub,
        ),
        (
            "sub_oob_underflow_ub",
            "sub_oob_underflow_ub",
            LeanQuery { args: vec![s_usize(1)], caller_mem: vec![] },
            ProbeKind::Ub,
        ),
        (
            "sub_from_oob_wrapped_ub",
            "sub_from_oob_wrapped_ub",
            LeanQuery { args: vec![], caller_mem: vec![] },
            ProbeKind::Ub,
        ),
        (
            "byte_add_oob_ub",
            "byte_add_oob_ub",
            LeanQuery { args: vec![s_usize(17)], caller_mem: vec![] },
            ProbeKind::Ub,
        ),
        (
            "byte_sub_oob_ub",
            "byte_sub_oob_ub",
            LeanQuery { args: vec![s_usize(1)], caller_mem: vec![] },
            ProbeKind::Ub,
        ),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::OkU32(bits) => format!(
                "isScalar {} {} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0,
                bits
            ),
            ProbeKind::OkU8(bits) => format!(
                "isScalar {} {} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I8).0,
                bits
            ),
            ProbeKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    batch_lean.push_str(
        r#"
private noncomputable def directPtrArithMem : MemoryState := {
  nextAllocId := 3,
  allocations := [
    { allocId := 1, alignLog2 := 2, mutability := .mut,
      bytes := List.replicate 8 (AllocByte.init (UInt8.ofNat 0) none),
      live := true },
    { allocId := 2, alignLog2 := 2, mutability := .mut,
      bytes := List.replicate 8 (AllocByte.init (UInt8.ofNat 0) none),
      live := false }
  ]
}

private theorem direct_ptr_sub_isize_overflow_ub :
    (match execCoreCallOp directPtrArithMem (.ptrSub .shared (.int .i32 false))
        [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 4, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 (Nat.pow 2 62)⟩)]
        (.rawPtr .shared (.int .i32 false)) with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_ptr_offset_dead_alloc_ub :
    (match execCoreCallOp directPtrArithMem (.ptrOffset .shared (.int .i32 false))
        [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩),
         (.int .isize true, .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)]
        (.rawPtr .shared (.int .i32 false)) with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_ptr_sub_null_zero_ok_and_nonzero_ub :
    (match execCoreCallOp MemoryState.empty (.ptrSub .shared (.int .i32 false))
        [(.rawPtr .shared (.int .i32 false), .ptr ⟨none, UInt64.ofNat 0, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 0⟩)]
        (.rawPtr .shared (.int .i32 false)) with
     | .ok (.ptr ⟨none, off, .isize⟩) => Nat.beq off.toNat 0
     | _ => false) = true ∧
    (match execCoreCallOp MemoryState.empty (.ptrSub .shared (.int .i32 false))
        [(.rawPtr .shared (.int .i32 false), .ptr ⟨none, UInt64.ofNat 0, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)]
        (.rawPtr .shared (.int .i32 false)) with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_ptr_wrapping_sub_modular_wrap :
    (match execCoreCallOp MemoryState.empty (.ptrWrappingSub .shared (.int .i32 false))
        [(.rawPtr .shared (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩),
         (.int .isize false, .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩)]
        (.rawPtr .shared (.int .i32 false)) with
     | .ok (.ptr ⟨some 1, off, .isize⟩) => Nat.beq off.toNat (Nat.pow 2 64 - 4)
     | _ => false) = true := by decide +kernel

private theorem direct_ptr_wrapping_byte_offset_str_preserves_len :
    (match execCoreCallOp MemoryState.empty (.ptrWrappingByteOffset .shared .str)
        [(.rawPtr .shared .str, .slicePtr ⟨some 1, UInt64.ofNat 4, .isize⟩ (UInt64.ofNat 9)),
         (.int .isize true, .scalar ⟨.isize, true, BitVec.ofNat 128 (Nat.pow 2 64 - 2)⟩)]
        (.rawPtr .shared .str) with
     | .ok (.slicePtr ⟨some 1, off, .isize⟩ len) =>
       Nat.beq off.toNat 2 && Nat.beq len.toNat 9
     | _ => false) = true := by decide +kernel
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "PtrArithMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("ptr_arith_miri.rs");
    fs::write(&miri_src_path, format!("{PTR_ARITH_DEFS}\n{PTR_ARITH_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::OkU32(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(v) }),
                ),
                ProbeKind::OkU8(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for ptr_arith probes");

    for (id, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::OkU32(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U32,
                bits: u128::from(v),
            })),
            ProbeKind::OkU8(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let mirror_leg = LegOutcome::Unsupported("mir_eval_ptr_arith_op_lag".into());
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
