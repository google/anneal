// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for
//! `core::mem::swap` (`CoreCallOp::MemSwap`), `core::cmp::Ord::{min, max}`
//! (`CoreCallOp::CmpMin` / `CoreCallOp::CmpMax`), and `core::cmp::Ord::clamp`
//! (`CoreCallOp::CmpClamp`) on primitive integers:
//!
//! 1. `core::mem::swap` across distinct mutable allocations, distinct fields of
//!    the same struct allocation, and zero-sized `()` locals.
//! 2. Deliberate-UB `core::mem::swap` probes: same-location aliasing
//!    (`swap_i32_refs(&mut *p, &mut *p)`), null/dangling second `&mut i32`,
//!    and uninitialized first `&mut i32`, where both live Miri and Lean
//!    `decide +kernel` reject execution as undefined behavior.
//! 3. `core::cmp::Ord::{min, max, clamp}` across signed `i32` (negative vs.
//!    positive, below/in/above bounds) and unsigned `u8` (`255` vs. `0`), plus
//!    panicking `min > max` where Lean terminates as `.aborted` under
//!    `-Cpanic=abort` and live Miri panics.
//! 4. Direct kernel-checked `execCoreContractOpOutcome` theorems covering
//!    disjoint swaps, partial overlap, dead/uninit/readonly/misaligned
//!    references, ZST swaps, and `cmpClamp` bounds + panic.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LeanScalarVal,
        LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, ExpectedMiriOutcome, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, ptr_arg, render_lean_query_literal, scalar_val, width_str,
};

const ABORT_HELPER: &str = "\
private noncomputable def isAborted : Option (StepResult State TerminalOut) → Bool
  | some (.done (.aborted _)) => true
  | _ => false
";

/// Definitions shared by the captured Profile v2 crate and the live Miri crate.
const MEM_SWAP_CMP_DEFS: &str = r#"
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub fn swap_i32_refs(x: &mut i32, y: &mut i32) -> u32 {
    core::mem::swap(x, y);
    ((*x as u32).wrapping_mul(1000)).wrapping_add(*y as u32)
}

pub fn swap_pair_fields(a: u32, b: u32) -> u32 {
    let mut p = Pair { a, b };
    core::mem::swap(&mut p.a, &mut p.b);
    p.a.wrapping_mul(1000).wrapping_add(p.b)
}

pub fn swap_unit_pair() -> u32 {
    let mut a = ();
    let mut b = ();
    core::mem::swap(&mut a, &mut b);
    7
}

pub fn ord_min_i32_u32(a: i32, b: i32) -> u32 {
    a.min(b) as u32
}

pub fn ord_max_i32_u32(a: i32, b: i32) -> u32 {
    a.max(b) as u32
}

pub fn ord_min_max_u8(a: u8, b: u8) -> u32 {
    (a.min(b) as u32).wrapping_mul(256).wrapping_add(a.max(b) as u32)
}

pub fn ord_clamp_i32_u32(x: i32, lo: i32, hi: i32) -> u32 {
    x.clamp(lo, hi) as u32
}
"#;

const MEM_SWAP_CMP_MIRI_WRAPPERS: &str = r#"
pub fn miri_swap_distinct_i32() -> u32 {
    let mut x: i32 = core::hint::black_box(10);
    let mut y: i32 = core::hint::black_box(42);
    swap_i32_refs(&mut x, &mut y)
}

pub fn miri_swap_pair_fields() -> u32 {
    swap_pair_fields(core::hint::black_box(12), core::hint::black_box(34))
}

pub fn miri_swap_unit_pair() -> u32 {
    swap_unit_pair()
}

pub fn miri_swap_same_loc_ub() -> u32 {
    let mut x: i32 = core::hint::black_box(10);
    let p: *mut i32 = core::hint::black_box(&mut x as *mut i32);
    unsafe { swap_i32_refs(&mut *p, &mut *p) }
}

#[allow(deref_nullptr)]
pub fn miri_swap_dangling_second_ub() -> u32 {
    let mut x: i32 = core::hint::black_box(10);
    let p: *mut i32 = core::hint::black_box(core::ptr::null_mut());
    unsafe { swap_i32_refs(&mut x, &mut *p) }
}

pub fn miri_swap_uninit_first_ub() -> u32 {
    let mut u = core::mem::MaybeUninit::<i32>::uninit();
    let mut y: i32 = core::hint::black_box(20);
    unsafe { swap_i32_refs(core::hint::black_box(u.assume_init_mut()), &mut y) }
}

pub fn miri_ord_min_i32_neg_pos() -> u32 {
    ord_min_i32_u32(core::hint::black_box(-5), core::hint::black_box(3))
}

pub fn miri_ord_max_i32_neg_pos() -> u32 {
    ord_max_i32_u32(core::hint::black_box(-5), core::hint::black_box(3))
}

pub fn miri_ord_min_max_u8_unsigned() -> u32 {
    ord_min_max_u8(core::hint::black_box(255), core::hint::black_box(0))
}

pub fn miri_ord_clamp_below_min() -> u32 {
    ord_clamp_i32_u32(
        core::hint::black_box(-5),
        core::hint::black_box(-2),
        core::hint::black_box(4),
    )
}

pub fn miri_ord_clamp_in_range() -> u32 {
    ord_clamp_i32_u32(
        core::hint::black_box(1),
        core::hint::black_box(-2),
        core::hint::black_box(4),
    )
}

pub fn miri_ord_clamp_above_max() -> u32 {
    ord_clamp_i32_u32(
        core::hint::black_box(9),
        core::hint::black_box(-2),
        core::hint::black_box(4),
    )
}

pub fn miri_ord_clamp_inverted_panics() -> u32 {
    ord_clamp_i32_u32(
        core::hint::black_box(1),
        core::hint::black_box(4),
        core::hint::black_box(-2),
    )
}
"#;

fn s_u8(v: u8) -> LeanVal {
    scalar_val(LeanIntWidth::I8, u128::from(v))
}

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

fn s_i32(v: i32) -> LeanVal {
    LeanVal::Scalar(LeanScalarVal {
        width: LeanIntWidth::I32,
        signed: true,
        bits: u128::from(v as u32),
    })
}

fn alloc_mut_i32(id: u64, value: i32) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 2,
        mutability: LeanMutability::Mut,
        bytes: le_bytes_with_prov(&value.to_le_bytes(), None),
        live: true,
    }
}

fn alloc_uninit_mut_i32(id: u64) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 2,
        mutability: LeanMutability::Mut,
        bytes: vec![LeanAllocByte::Uninit; 4],
        live: true,
    }
}

#[test]
fn mem_swap_and_ord_min_max_clamp_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-mem-swap-cmp-")
        .tempdir()
        .expect("create mem_swap_cmp differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("mem_swap_cmp_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("mem_swap_cmp_v2.rs");
    fs::write(&src_path, MEM_SWAP_CMP_DEFS).expect("write mem_swap_cmp_v2.rs");
    let selected = [
        "swap_i32_refs",
        "swap_pair_fields",
        "swap_unit_pair",
        "ord_min_i32_u32",
        "ord_max_i32_u32",
        "ord_min_max_u8",
        "ord_clamp_i32_u32",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "mem_swap_cmp_v2", &src_path, &selected);

    // Structural capture assertions on `capture.json`.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    let count_op = |name: &str, op_kind: &str| -> usize {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing body {name}"));
        body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| {
                blk["terminator"]["kind"] == "core_call"
                    && blk["terminator"]["op"]["kind"] == op_kind
            })
            .count()
    };
    for name in ["swap_i32_refs", "swap_pair_fields", "swap_unit_pair"] {
        assert_eq!(count_op(name, "mem_swap"), 1, "{name} must call mem_swap once");
    }
    assert_eq!(count_op("ord_min_i32_u32", "cmp_min"), 1);
    assert_eq!(count_op("ord_max_i32_u32", "cmp_max"), 1);
    assert_eq!(count_op("ord_min_max_u8", "cmp_min"), 1);
    assert_eq!(count_op("ord_min_max_u8", "cmp_max"), 1);
    assert_eq!(count_op("ord_clamp_i32_u32", "cmp_clamp"), 1);

    #[derive(Clone, Copy)]
    enum ProbeKind {
        Ok(u32),
        Ub,
        AbortPanics,
    }

    let q_swap_distinct = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(Some(3), 0)],
        caller_mem: vec![alloc_mut_i32(2, 10), alloc_mut_i32(3, 42)],
    };
    let q_swap_same_loc = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_mut_i32(2, 10)],
    };
    let q_swap_dangling = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(None, 0)],
        caller_mem: vec![alloc_mut_i32(2, 10)],
    };
    let q_swap_uninit = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(Some(3), 0)],
        caller_mem: vec![alloc_uninit_mut_i32(2), alloc_mut_i32(3, 20)],
    };
    let q_u32_pair =
        |a: u32, b: u32| LeanQuery { args: vec![s_u32(a), s_u32(b)], caller_mem: vec![] };
    let q_u8_pair = |a: u8, b: u8| LeanQuery { args: vec![s_u8(a), s_u8(b)], caller_mem: vec![] };
    let q_i32_pair =
        |a: i32, b: i32| LeanQuery { args: vec![s_i32(a), s_i32(b)], caller_mem: vec![] };
    let q_i32_triple = |x: i32, lo: i32, hi: i32| LeanQuery {
        args: vec![s_i32(x), s_i32(lo), s_i32(hi)],
        caller_mem: vec![],
    };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 13] = [
        ("swap_distinct_i32", "swap_i32_refs", q_swap_distinct, ProbeKind::Ok(42_010)),
        ("swap_pair_fields", "swap_pair_fields", q_u32_pair(12, 34), ProbeKind::Ok(34_012)),
        (
            "swap_unit_pair",
            "swap_unit_pair",
            LeanQuery { args: vec![], caller_mem: vec![] },
            ProbeKind::Ok(7),
        ),
        ("swap_same_loc_ub", "swap_i32_refs", q_swap_same_loc, ProbeKind::Ub),
        ("swap_dangling_second_ub", "swap_i32_refs", q_swap_dangling, ProbeKind::Ub),
        ("swap_uninit_first_ub", "swap_i32_refs", q_swap_uninit, ProbeKind::Ub),
        (
            "ord_min_i32_neg_pos",
            "ord_min_i32_u32",
            q_i32_pair(-5, 3),
            ProbeKind::Ok((-5i32) as u32),
        ),
        ("ord_max_i32_neg_pos", "ord_max_i32_u32", q_i32_pair(-5, 3), ProbeKind::Ok(3)),
        ("ord_min_max_u8_unsigned", "ord_min_max_u8", q_u8_pair(255, 0), ProbeKind::Ok(255)),
        (
            "ord_clamp_below_min",
            "ord_clamp_i32_u32",
            q_i32_triple(-5, -2, 4),
            ProbeKind::Ok((-2i32) as u32),
        ),
        ("ord_clamp_in_range", "ord_clamp_i32_u32", q_i32_triple(1, -2, 4), ProbeKind::Ok(1)),
        ("ord_clamp_above_max", "ord_clamp_i32_u32", q_i32_triple(9, -2, 4), ProbeKind::Ok(4)),
        (
            "ord_clamp_inverted_panics",
            "ord_clamp_i32_u32",
            q_i32_triple(1, 4, -2),
            ProbeKind::AbortPanics,
        ),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n{ABORT_HELPER}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0,
                bits
            ),
            ProbeKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
            ProbeKind::AbortPanics => format!("isAborted (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    batch_lean.push_str(
        r#"
private noncomputable def directSwapMem : MemoryState := {
  nextAllocId := 6,
  allocations := [
    { allocId := 1, alignLog2 := 2, mutability := .mut,
      bytes := [AllocByte.init (UInt8.ofNat 10) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 20) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none],
      live := true },
    { allocId := 2, alignLog2 := 2, mutability := .shared,
      bytes := [AllocByte.init (UInt8.ofNat 1) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none],
      live := true },
    { allocId := 3, alignLog2 := 2, mutability := .mut,
      bytes := [AllocByte.uninit, AllocByte.uninit,
                AllocByte.uninit, AllocByte.uninit],
      live := true },
    { allocId := 4, alignLog2 := 2, mutability := .mut,
      bytes := [AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none],
      live := false },
    { allocId := 5, alignLog2 := 2, mutability := .mut,
      bytes := [AllocByte.init (UInt8.ofNat 1) none,
                AllocByte.init (UInt8.ofNat 2) none,
                AllocByte.init (UInt8.ofNat 3) none,
                AllocByte.init (UInt8.ofNat 4) none,
                AllocByte.init (UInt8.ofNat 5) none,
                AllocByte.init (UInt8.ofNat 6) none],
      live := true }
  ]
}

private theorem direct_mem_swap_same_alloc_disjoint_ok :
    (match execCoreContractOpOutcome directSwapMem (.memSwap (.int .i32 false))
        [(.ref .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩),
         (.ref .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 4, .isize⟩)]
        .unit with
     | .ok .unit m' =>
       match loadIndirectV2 m' (.int .i32 false) ⟨1, 0⟩,
           loadIndirectV2 m' (.int .i32 false) ⟨1, 4⟩ with
       | .ok (some (.scalar s1)), .ok (some (.scalar s2)) =>
         Nat.beq s1.bits.toNat 20 && Nat.beq s2.bits.toNat 10
       | _, _ => false
     | _ => false) = true := by decide +kernel

private theorem direct_mem_swap_same_loc_ub :
    (match execCoreContractOpOutcome directSwapMem (.memSwap (.int .i32 false))
        [(.ref .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩),
         (.ref .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩)]
        .unit with
     | .fault .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_mem_swap_partial_overlap_ub :
    (match execCoreContractOpOutcome directSwapMem
        (.memSwap (.array (.int .i8 false) 4))
        [(.ref .mut (.array (.int .i8 false) 4), .ptr ⟨some 5, UInt64.ofNat 0, .isize⟩),
         (.ref .mut (.array (.int .i8 false) 4), .ptr ⟨some 5, UInt64.ofNat 2, .isize⟩)]
        .unit with
     | .fault .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_mem_swap_readonly_ub :
    (match execCoreContractOpOutcome directSwapMem (.memSwap (.int .i32 false))
        [(.ref .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩),
         (.ref .mut (.int .i32 false), .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩)]
        .unit with
     | .fault .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_mem_swap_uninit_ub :
    (match execCoreContractOpOutcome directSwapMem (.memSwap (.int .i32 false))
        [(.ref .mut (.int .i32 false), .ptr ⟨some 3, UInt64.ofNat 0, .isize⟩),
         (.ref .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩)]
        .unit with
     | .fault .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_mem_swap_dead_ub :
    (match execCoreContractOpOutcome directSwapMem (.memSwap (.int .i32 false))
        [(.ref .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩),
         (.ref .mut (.int .i32 false), .ptr ⟨some 4, UInt64.ofNat 0, .isize⟩)]
        .unit with
     | .fault .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_mem_swap_misaligned_ub :
    (match execCoreContractOpOutcome directSwapMem (.memSwap (.int .i32 false))
        [(.ref .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 1, .isize⟩),
         (.ref .mut (.int .i32 false), .ptr ⟨some 1, UInt64.ofNat 4, .isize⟩)]
        .unit with
     | .fault .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_mem_swap_zst_same_loc_ok :
    (match execCoreContractOpOutcome directSwapMem (.memSwap .unit)
        [(.ref .mut .unit, .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩),
         (.ref .mut .unit, .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩)]
        .unit with
     | .ok .unit _ => true
     | _ => false) = true := by decide +kernel

private theorem direct_cmp_clamp_inverted_panics :
    (match execCoreContractOpOutcome MemoryState.empty (.cmpClamp .i32 true)
        [(.int .i32 true, .scalar ⟨.i32, true, BitVec.ofNat 128 1⟩),
         (.int .i32 true, .scalar ⟨.i32, true, BitVec.ofNat 128 4⟩),
         (.int .i32 true, .scalar ⟨.i32, true, BitVec.ofNat 128 2⟩)]
        (.int .i32 true) with
     | .panicked => true
     | _ => false) = true := by decide +kernel
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "MemSwapCmpMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("mem_swap_cmp_miri.rs");
    fs::write(&miri_src_path, format!("{MEM_SWAP_CMP_DEFS}\n{MEM_SWAP_CMP_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            match *kind {
                ProbeKind::Ok(v) => mk_miri_case(
                    id,
                    &miri_src_path,
                    &miri_fn,
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => mk_miri_case(id, &miri_src_path, &miri_fn, Expectation::Ub, None),
                ProbeKind::AbortPanics => {
                    let mut case = mk_miri_case(
                        id,
                        &miri_src_path,
                        &miri_fn,
                        Expectation::UnsupportedControl,
                        None,
                    );
                    case.expected_miri = Some(ExpectedMiriOutcome::Panic);
                    case
                }
            }
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for mem_swap_cmp probes");

    for (id, _, _, kind) in &probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            ProbeKind::AbortPanics => {
                assert!(
                    matches!(miri, ObservedOutcome::Panic { .. }),
                    "{id}: Miri must panic on min > max, got {miri:?}"
                );
            }
            ProbeKind::Ok(_) | ProbeKind::Ub => {
                let lean_leg = match *kind {
                    ProbeKind::Ok(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                        int_kind: IntKind::U32,
                        bits: u128::from(v),
                    })),
                    ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
                    ProbeKind::AbortPanics => unreachable!(),
                };
                let miri_leg = observed_to_leg(miri);
                // `tools/anneal-mir-eval` does not model `mem_swap` or
                // `cmp_clamp`, so the optional mirror leg is reported as lag.
                let mirror_leg = LegOutcome::Unsupported("mir_eval_mem_swap_cmp_op_lag".into());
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
    }
}
