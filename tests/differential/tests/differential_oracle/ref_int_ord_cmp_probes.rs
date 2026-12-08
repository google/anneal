// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for primitive integer
//! `core::cmp::impls::<impl core::cmp::Ord for T>::cmp`
//! (`CoreCallOp::RefIntOrdCmp`), unblocking `zerocopy`'s
//! `<byteorder::Order as core::cmp::Ord>::cmp` and
//! `<byteorder::Order as core::cmp::PartialOrd>::partial_cmp`:
//!
//! 1. Derived `Ord::cmp` and `PartialOrd::partial_cmp` on a fieldless `Order`
//!    enum matching `zerocopy::byteorder::Order` (`Less`, `Equal`, `Greater`).
//! 2. Direct `<i32 as Ord>::cmp` (signed negative vs. positive) and
//!    `<u8 as Ord>::cmp` (unsigned `255` vs. `0`) value parity across live Miri
//!    and Lean `decide +kernel`.
//! 3. Deliberate-UB probes passing a dangling/null second `&i32` or an
//!    uninitialized first `&i32`, where both live Miri and Lean
//!    `decide +kernel` reject execution as undefined behavior
//!    (`.fault .undefined`), plus direct kernel-checked
//!    `execCoreContractOpOutcome` theorems covering signed ordering and
//!    dead/uninitialized/misaligned references.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LeanVal,
        LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, ptr_arg, render_lean_query_literal, scalar_val, width_str,
};

/// Definitions shared by the captured Profile v2 crate and the live Miri crate.
const ORD_CMP_DEFS: &str = r#"
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd)]
pub enum Order {
    BigEndian,
    LittleEndian,
}

fn order_from_u8(v: u8) -> Order {
    if v == 0 {
        Order::BigEndian
    } else {
        Order::LittleEndian
    }
}

fn ordering_code(o: core::cmp::Ordering) -> u8 {
    match o {
        core::cmp::Ordering::Less => 0,
        core::cmp::Ordering::Equal => 1,
        core::cmp::Ordering::Greater => 2,
    }
}

pub fn order_cmp_code(a: u8, b: u8) -> u8 {
    let oa = order_from_u8(a);
    let ob = order_from_u8(b);
    ordering_code(core::cmp::Ord::cmp(&oa, &ob))
}

pub fn order_partial_cmp_code(a: u8, b: u8) -> u8 {
    let oa = order_from_u8(a);
    let ob = order_from_u8(b);
    match core::cmp::PartialOrd::partial_cmp(&oa, &ob) {
        Some(o) => ordering_code(o),
        None => 99,
    }
}

pub fn cmp_i32_refs(a: &i32, b: &i32) -> u8 {
    ordering_code(core::cmp::Ord::cmp(a, b))
}

pub fn cmp_u8_vals(a: u8, b: u8) -> u8 {
    ordering_code(a.cmp(&b))
}
"#;

const ORD_CMP_MIRI_WRAPPERS: &str = r#"
pub fn miri_order_cmp_lt() -> u8 {
    order_cmp_code(core::hint::black_box(0), core::hint::black_box(1))
}

pub fn miri_order_cmp_eq() -> u8 {
    order_cmp_code(core::hint::black_box(1), core::hint::black_box(1))
}

pub fn miri_order_cmp_gt() -> u8 {
    order_cmp_code(core::hint::black_box(1), core::hint::black_box(0))
}

pub fn miri_order_partial_cmp_lt() -> u8 {
    order_partial_cmp_code(core::hint::black_box(0), core::hint::black_box(1))
}

pub fn miri_order_partial_cmp_gt() -> u8 {
    order_partial_cmp_code(core::hint::black_box(1), core::hint::black_box(0))
}

pub fn miri_i32_signed_neg_lt_pos() -> u8 {
    cmp_i32_refs(&core::hint::black_box(-5), &core::hint::black_box(3))
}

pub fn miri_i32_eq() -> u8 {
    cmp_i32_refs(&core::hint::black_box(-1), &core::hint::black_box(-1))
}

pub fn miri_i32_gt() -> u8 {
    cmp_i32_refs(&core::hint::black_box(7), &core::hint::black_box(-2))
}

pub fn miri_u8_max_gt_zero() -> u8 {
    cmp_u8_vals(core::hint::black_box(255), core::hint::black_box(0))
}

#[allow(deref_nullptr)]
pub fn miri_i32_dangling_second_arg_ub() -> u8 {
    let x: i32 = core::hint::black_box(10);
    let p: *const i32 = core::hint::black_box(core::ptr::null());
    unsafe { cmp_i32_refs(&x, &*p) }
}

pub fn miri_i32_uninit_first_arg_ub() -> u8 {
    let u = core::mem::MaybeUninit::<i32>::uninit();
    let y: i32 = core::hint::black_box(10);
    unsafe { cmp_i32_refs(core::hint::black_box(u.assume_init_ref()), &y) }
}
"#;

fn s_u8(v: u8) -> LeanVal {
    scalar_val(LeanIntWidth::I8, u128::from(v))
}

fn alloc_shared_i32(id: u64, value: i32) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 2,
        mutability: LeanMutability::Shared,
        bytes: le_bytes_with_prov(&value.to_le_bytes(), None),
        live: true,
    }
}

fn alloc_uninit_i32(id: u64) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 2,
        mutability: LeanMutability::Shared,
        bytes: vec![LeanAllocByte::Uninit; 4],
        live: true,
    }
}

pub(super) fn ref_int_ord_cmp_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-ref-int-ord-cmp-")
        .tempdir()
        .expect("create ref_int_ord_cmp differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("ref_int_ord_cmp_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("ref_int_ord_cmp_v2.rs");
    fs::write(&src_path, ORD_CMP_DEFS).expect("write ref_int_ord_cmp_v2.rs");
    let selected = ["order_cmp_code", "order_partial_cmp_code", "cmp_i32_refs", "cmp_u8_vals"];
    let compiled = env.capture_and_compile_v2(&cap_dir, "ref_int_ord_cmp_v2", &src_path, &selected);

    // Structural capture assertions on `capture.json`: direct integer
    // `Ord::cmp` callers and derived `<Order as Ord>::cmp` lower to
    // `ref_int_ord_cmp`, and `<Order as PartialOrd>::partial_cmp` is captured
    // transitively.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for name in ["cmp_i32_refs", "cmp_u8_vals"] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing body {name}"));
        let calls = body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| {
                blk["terminator"]["kind"] == "core_call"
                    && blk["terminator"]["op"]["kind"] == "ref_int_ord_cmp"
            })
            .count();
        assert_eq!(calls, 1, "{name} must call ref_int_ord_cmp once");
    }
    let order_cmp = bodies
        .iter()
        .find(|b| {
            let id = b["identity"].as_str().unwrap_or("");
            id.contains("Order") && id.ends_with("::cmp")
        })
        .expect("missing captured <Order as core::cmp::Ord>::cmp body");
    let order_cmp_calls = order_cmp["blocks"]
        .as_array()
        .expect("blocks array")
        .iter()
        .filter(|blk| {
            blk["terminator"]["kind"] == "core_call"
                && blk["terminator"]["op"]["kind"] == "ref_int_ord_cmp"
        })
        .count();
    assert_eq!(order_cmp_calls, 1, "<Order as Ord>::cmp must call ref_int_ord_cmp once");
    assert!(
        bodies.iter().any(|b| {
            let id = b["identity"].as_str().unwrap_or("");
            id.contains("Order") && id.ends_with("::partial_cmp")
        }),
        "missing captured <Order as core::cmp::PartialOrd>::partial_cmp body"
    );

    #[derive(Clone, Copy)]
    enum ProbeKind {
        Ok(u8),
        Ub,
    }

    let q_u8_pair = |a: u8, b: u8| LeanQuery { args: vec![s_u8(a), s_u8(b)], caller_mem: vec![] };
    let q_i32_refs = |a: i32, b: i32| LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(Some(3), 0)],
        caller_mem: vec![alloc_shared_i32(2, a), alloc_shared_i32(3, b)],
    };
    let q_i32_dangling = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(None, 0)],
        caller_mem: vec![alloc_shared_i32(2, 10)],
    };
    let q_i32_uninit = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), ptr_arg(Some(3), 0)],
        caller_mem: vec![alloc_uninit_i32(2), alloc_shared_i32(3, 10)],
    };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 11] = [
        ("order_cmp_lt", "order_cmp_code", q_u8_pair(0, 1), ProbeKind::Ok(0)),
        ("order_cmp_eq", "order_cmp_code", q_u8_pair(1, 1), ProbeKind::Ok(1)),
        ("order_cmp_gt", "order_cmp_code", q_u8_pair(1, 0), ProbeKind::Ok(2)),
        ("order_partial_cmp_lt", "order_partial_cmp_code", q_u8_pair(0, 1), ProbeKind::Ok(0)),
        ("order_partial_cmp_gt", "order_partial_cmp_code", q_u8_pair(1, 0), ProbeKind::Ok(2)),
        ("i32_signed_neg_lt_pos", "cmp_i32_refs", q_i32_refs(-5, 3), ProbeKind::Ok(0)),
        ("i32_eq", "cmp_i32_refs", q_i32_refs(-1, -1), ProbeKind::Ok(1)),
        ("i32_gt", "cmp_i32_refs", q_i32_refs(7, -2), ProbeKind::Ok(2)),
        ("u8_max_gt_zero", "cmp_u8_vals", q_u8_pair(255, 0), ProbeKind::Ok(2)),
        ("i32_dangling_second_arg_ub", "cmp_i32_refs", q_i32_dangling, ProbeKind::Ub),
        ("i32_uninit_first_arg_ub", "cmp_i32_refs", q_i32_uninit, ProbeKind::Ub),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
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
private noncomputable def directOrdCmpMem : MemoryState := {
  nextAllocId := 5,
  allocations := [
    { allocId := 1, alignLog2 := 2, mutability := .shared,
      bytes := [AllocByte.init (UInt8.ofNat 251) none,
                AllocByte.init (UInt8.ofNat 255) none,
                AllocByte.init (UInt8.ofNat 255) none,
                AllocByte.init (UInt8.ofNat 255) none],
      live := true },
    { allocId := 2, alignLog2 := 2, mutability := .shared,
      bytes := [AllocByte.init (UInt8.ofNat 3) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none],
      live := true },
    { allocId := 3, alignLog2 := 2, mutability := .shared,
      bytes := [AllocByte.uninit, AllocByte.uninit,
                AllocByte.uninit, AllocByte.uninit],
      live := true },
    { allocId := 4, alignLog2 := 2, mutability := .shared,
      bytes := [AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none],
      live := false }
  ]
}

private theorem direct_ref_int_ord_cmp_less :
    (match execCoreContractOpOutcome directOrdCmpMem (.refIntOrdCmp .i32 true)
        [(.ref .shared (.int .i32 true), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩),
         (.ref .shared (.int .i32 true), .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩)]
        .ordering with
     | .ok (.ordering .less) _ => true
     | _ => false) = true := by decide +kernel

private theorem direct_ref_int_ord_cmp_dead_second_ub :
    (match execCoreContractOpOutcome directOrdCmpMem (.refIntOrdCmp .i32 true)
        [(.ref .shared (.int .i32 true), .ptr ⟨some 1, UInt64.ofNat 0, .isize⟩),
         (.ref .shared (.int .i32 true), .ptr ⟨some 4, UInt64.ofNat 0, .isize⟩)]
        .ordering with
     | .fault .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_ref_int_ord_cmp_uninit_first_ub :
    (match execCoreContractOpOutcome directOrdCmpMem (.refIntOrdCmp .i32 true)
        [(.ref .shared (.int .i32 true), .ptr ⟨some 3, UInt64.ofNat 0, .isize⟩),
         (.ref .shared (.int .i32 true), .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩)]
        .ordering with
     | .fault .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_ref_int_ord_cmp_misaligned_ub :
    (match execCoreContractOpOutcome directOrdCmpMem (.refIntOrdCmp .i32 true)
        [(.ref .shared (.int .i32 true), .ptr ⟨some 1, UInt64.ofNat 1, .isize⟩),
         (.ref .shared (.int .i32 true), .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩)]
        .ordering with
     | .fault .undefined => true
     | _ => false) = true := by decide +kernel
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "RefIntOrdCmpMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("ref_int_ord_cmp_miri.rs");
    fs::write(&miri_src_path, format!("{ORD_CMP_DEFS}\n{ORD_CMP_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::Ok(v) => (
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
        .expect("execute live Miri batch for ref_int_ord_cmp probes");

    for (id, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::Ok(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        // `tools/anneal-mir-eval` does not model `ref_int_ord_cmp`, so the
        // optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_ref_int_ord_cmp_op_lag".into());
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
