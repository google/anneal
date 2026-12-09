// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for
//! `core::mem::ManuallyDrop<T>` transparent layout and core operations
//! (`CoreCallOp::{ManuallyDropNew, ManuallyDropIntoInner, ManuallyDropDeref}`):
//!
//! 1. Positive `ManuallyDrop::{new, into_inner}` and `Deref`/`DerefMut`
//!    roundtrips across signed/unsigned scalars, a multi-field struct, and
//!    zero-sized `()`.
//! 2. Deliberate-UB probes passing a null or uninitialized
//!    `&ManuallyDrop<i32>` reference to `Deref::deref`, where both live Miri
//!    and Lean `decide +kernel` reject execution as undefined behavior
//!    (`.fault .undefined`).
//! 3. Direct kernel-checked `execCoreCallOp` theorems for `manuallyDropNew`,
//!    `manuallyDropIntoInner`, and `manuallyDropDeref` (including dead,
//!    uninitialized, and misaligned references).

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
const MANUALLY_DROP_DEFS: &str = r#"
use core::mem::ManuallyDrop;

#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u8,
    pub b: u8,
}

pub fn md_u8_roundtrip(x: u8) -> u8 {
    let mut m = ManuallyDrop::new(x);
    let r: &u8 = &*m;
    let v = *r;
    let rm: &mut u8 = &mut *m;
    *rm = v.wrapping_add(10);
    ManuallyDrop::into_inner(m)
}

pub fn md_pair_deref_mut(a: u8, b: u8) -> u8 {
    let mut m = ManuallyDrop::new(Pair { a, b });
    m.a = m.a.wrapping_add(m.b);
    let out = ManuallyDrop::into_inner(m);
    out.a
}

pub fn md_zst_roundtrip(x: u8) -> u8 {
    let m = ManuallyDrop::new(());
    let _r: &() = &*m;
    let () = ManuallyDrop::into_inner(m);
    x.wrapping_add(1)
}

pub fn md_deref_i32_ref(m: &ManuallyDrop<i32>) -> u8 {
    let r: &i32 = &**m;
    (*r).to_le_bytes()[0]
}
"#;

const MANUALLY_DROP_MIRI_WRAPPERS: &str = r#"
pub fn miri_md_u8_roundtrip() -> u8 {
    md_u8_roundtrip(core::hint::black_box(32))
}

pub fn miri_md_u8_wrap() -> u8 {
    md_u8_roundtrip(core::hint::black_box(250))
}

pub fn miri_md_pair_deref_mut() -> u8 {
    md_pair_deref_mut(core::hint::black_box(17), core::hint::black_box(25))
}

pub fn miri_md_zst_roundtrip() -> u8 {
    md_zst_roundtrip(core::hint::black_box(41))
}

pub fn miri_md_deref_i32_ok() -> u8 {
    let m = core::mem::ManuallyDrop::new(core::hint::black_box(0x1234_5678_i32));
    md_deref_i32_ref(&m)
}

#[allow(deref_nullptr)]
pub fn miri_md_deref_null_ub() -> u8 {
    let p: *const core::mem::ManuallyDrop<i32> = core::hint::black_box(core::ptr::null());
    unsafe { md_deref_i32_ref(&*p) }
}

pub fn miri_md_deref_uninit_ub() -> u8 {
    let u = core::mem::MaybeUninit::<core::mem::ManuallyDrop<i32>>::uninit();
    unsafe { md_deref_i32_ref(core::hint::black_box(u.assume_init_ref())) }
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

#[test]
fn manually_drop_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-manually-drop-")
        .tempdir()
        .expect("create manually_drop differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("manually_drop_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("manually_drop_v2.rs");
    fs::write(&src_path, MANUALLY_DROP_DEFS).expect("write manually_drop_v2.rs");
    let selected = ["md_u8_roundtrip", "md_pair_deref_mut", "md_zst_roundtrip", "md_deref_i32_ref"];
    let compiled = env.capture_and_compile_v2(&cap_dir, "manually_drop_v2", &src_path, &selected);

    // Structural capture assertions on `capture.json`: all three `CoreCallOp`
    // kinds appear and no live `Drop` terminator is emitted.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    let u8_body = bodies
        .iter()
        .find(|b| b["identity"].as_str().unwrap_or("").ends_with("::md_u8_roundtrip"))
        .expect("missing md_u8_roundtrip body");
    for kind in ["manually_drop_new", "manually_drop_into_inner", "manually_drop_deref"] {
        let count = u8_body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| {
                blk["terminator"]["kind"] == "core_call" && blk["terminator"]["op"]["kind"] == kind
            })
            .count();
        assert!(count >= 1, "md_u8_roundtrip must emit {kind}: {u8_body}");
    }
    for body in bodies {
        let has_drop = body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .any(|blk| blk["terminator"]["kind"] == "drop");
        assert!(!has_drop, "ManuallyDrop probes must elide Drop to Goto: {body}");
    }

    #[derive(Clone, Copy)]
    enum ProbeKind {
        Ok(u8),
        Ub,
    }

    let q_u8 = |a: u8| LeanQuery { args: vec![s_u8(a)], caller_mem: vec![] };
    let q_u8_pair = |a: u8, b: u8| LeanQuery { args: vec![s_u8(a), s_u8(b)], caller_mem: vec![] };
    let q_md_i32_ok = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_shared_i32(2, 0x1234_5678)],
    };
    let q_md_i32_null = LeanQuery { args: vec![ptr_arg(None, 0)], caller_mem: vec![] };
    let q_md_i32_uninit =
        LeanQuery { args: vec![ptr_arg(Some(2), 0)], caller_mem: vec![alloc_uninit_i32(2)] };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 7] = [
        ("md_u8_roundtrip", "md_u8_roundtrip", q_u8(32), ProbeKind::Ok(42)),
        ("md_u8_wrap", "md_u8_roundtrip", q_u8(250), ProbeKind::Ok(4)),
        ("md_pair_deref_mut", "md_pair_deref_mut", q_u8_pair(17, 25), ProbeKind::Ok(42)),
        ("md_zst_roundtrip", "md_zst_roundtrip", q_u8(41), ProbeKind::Ok(42)),
        ("md_deref_i32_ok", "md_deref_i32_ref", q_md_i32_ok, ProbeKind::Ok(0x78)),
        ("md_deref_null_ub", "md_deref_i32_ref", q_md_i32_null, ProbeKind::Ub),
        ("md_deref_uninit_ub", "md_deref_i32_ref", q_md_i32_uninit, ProbeKind::Ub),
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
private noncomputable def directMdMem : MemoryState := {
  nextAllocId := 4,
  allocations := [
    { allocId := 1, alignLog2 := 2, mutability := .mut,
      bytes := [AllocByte.init (UInt8.ofNat 42) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none],
      live := true },
    { allocId := 2, alignLog2 := 2, mutability := .shared,
      bytes := [AllocByte.uninit, AllocByte.uninit,
                AllocByte.uninit, AllocByte.uninit],
      live := true },
    { allocId := 3, alignLog2 := 2, mutability := .shared,
      bytes := [AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none,
                AllocByte.init (UInt8.ofNat 0) none],
      live := false }
  ]
}

private def directMdU32Ty : MirTy :=
  .struct_ ⟨101, 4, 2, [0]⟩ [.int .i32 false]

private theorem direct_manually_drop_new_into_inner :
    let u32Ty : MirTy := .int .i32 false
    let v : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 42⟩
    (match execCoreCallOp directMdMem (.manuallyDropNew u32Ty) [(u32Ty, v)] directMdU32Ty with
     | .ok (.tuple [w]) =>
       match execCoreCallOp directMdMem (.manuallyDropIntoInner u32Ty)
           [(directMdU32Ty, .tuple [w])] u32Ty with
       | .ok (.scalar sv) => Nat.beq sv.bits.toNat 42
       | _ => false
     | _ => false) = true := by decide +kernel

private theorem direct_manually_drop_deref_dead_ub :
    (match execCoreCallOp directMdMem (.manuallyDropDeref .shared (.int .i32 false))
        [(.ref .shared directMdU32Ty, .ptr ⟨some 3, UInt64.ofNat 0, .isize⟩)]
        (.ref .shared (.int .i32 false)) with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_manually_drop_deref_uninit_ub :
    (match execCoreCallOp directMdMem (.manuallyDropDeref .shared (.int .i32 false))
        [(.ref .shared directMdU32Ty, .ptr ⟨some 2, UInt64.ofNat 0, .isize⟩)]
        (.ref .shared (.int .i32 false)) with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel

private theorem direct_manually_drop_deref_misaligned_ub :
    (match execCoreCallOp directMdMem (.manuallyDropDeref .shared (.int .i32 false))
        [(.ref .shared directMdU32Ty, .ptr ⟨some 1, UInt64.ofNat 1, .isize⟩)]
        (.ref .shared (.int .i32 false)) with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "ManuallyDropMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("manually_drop_miri.rs");
    fs::write(&miri_src_path, format!("{MANUALLY_DROP_DEFS}\n{MANUALLY_DROP_MIRI_WRAPPERS}"))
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
        .expect("execute live Miri batch for manually_drop probes");

    for (id, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::Ok(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        // `tools/anneal-mir-eval` does not model `manually_drop_*`, so the
        // optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_manually_drop_op_lag".into());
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
