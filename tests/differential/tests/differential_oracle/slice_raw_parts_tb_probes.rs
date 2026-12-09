// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri (`-Zmiri-tree-borrows`) + Lean `decide +kernel` Profile v3 Tree
//! Borrows differential probes for `<[T]>::{as_ptr, as_mut_ptr}`,
//! `core::slice::{from_raw_parts, from_raw_parts_mut}`, and Tree Borrows
//! `execCoreCallTb` hooks (`ptrCopyNonoverlapping` / `#[rustc_no_writable]`
//! `as_mut_ptr` / raw-to-`&mut` retag), exercising real `zerocopy` patterns:
//!
//! 1. Verbatim `zerocopy` `<&mut [u8] as SplitByteSlice>::split_at_unchecked`
//!    (interior split `mid = 2`, empty left `mid = 0`, and one-past-the-end
//!    empty right `mid = len`) followed by disjoint writes to both halves.
//! 2. Verbatim `zerocopy` `util::copy_unchecked` (`src.as_ptr()`,
//!    `dst.as_mut_ptr()`, `core::ptr::copy_nonoverlapping`) for non-empty and
//!    empty slices.
//! 3. `[u32]` `as_ptr` -> `add` -> `from_raw_parts` and empty dangling
//!    `from_raw_parts(NonNull::dangling().as_ptr(), 0)`.
//! 4. Deliberate-UB validity probes: null `from_raw_parts` (even `len = 0`),
//!    misaligned `*const u32`, out-of-bounds `len`, and uninitialized bytes.
//! 5. Deliberate-UB Tree Borrows aliasing probes: overlapping
//!    `from_raw_parts_mut` return pair, writing through `from_raw_parts_mut`
//!    forged from `&[u8]::as_ptr() as *mut u8`, activating `l_ptr` before
//!    `s.len()` freezes it, and `copy_nonoverlapping` writing through a
//!    shared-derived `*mut u8`.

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
    LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case, observed_to_leg, ptr_arg,
    render_lean_query_literal, scalar_val, slice_arg, width_str,
};

const BATCH_TB_LEAN_PREAMBLE: &str = "\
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
  match initStateTbWith p { bodyMeta := [] } q with
  | .error k => some (.fault k)
  | .ok s0 => execProgTb 256 p s0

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

const SLICE_TB_DEFS: &str = r#"
pub unsafe fn zc_split_and_write(s: &mut [u8], mid: usize) -> u8 {
    // Verbatim `zerocopy` `<&mut [u8] as SplitByteSlice>::split_at_unchecked`.
    let (l, r) = {
        let l_ptr = s.as_mut_ptr();
        let r_ptr = unsafe { l_ptr.add(mid) };
        let l_len = mid;
        let r_len = unsafe { s.len().unchecked_sub(mid) };
        unsafe {
            (
                core::slice::from_raw_parts_mut(l_ptr, l_len),
                core::slice::from_raw_parts_mut(r_ptr, r_len),
            )
        }
    };
    let a = if l.len() > 0 {
        l[0] = 77;
        l[0]
    } else {
        0
    };
    let b = if r.len() > 0 {
        r[0] = 88;
        r[0]
    } else {
        0
    };
    a.wrapping_add(b)
}

pub unsafe fn zc_copy_and_sum(src: &[u8], dst: &mut [u8]) -> u8 {
    // Verbatim `zerocopy` `util::copy_unchecked`.
    unsafe {
        core::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), src.len());
    }
    if dst.len() >= 2 {
        dst[0].wrapping_add(dst[1])
    } else {
        0
    }
}

pub unsafe fn slice_u32_tail_first(s: &[u32]) -> u32 {
    let p = unsafe { s.as_ptr().add(1) };
    let tail = unsafe { core::slice::from_raw_parts(p, 1) };
    tail[0]
}

pub unsafe fn from_raw_parts_dangling_empty(p: *const u32) -> u8 {
    let s: &[u32] = unsafe { core::slice::from_raw_parts(p, 0) };
    s.len() as u8
}

pub unsafe fn from_raw_parts_null_empty_ub(p: *const u8) -> u8 {
    let s: &[u8] = unsafe { core::slice::from_raw_parts(p, 0) };
    s.len() as u8
}

pub unsafe fn from_raw_parts_misaligned_u32_ub(s: &[u8]) -> u8 {
    let p = unsafe { s.as_ptr().add(1) } as *const u32;
    let bad = unsafe { core::slice::from_raw_parts(p, 1) };
    bad[0] as u8
}

pub unsafe fn from_raw_parts_oob_ub(s: &[u8]) -> u8 {
    let bad = unsafe { core::slice::from_raw_parts(s.as_ptr(), 8) };
    bad[0]
}

pub unsafe fn from_raw_parts_uninit_ub(p: *const u8) -> u8 {
    let sl = unsafe { core::slice::from_raw_parts(p, 1) };
    sl[0]
}

pub unsafe fn tb_overlap_split_return_ub(s: &mut [u8]) -> (&mut [u8], &mut [u8]) {
    let p = s.as_mut_ptr();
    let q = unsafe { p.add(1) };
    unsafe {
        (
            core::slice::from_raw_parts_mut(p, 3),
            core::slice::from_raw_parts_mut(q, 3),
        )
    }
}

pub unsafe fn tb_write_through_frozen_ub(s: &[u8]) -> u8 {
    let p = s.as_ptr() as *mut u8;
    let m = unsafe { core::slice::from_raw_parts_mut(p, 2) };
    m[0] = 99;
    m[0]
}

pub unsafe fn tb_write_before_len_freezes_ptr_ub(s: &mut [u8]) -> u8 {
    let l_ptr = s.as_mut_ptr();
    unsafe { *l_ptr = 99 };
    let r_ptr = unsafe { l_ptr.add(2) };
    let r_len = unsafe { s.len().unchecked_sub(2) };
    let (l, r) = unsafe {
        (
            core::slice::from_raw_parts_mut(l_ptr, 2),
            core::slice::from_raw_parts_mut(r_ptr, r_len),
        )
    };
    l[0] = 77;
    l[0].wrapping_add(r[0])
}

pub unsafe fn tb_copy_to_frozen_ptr_ub(src: &[u8], frozen_dst: &[u8]) -> u8 {
    let dst_mut = frozen_dst.as_ptr() as *mut u8;
    unsafe {
        core::ptr::copy_nonoverlapping(src.as_ptr(), dst_mut, 2);
    }
    frozen_dst[0]
}
"#;

const SLICE_TB_MIRI_WRAPPERS: &str = r#"
pub fn miri_zc_split_mid2() -> u8 {
    let mut buf = core::hint::black_box([10u8, 20, 30, 40]);
    unsafe { zc_split_and_write(&mut buf, core::hint::black_box(2)) }
}

pub fn miri_zc_split_mid0() -> u8 {
    let mut buf = core::hint::black_box([10u8, 20, 30, 40]);
    unsafe { zc_split_and_write(&mut buf, core::hint::black_box(0)) }
}

pub fn miri_zc_split_end() -> u8 {
    let mut buf = core::hint::black_box([10u8, 20, 30, 40]);
    unsafe { zc_split_and_write(&mut buf, core::hint::black_box(4)) }
}

pub fn miri_zc_copy_ok() -> u8 {
    let src = core::hint::black_box([11u8, 22, 33, 44]);
    let mut dst = core::hint::black_box([0u8, 0, 0, 0]);
    unsafe { zc_copy_and_sum(&src, &mut dst) }
}

pub fn miri_zc_copy_empty() -> u8 {
    let src: [u8; 0] = [];
    let mut dst = core::hint::black_box([5u8, 6]);
    unsafe { zc_copy_and_sum(core::hint::black_box(&src), &mut dst) }
}

pub fn miri_slice_u32_tail_first() -> u32 {
    let arr = core::hint::black_box([0x11223344u32, 0x55667788u32]);
    unsafe { slice_u32_tail_first(&arr) }
}

pub fn miri_from_raw_parts_dangling_empty() -> u8 {
    let p: *const u32 = core::hint::black_box(core::ptr::NonNull::<u32>::dangling().as_ptr());
    unsafe { from_raw_parts_dangling_empty(p) }
}

pub fn miri_from_raw_parts_null_empty_ub() -> u8 {
    let p: *const u8 = core::hint::black_box(core::ptr::null());
    unsafe { from_raw_parts_null_empty_ub(p) }
}

pub fn miri_from_raw_parts_misaligned_u32_ub() -> u8 {
    let buf = core::hint::black_box([1u8, 2, 3, 4, 5, 6, 7, 8]);
    unsafe { from_raw_parts_misaligned_u32_ub(&buf) }
}

pub fn miri_from_raw_parts_oob_ub() -> u8 {
    let buf = core::hint::black_box([1u8, 2, 3, 4]);
    unsafe { from_raw_parts_oob_ub(&buf) }
}

pub fn miri_from_raw_parts_uninit_ub() -> u8 {
    let u = core::mem::MaybeUninit::<[u8; 2]>::uninit();
    unsafe { from_raw_parts_uninit_ub(core::hint::black_box(u.as_ptr() as *const u8)) }
}

pub fn miri_tb_overlap_split_return_ub() -> u8 {
    let mut buf = core::hint::black_box([10u8, 20, 30, 40]);
    let (l, r) = unsafe { tb_overlap_split_return_ub(&mut buf) };
    l[1] = 1;
    r[0] = 2;
    l[1].wrapping_add(r[0])
}

pub fn miri_tb_write_through_frozen_ub() -> u8 {
    let buf = core::hint::black_box([10u8, 20, 30, 40]);
    unsafe { tb_write_through_frozen_ub(&buf) }
}

pub fn miri_tb_write_before_len_freezes_ptr_ub() -> u8 {
    let mut buf = core::hint::black_box([10u8, 20, 30, 40]);
    unsafe { tb_write_before_len_freezes_ptr_ub(&mut buf) }
}

pub fn miri_tb_copy_to_frozen_ptr_ub() -> u8 {
    let src = core::hint::black_box([1u8, 2, 3, 4]);
    let dst = core::hint::black_box([5u8, 6, 7, 8]);
    unsafe { tb_copy_to_frozen_ptr_ub(&src, &dst) }
}
"#;

fn alloc_bytes(
    id: u64,
    align_log2: u32,
    mutability: LeanMutability,
    data: &[u8],
) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2,
        mutability,
        bytes: le_bytes_with_prov(data, None),
        live: true,
    }
}

fn alloc_uninit_bytes(id: u64, len: usize) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 0,
        mutability: LeanMutability::Shared,
        bytes: vec![LeanAllocByte::Uninit; len],
        live: true,
    }
}

fn s_usize(v: usize) -> LeanVal {
    scalar_val(LeanIntWidth::Isize, v as u128)
}

#[test]
fn slice_raw_parts_tb_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-slice-raw-parts-tb-")
        .tempdir()
        .expect("create slice_raw_parts_tb differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("slice_tb_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("slice_raw_parts_tb_v3.rs");
    fs::write(&src_path, SLICE_TB_DEFS).expect("write slice_raw_parts_tb_v3.rs");
    let selected = [
        "zc_split_and_write",
        "zc_copy_and_sum",
        "slice_u32_tail_first",
        "from_raw_parts_dangling_empty",
        "from_raw_parts_null_empty_ub",
        "from_raw_parts_misaligned_u32_ub",
        "from_raw_parts_oob_ub",
        "from_raw_parts_uninit_ub",
        "tb_overlap_split_return_ub",
        "tb_write_through_frozen_ub",
        "tb_write_before_len_freezes_ptr_ub",
        "tb_copy_to_frozen_ptr_ub",
    ];
    let compiled =
        env.capture_and_compile_v3_tb(&cap_dir, "slice_raw_parts_tb_v3", &src_path, &selected);

    // Structural capture check: all four new CoreCallOp variants and
    // ptr_copy_nonoverlapping are emitted in the Profile v3 capture JSON.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let cap_text = cap_doc.to_string();
    for op_kind in [
        "\"slice_as_ptr\"",
        "\"slice_as_mut_ptr\"",
        "\"slice_from_raw_parts\"",
        "\"slice_from_raw_parts_mut\"",
        "\"ptr_copy_nonoverlapping\"",
    ] {
        assert!(cap_text.contains(op_kind), "capture.json missing {op_kind}");
    }

    #[derive(Clone, Copy)]
    enum ProbeKind {
        OkU8(u8),
        OkU32(u32),
        Ub,
    }

    let u32_bytes: Vec<u8> =
        [0x11223344u32, 0x55667788u32].iter().flat_map(|v| v.to_le_bytes()).collect();

    let probes: Vec<(&str, &str, LeanQuery, ProbeKind)> = vec![
        (
            "zc_split_mid2",
            "zc_split_and_write",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4), s_usize(2)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[10, 20, 30, 40])],
            },
            ProbeKind::OkU8(77u8.wrapping_add(88)),
        ),
        (
            "zc_split_mid0",
            "zc_split_and_write",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4), s_usize(0)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[10, 20, 30, 40])],
            },
            ProbeKind::OkU8(88),
        ),
        (
            "zc_split_end",
            "zc_split_and_write",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4), s_usize(4)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[10, 20, 30, 40])],
            },
            ProbeKind::OkU8(77),
        ),
        (
            "zc_copy_ok",
            "zc_copy_and_sum",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4), slice_arg(Some(3), 0, 4)],
                caller_mem: vec![
                    alloc_bytes(2, 0, LeanMutability::Shared, &[11, 22, 33, 44]),
                    alloc_bytes(3, 0, LeanMutability::Mut, &[0, 0, 0, 0]),
                ],
            },
            ProbeKind::OkU8(33),
        ),
        (
            "zc_copy_empty",
            "zc_copy_and_sum",
            LeanQuery {
                args: vec![slice_arg(None, 1, 0), slice_arg(Some(3), 0, 2)],
                caller_mem: vec![alloc_bytes(3, 0, LeanMutability::Mut, &[5, 6])],
            },
            ProbeKind::OkU8(11),
        ),
        (
            "slice_u32_tail_first",
            "slice_u32_tail_first",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 2)],
                caller_mem: vec![alloc_bytes(2, 2, LeanMutability::Shared, &u32_bytes)],
            },
            ProbeKind::OkU32(0x55667788),
        ),
        (
            "from_raw_parts_dangling_empty",
            "from_raw_parts_dangling_empty",
            LeanQuery { args: vec![ptr_arg(None, 4)], caller_mem: vec![] },
            ProbeKind::OkU8(0),
        ),
        (
            "from_raw_parts_null_empty_ub",
            "from_raw_parts_null_empty_ub",
            LeanQuery { args: vec![ptr_arg(None, 0)], caller_mem: vec![] },
            ProbeKind::Ub,
        ),
        (
            "from_raw_parts_misaligned_u32_ub",
            "from_raw_parts_misaligned_u32_ub",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 8)],
                caller_mem: vec![alloc_bytes(
                    2,
                    2,
                    LeanMutability::Shared,
                    &[1, 2, 3, 4, 5, 6, 7, 8],
                )],
            },
            ProbeKind::Ub,
        ),
        (
            "from_raw_parts_oob_ub",
            "from_raw_parts_oob_ub",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Shared, &[1, 2, 3, 4])],
            },
            ProbeKind::Ub,
        ),
        (
            "from_raw_parts_uninit_ub",
            "from_raw_parts_uninit_ub",
            LeanQuery {
                args: vec![ptr_arg(Some(2), 0)],
                caller_mem: vec![alloc_uninit_bytes(2, 2)],
            },
            ProbeKind::Ub,
        ),
        (
            "tb_overlap_split_return_ub",
            "tb_overlap_split_return_ub",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[10, 20, 30, 40])],
            },
            ProbeKind::Ub,
        ),
        (
            "tb_write_through_frozen_ub",
            "tb_write_through_frozen_ub",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[10, 20, 30, 40])],
            },
            ProbeKind::Ub,
        ),
        (
            "tb_write_before_len_freezes_ptr_ub",
            "tb_write_before_len_freezes_ptr_ub",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[10, 20, 30, 40])],
            },
            ProbeKind::Ub,
        ),
        (
            "tb_copy_to_frozen_ptr_ub",
            "tb_copy_to_frozen_ptr_ub",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4), slice_arg(Some(3), 0, 4)],
                caller_mem: vec![
                    alloc_bytes(2, 0, LeanMutability::Shared, &[1, 2, 3, 4]),
                    alloc_bytes(3, 0, LeanMutability::Mut, &[5, 6, 7, 8]),
                ],
            },
            ProbeKind::Ub,
        ),
    ];

    let mut batch_lean = format!("{BATCH_TB_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::OkU8(bits) => format!(
                "isScalarTb {} {} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::I8).0,
                bits
            ),
            ProbeKind::OkU32(bits) => format!(
                "isScalarTb {} {} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0,
                bits
            ),
            ProbeKind::Ub => format!("isUbTb (runCaseTb prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "SliceRawPartsTbMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("slice_raw_parts_tb_miri.rs");
    fs::write(&miri_src_path, format!("{SLICE_TB_DEFS}\n{SLICE_TB_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::OkU8(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) }),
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
        .expect("execute live Miri batch for slice_raw_parts_tb probes");

    for (id, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::OkU8(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::OkU32(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U32,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_tb_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let mirror_leg = LegOutcome::Unsupported("mir_eval_profile_v3_tb_lag".into());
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
