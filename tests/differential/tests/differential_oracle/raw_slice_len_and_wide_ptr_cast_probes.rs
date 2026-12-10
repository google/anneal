// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri (`-Zmiri-tree-borrows`) + Lean `decide +kernel` differential
//! probes for `<*const [T]>::len`, `<*mut [T]>::len`, wide same-pointee
//! `PtrCast` (`NonNull::<[T]>::as_ptr`, `NonNull::<str>::as_ptr`), `str`
//! wide-to-thin `PtrCast`, `NonNull::<[T]>::slice_from_raw_parts`, and
//! `NonNull::<str>::new_unchecked` — covering the verbatim `zerocopy`
//! `<str as KnownLayout>::{raw_from_ptr_len, pointer_to_metadata}` pipeline:
//!
//! 1. Verbatim `zerocopy` `str` `raw_from_ptr_len` + `pointer_to_metadata`
//!    round-trip (`NonNull::slice_from_raw_parts` -> `as_ptr` -> `as *mut str`
//!    -> `NonNull::new_unchecked` -> `as_ptr` -> `as *mut [u8]` ->
//!    `<*mut [T]>::len`).
//! 2. Provenance & Tree Borrows tag preservation on read/write through wide
//!    `PtrCast` + `NonNull::<str>` round-trips.
//! 3. `<*mut [T]>::len` and `<*const [T]>::len` on valid slices (element count,
//!    not byte count), empty slices, null raw slice pointers, unaligned
//!    dangling addresses, and freed stack-local pointers (all safe, no UB).
//! 4. Wide-to-thin `(*mut str).cast::<u8>()` and `(*const str).cast::<u8>()`.
//! 5. Deliberate-UB probes: `NonNull::<str>::new_unchecked` on a null
//!    `*mut str` (even with non-zero length) and writing through a frozen
//!    shared-derived pointer routed through wide `PtrCast` / `NonNull::<str>`
//!    under Tree Borrows.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LeanVal,
        LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg, render_lean_query_literal,
    scalar_val, slice_arg, width_str,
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

const RAW_SLICE_LEN_AND_WIDE_CAST_DEFS: &str = r#"
use core::ptr::NonNull;

#[inline(never)]
fn slice_raw_from_ptr_len(data: NonNull<u8>, elems: usize) -> NonNull<[u8]> {
    NonNull::slice_from_raw_parts(data.cast::<u8>(), elems)
}

#[inline(never)]
fn str_raw_from_ptr_len(bytes: NonNull<u8>, meta: usize) -> NonNull<str> {
    let ptr = slice_raw_from_ptr_len(bytes, meta).as_ptr() as *mut str;
    unsafe { NonNull::new_unchecked(ptr) }
}

#[inline(never)]
fn slice_pointer_to_metadata(ptr: *mut [u8]) -> usize {
    ptr.len()
}

#[inline(never)]
fn str_pointer_to_metadata(ptr: *mut str) -> usize {
    let ptr = ptr as *mut [u8];
    slice_pointer_to_metadata(ptr)
}

pub fn zc_str_known_layout_roundtrip(s: &mut [u8]) -> usize {
    let nn = unsafe { NonNull::new_unchecked(s.as_mut_ptr()) };
    let str_nn = str_raw_from_ptr_len(nn, s.len());
    str_pointer_to_metadata(str_nn.as_ptr())
}

pub fn zc_str_wide_cast_preserves_prov_rw(s: &mut [u8], v: u8) -> u8 {
    let nn = unsafe { NonNull::new_unchecked(s.as_mut_ptr()) };
    let str_nn = str_raw_from_ptr_len(nn, s.len());
    let back_slice: *mut [u8] = str_nn.as_ptr() as *mut [u8];
    let len = back_slice.len();
    if len >= 2 {
        unsafe {
            (*back_slice)[1] = v;
            (*back_slice)[1]
        }
    } else {
        0
    }
}

pub fn raw_slice_len_mut_and_const_valid() -> usize {
    let mut a32: [u32; 3] = [1, 2, 3];
    let a16: [u16; 5] = [10, 20, 30, 40, 50];
    let mut empty: [u8; 0] = [];
    let p_mut_u32: *mut [u32] = &raw mut a32;
    let p_const_u16: *const [u16] = &raw const a16;
    let p_empty: *mut [u8] = &raw mut empty;
    p_mut_u32.len() + p_const_u16.len() + p_empty.len()
}

pub fn raw_slice_len_null_and_dangling() -> usize {
    let null_mut_u8: *mut [u8] =
        core::ptr::slice_from_raw_parts_mut(core::ptr::null_mut::<u8>(), 5);
    let null_const_u32: *const [u32] =
        core::ptr::slice_from_raw_parts(core::ptr::null::<u32>(), 3);
    let unaligned_mut_u32: *mut [u32] =
        core::ptr::slice_from_raw_parts_mut(1usize as *mut u32, 9);
    let unaligned_const_u16: *const [u16] =
        core::ptr::slice_from_raw_parts(3usize as *const u16, 7);
    null_mut_u8.len() + null_const_u32.len() + unaligned_mut_u32.len() + unaligned_const_u16.len()
}

pub fn raw_slice_len_freed_local() -> usize {
    let p: *mut [u8];
    {
        let mut dead: [u8; 4] = [1, 2, 3, 4];
        p = &raw mut dead;
    }
    p.len()
}

pub fn raw_str_cast_to_thin_preserves_prov(a: u8, b: u8) -> u8 {
    let mut buf: [u8; 2] = [a, b];
    let raw_slice: *mut [u8] = &raw mut buf;
    let raw_str_mut: *mut str = raw_slice as *mut str;
    let thin_mut: *mut u8 = raw_str_mut.cast::<u8>();
    unsafe {
        *thin_mut = (*thin_mut).wrapping_add(1);
    }
    let raw_str_const: *const str = raw_str_mut as *const str;
    let thin_const: *const u8 = raw_str_const.cast::<u8>();
    unsafe { *thin_const }
}

pub fn non_null_str_new_unchecked_null_ub() -> usize {
    let p: *mut str =
        core::ptr::slice_from_raw_parts_mut(core::ptr::null_mut::<u8>(), 4) as *mut str;
    let nn = unsafe { NonNull::new_unchecked(p) };
    str_pointer_to_metadata(nn.as_ptr())
}

pub fn tb_wide_cast_frozen_write_ub(s: &[u8]) -> u8 {
    let forged: *mut u8 = s.as_ptr() as *mut u8;
    let nn = unsafe { NonNull::new_unchecked(forged) };
    let str_nn = str_raw_from_ptr_len(nn, s.len());
    let back_slice: *mut [u8] = str_nn.as_ptr() as *mut [u8];
    unsafe {
        (*back_slice)[0] = 99;
        (*back_slice)[0]
    }
}
"#;

const MIRI_WRAPPERS: &str = r#"
pub fn miri_zc_str_roundtrip() -> usize {
    let mut buf = core::hint::black_box([10u8, 20, 30, 40]);
    zc_str_known_layout_roundtrip(&mut buf)
}

pub fn miri_zc_str_wide_rw() -> u8 {
    let mut buf = core::hint::black_box([1u8, 2, 3]);
    zc_str_wide_cast_preserves_prov_rw(&mut buf, core::hint::black_box(77))
}

pub fn miri_raw_slice_len_valid() -> usize {
    raw_slice_len_mut_and_const_valid()
}

pub fn miri_raw_slice_len_null_dangling() -> usize {
    raw_slice_len_null_and_dangling()
}

pub fn miri_raw_slice_len_freed() -> usize {
    raw_slice_len_freed_local()
}

pub fn miri_raw_str_thin_cast() -> u8 {
    raw_str_cast_to_thin_preserves_prov(core::hint::black_box(41), core::hint::black_box(99))
}

pub fn miri_non_null_str_null_ub() -> usize {
    non_null_str_new_unchecked_null_ub()
}

pub fn miri_tb_wide_cast_frozen_ub() -> u8 {
    let buf = core::hint::black_box([1u8, 2, 3, 4]);
    tb_wide_cast_frozen_write_ub(&buf)
}
"#;

fn alloc_bytes(
    id: u64,
    align_log2: u32,
    mutability: LeanMutability,
    bytes: &[u8],
) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2,
        mutability,
        bytes: bytes.iter().map(|&b| LeanAllocByte::Init { byte: b, prov: None }).collect(),
        live: true,
    }
}

fn s_u8(v: u8) -> LeanVal {
    scalar_val(LeanIntWidth::I8, u128::from(v))
}

#[derive(Clone, Copy)]
enum ProbeKind {
    OkUsize(usize),
    OkU8(u8),
    Ub,
    /// `NonNull::new_unchecked(null)` aborts with UB checks or reports UB.
    NullNonNullUb,
}

#[test]
fn raw_slice_len_and_wide_ptr_cast_tb_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-raw-slice-len-wide-cast-")
        .tempdir()
        .expect("create raw_slice_len/wide_ptr_cast differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("tb_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("raw_slice_len_wide_cast_v3.rs");
    fs::write(&src_path, RAW_SLICE_LEN_AND_WIDE_CAST_DEFS).expect("write probe source");
    let selected = [
        "zc_str_known_layout_roundtrip",
        "zc_str_wide_cast_preserves_prov_rw",
        "raw_slice_len_mut_and_const_valid",
        "raw_slice_len_null_and_dangling",
        "raw_slice_len_freed_local",
        "raw_str_cast_to_thin_preserves_prov",
        "non_null_str_new_unchecked_null_ub",
        "tb_wide_cast_frozen_write_ub",
    ];
    let compiled =
        env.capture_and_compile_v3_tb(&cap_dir, "raw_slice_len_wide_cast_v3", &src_path, &selected);

    // Structural capture check: verify `slice_len`, `ptr_cast`,
    // `ptr_slice_from_raw_parts`, and `non_null_new_unchecked` were emitted.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let cap_text = cap_doc.to_string();
    for op_kind in [
        "\"slice_len\"",
        "\"ptr_cast\"",
        "\"ptr_slice_from_raw_parts\"",
        "\"non_null_new_unchecked\"",
    ] {
        assert!(cap_text.contains(op_kind), "capture.json missing {op_kind}");
    }

    let probes: Vec<(&str, &str, LeanQuery, ProbeKind)> = vec![
        (
            "zc_str_roundtrip",
            "zc_str_known_layout_roundtrip",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[10, 20, 30, 40])],
            },
            ProbeKind::OkUsize(4),
        ),
        (
            "zc_str_wide_rw",
            "zc_str_wide_cast_preserves_prov_rw",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 3), s_u8(77)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[1, 2, 3])],
            },
            ProbeKind::OkU8(77),
        ),
        (
            "raw_slice_len_valid",
            "raw_slice_len_mut_and_const_valid",
            LeanQuery { args: vec![], caller_mem: vec![] },
            ProbeKind::OkUsize(8),
        ),
        (
            "raw_slice_len_null_dangling",
            "raw_slice_len_null_and_dangling",
            LeanQuery { args: vec![], caller_mem: vec![] },
            ProbeKind::OkUsize(24),
        ),
        (
            "raw_slice_len_freed",
            "raw_slice_len_freed_local",
            LeanQuery { args: vec![], caller_mem: vec![] },
            ProbeKind::OkUsize(4),
        ),
        (
            "raw_str_thin_cast",
            "raw_str_cast_to_thin_preserves_prov",
            LeanQuery { args: vec![s_u8(41), s_u8(99)], caller_mem: vec![] },
            ProbeKind::OkU8(42),
        ),
        (
            "non_null_str_null_ub",
            "non_null_str_new_unchecked_null_ub",
            LeanQuery { args: vec![], caller_mem: vec![] },
            ProbeKind::NullNonNullUb,
        ),
        (
            "tb_wide_cast_frozen_ub",
            "tb_wide_cast_frozen_write_ub",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 4)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Shared, &[1, 2, 3, 4])],
            },
            ProbeKind::Ub,
        ),
    ];

    let mut batch_lean = format!("{BATCH_TB_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::OkUsize(bits) => format!(
                "isScalarTb {} {bits} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::Isize).0
            ),
            ProbeKind::OkU8(bits) => format!(
                "isScalarTb {} {bits} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::I8).0
            ),
            ProbeKind::Ub | ProbeKind::NullNonNullUb => {
                format!("isUbTb (runCaseTb prog_{func} {q_lit})")
            }
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(
        &cap_dir,
        &compiled.lean_path,
        "RawSliceLenWidePtrCastTbMatrix.lean",
        &batch_lean,
    );

    let miri_src_path = work_dir.join("raw_slice_len_wide_cast_miri.rs");
    fs::write(&miri_src_path, format!("{RAW_SLICE_LEN_AND_WIDE_CAST_DEFS}\n{MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::OkUsize(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::Usize, bits: v as u128 }),
                ),
                ProbeKind::OkU8(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) }),
                ),
                ProbeKind::Ub | ProbeKind::NullNonNullUb => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for raw_slice_len/wide_ptr_cast probes");

    for (id, _, _, kind) in &probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            ProbeKind::NullNonNullUb => {
                assert!(
                    matches!(
                        miri,
                        ObservedOutcome::UndefinedBehavior { .. }
                            | ObservedOutcome::AbnormalAbort { .. }
                    ),
                    "{id}: Miri must reject null NonNull<str>, got {miri:?}"
                );
            }
            ProbeKind::OkUsize(_) | ProbeKind::OkU8(_) | ProbeKind::Ub => {
                let lean_leg = match *kind {
                    ProbeKind::OkUsize(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                        int_kind: IntKind::Usize,
                        bits: v as u128,
                    })),
                    ProbeKind::OkU8(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                        int_kind: IntKind::U8,
                        bits: u128::from(v),
                    })),
                    ProbeKind::Ub => LegOutcome::Ub("lean_kernel_tb_ub".into()),
                    ProbeKind::NullNonNullUb => unreachable!(),
                };
                let miri_leg = observed_to_leg(miri);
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
    }
}
