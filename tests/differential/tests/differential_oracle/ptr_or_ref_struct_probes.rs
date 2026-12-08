// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for structs carrying
//! `&T`, `&mut T`, and raw-pointer (`*const T` / `*mut T` / `*const str` /
//! `*mut str`) fields, including concrete generic wrapper instantiations
//! (`RefWrap<'a, T, I>`, `MutWrap<'a, T, I>`, `RawPtr<T, I>`,
//! `ConstRawPtr<T>`):
//!
//! 1. Positive ref-only probes: arrays and generic wrapper structs carrying
//!    `&T`, `&[T]`, `&str`, and `&mut T`, including mutating through `&mut T`
//!    struct fields and passing structs by value.
//! 2. Positive raw-pointer-only probes: generic wrapper structs carrying
//!    `*mut T`, `*const T`, and `*mut str` (preserving non-UTF-8 byte slices
//!    through a `*mut str` struct field without requiring UTF-8 validity).
//! 3. Deliberate-UB probes:
//!    - Dereferencing a null `*mut u8` stored inside `RawPtr<u8, ()>`.
//!    - Passing a `RefWrap<'_, u8, ()>` argument whose `&u8` field points to
//!      uninitialized caller memory (`refsValidInMem` recurses into
//!      `.struct_`).
//!    - Passing two `MutWrap<'_, u8, ()>` arguments whose `&mut u8` fields
//!      alias the same caller allocation (`refAccessSpans` /
//!      `spansPairwiseDisjoint` recurse into `.struct_`).
//! 4. Direct Lean `decide +kernel` theorems confirming `isPtrOrRefStructTyV2`
//!    and `bodyMixesRefsAndRawPtrsV2` recursion into `.struct_` fields.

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

const PTR_OR_REF_STRUCT_DEFS: &str = r#"
pub struct RefWrap<'a, T: ?Sized, I> {
    pub r: &'a T,
    pub inv: I,
}

pub struct MutWrap<'a, T: ?Sized, I> {
    pub r: &'a mut T,
    pub inv: I,
}

pub struct RawPtr<T: ?Sized, I> {
    pub ptr: *mut T,
    pub inv: I,
}

pub struct ConstRawPtr<T: ?Sized> {
    pub ptr: *const T,
}

pub fn read_generic_ref_struct(a: u8, b: u8) -> u8 {
    let w0 = RefWrap { r: &a, inv: () };
    let w1 = RefWrap { r: &b, inv: () };
    let arr = [w0, w1];
    (*arr[0].r).wrapping_add(*arr[1].r)
}

pub fn read_generic_slice_and_str_struct(b0: u8, b1: u8) -> u8 {
    let buf: [u8; 2] = [b0, b1];
    let sl: &[u8] = &buf;
    let ws = RefWrap { r: sl, inv: 1u8 };
    let wt = RefWrap { r: "hi", inv: () };
    ws.r[1].wrapping_add(ws.inv).wrapping_add(wt.r.as_bytes().len() as u8)
}

pub fn mutate_generic_mut_ref_struct(mut x: u8, delta: u8) -> u8 {
    let w = MutWrap { r: &mut x, inv: () };
    *w.r = (*w.r).wrapping_add(delta);
    *w.r
}

pub fn raw_ptr_struct_write_and_read(init: u8, next_val: u8) -> u8 {
    let mut x: u8 = init;
    let w = RawPtr { ptr: &raw mut x, inv: () };
    let c = ConstRawPtr { ptr: w.ptr as *const u8 };
    let before = unsafe { *c.ptr };
    unsafe { *w.ptr = before.wrapping_add(next_val) };
    unsafe { *c.ptr }
}

pub fn raw_str_ptr_struct_non_utf8_roundtrip(b0: u8, b1: u8, idx: usize) -> u8 {
    let mut buf: [u8; 2] = [b0, b1];
    let sl: *mut [u8] = &raw mut buf;
    let ws = RawPtr { ptr: sl as *mut str, inv: () };
    let back: *const [u8] = (ws.ptr as *const str) as *const [u8];
    unsafe { (*back)[idx] }
}

pub fn raw_ptr_struct_null_deref_ub() -> u8 {
    let p: *mut u8 = 0usize as *mut u8;
    let w = RawPtr { ptr: p, inv: () };
    unsafe { *w.ptr }
}

pub fn read_ref_struct_arg(w: RefWrap<'_, u8, ()>) -> u8 {
    *w.r
}

pub fn read_two_mut_structs(a: MutWrap<'_, u8, ()>, b: MutWrap<'_, u8, ()>) -> u8 {
    *a.r = 1;
    *b.r = 2;
    *a.r
}
"#;

const PTR_OR_REF_STRUCT_MIRI_WRAPPERS: &str = r#"
pub fn miri_generic_ref_struct() -> u8 {
    read_generic_ref_struct(core::hint::black_box(19), core::hint::black_box(23))
}

pub fn miri_generic_slice_and_str_struct() -> u8 {
    read_generic_slice_and_str_struct(core::hint::black_box(10), core::hint::black_box(20))
}

pub fn miri_generic_mut_ref_struct() -> u8 {
    mutate_generic_mut_ref_struct(core::hint::black_box(30), core::hint::black_box(12))
}

pub fn miri_raw_ptr_struct_write_read() -> u8 {
    raw_ptr_struct_write_and_read(core::hint::black_box(50), core::hint::black_box(7))
}

pub fn miri_raw_str_ptr_struct_non_utf8() -> u8 {
    raw_str_ptr_struct_non_utf8_roundtrip(
        core::hint::black_box(0xff),
        core::hint::black_box(0xfe),
        core::hint::black_box(1),
    )
}

pub fn miri_read_ref_struct_arg_ok() -> u8 {
    let x: u8 = core::hint::black_box(77);
    let w = RefWrap { r: &x, inv: () };
    read_ref_struct_arg(core::hint::black_box(w))
}

pub fn miri_read_two_mut_structs_disjoint_ok() -> u8 {
    let mut x: u8 = core::hint::black_box(5);
    let mut y: u8 = core::hint::black_box(9);
    let a = MutWrap { r: &mut x, inv: () };
    let b = MutWrap { r: &mut y, inv: () };
    read_two_mut_structs(core::hint::black_box(a), core::hint::black_box(b))
}

pub fn miri_raw_ptr_struct_null_deref_ub() -> u8 {
    raw_ptr_struct_null_deref_ub()
}

pub fn miri_ref_struct_uninit_field_ub() -> u8 {
    let u = core::mem::MaybeUninit::<u8>::uninit();
    let w = RefWrap { r: unsafe { u.assume_init_ref() }, inv: () };
    read_ref_struct_arg(core::hint::black_box(w))
}

pub fn miri_mut_ref_struct_aliased_entry_ub() -> u8 {
    let mut x: u8 = core::hint::black_box(5);
    let p: *mut u8 = &raw mut x;
    let a = MutWrap { r: unsafe { &mut *p }, inv: () };
    let b = MutWrap { r: unsafe { &mut *p }, inv: () };
    read_two_mut_structs(core::hint::black_box(a), core::hint::black_box(b))
}
"#;

fn s_u8(v: u8) -> LeanVal {
    scalar_val(LeanIntWidth::I8, u128::from(v))
}

fn s_usize(v: usize) -> LeanVal {
    scalar_val(LeanIntWidth::Isize, v as u128)
}

fn alloc_u8(id: u64, mutability: LeanMutability, value: u8) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 0,
        mutability,
        bytes: le_bytes_with_prov(&[value], None),
        live: true,
    }
}

fn alloc_uninit_u8(id: u64) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 0,
        mutability: LeanMutability::Shared,
        bytes: vec![LeanAllocByte::Uninit],
        live: true,
    }
}

#[test]
fn ptr_or_ref_struct_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-ptr-or-ref-struct-")
        .tempdir()
        .expect("create ptr_or_ref_struct differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("ptr_or_ref_struct_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("ptr_or_ref_struct_v2.rs");
    fs::write(&src_path, PTR_OR_REF_STRUCT_DEFS).expect("write ptr_or_ref_struct_v2.rs");
    let selected = [
        "read_generic_ref_struct",
        "read_generic_slice_and_str_struct",
        "mutate_generic_mut_ref_struct",
        "raw_ptr_struct_write_and_read",
        "raw_str_ptr_struct_non_utf8_roundtrip",
        "raw_ptr_struct_null_deref_ub",
        "read_ref_struct_arg",
        "read_two_mut_structs",
    ];
    let compiled =
        env.capture_and_compile_v2(&cap_dir, "ptr_or_ref_struct_v2", &src_path, &selected);

    #[derive(Clone, Copy)]
    enum ProbeKind {
        Ok(u8),
        Ub,
    }

    let q_ref_arg_ok = LeanQuery {
        args: vec![LeanVal::Tuple(vec![ptr_arg(Some(2), 0), LeanVal::Unit])],
        caller_mem: vec![alloc_u8(2, LeanMutability::Shared, 77)],
    };
    let q_ref_arg_uninit_ub = LeanQuery {
        args: vec![LeanVal::Tuple(vec![ptr_arg(Some(2), 0), LeanVal::Unit])],
        caller_mem: vec![alloc_uninit_u8(2)],
    };
    let q_two_mut_disjoint_ok = LeanQuery {
        args: vec![
            LeanVal::Tuple(vec![ptr_arg(Some(2), 0), LeanVal::Unit]),
            LeanVal::Tuple(vec![ptr_arg(Some(3), 0), LeanVal::Unit]),
        ],
        caller_mem: vec![
            alloc_u8(2, LeanMutability::Mut, 5),
            alloc_u8(3, LeanMutability::Mut, 9),
        ],
    };
    let q_two_mut_aliased_ub = LeanQuery {
        args: vec![
            LeanVal::Tuple(vec![ptr_arg(Some(2), 0), LeanVal::Unit]),
            LeanVal::Tuple(vec![ptr_arg(Some(2), 0), LeanVal::Unit]),
        ],
        caller_mem: vec![alloc_u8(2, LeanMutability::Mut, 5)],
    };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 10] = [
        (
            "generic_ref_struct",
            "read_generic_ref_struct",
            LeanQuery { args: vec![s_u8(19), s_u8(23)], caller_mem: vec![] },
            ProbeKind::Ok(42),
        ),
        (
            "generic_slice_and_str_struct",
            "read_generic_slice_and_str_struct",
            LeanQuery { args: vec![s_u8(10), s_u8(20)], caller_mem: vec![] },
            ProbeKind::Ok(23),
        ),
        (
            "generic_mut_ref_struct",
            "mutate_generic_mut_ref_struct",
            LeanQuery { args: vec![s_u8(30), s_u8(12)], caller_mem: vec![] },
            ProbeKind::Ok(42),
        ),
        (
            "raw_ptr_struct_write_read",
            "raw_ptr_struct_write_and_read",
            LeanQuery { args: vec![s_u8(50), s_u8(7)], caller_mem: vec![] },
            ProbeKind::Ok(57),
        ),
        (
            "raw_str_ptr_struct_non_utf8",
            "raw_str_ptr_struct_non_utf8_roundtrip",
            LeanQuery { args: vec![s_u8(0xff), s_u8(0xfe), s_usize(1)], caller_mem: vec![] },
            ProbeKind::Ok(0xfe),
        ),
        ("read_ref_struct_arg_ok", "read_ref_struct_arg", q_ref_arg_ok, ProbeKind::Ok(77)),
        (
            "read_two_mut_structs_disjoint_ok",
            "read_two_mut_structs",
            q_two_mut_disjoint_ok,
            ProbeKind::Ok(1),
        ),
        (
            "raw_ptr_struct_null_deref_ub",
            "raw_ptr_struct_null_deref_ub",
            LeanQuery::empty(),
            ProbeKind::Ub,
        ),
        ("ref_struct_uninit_field_ub", "read_ref_struct_arg", q_ref_arg_uninit_ub, ProbeKind::Ub),
        (
            "mut_ref_struct_aliased_entry_ub",
            "read_two_mut_structs",
            q_two_mut_aliased_ub,
            ProbeKind::Ub,
        ),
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
private theorem ptr_or_ref_struct_raw_str_and_no_mix :
    isPtrOrRefStructTyV2 (.struct_ ⟨950, 16, 3, [0]⟩ [.rawPtr .mut .str]) = true ∧
    isPtrOrRefStructTyV2 (.struct_ ⟨951, 8, 3, [0]⟩ [.ref .mut (.int .i8 false)]) = true ∧
    bodyMixesRefsAndRawPtrsV2
      { argumentCount := 0,
        locals := [.unit,
          .struct_ ⟨952, 8, 3, [0]⟩ [.rawPtr .mut (.int .i8 false)],
          .ref .shared (.int .i8 false)],
        basicBlocks := [] } = true ∧
    bodyMixesRefsAndRawPtrsV2
      { argumentCount := 0,
        locals := [.unit,
          .struct_ ⟨953, 8, 3, [0]⟩ [.ref .shared (.int .i8 false)],
          .rawPtr .shared (.int .i8 false)],
        basicBlocks := [] } = true ∧
    bodyMixesRefsAndRawPtrsV2
      { argumentCount := 0,
        locals := [.unit,
          .struct_ ⟨954, 16, 3, [0, 8]⟩
            [.ref .shared (.int .i8 false), .rawPtr .shared (.int .i8 false)]],
        basicBlocks := [] } = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "PtrOrRefStructMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("ptr_or_ref_struct_miri.rs");
    fs::write(&miri_src_path, format!("{PTR_OR_REF_STRUCT_DEFS}\n{PTR_OR_REF_STRUCT_MIRI_WRAPPERS}"))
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
        .expect("execute live Miri batch for ptr_or_ref_struct probes");

    for (id, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::Ok(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        // `tools/anneal-mir-eval`'s `ir::Ty` does not deserialize `Ty::Struct`,
        // so cross-check in two-way Miri == Lean mode (`MirrorLag`, matching
        // `ptr_read_unaligned_ctfe_litmus.rs`).
        let mirror_leg = LegOutcome::Unsupported("mir_eval_struct_ty_lag".into());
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
