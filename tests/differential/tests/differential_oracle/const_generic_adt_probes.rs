// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live 3-way Miri + Lean `decide +kernel` + `mir-eval` differential probes for
//! concrete crate-local const-generic, trait-bounded, and fieldless generic
//! ADTs:
//!
//! 1. Pure const-generic struct `Buf<const N: usize>([u8; N])` construction and
//!    indexed field read (`Buf<4>`).
//! 2. Mixed type+const payload enum `C<T, const N: usize> { A([T; N]), B }`
//!    construction, matching, and array element reads (`C<u8, 3>`).
//! 3. Trait-bounded generic structs `Bounded<T: Tr>(T)` and associated-type
//!    projection `Proj<T: HasElem>(T::Elem)` construction and field reads.
//! 4. Fieldless const-generic enum `Flag<const N: usize> { A, B }` variant
//!    construction and discriminant dispatch (`Flag<2>`).
//! 5. Drop glue on generic and const-generic structs owning heap buffers
//!    (`W<Vec<u8>>` and `ArrBuf<Vec<u8>, 2>`).
//! 6. `[T; N]` repeat/index and `bool`/`u32`/`i128` const-generic functions and
//!    unused const-parameter marker structs (`Flagged<T, const B: bool>`).

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const CONST_GENERIC_ADT_FNS: &str = r#"
extern crate alloc;
use alloc::vec::Vec;

pub trait Tr {}
impl Tr for u32 {}

pub trait HasElem {
    type Elem;
}
impl HasElem for u8 {
    type Elem = u32;
}

pub struct Buf<const N: usize>(pub [u8; N]);

pub enum C<T, const N: usize> {
    A([T; N]),
    B,
}

pub struct Bounded<T: Tr>(pub T);

pub struct Proj<T: HasElem>(pub T::Elem);

pub enum Flag<const N: usize> {
    A,
    B,
}

pub struct W<T>(pub T);

pub struct ArrBuf<T, const N: usize>(pub [T; N]);

pub struct Flagged<T, const B: bool>(pub T);

fn repeat_n<T: Copy, const N: usize>(x: T) -> [T; N] {
    [x; N]
}

fn const_bool_select<const B: bool>(a: u32, b: u32) -> u32 {
    if B { a } else { b }
}

fn const_u32_add<const K: u32>(x: u32) -> u32 {
    x.wrapping_add(K)
}

fn const_i128_add<const DELTA: i128>(x: i128) -> i128 {
    x.wrapping_add(DELTA)
}

pub fn repeat_index_u8(val: u8, idx: usize) -> u8 {
    let arr = repeat_n::<u8, 4>(val);
    arr[idx]
}

pub fn flagged_bool_u32(a: u32, b: u32) -> u32 {
    let ft: Flagged<u32, true> = Flagged(const_bool_select::<true>(a, b));
    let ff: Flagged<u32, false> = Flagged(const_bool_select::<false>(a, b));
    const_u32_add::<7>(ft.0).wrapping_add(ff.0)
}

pub fn const_i128_step(x: u128) -> u128 {
    const_i128_add::<-5>(x as i128) as u128
}

pub fn buf4_read(a: u8, b: u8, c: u8, d: u8, idx: usize) -> u8 {
    let buf: Buf<4> = Buf([a, b, c, d]);
    buf.0[idx]
}

pub fn mixed_enum_sum(tag: u8, a: u8, b: u8, c: u8) -> u8 {
    let val: C<u8, 3> = if tag == 0 { C::A([a, b, c]) } else { C::B };
    match val {
        C::A(arr) => arr[0].wrapping_add(arr[1]).wrapping_add(arr[2]),
        C::B => 99,
    }
}

pub fn bounded_add(x: u32, y: u32) -> u32 {
    let b: Bounded<u32> = Bounded(x);
    let p: Proj<u8> = Proj(y);
    b.0.wrapping_add(p.0)
}

pub fn flag_match(which: u8) -> u8 {
    let f: Flag<2> = if which == 0 { Flag::A } else { Flag::B };
    match f {
        Flag::A => 11,
        Flag::B => 22,
    }
}

pub fn drop_wrapped_vecs(a: u8, b: u8) -> usize {
    let mut v0 = Vec::<u8>::new();
    v0.push(a);
    let w: W<Vec<u8>> = W(v0);

    let mut v1 = Vec::<u8>::new();
    v1.push(a);
    v1.push(b);
    let mut v2 = Vec::<u8>::new();
    v2.push(b);
    let arr: ArrBuf<Vec<u8>, 2> = ArrBuf([v1, v2]);

    w.0.len() + arr.0[0].len() + arr.0[1].len()
}
"#;

#[test]
fn const_generic_adt_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-const-generic-adt-")
        .tempdir()
        .expect("create const-generic ADT differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("const_generic_adt_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("const_generic_adt_v2.rs");
    fs::write(&src_path, CONST_GENERIC_ADT_FNS).expect("write const_generic_adt_v2.rs");
    let selected = [
        "buf4_read",
        "mixed_enum_sum",
        "bounded_add",
        "flag_match",
        "drop_wrapped_vecs",
        "repeat_index_u8",
        "flagged_bool_u32",
        "const_i128_step",
    ];
    let compiled =
        env.capture_and_compile_v2(&cap_dir, "const_generic_adt_v2", &src_path, &selected);

    struct Probe {
        id: &'static str,
        func: &'static str,
        args: Vec<(LeanIntWidth, u128, &'static str)>,
        ret_w: LeanIntWidth,
        ret_kind: IntKind,
        ret_rust: &'static str,
        expected: u128,
    }

    let probes = [
        Probe {
            id: "buf4_read_idx2",
            func: "buf4_read",
            args: vec![
                (LeanIntWidth::I8, 10, "u8"),
                (LeanIntWidth::I8, 20, "u8"),
                (LeanIntWidth::I8, 30, "u8"),
                (LeanIntWidth::I8, 40, "u8"),
                (LeanIntWidth::Isize, 2, "usize"),
            ],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 30,
        },
        Probe {
            id: "mixed_enum_variant_a",
            func: "mixed_enum_sum",
            args: vec![
                (LeanIntWidth::I8, 0, "u8"),
                (LeanIntWidth::I8, 5, "u8"),
                (LeanIntWidth::I8, 15, "u8"),
                (LeanIntWidth::I8, 25, "u8"),
            ],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 45,
        },
        Probe {
            id: "mixed_enum_variant_b",
            func: "mixed_enum_sum",
            args: vec![
                (LeanIntWidth::I8, 1, "u8"),
                (LeanIntWidth::I8, 5, "u8"),
                (LeanIntWidth::I8, 15, "u8"),
                (LeanIntWidth::I8, 25, "u8"),
            ],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 99,
        },
        Probe {
            id: "bounded_and_proj_add",
            func: "bounded_add",
            args: vec![(LeanIntWidth::I32, 100, "u32"), (LeanIntWidth::I32, 234, "u32")],
            ret_w: LeanIntWidth::I32,
            ret_kind: IntKind::U32,
            ret_rust: "u32",
            expected: 334,
        },
        Probe {
            id: "flag_variant_a",
            func: "flag_match",
            args: vec![(LeanIntWidth::I8, 0, "u8")],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 11,
        },
        Probe {
            id: "flag_variant_b",
            func: "flag_match",
            args: vec![(LeanIntWidth::I8, 1, "u8")],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 22,
        },
        Probe {
            id: "drop_wrapped_vecs_total",
            func: "drop_wrapped_vecs",
            args: vec![(LeanIntWidth::I8, 7, "u8"), (LeanIntWidth::I8, 9, "u8")],
            ret_w: LeanIntWidth::Isize,
            ret_kind: IntKind::Usize,
            ret_rust: "usize",
            expected: 4,
        },
        Probe {
            id: "repeat_index_u8_idx3",
            func: "repeat_index_u8",
            args: vec![(LeanIntWidth::I8, 42, "u8"), (LeanIntWidth::Isize, 3, "usize")],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 42,
        },
        Probe {
            id: "flagged_bool_u32_sum",
            func: "flagged_bool_u32",
            args: vec![(LeanIntWidth::I32, 10, "u32"), (LeanIntWidth::I32, 20, "u32")],
            ret_w: LeanIntWidth::I32,
            ret_kind: IntKind::U32,
            ret_rust: "u32",
            expected: 37,
        },
        Probe {
            id: "const_i128_step_neg",
            func: "const_i128_step",
            args: vec![(LeanIntWidth::I128, 12, "u128")],
            ret_w: LeanIntWidth::I128,
            ret_kind: IntKind::U128,
            ret_rust: "u128",
            expected: 7,
        },
    ];

    let mk_query = |p: &Probe| LeanQuery {
        args: p.args.iter().map(|(w, v, _)| -> LeanVal { scalar_val(*w, *v) }).collect(),
        caller_mem: vec![],
    };

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for p in &probes {
        let q = mk_query(p);
        let q_lit = render_lean_query_literal(&q);
        batch_lean.push_str(&format!(
            "theorem case_{} : isScalar {} {} (runCase prog_{} {q_lit}) = true := by \
             decide +kernel\n",
            p.id,
            width_str(p.ret_w).0,
            p.expected,
            p.func
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "ConstGenericAdtMatrix.lean", &batch_lean);

    let mut miri_src = String::from(CONST_GENERIC_ADT_FNS);
    for p in &probes {
        let args_str = p
            .args
            .iter()
            .map(|(_, v, r)| format!("core::hint::black_box({v}_{r})"))
            .collect::<Vec<_>>()
            .join(", ");
        miri_src.push_str(&format!(
            "\npub fn miri_{}() -> {} {{ {}({args_str}) }}\n",
            p.id, p.ret_rust, p.func
        ));
    }
    let miri_src_path = work_dir.join("const_generic_adt_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|p| {
            mk_miri_case(
                p.id,
                &miri_src_path,
                &format!("miri_{}", p.id),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: p.ret_kind, bits: p.expected }),
            )
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for const-generic ADTs");

    for p in &probes {
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: p.ret_kind,
            bits: p.expected,
        }));
        let miri_leg = observed_to_leg(&miri_outcomes[p.id]);
        let body_id = compiled.body_ids_by_fn[p.func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &mk_query(p))
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}",
            p.id
        );
        assert!(
            matches!(v.disposition, ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag),
            "{}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
            p.id
        );
    }
}
