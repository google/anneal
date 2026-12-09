// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes under `-Cpanic=abort`
//! for crate-local `#[track_caller]` calls, promoted constants inside runtime
//! `#[track_caller]` functions, and direct CTFE calls to pure crate-local
//! `#[track_caller] const fn` items:
//!
//! 1. Direct non-generic and concrete generic intra-crate `#[track_caller]`
//!    callees (`LocalCall` and `InstanceCall`).
//! 2. Crate-local `#[track_caller]` `PartialEq::eq` (via `ne` and `&K == &K`),
//!    `PartialOrd::partial_cmp` (via `>=`), and `Clone::clone` (via
//!    `Box<W>::clone`).
//! 3. Promoted constant (`&42u32`) inside a runtime `#[track_caller]` body.
//! 4. Pure CTFE constant evaluated through a crate-local `#[track_caller]`
//!    `const fn` with an untaken `assert!`.
//! 5. Panicking path inside a crate-local `#[track_caller]` helper: returns on
//!    passing assertions and aborts (`.aborted` in Lean, panic in Miri) on
//!    failing assertions.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, ExpectedMiriOutcome, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const OUTCOME_HELPERS: &str = "\
private noncomputable def isAborted : Option (StepResult State TerminalOut) → Bool
  | some (.done (.aborted _)) => true
  | _ => false
";

/// Definitions shared by the captured Profile v2 crate and the live Miri crate.
const TRACK_CALLER_DEFS: &str = r#"
extern crate alloc;
use alloc::boxed::Box;
use core::cmp::Ordering;

#[track_caller]
const fn tracked_const_factor(n: u32) -> u32 {
    assert!(n > 0);
    n * 7
}

const FACTOR: u32 = tracked_const_factor(3);

#[track_caller]
fn tracked_add(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

#[track_caller]
fn tracked_generic_id<T: Copy>(x: T) -> T {
    x
}

#[track_caller]
fn tracked_assert_nonzero(x: u32) -> u32 {
    assert!(x > 0, "nonzero");
    x
}

pub struct Key(pub u32);

impl PartialEq for Key {
    #[track_caller]
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl PartialOrd for Key {
    #[track_caller]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        if self.0 < other.0 {
            Some(Ordering::Less)
        } else if self.0 == other.0 {
            Some(Ordering::Equal)
        } else {
            Some(Ordering::Greater)
        }
    }
}

pub struct TrackedVal(pub u32);

impl Clone for TrackedVal {
    #[track_caller]
    fn clone(&self) -> Self {
        Self(self.0.wrapping_add(1))
    }
}

pub fn direct_tracked(x: u32) -> u32 {
    tracked_add(x, 5)
}

pub fn generic_tracked(x: u32) -> u32 {
    tracked_generic_id(x).wrapping_add(2)
}

pub fn trait_eq_ord_tracked(a: u32, b: u32) -> u32 {
    let ka = Key(a);
    let kb = Key(b);
    let ra = &ka;
    let rb = &kb;
    let mut acc = 0u32;
    if ra == rb {
        acc = acc.wrapping_add(1);
    }
    if ka != kb {
        acc = acc.wrapping_add(2);
    }
    if ka >= kb {
        acc = acc.wrapping_add(4);
    }
    acc
}

pub fn box_clone_tracked(x: u32) -> u32 {
    let b = Box::new(TrackedVal(x));
    let c = b.clone();
    let r: &TrackedVal = &*c;
    r.0
}

#[track_caller]
pub fn promoted_in_tracked(x: u32) -> u32 {
    let p: &'static u32 = &42;
    x.wrapping_add(*p)
}

pub fn ctfe_tracked_const(x: u32) -> u32 {
    x.wrapping_add(FACTOR)
}

pub fn tracked_assert_caller(x: u32) -> u32 {
    tracked_assert_nonzero(x).wrapping_add(10)
}
"#;

const TRACK_CALLER_MIRI_WRAPPERS: &str = r#"
pub fn miri_direct_tracked_ok() -> u32 {
    direct_tracked(core::hint::black_box(37))
}

pub fn miri_generic_tracked_ok() -> u32 {
    generic_tracked(core::hint::black_box(40))
}

pub fn miri_trait_eq_ord_equal_ok() -> u32 {
    trait_eq_ord_tracked(core::hint::black_box(9), core::hint::black_box(9))
}

pub fn miri_trait_eq_ord_greater_ok() -> u32 {
    trait_eq_ord_tracked(core::hint::black_box(12), core::hint::black_box(3))
}

pub fn miri_box_clone_tracked_ok() -> u32 {
    box_clone_tracked(core::hint::black_box(41))
}

pub fn miri_promoted_in_tracked_ok() -> u32 {
    promoted_in_tracked(core::hint::black_box(8))
}

pub fn miri_ctfe_tracked_const_ok() -> u32 {
    ctfe_tracked_const(core::hint::black_box(21))
}

pub fn miri_tracked_assert_ok() -> u32 {
    tracked_assert_caller(core::hint::black_box(5))
}

pub fn miri_tracked_assert_panics() -> u32 {
    tracked_assert_caller(core::hint::black_box(0))
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

#[derive(Clone, Copy)]
enum ProbeKind {
    Ok(u32),
    AbortPanics,
}

#[test]
fn track_caller_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-track-caller-")
        .tempdir()
        .expect("create track_caller differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("track_caller_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("track_caller_v2.rs");
    fs::write(&src_path, TRACK_CALLER_DEFS).expect("write track_caller_v2.rs");

    let selected = [
        "direct_tracked",
        "generic_tracked",
        "trait_eq_ord_tracked",
        "box_clone_tracked",
        "promoted_in_tracked",
        "ctfe_tracked_const",
        "tracked_assert_caller",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "track_caller_v2", &src_path, &selected);

    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for expected_callee in [
        "::tracked_add",
        "::tracked_generic_id::<u32>",
        "::tracked_assert_nonzero",
        "::<Key as core::cmp::PartialEq>::eq",
        "::<Key as core::cmp::PartialOrd>::partial_cmp",
        "::<TrackedVal as core::clone::Clone>::clone",
    ] {
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").ends_with(expected_callee)),
            "missing captured #[track_caller] callee {expected_callee}"
        );
    }

    let q1 = |x: u32| LeanQuery { args: vec![s_u32(x)], caller_mem: vec![] };
    let q2 = |a: u32, b: u32| LeanQuery { args: vec![s_u32(a), s_u32(b)], caller_mem: vec![] };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 9] = [
        ("direct_tracked_ok", "direct_tracked", q1(37), ProbeKind::Ok(42)),
        ("generic_tracked_ok", "generic_tracked", q1(40), ProbeKind::Ok(42)),
        ("trait_eq_ord_equal_ok", "trait_eq_ord_tracked", q2(9, 9), ProbeKind::Ok(5)),
        ("trait_eq_ord_greater_ok", "trait_eq_ord_tracked", q2(12, 3), ProbeKind::Ok(6)),
        ("box_clone_tracked_ok", "box_clone_tracked", q1(41), ProbeKind::Ok(42)),
        ("promoted_in_tracked_ok", "promoted_in_tracked", q1(8), ProbeKind::Ok(50)),
        ("ctfe_tracked_const_ok", "ctfe_tracked_const", q1(21), ProbeKind::Ok(42)),
        ("tracked_assert_ok", "tracked_assert_caller", q1(5), ProbeKind::Ok(15)),
        ("tracked_assert_panics", "tracked_assert_caller", q1(0), ProbeKind::AbortPanics),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n{OUTCOME_HELPERS}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {bits} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0
            ),
            ProbeKind::AbortPanics => format!("isAborted (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "TrackCallerMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("track_caller_miri.rs");
    fs::write(&miri_src_path, format!("{TRACK_CALLER_DEFS}\n{TRACK_CALLER_MIRI_WRAPPERS}"))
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
        .expect("execute live Miri batch for track_caller probes");

    for (id, func, query, kind) in &probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            ProbeKind::AbortPanics => {
                assert!(
                    matches!(miri, ObservedOutcome::Panic { .. }),
                    "{id}: Miri must panic, got {miri:?}"
                );
            }
            ProbeKind::Ok(v) => {
                let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: IntKind::U32,
                    bits: u128::from(v),
                }));
                let miri_leg = observed_to_leg(miri);
                let body_id = compiled.body_ids_by_fn[*func];
                let mirror_leg = env
                    .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, query)
                    .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
                let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
                assert!(
                    !v.blocks_merge,
                    "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
                     mirror={mirror_leg:?} verdict={v:?}"
                );
                assert!(
                    matches!(
                        v.disposition,
                        ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag
                    ),
                    "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
                );
            }
        }
    }
}
