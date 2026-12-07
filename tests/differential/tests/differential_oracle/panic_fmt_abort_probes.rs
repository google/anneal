// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for literal-message
//! panics under `-Cpanic=abort`:
//!
//! 1. `assert!(c, "msg")`, `panic!("msg")`, and `unreachable!("msg")`, which
//!    call `core::panicking::panic_fmt` with `fmt::Arguments::from_str`, lower
//!    to `CoreCallOp.panicAbort`. Their non-panicking paths return the same
//!    value as live Miri, and their panicking paths terminate as `.aborted`
//!    exactly where live Miri panics.
//! 2. Panics whose message has arguments stay `TerminatorKind.unsupported`:
//!    `panic!("{}", x)` faults `.unsupported` where live Miri panics, and
//!    `panic!("{}", b)` with a user `Display` impl that is undefined behavior
//!    faults `.unsupported` where live Miri reports the UB inside the panic
//!    hook, before any abort.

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

private noncomputable def isUnsupported : Option (StepResult State TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
";

const PANIC_FMT_ABORT_V2_SRC: &str = r#"
pub struct Bad(pub u32);

impl core::fmt::Display for Bad {
    fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        unsafe { core::hint::unreachable_unchecked() }
    }
}

pub fn checked_index_lit(len: u32, i: u32) -> u32 {
    assert!(i < len, "index out of range");
    i
}

pub fn literal_panic(x: u32) -> u32 {
    if x == 0 {
        panic!("zero");
    }
    x
}

pub fn unreachable_lit(tag: u32) -> u32 {
    match tag {
        0 => 10,
        1 => 20,
        _ => unreachable!("bad tag"),
    }
}

pub fn display_panic(x: u32) -> u32 {
    if x > 100 {
        panic!("{}", x);
    }
    x
}

pub fn user_display_panic(x: u32) -> u32 {
    let b = Bad(x);
    if x == 0 {
        panic!("{}", b);
    }
    b.0
}
"#;

const PANIC_FMT_ABORT_MIRI_SRC: &str = r#"
pub struct Bad(pub u32);

impl core::fmt::Display for Bad {
    fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        unsafe { core::hint::unreachable_unchecked() }
    }
}

#[inline(never)]
fn checked_index_lit(len: u32, i: u32) -> u32 {
    assert!(i < len, "index out of range");
    i
}

#[inline(never)]
fn literal_panic(x: u32) -> u32 {
    if x == 0 {
        panic!("zero");
    }
    x
}

#[inline(never)]
fn unreachable_lit(tag: u32) -> u32 {
    match tag {
        0 => 10,
        1 => 20,
        _ => unreachable!("bad tag"),
    }
}

#[inline(never)]
fn display_panic(x: u32) -> u32 {
    if x > 100 {
        panic!("{}", x);
    }
    x
}

#[inline(never)]
fn user_display_panic(x: u32) -> u32 {
    let b = Bad(x);
    if x == 0 {
        panic!("{}", b);
    }
    b.0
}

pub fn miri_checked_index_ok() -> u32 {
    checked_index_lit(5, 3)
}

pub fn miri_checked_index_panics() -> u32 {
    checked_index_lit(5, core::hint::black_box(7))
}

pub fn miri_literal_ok() -> u32 {
    literal_panic(4)
}

pub fn miri_literal_panics() -> u32 {
    literal_panic(core::hint::black_box(0))
}

pub fn miri_unreachable_ok() -> u32 {
    unreachable_lit(1)
}

pub fn miri_unreachable_panics() -> u32 {
    unreachable_lit(core::hint::black_box(7))
}

pub fn miri_display_ok() -> u32 {
    display_panic(100)
}

pub fn miri_display_panics() -> u32 {
    display_panic(core::hint::black_box(200))
}

pub fn miri_user_display_ok() -> u32 {
    user_display_panic(6)
}

pub fn miri_user_display_ub() -> u32 {
    user_display_panic(core::hint::black_box(0))
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

#[derive(Clone, Copy)]
enum ProbeKind {
    /// Lean and Miri both return this `u32`.
    Ok(u32),
    /// Lean terminates as `.aborted`; Miri panics.
    AbortPanics,
    /// Lean stays `.unsupported`; Miri panics.
    UnsupportedPanics,
    /// Lean stays `.unsupported`; Miri reports UB in the panic hook.
    UnsupportedUb,
}

pub(super) fn panic_fmt_abort_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-panic-fmt-abort-")
        .tempdir()
        .expect("create panic_fmt abort differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("panic_fmt_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("panic_fmt_abort_v2.rs");
    fs::write(&src_path, PANIC_FMT_ABORT_V2_SRC).expect("write panic_fmt_abort_v2.rs");

    let selected = [
        "checked_index_lit",
        "literal_panic",
        "unreachable_lit",
        "display_panic",
        "user_display_panic",
    ];
    let compiled =
        env.capture_and_compile_v2(&cap_dir, "panic_fmt_abort_v2", &src_path, &selected);

    // Structural capture assertions on `capture.json`: every literal-message
    // body lowers its panic to `panic_abort` with no `unsupported` terminator,
    // and both bodies whose panic message has an argument keep `unsupported`
    // with no `panic_abort`.
    let cap_doc: Value = serde_json::from_slice(
        &fs::read(&compiled.capture_json).expect("read capture.json"),
    )
    .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    let count_terms = |name: &str, pred: &dyn Fn(&Value) -> bool| {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing body {name}"));
        body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| pred(&blk["terminator"]))
            .count()
    };
    let is_abort = |t: &Value| t["kind"] == "core_call" && t["op"]["kind"] == "panic_abort";
    let is_unsupported = |t: &Value| t["kind"] == "unsupported";
    for name in ["checked_index_lit", "literal_panic", "unreachable_lit"] {
        assert!(count_terms(name, &is_abort) >= 1, "{name} must lower to panic_abort");
        assert_eq!(count_terms(name, &is_unsupported), 0, "{name} must not keep unsupported");
    }
    for name in ["display_panic", "user_display_panic"] {
        assert_eq!(count_terms(name, &is_abort), 0, "{name} must not lower to panic_abort");
        assert!(count_terms(name, &is_unsupported) >= 1, "{name} must keep unsupported");
    }

    let q2 = |a: u32, b: u32| LeanQuery { args: vec![s_u32(a), s_u32(b)], caller_mem: vec![] };
    let q1 = |x: u32| LeanQuery { args: vec![s_u32(x)], caller_mem: vec![] };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 10] = [
        ("checked_index_ok", "checked_index_lit", q2(5, 3), ProbeKind::Ok(3)),
        ("checked_index_panics", "checked_index_lit", q2(5, 7), ProbeKind::AbortPanics),
        ("literal_ok", "literal_panic", q1(4), ProbeKind::Ok(4)),
        ("literal_panics", "literal_panic", q1(0), ProbeKind::AbortPanics),
        ("unreachable_ok", "unreachable_lit", q1(1), ProbeKind::Ok(20)),
        ("unreachable_panics", "unreachable_lit", q1(7), ProbeKind::AbortPanics),
        ("display_ok", "display_panic", q1(100), ProbeKind::Ok(100)),
        ("display_panics", "display_panic", q1(200), ProbeKind::UnsupportedPanics),
        ("user_display_ok", "user_display_panic", q1(6), ProbeKind::Ok(6)),
        ("user_display_ub", "user_display_panic", q1(0), ProbeKind::UnsupportedUb),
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
            ProbeKind::UnsupportedPanics | ProbeKind::UnsupportedUb => {
                format!("isUnsupported (runCase prog_{func} {q_lit})")
            }
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "PanicFmtAbortMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("panic_fmt_abort_miri.rs");
    fs::write(&miri_src_path, PANIC_FMT_ABORT_MIRI_SRC).expect("write Miri source");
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
                ProbeKind::AbortPanics | ProbeKind::UnsupportedPanics => {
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
                ProbeKind::UnsupportedUb => {
                    mk_miri_case(id, &miri_src_path, &miri_fn, Expectation::Ub, None)
                }
            }
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for panic_fmt abort probes");

    for (id, func, query, kind) in &probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            ProbeKind::AbortPanics | ProbeKind::UnsupportedPanics => {
                // A panic under `-Cpanic=unwind` (Miri's harness) is an abort
                // under `-Cpanic=abort`; the Lean theorems above pin
                // `.aborted` for literal messages and `.unsupported` for
                // messages with arguments.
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
            ProbeKind::UnsupportedUb => {
                let miri_leg = observed_to_leg(miri);
                assert!(
                    matches!(miri_leg, LegOutcome::Ub(_)),
                    "{id}: Miri must report UB in the user Display impl, got {miri:?}"
                );
                let lean_leg = LegOutcome::Unsupported("lean_kernel_unsupported".into());
                let v = classify_three_way(
                    &miri_leg,
                    &lean_leg,
                    &LegOutcome::Unsupported("refusal".into()),
                    false,
                    false,
                );
                assert!(!v.blocks_merge, "{id}: verdict={v:?}");
            }
        }
    }
}
