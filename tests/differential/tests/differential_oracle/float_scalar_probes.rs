// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for `f32` and `f64`,
//! which capture models as opaque bit patterns:
//!
//! 1. An integer's bytes read as a float through a raw pointer, copied into a
//!    float local, and read back as an integer keep every bit, including
//!    quiet and signaling NaN payloads, negative zero, and infinities.
//! 2. `core::mem::transmute` from an integer to a float of the same size and
//!    back keeps every bit, including NaN payloads.
//! 3. A float constant evaluates to the compiler's exact bit pattern.
//!
//! Every probe returns an integer, so the Lean and Miri legs compare bits.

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

const FLOAT_FNS: &str = r#"
pub fn f32_ptr_roundtrip(bits: u32) -> u32 {
    let mut x = bits;
    let p = &raw mut x as *mut f32;
    let f: f32 = unsafe { *p };
    let mut y = f;
    let q = &raw mut y as *mut u32;
    unsafe { *q }
}

pub fn f64_ptr_roundtrip(bits: u64) -> u64 {
    let mut x = bits;
    let p = &raw mut x as *mut f64;
    let f: f64 = unsafe { *p };
    let mut y = f;
    let q = &raw mut y as *mut u64;
    unsafe { *q }
}

pub fn f32_transmute_roundtrip(bits: u32) -> u32 {
    let f: f32 = unsafe { core::mem::transmute(bits) };
    let g = f;
    unsafe { core::mem::transmute(g) }
}

pub fn f64_transmute_roundtrip(bits: u64) -> u64 {
    let f: f64 = unsafe { core::mem::transmute(bits) };
    let g = f;
    unsafe { core::mem::transmute(g) }
}

pub fn f32_neg_zero_const_bits() -> u32 {
    let mut f: f32 = -0.0;
    let p = &raw mut f as *mut u32;
    unsafe { *p }
}

pub fn f64_min_subnormal_const_bits() -> u64 {
    let mut f: f64 = 5e-324;
    let p = &raw mut f as *mut u64;
    unsafe { *p }
}
"#;

#[derive(Clone, Copy)]
enum Width {
    W32,
    W64,
}

impl Width {
    fn lean(self) -> LeanIntWidth {
        match self {
            Self::W32 => LeanIntWidth::I32,
            Self::W64 => LeanIntWidth::I64,
        }
    }

    fn int_kind(self) -> IntKind {
        match self {
            Self::W32 => IntKind::U32,
            Self::W64 => IntKind::U64,
        }
    }

    fn rust(self) -> &'static str {
        match self {
            Self::W32 => "u32",
            Self::W64 => "u64",
        }
    }
}

pub(super) fn float_scalar_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-float-scalar-")
        .tempdir()
        .expect("create float differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("float_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("float_v2.rs");
    fs::write(&src_path, FLOAT_FNS).expect("write float_v2.rs");
    let selected = [
        "f32_ptr_roundtrip",
        "f64_ptr_roundtrip",
        "f32_transmute_roundtrip",
        "f64_transmute_roundtrip",
        "f32_neg_zero_const_bits",
        "f64_min_subnormal_const_bits",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "float_v2", &src_path, &selected);
    let cap_doc: serde_json::Value = serde_json::from_slice(
        &fs::read(&compiled.capture_json).expect("read capture.json"),
    )
    .expect("parse capture.json");
    fn has_float(v: &serde_json::Value, width: &str) -> bool {
        match v {
            serde_json::Value::Object(m) => {
                (m.get("kind").and_then(|k| k.as_str()) == Some("float")
                    && m.get("width").and_then(|w| w.as_str()) == Some(width))
                    || m.values().any(|x| has_float(x, width))
            }
            serde_json::Value::Array(xs) => xs.iter().any(|x| has_float(x, width)),
            _ => false,
        }
    }
    for width in ["f32", "f64"] {
        assert!(has_float(&cap_doc, width), "capture.json must carry `{width}` as a float type");
    }

    // (id, function, width, argument bits, expected returned bits)
    let probes: [(&str, &str, Width, Option<u128>, u128); 16] = [
        ("f32_one", "f32_ptr_roundtrip", Width::W32, Some(0x3f80_0000), 0x3f80_0000),
        ("f32_neg_zero", "f32_ptr_roundtrip", Width::W32, Some(0x8000_0000), 0x8000_0000),
        ("f32_neg_inf", "f32_ptr_roundtrip", Width::W32, Some(0xff80_0000), 0xff80_0000),
        ("f32_qnan_payload", "f32_ptr_roundtrip", Width::W32, Some(0x7fc0_0001), 0x7fc0_0001),
        ("f32_snan", "f32_ptr_roundtrip", Width::W32, Some(0x7f80_0001), 0x7f80_0001),
        ("f32_neg_nan_all_ones", "f32_ptr_roundtrip", Width::W32, Some(0xffff_ffff), 0xffff_ffff),
        ("f64_snan", "f64_ptr_roundtrip", Width::W64, Some(0x7ff0_0000_0000_0001), 0x7ff0_0000_0000_0001),
        (
            "f64_neg_qnan_payload",
            "f64_ptr_roundtrip",
            Width::W64,
            Some(0xfff8_0000_dead_beef),
            0xfff8_0000_dead_beef,
        ),
        ("f64_subnormal", "f64_ptr_roundtrip", Width::W64, Some(1), 1),
        ("f64_pos_inf", "f64_ptr_roundtrip", Width::W64, Some(0x7ff0_0000_0000_0000), 0x7ff0_0000_0000_0000),
        ("f32_tm_snan", "f32_transmute_roundtrip", Width::W32, Some(0x7f80_0001), 0x7f80_0001),
        ("f32_tm_neg_qnan", "f32_transmute_roundtrip", Width::W32, Some(0xffc0_1234), 0xffc0_1234),
        (
            "f64_tm_snan",
            "f64_transmute_roundtrip",
            Width::W64,
            Some(0x7ff4_0000_0000_0000),
            0x7ff4_0000_0000_0000,
        ),
        ("f64_tm_neg_zero", "f64_transmute_roundtrip", Width::W64, Some(1 << 63), 1 << 63),
        ("f32_neg_zero_const", "f32_neg_zero_const_bits", Width::W32, None, 0x8000_0000),
        ("f64_min_subnormal_const", "f64_min_subnormal_const_bits", Width::W64, None, 1),
    ];
    let query = |w: Width, arg: Option<u128>| LeanQuery {
        args: arg.map(|bits| -> LeanVal { scalar_val(w.lean(), bits) }).into_iter().collect(),
        caller_mem: vec![],
    };

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, w, arg, ret) in &probes {
        let q_lit = render_lean_query_literal(&query(*w, *arg));
        batch_lean.push_str(&format!(
            "theorem case_{id} : isScalar {} {ret} (runCase prog_{func} {q_lit}) = true := by \
             decide +kernel\n",
            width_str(w.lean()).0
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "FloatScalarMatrix.lean", &batch_lean);

    let mut miri_src = String::from(FLOAT_FNS);
    for (id, func, w, arg, _) in &probes {
        let call = match arg {
            Some(bits) => format!("{func}(core::hint::black_box({bits:#x}_{}))", w.rust()),
            None => format!("{func}()"),
        };
        miri_src.push_str(&format!("\npub fn miri_{id}() -> {} {{ {call} }}\n", w.rust()));
    }
    let miri_src_path = work_dir.join("float_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, w, _, ret)| {
            mk_miri_case(
                id,
                &miri_src_path,
                &format!("miri_{id}"),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: w.int_kind(), bits: *ret }),
            )
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for float probes");

    for (id, func, w, arg, ret) in &probes {
        let lean_leg =
            LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind: w.int_kind(), bits: *ret }));
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let body_id = compiled.body_ids_by_fn[*func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &query(*w, *arg))
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert!(
            matches!(v.disposition, ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag),
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}
