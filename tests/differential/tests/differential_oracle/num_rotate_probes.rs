// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for primitive integer
//! `core::num::<impl {uN,iN}>::{rotate_left, rotate_right}`
//! (`CoreCallOp::NumRotateLeft`, `CoreCallOp::NumRotateRight`), unblocking
//! `zerocopy::util::macro_util::hash_name`:
//!
//! 1. Unsigned (`u8`, `u32`, `u128`, `usize`) and signed (`i16`, `i64`,
//!    `isize`) bit rotations across live Miri and Lean `decide +kernel`.
//! 2. Edge shift counts: `0`, `bit_width`, `> bit_width`, and `u32::MAX`.
//! 3. Negative signed values (`i16`, `i64`, `isize`) verifying two's-complement
//!    logical bit rotation without arithmetic sign-extension drift.
//! 4. `u128::rotate_left(5)` matching the FxHasher mixing step in
//!    `zerocopy::util::macro_util::hash_name`, plus direct kernel-checked
//!    `execCoreContractOpOutcome` theorems covering fail-closed type
//!    mismatches.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanScalarVal, LeanVal, LegOutcome, ThreeWayDisposition,
        classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

/// Definitions shared by the captured Profile v2 crate and the live Miri crate.
const NUM_ROTATE_DEFS: &str = r#"
pub fn rotl_u8(x: u8, s: u32) -> u8 {
    x.rotate_left(s)
}

pub fn rotr_u8(x: u8, s: u32) -> u8 {
    x.rotate_right(s)
}

pub fn rotl_u32(x: u32, s: u32) -> u32 {
    x.rotate_left(s)
}

pub fn rotr_u32(x: u32, s: u32) -> u32 {
    x.rotate_right(s)
}

pub fn rotl_i16(x: i16, s: u32) -> i16 {
    x.rotate_left(s)
}

pub fn rotr_i16(x: i16, s: u32) -> i16 {
    x.rotate_right(s)
}

pub fn rotl_i64(x: i64, s: u32) -> i64 {
    x.rotate_left(s)
}

pub fn rotr_i64(x: i64, s: u32) -> i64 {
    x.rotate_right(s)
}

pub fn rotl_usize(x: usize, s: u32) -> usize {
    x.rotate_left(s)
}

pub fn rotr_usize(x: usize, s: u32) -> usize {
    x.rotate_right(s)
}

pub fn rotl_isize(x: isize, s: u32) -> isize {
    x.rotate_left(s)
}

pub fn rotr_isize(x: isize, s: u32) -> isize {
    x.rotate_right(s)
}

pub fn hash_mix_u128(hash: u128, byte: u8) -> u128 {
    const K: u128 = 0x517cc1b727220a95517cc1b727220a95;
    (hash.rotate_left(5) ^ (byte as u128)).wrapping_mul(K)
}
"#;

const NUM_ROTATE_MIRI_WRAPPERS: &str = r#"
pub fn miri_u8_rotl_0() -> u8 {
    rotl_u8(core::hint::black_box(0x81), core::hint::black_box(0))
}

pub fn miri_u8_rotl_width() -> u8 {
    rotl_u8(core::hint::black_box(0x81), core::hint::black_box(8))
}

pub fn miri_u8_rotl_gt_width() -> u8 {
    rotl_u8(core::hint::black_box(0x81), core::hint::black_box(9))
}

pub fn miri_u8_rotr_max() -> u8 {
    rotr_u8(core::hint::black_box(0x81), core::hint::black_box(u32::MAX))
}

pub fn miri_u32_rotl_max() -> u32 {
    rotl_u32(core::hint::black_box(0x1234_5678), core::hint::black_box(u32::MAX))
}

pub fn miri_u32_rotr_gt_width() -> u32 {
    rotr_u32(core::hint::black_box(0x1234_5678), core::hint::black_box(36))
}

pub fn miri_i16_neg_rotl_1() -> i16 {
    rotl_i16(core::hint::black_box(-32767), core::hint::black_box(1))
}

pub fn miri_i16_neg_rotr_1() -> i16 {
    rotr_i16(core::hint::black_box(-32767), core::hint::black_box(1))
}

pub fn miri_i16_neg_rotr_width() -> i16 {
    rotr_i16(core::hint::black_box(-12345), core::hint::black_box(16))
}

pub fn miri_i64_neg_rotl_gt_width() -> i64 {
    rotl_i64(core::hint::black_box(-0x1234_5678_9abc_def1), core::hint::black_box(68))
}

pub fn miri_i64_neg_rotr_max() -> i64 {
    rotr_i64(core::hint::black_box(-2), core::hint::black_box(u32::MAX))
}

pub fn miri_usize_rotl_gt_width() -> usize {
    rotl_usize(core::hint::black_box(0x8000_0000_0000_0005), core::hint::black_box(65))
}

pub fn miri_usize_rotr_0() -> usize {
    rotr_usize(core::hint::black_box(0xdead_beef_cafe_babe), core::hint::black_box(0))
}

pub fn miri_isize_neg_rotl_max() -> isize {
    rotl_isize(core::hint::black_box(-17), core::hint::black_box(u32::MAX))
}

pub fn miri_isize_neg_rotr_gt_width() -> isize {
    rotr_isize(core::hint::black_box(isize::MIN + 1), core::hint::black_box(65))
}

pub fn miri_u128_hash_mix() -> u128 {
    hash_mix_u128(
        core::hint::black_box(0xf000_0000_0000_0000_1234_5678_9abc_def0),
        core::hint::black_box(b'z'),
    )
}
"#;

fn signed_scalar(width: LeanIntWidth, bits: u128) -> LeanVal {
    LeanVal::Scalar(LeanScalarVal { width, signed: true, bits })
}

struct RotateProbe {
    id: &'static str,
    func: &'static str,
    query: LeanQuery,
    ret_width: LeanIntWidth,
    ret_signed: bool,
    ret_kind: IntKind,
    expected_bits: u128,
}

pub(super) fn num_rotate_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-num-rotate-")
        .tempdir()
        .expect("create num_rotate differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("num_rotate_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("num_rotate_v2.rs");
    fs::write(&src_path, NUM_ROTATE_DEFS).expect("write num_rotate_v2.rs");
    let selected = [
        "rotl_u8",
        "rotr_u8",
        "rotl_u32",
        "rotr_u32",
        "rotl_i16",
        "rotr_i16",
        "rotl_i64",
        "rotr_i64",
        "rotl_usize",
        "rotr_usize",
        "rotl_isize",
        "rotr_isize",
        "hash_mix_u128",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "num_rotate_v2", &src_path, &selected);

    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for (name, expected_op) in [
        ("rotl_u8", "num_rotate_left"),
        ("rotr_u8", "num_rotate_right"),
        ("rotl_u32", "num_rotate_left"),
        ("rotr_u32", "num_rotate_right"),
        ("rotl_i16", "num_rotate_left"),
        ("rotr_i16", "num_rotate_right"),
        ("rotl_i64", "num_rotate_left"),
        ("rotr_i64", "num_rotate_right"),
        ("rotl_usize", "num_rotate_left"),
        ("rotr_usize", "num_rotate_right"),
        ("rotl_isize", "num_rotate_left"),
        ("rotr_isize", "num_rotate_right"),
        ("hash_mix_u128", "num_rotate_left"),
    ] {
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
                    && blk["terminator"]["op"]["kind"] == expected_op
            })
            .count();
        assert_eq!(calls, 1, "{name} must call {expected_op} once");
    }

    let q_u = |w: LeanIntWidth, x: u128, s: u32| LeanQuery {
        args: vec![scalar_val(w, x), scalar_val(LeanIntWidth::I32, u128::from(s))],
        caller_mem: vec![],
    };
    let q_s = |w: LeanIntWidth, x: u128, s: u32| LeanQuery {
        args: vec![signed_scalar(w, x), scalar_val(LeanIntWidth::I32, u128::from(s))],
        caller_mem: vec![],
    };

    const K: u128 = 0x517cc1b727220a95517cc1b727220a95;
    let hash_in: u128 = 0xf000_0000_0000_0000_1234_5678_9abc_def0;
    let hash_out: u128 = (hash_in.rotate_left(5) ^ u128::from(b'z')).wrapping_mul(K);

    let probes = [
        RotateProbe {
            id: "u8_rotl_0",
            func: "rotl_u8",
            query: q_u(LeanIntWidth::I8, 0x81, 0),
            ret_width: LeanIntWidth::I8,
            ret_signed: false,
            ret_kind: IntKind::U8,
            expected_bits: u128::from(0x81u8.rotate_left(0)),
        },
        RotateProbe {
            id: "u8_rotl_width",
            func: "rotl_u8",
            query: q_u(LeanIntWidth::I8, 0x81, 8),
            ret_width: LeanIntWidth::I8,
            ret_signed: false,
            ret_kind: IntKind::U8,
            expected_bits: u128::from(0x81u8.rotate_left(8)),
        },
        RotateProbe {
            id: "u8_rotl_gt_width",
            func: "rotl_u8",
            query: q_u(LeanIntWidth::I8, 0x81, 9),
            ret_width: LeanIntWidth::I8,
            ret_signed: false,
            ret_kind: IntKind::U8,
            expected_bits: u128::from(0x81u8.rotate_left(9)),
        },
        RotateProbe {
            id: "u8_rotr_max",
            func: "rotr_u8",
            query: q_u(LeanIntWidth::I8, 0x81, u32::MAX),
            ret_width: LeanIntWidth::I8,
            ret_signed: false,
            ret_kind: IntKind::U8,
            expected_bits: u128::from(0x81u8.rotate_right(u32::MAX)),
        },
        RotateProbe {
            id: "u32_rotl_max",
            func: "rotl_u32",
            query: q_u(LeanIntWidth::I32, 0x1234_5678, u32::MAX),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(0x1234_5678u32.rotate_left(u32::MAX)),
        },
        RotateProbe {
            id: "u32_rotr_gt_width",
            func: "rotr_u32",
            query: q_u(LeanIntWidth::I32, 0x1234_5678, 36),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(0x1234_5678u32.rotate_right(36)),
        },
        RotateProbe {
            id: "i16_neg_rotl_1",
            func: "rotl_i16",
            query: q_s(LeanIntWidth::I16, u128::from((-32767i16) as u16), 1),
            ret_width: LeanIntWidth::I16,
            ret_signed: true,
            ret_kind: IntKind::I16,
            expected_bits: u128::from((-32767i16).rotate_left(1) as u16),
        },
        RotateProbe {
            id: "i16_neg_rotr_1",
            func: "rotr_i16",
            query: q_s(LeanIntWidth::I16, u128::from((-32767i16) as u16), 1),
            ret_width: LeanIntWidth::I16,
            ret_signed: true,
            ret_kind: IntKind::I16,
            expected_bits: u128::from((-32767i16).rotate_right(1) as u16),
        },
        RotateProbe {
            id: "i16_neg_rotr_width",
            func: "rotr_i16",
            query: q_s(LeanIntWidth::I16, u128::from((-12345i16) as u16), 16),
            ret_width: LeanIntWidth::I16,
            ret_signed: true,
            ret_kind: IntKind::I16,
            expected_bits: u128::from((-12345i16).rotate_right(16) as u16),
        },
        RotateProbe {
            id: "i64_neg_rotl_gt_width",
            func: "rotl_i64",
            query: q_s(LeanIntWidth::I64, u128::from((-0x1234_5678_9abc_def1i64) as u64), 68),
            ret_width: LeanIntWidth::I64,
            ret_signed: true,
            ret_kind: IntKind::I64,
            expected_bits: u128::from((-0x1234_5678_9abc_def1i64).rotate_left(68) as u64),
        },
        RotateProbe {
            id: "i64_neg_rotr_max",
            func: "rotr_i64",
            query: q_s(LeanIntWidth::I64, u128::from((-2i64) as u64), u32::MAX),
            ret_width: LeanIntWidth::I64,
            ret_signed: true,
            ret_kind: IntKind::I64,
            expected_bits: u128::from((-2i64).rotate_right(u32::MAX) as u64),
        },
        RotateProbe {
            id: "usize_rotl_gt_width",
            func: "rotl_usize",
            query: q_u(LeanIntWidth::Isize, 0x8000_0000_0000_0005, 65),
            ret_width: LeanIntWidth::Isize,
            ret_signed: false,
            ret_kind: IntKind::Usize,
            expected_bits: (0x8000_0000_0000_0005usize.rotate_left(65)) as u128,
        },
        RotateProbe {
            id: "usize_rotr_0",
            func: "rotr_usize",
            query: q_u(LeanIntWidth::Isize, 0xdead_beef_cafe_babe, 0),
            ret_width: LeanIntWidth::Isize,
            ret_signed: false,
            ret_kind: IntKind::Usize,
            expected_bits: (0xdead_beef_cafe_babeusize.rotate_right(0)) as u128,
        },
        RotateProbe {
            id: "isize_neg_rotl_max",
            func: "rotl_isize",
            query: q_s(LeanIntWidth::Isize, ((-17isize) as usize) as u128, u32::MAX),
            ret_width: LeanIntWidth::Isize,
            ret_signed: true,
            ret_kind: IntKind::Isize,
            expected_bits: ((-17isize).rotate_left(u32::MAX) as usize) as u128,
        },
        RotateProbe {
            id: "isize_neg_rotr_gt_width",
            func: "rotr_isize",
            query: q_s(LeanIntWidth::Isize, ((isize::MIN + 1) as usize) as u128, 65),
            ret_width: LeanIntWidth::Isize,
            ret_signed: true,
            ret_kind: IntKind::Isize,
            expected_bits: ((isize::MIN + 1).rotate_right(65) as usize) as u128,
        },
        RotateProbe {
            id: "u128_hash_mix",
            func: "hash_mix_u128",
            query: LeanQuery {
                args: vec![
                    scalar_val(LeanIntWidth::I128, hash_in),
                    scalar_val(LeanIntWidth::I8, u128::from(b'z')),
                ],
                caller_mem: vec![],
            },
            ret_width: LeanIntWidth::I128,
            ret_signed: false,
            ret_kind: IntKind::U128,
            expected_bits: hash_out,
        },
    ];

    let mut batch_lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         private noncomputable def isScalarWithSign (w : IntWidth) (signed : Bool) (bits : Nat) :\n\
         \x20   Option (StepResult State TerminalOut) → Bool\n\
         \x20 | some (.done (.returned out)) =>\n\
         \x20   match out.ret with\n\
         \x20   | .scalar sv =>\n\
         \x20     IntWidth.beq sv.width w && (sv.signed == signed) && (sv.bits == BitVec.ofNat 128 bits)\n\
         \x20   | _ => false\n\
         \x20 | _ => false\n\n"
    );
    for probe in &probes {
        let q_lit = render_lean_query_literal(&probe.query);
        let signed_lit = if probe.ret_signed { "true" } else { "false" };
        batch_lean.push_str(&format!(
            "theorem case_{id} : isScalarWithSign {w} {signed_lit} {bits} \
             (runCase prog_{func} {q_lit}) = true := by decide +kernel\n",
            id = probe.id,
            w = width_str(probe.ret_width).0,
            bits = probe.expected_bits,
            func = probe.func,
        ));
    }
    batch_lean.push_str(
        r#"
private theorem direct_num_rotate_left_wrong_dst_unsupported :
    (match execCoreContractOpOutcome MemoryState.empty (.numRotateLeft .i8 false)
        [(.int .i8 false, .scalar ⟨.i8, false, BitVec.ofNat 128 1⟩),
         (.int .i32 false, .scalar ⟨.i32, false, BitVec.ofNat 128 1⟩)]
        (.int .i32 false) with
     | .fault .unsupported => true
     | _ => false) = true := by decide +kernel

private theorem direct_num_rotate_right_wrong_shift_unsupported :
    (match execCoreContractOpOutcome MemoryState.empty (.numRotateRight .i16 true)
        [(.int .i16 true, .scalar ⟨.i16, true, BitVec.ofNat 128 0x8001⟩),
         (.int .i32 true, .scalar ⟨.i32, true, BitVec.ofNat 128 1⟩)]
        (.int .i16 true) with
     | .fault .unsupported => true
     | _ => false) = true := by decide +kernel
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "NumRotateMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("num_rotate_miri.rs");
    fs::write(&miri_src_path, format!("{NUM_ROTATE_DEFS}\n{NUM_ROTATE_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|probe| {
            let miri_fn = format!("miri_{}", probe.id);
            mk_miri_case(
                probe.id,
                &miri_src_path,
                &miri_fn,
                Expectation::Pass,
                Some(MirValue::Int { int_kind: probe.ret_kind, bits: probe.expected_bits }),
            )
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for num_rotate probes");

    for probe in &probes {
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: probe.ret_kind,
            bits: probe.expected_bits,
        }));
        let miri_leg = observed_to_leg(&miri_outcomes[probe.id]);
        // `tools/anneal-mir-eval` does not model `num_rotate_{left,right}`, so
        // the optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_num_rotate_op_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}",
            probe.id
        );
        assert_eq!(
            v.disposition,
            ThreeWayDisposition::MirrorLag,
            "{}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
            probe.id
        );
    }
}
