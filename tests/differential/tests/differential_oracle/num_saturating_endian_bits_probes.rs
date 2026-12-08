// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for primitive integer
//! saturating arithmetic and endian/bit operations:
//!
//! 1. `saturating_{add, sub, mul}` clamping to `[min, max]` across unsigned
//!    and signed widths (`u8`, `u128`, `usize`, `i8`, `i64`, `i128`, `isize`),
//!    including `iN::MIN * -1`, `i128::MIN * i128::MIN`, and `u128::MAX * 2`.
//! 2. `swap_bytes`, `reverse_bits`, and `count_zeros` (`-> u32`) across signed
//!    and unsigned integer widths including 1-byte and 128-bit values.
//! 3. `to_le`, `from_le`, `to_be`, and `from_be` matching Anneal's
//!    little-endian target profile and live Miri.
//! 4. Direct kernel-checked `execCoreContractOpOutcome` fail-closed type
//!    mismatch theorems and Tree Borrows `isPureValueCoreCallOpTb` checks.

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
const NUM_SAT_ENDIAN_BITS_DEFS: &str = r#"
pub fn sat_add_u8(a: u8, b: u8) -> u8 {
    a.saturating_add(b)
}

pub fn sat_sub_u8(a: u8, b: u8) -> u8 {
    a.saturating_sub(b)
}

pub fn sat_mul_u8(a: u8, b: u8) -> u8 {
    a.saturating_mul(b)
}

pub fn sat_sub_i8(a: i8, b: i8) -> i8 {
    a.saturating_sub(b)
}

pub fn sat_mul_i8(a: i8, b: i8) -> i8 {
    a.saturating_mul(b)
}

pub fn sat_mul_i64(a: i64, b: i64) -> i64 {
    a.saturating_mul(b)
}

pub fn sat_sub_u128(a: u128, b: u128) -> u128 {
    a.saturating_sub(b)
}

pub fn sat_mul_u128(a: u128, b: u128) -> u128 {
    a.saturating_mul(b)
}

pub fn sat_mul_i128(a: i128, b: i128) -> i128 {
    a.saturating_mul(b)
}

pub fn sat_mul_isize(a: isize, b: isize) -> isize {
    a.saturating_mul(b)
}

pub fn swap_u8(x: u8) -> u8 {
    x.swap_bytes()
}

pub fn swap_u16(x: u16) -> u16 {
    x.swap_bytes()
}

pub fn swap_i16(x: i16) -> i16 {
    x.swap_bytes()
}

pub fn swap_u32(x: u32) -> u32 {
    x.swap_bytes()
}

pub fn swap_i64(x: i64) -> i64 {
    x.swap_bytes()
}

pub fn swap_u128(x: u128) -> u128 {
    x.swap_bytes()
}

pub fn rev_u8(x: u8) -> u8 {
    x.reverse_bits()
}

pub fn rev_i8(x: i8) -> i8 {
    x.reverse_bits()
}

pub fn rev_u32(x: u32) -> u32 {
    x.reverse_bits()
}

pub fn rev_u128(x: u128) -> u128 {
    x.reverse_bits()
}

pub fn cz_u8(x: u8) -> u32 {
    x.count_zeros()
}

pub fn cz_i16(x: i16) -> u32 {
    x.count_zeros()
}

pub fn cz_u128(x: u128) -> u32 {
    x.count_zeros()
}

pub fn cz_isize(x: isize) -> u32 {
    x.count_zeros()
}

pub fn to_le_u16(x: u16) -> u16 {
    x.to_le()
}

pub fn from_le_i16(x: i16) -> i16 {
    i16::from_le(x)
}

pub fn to_be_u32(x: u32) -> u32 {
    x.to_be()
}

pub fn from_be_u32(x: u32) -> u32 {
    u32::from_be(x)
}

pub fn to_be_i64(x: i64) -> i64 {
    x.to_be()
}

pub fn from_be_i64(x: i64) -> i64 {
    i64::from_be(x)
}

pub fn to_be_usize(x: usize) -> usize {
    x.to_be()
}
"#;

const NUM_SAT_ENDIAN_BITS_MIRI_WRAPPERS: &str = r#"
pub fn miri_u8_sat_add_ovf() -> u8 {
    sat_add_u8(core::hint::black_box(u8::MAX), core::hint::black_box(1))
}

pub fn miri_u8_sat_sub_underflow() -> u8 {
    sat_sub_u8(core::hint::black_box(0), core::hint::black_box(1))
}

pub fn miri_u8_sat_mul_ovf() -> u8 {
    sat_mul_u8(core::hint::black_box(200), core::hint::black_box(2))
}

pub fn miri_i8_sat_sub_underflow() -> i8 {
    sat_sub_i8(core::hint::black_box(i8::MIN), core::hint::black_box(1))
}

pub fn miri_i8_sat_sub_ovf() -> i8 {
    sat_sub_i8(core::hint::black_box(i8::MAX), core::hint::black_box(-1))
}

pub fn miri_i8_sat_mul_min_neg1() -> i8 {
    sat_mul_i8(core::hint::black_box(i8::MIN), core::hint::black_box(-1))
}

pub fn miri_i64_sat_mul_min_neg1() -> i64 {
    sat_mul_i64(core::hint::black_box(i64::MIN), core::hint::black_box(-1))
}

pub fn miri_u128_sat_sub_underflow() -> u128 {
    sat_sub_u128(core::hint::black_box(0), core::hint::black_box(u128::MAX))
}

pub fn miri_u128_sat_mul_ovf() -> u128 {
    sat_mul_u128(core::hint::black_box(u128::MAX), core::hint::black_box(2))
}

pub fn miri_i128_sat_mul_min_neg1() -> i128 {
    sat_mul_i128(core::hint::black_box(i128::MIN), core::hint::black_box(-1))
}

pub fn miri_i128_sat_mul_min_min() -> i128 {
    sat_mul_i128(core::hint::black_box(i128::MIN), core::hint::black_box(i128::MIN))
}

pub fn miri_i128_sat_mul_min_pos2() -> i128 {
    sat_mul_i128(core::hint::black_box(i128::MIN), core::hint::black_box(2))
}

pub fn miri_isize_sat_mul_min_neg1() -> isize {
    sat_mul_isize(core::hint::black_box(isize::MIN), core::hint::black_box(-1))
}

pub fn miri_u8_swap() -> u8 {
    swap_u8(core::hint::black_box(0xab))
}

pub fn miri_u16_swap() -> u16 {
    swap_u16(core::hint::black_box(0x1234))
}

pub fn miri_i16_swap_neg() -> i16 {
    swap_i16(core::hint::black_box(-2))
}

pub fn miri_u32_swap() -> u32 {
    swap_u32(core::hint::black_box(0x1234_5678))
}

pub fn miri_i64_swap_neg() -> i64 {
    swap_i64(core::hint::black_box(i64::MIN + 1))
}

pub fn miri_u128_swap() -> u128 {
    swap_u128(core::hint::black_box(0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10))
}

pub fn miri_u8_rev() -> u8 {
    rev_u8(core::hint::black_box(0xb1))
}

pub fn miri_i8_rev_one() -> i8 {
    rev_i8(core::hint::black_box(1))
}

pub fn miri_i8_rev_min() -> i8 {
    rev_i8(core::hint::black_box(i8::MIN))
}

pub fn miri_u32_rev() -> u32 {
    rev_u32(core::hint::black_box(0x1234_5678))
}

pub fn miri_u128_rev_one() -> u128 {
    rev_u128(core::hint::black_box(1))
}

pub fn miri_u8_cz_zero() -> u32 {
    cz_u8(core::hint::black_box(0))
}

pub fn miri_u8_cz_all_ones() -> u32 {
    cz_u8(core::hint::black_box(0xff))
}

pub fn miri_i16_cz_neg_one() -> u32 {
    cz_i16(core::hint::black_box(-1))
}

pub fn miri_i16_cz_min() -> u32 {
    cz_i16(core::hint::black_box(i16::MIN))
}

pub fn miri_u128_cz_mixed() -> u32 {
    cz_u128(core::hint::black_box(0x0f0f_0000_0000_0000_0000_0000_0000_00f0))
}

pub fn miri_isize_cz_min() -> u32 {
    cz_isize(core::hint::black_box(isize::MIN))
}

pub fn miri_u16_to_le() -> u16 {
    to_le_u16(core::hint::black_box(0x1234))
}

pub fn miri_i16_from_le_neg() -> i16 {
    from_le_i16(core::hint::black_box(-2))
}

pub fn miri_u32_to_be() -> u32 {
    to_be_u32(core::hint::black_box(0x1234_5678))
}

pub fn miri_u32_from_be() -> u32 {
    from_be_u32(core::hint::black_box(0x7856_3412))
}

pub fn miri_i64_to_be_neg() -> i64 {
    to_be_i64(core::hint::black_box(i64::MIN + 0x12))
}

pub fn miri_i64_from_be_neg() -> i64 {
    from_be_i64(core::hint::black_box((i64::MIN + 0x12).to_be()))
}

pub fn miri_usize_to_be() -> usize {
    to_be_usize(core::hint::black_box(0x0102_0304_0506_0708))
}
"#;

fn signed_scalar(width: LeanIntWidth, bits: u128) -> LeanVal {
    LeanVal::Scalar(LeanScalarVal { width, signed: true, bits })
}

struct NumProbe {
    id: &'static str,
    func: &'static str,
    query: LeanQuery,
    ret_width: LeanIntWidth,
    ret_signed: bool,
    ret_kind: IntKind,
    expected_bits: u128,
}

#[test]
fn num_saturating_endian_bits_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-num-sat-endian-bits-")
        .tempdir()
        .expect("create num_saturating_endian_bits differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("num_sat_endian_bits_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("num_sat_endian_bits_v2.rs");
    fs::write(&src_path, NUM_SAT_ENDIAN_BITS_DEFS).expect("write num_sat_endian_bits_v2.rs");
    let expected_ops = [
        ("sat_add_u8", "num_saturating_add"),
        ("sat_sub_u8", "num_saturating_sub"),
        ("sat_mul_u8", "num_saturating_mul"),
        ("sat_sub_i8", "num_saturating_sub"),
        ("sat_mul_i8", "num_saturating_mul"),
        ("sat_mul_i64", "num_saturating_mul"),
        ("sat_sub_u128", "num_saturating_sub"),
        ("sat_mul_u128", "num_saturating_mul"),
        ("sat_mul_i128", "num_saturating_mul"),
        ("sat_mul_isize", "num_saturating_mul"),
        ("swap_u8", "num_swap_bytes"),
        ("swap_u16", "num_swap_bytes"),
        ("swap_i16", "num_swap_bytes"),
        ("swap_u32", "num_swap_bytes"),
        ("swap_i64", "num_swap_bytes"),
        ("swap_u128", "num_swap_bytes"),
        ("rev_u8", "num_reverse_bits"),
        ("rev_i8", "num_reverse_bits"),
        ("rev_u32", "num_reverse_bits"),
        ("rev_u128", "num_reverse_bits"),
        ("cz_u8", "num_count_zeros"),
        ("cz_i16", "num_count_zeros"),
        ("cz_u128", "num_count_zeros"),
        ("cz_isize", "num_count_zeros"),
        ("to_le_u16", "num_to_le"),
        ("from_le_i16", "num_from_le"),
        ("to_be_u32", "num_to_be"),
        ("from_be_u32", "num_from_be"),
        ("to_be_i64", "num_to_be"),
        ("from_be_i64", "num_from_be"),
        ("to_be_usize", "num_to_be"),
    ];
    let selected: Vec<&str> = expected_ops.iter().map(|(name, _)| *name).collect();
    let compiled =
        env.capture_and_compile_v2(&cap_dir, "num_sat_endian_bits_v2", &src_path, &selected);

    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for (name, expected_op) in expected_ops {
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

    let q_u1 =
        |w: LeanIntWidth, x: u128| LeanQuery { args: vec![scalar_val(w, x)], caller_mem: vec![] };
    let q_s1 = |w: LeanIntWidth, x: u128| LeanQuery {
        args: vec![signed_scalar(w, x)],
        caller_mem: vec![],
    };
    let q_u2 = |w: LeanIntWidth, a: u128, b: u128| LeanQuery {
        args: vec![scalar_val(w, a), scalar_val(w, b)],
        caller_mem: vec![],
    };
    let q_s2 = |w: LeanIntWidth, a: u128, b: u128| LeanQuery {
        args: vec![signed_scalar(w, a), signed_scalar(w, b)],
        caller_mem: vec![],
    };

    let i64_edge: i64 = i64::MIN + 0x12;
    let probes = [
        NumProbe {
            id: "u8_sat_add_ovf",
            func: "sat_add_u8",
            query: q_u2(LeanIntWidth::I8, u128::from(u8::MAX), 1),
            ret_width: LeanIntWidth::I8,
            ret_signed: false,
            ret_kind: IntKind::U8,
            expected_bits: u128::from(u8::MAX.saturating_add(1)),
        },
        NumProbe {
            id: "u8_sat_sub_underflow",
            func: "sat_sub_u8",
            query: q_u2(LeanIntWidth::I8, 0, 1),
            ret_width: LeanIntWidth::I8,
            ret_signed: false,
            ret_kind: IntKind::U8,
            expected_bits: u128::from(0u8.saturating_sub(1)),
        },
        NumProbe {
            id: "u8_sat_mul_ovf",
            func: "sat_mul_u8",
            query: q_u2(LeanIntWidth::I8, 200, 2),
            ret_width: LeanIntWidth::I8,
            ret_signed: false,
            ret_kind: IntKind::U8,
            expected_bits: u128::from(200u8.saturating_mul(2)),
        },
        NumProbe {
            id: "i8_sat_sub_underflow",
            func: "sat_sub_i8",
            query: q_s2(LeanIntWidth::I8, u128::from(i8::MIN as u8), 1),
            ret_width: LeanIntWidth::I8,
            ret_signed: true,
            ret_kind: IntKind::I8,
            expected_bits: u128::from(i8::MIN.saturating_sub(1) as u8),
        },
        NumProbe {
            id: "i8_sat_sub_ovf",
            func: "sat_sub_i8",
            query: q_s2(LeanIntWidth::I8, u128::from(i8::MAX as u8), u128::from((-1i8) as u8)),
            ret_width: LeanIntWidth::I8,
            ret_signed: true,
            ret_kind: IntKind::I8,
            expected_bits: u128::from(i8::MAX.saturating_sub(-1) as u8),
        },
        NumProbe {
            id: "i8_sat_mul_min_neg1",
            func: "sat_mul_i8",
            query: q_s2(LeanIntWidth::I8, u128::from(i8::MIN as u8), u128::from((-1i8) as u8)),
            ret_width: LeanIntWidth::I8,
            ret_signed: true,
            ret_kind: IntKind::I8,
            expected_bits: u128::from(i8::MIN.saturating_mul(-1) as u8),
        },
        NumProbe {
            id: "i64_sat_mul_min_neg1",
            func: "sat_mul_i64",
            query: q_s2(LeanIntWidth::I64, u128::from(i64::MIN as u64), u128::from((-1i64) as u64)),
            ret_width: LeanIntWidth::I64,
            ret_signed: true,
            ret_kind: IntKind::I64,
            expected_bits: u128::from(i64::MIN.saturating_mul(-1) as u64),
        },
        NumProbe {
            id: "u128_sat_sub_underflow",
            func: "sat_sub_u128",
            query: q_u2(LeanIntWidth::I128, 0, u128::MAX),
            ret_width: LeanIntWidth::I128,
            ret_signed: false,
            ret_kind: IntKind::U128,
            expected_bits: 0u128.saturating_sub(u128::MAX),
        },
        NumProbe {
            id: "u128_sat_mul_ovf",
            func: "sat_mul_u128",
            query: q_u2(LeanIntWidth::I128, u128::MAX, 2),
            ret_width: LeanIntWidth::I128,
            ret_signed: false,
            ret_kind: IntKind::U128,
            expected_bits: u128::MAX.saturating_mul(2),
        },
        NumProbe {
            id: "i128_sat_mul_min_neg1",
            func: "sat_mul_i128",
            query: q_s2(LeanIntWidth::I128, i128::MIN as u128, (-1i128) as u128),
            ret_width: LeanIntWidth::I128,
            ret_signed: true,
            ret_kind: IntKind::I128,
            expected_bits: i128::MIN.saturating_mul(-1) as u128,
        },
        NumProbe {
            id: "i128_sat_mul_min_min",
            func: "sat_mul_i128",
            query: q_s2(LeanIntWidth::I128, i128::MIN as u128, i128::MIN as u128),
            ret_width: LeanIntWidth::I128,
            ret_signed: true,
            ret_kind: IntKind::I128,
            expected_bits: i128::MIN.saturating_mul(i128::MIN) as u128,
        },
        NumProbe {
            id: "i128_sat_mul_min_pos2",
            func: "sat_mul_i128",
            query: q_s2(LeanIntWidth::I128, i128::MIN as u128, 2),
            ret_width: LeanIntWidth::I128,
            ret_signed: true,
            ret_kind: IntKind::I128,
            expected_bits: i128::MIN.saturating_mul(2) as u128,
        },
        NumProbe {
            id: "isize_sat_mul_min_neg1",
            func: "sat_mul_isize",
            query: q_s2(
                LeanIntWidth::Isize,
                (isize::MIN as usize) as u128,
                ((-1isize) as usize) as u128,
            ),
            ret_width: LeanIntWidth::Isize,
            ret_signed: true,
            ret_kind: IntKind::Isize,
            expected_bits: (isize::MIN.saturating_mul(-1) as usize) as u128,
        },
        NumProbe {
            id: "u8_swap",
            func: "swap_u8",
            query: q_u1(LeanIntWidth::I8, 0xab),
            ret_width: LeanIntWidth::I8,
            ret_signed: false,
            ret_kind: IntKind::U8,
            expected_bits: u128::from(0xabu8.swap_bytes()),
        },
        NumProbe {
            id: "u16_swap",
            func: "swap_u16",
            query: q_u1(LeanIntWidth::I16, 0x1234),
            ret_width: LeanIntWidth::I16,
            ret_signed: false,
            ret_kind: IntKind::U16,
            expected_bits: u128::from(0x1234u16.swap_bytes()),
        },
        NumProbe {
            id: "i16_swap_neg",
            func: "swap_i16",
            query: q_s1(LeanIntWidth::I16, u128::from((-2i16) as u16)),
            ret_width: LeanIntWidth::I16,
            ret_signed: true,
            ret_kind: IntKind::I16,
            expected_bits: u128::from((-2i16).swap_bytes() as u16),
        },
        NumProbe {
            id: "u32_swap",
            func: "swap_u32",
            query: q_u1(LeanIntWidth::I32, 0x1234_5678),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(0x1234_5678u32.swap_bytes()),
        },
        NumProbe {
            id: "i64_swap_neg",
            func: "swap_i64",
            query: q_s1(LeanIntWidth::I64, u128::from((i64::MIN + 1) as u64)),
            ret_width: LeanIntWidth::I64,
            ret_signed: true,
            ret_kind: IntKind::I64,
            expected_bits: u128::from((i64::MIN + 1).swap_bytes() as u64),
        },
        NumProbe {
            id: "u128_swap",
            func: "swap_u128",
            query: q_u1(LeanIntWidth::I128, 0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10),
            ret_width: LeanIntWidth::I128,
            ret_signed: false,
            ret_kind: IntKind::U128,
            expected_bits: 0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10u128.swap_bytes(),
        },
        NumProbe {
            id: "u8_rev",
            func: "rev_u8",
            query: q_u1(LeanIntWidth::I8, 0xb1),
            ret_width: LeanIntWidth::I8,
            ret_signed: false,
            ret_kind: IntKind::U8,
            expected_bits: u128::from(0xb1u8.reverse_bits()),
        },
        NumProbe {
            id: "i8_rev_one",
            func: "rev_i8",
            query: q_s1(LeanIntWidth::I8, 1),
            ret_width: LeanIntWidth::I8,
            ret_signed: true,
            ret_kind: IntKind::I8,
            expected_bits: u128::from(1i8.reverse_bits() as u8),
        },
        NumProbe {
            id: "i8_rev_min",
            func: "rev_i8",
            query: q_s1(LeanIntWidth::I8, u128::from(i8::MIN as u8)),
            ret_width: LeanIntWidth::I8,
            ret_signed: true,
            ret_kind: IntKind::I8,
            expected_bits: u128::from(i8::MIN.reverse_bits() as u8),
        },
        NumProbe {
            id: "u32_rev",
            func: "rev_u32",
            query: q_u1(LeanIntWidth::I32, 0x1234_5678),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(0x1234_5678u32.reverse_bits()),
        },
        NumProbe {
            id: "u128_rev_one",
            func: "rev_u128",
            query: q_u1(LeanIntWidth::I128, 1),
            ret_width: LeanIntWidth::I128,
            ret_signed: false,
            ret_kind: IntKind::U128,
            expected_bits: 1u128.reverse_bits(),
        },
        NumProbe {
            id: "u8_cz_zero",
            func: "cz_u8",
            query: q_u1(LeanIntWidth::I8, 0),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(0u8.count_zeros()),
        },
        NumProbe {
            id: "u8_cz_all_ones",
            func: "cz_u8",
            query: q_u1(LeanIntWidth::I8, 0xff),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(0xffu8.count_zeros()),
        },
        NumProbe {
            id: "i16_cz_neg_one",
            func: "cz_i16",
            query: q_s1(LeanIntWidth::I16, u128::from((-1i16) as u16)),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from((-1i16).count_zeros()),
        },
        NumProbe {
            id: "i16_cz_min",
            func: "cz_i16",
            query: q_s1(LeanIntWidth::I16, u128::from(i16::MIN as u16)),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(i16::MIN.count_zeros()),
        },
        NumProbe {
            id: "u128_cz_mixed",
            func: "cz_u128",
            query: q_u1(LeanIntWidth::I128, 0x0f0f_0000_0000_0000_0000_0000_0000_00f0),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(0x0f0f_0000_0000_0000_0000_0000_0000_00f0u128.count_zeros()),
        },
        NumProbe {
            id: "isize_cz_min",
            func: "cz_isize",
            query: q_s1(LeanIntWidth::Isize, (isize::MIN as usize) as u128),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(isize::MIN.count_zeros()),
        },
        NumProbe {
            id: "u16_to_le",
            func: "to_le_u16",
            query: q_u1(LeanIntWidth::I16, 0x1234),
            ret_width: LeanIntWidth::I16,
            ret_signed: false,
            ret_kind: IntKind::U16,
            expected_bits: u128::from(0x1234u16.to_le()),
        },
        NumProbe {
            id: "i16_from_le_neg",
            func: "from_le_i16",
            query: q_s1(LeanIntWidth::I16, u128::from((-2i16) as u16)),
            ret_width: LeanIntWidth::I16,
            ret_signed: true,
            ret_kind: IntKind::I16,
            expected_bits: u128::from(i16::from_le(-2) as u16),
        },
        NumProbe {
            id: "u32_to_be",
            func: "to_be_u32",
            query: q_u1(LeanIntWidth::I32, 0x1234_5678),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(0x1234_5678u32.to_be()),
        },
        NumProbe {
            id: "u32_from_be",
            func: "from_be_u32",
            query: q_u1(LeanIntWidth::I32, 0x7856_3412),
            ret_width: LeanIntWidth::I32,
            ret_signed: false,
            ret_kind: IntKind::U32,
            expected_bits: u128::from(u32::from_be(0x7856_3412)),
        },
        NumProbe {
            id: "i64_to_be_neg",
            func: "to_be_i64",
            query: q_s1(LeanIntWidth::I64, u128::from(i64_edge as u64)),
            ret_width: LeanIntWidth::I64,
            ret_signed: true,
            ret_kind: IntKind::I64,
            expected_bits: u128::from(i64_edge.to_be() as u64),
        },
        NumProbe {
            id: "i64_from_be_neg",
            func: "from_be_i64",
            query: q_s1(LeanIntWidth::I64, u128::from(i64_edge.to_be() as u64)),
            ret_width: LeanIntWidth::I64,
            ret_signed: true,
            ret_kind: IntKind::I64,
            expected_bits: u128::from(i64::from_be(i64_edge.to_be()) as u64),
        },
        NumProbe {
            id: "usize_to_be",
            func: "to_be_usize",
            query: q_u1(LeanIntWidth::Isize, 0x0102_0304_0506_0708),
            ret_width: LeanIntWidth::Isize,
            ret_signed: false,
            ret_kind: IntKind::Usize,
            expected_bits: 0x0102_0304_0506_0708usize.to_be() as u128,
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
private theorem direct_num_saturating_sub_wrong_dst_unsupported :
    (match execCoreContractOpOutcome MemoryState.empty (.numSaturatingSub .i8 false)
        [(.int .i8 false, .scalar ⟨.i8, false, BitVec.ofNat 128 0⟩),
         (.int .i8 false, .scalar ⟨.i8, false, BitVec.ofNat 128 1⟩)]
        (.int .i32 false) with
     | .fault .unsupported => true
     | _ => false) = true := by decide +kernel

private theorem direct_num_saturating_mul_wrong_sign_unsupported :
    (match execCoreContractOpOutcome MemoryState.empty (.numSaturatingMul .i16 true)
        [(.int .i16 true, .scalar ⟨.i16, true, BitVec.ofNat 128 1⟩),
         (.int .i16 false, .scalar ⟨.i16, false, BitVec.ofNat 128 1⟩)]
        (.int .i16 true) with
     | .fault .unsupported => true
     | _ => false) = true := by decide +kernel

private theorem direct_num_count_zeros_signed_dst_unsupported :
    (match execCoreContractOpOutcome MemoryState.empty (.numCountZeros .i16 false)
        [(.int .i16 false, .scalar ⟨.i16, false, BitVec.ofNat 128 0⟩)]
        (.int .i32 true) with
     | .fault .unsupported => true
     | _ => false) = true := by decide +kernel

private theorem direct_num_swap_bytes_wrong_dst_unsupported :
    (match execCoreContractOpOutcome MemoryState.empty (.numSwapBytes .i16 false)
        [(.int .i16 false, .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩)]
        (.int .i32 false) with
     | .fault .unsupported => true
     | _ => false) = true := by decide +kernel

private theorem direct_num_to_be_wrong_width_unsupported :
    (match execCoreContractOpOutcome MemoryState.empty (.numToBe .i32 false)
        [(.int .i16 false, .scalar ⟨.i16, false, BitVec.ofNat 128 0x1234⟩)]
        (.int .i32 false) with
     | .fault .unsupported => true
     | _ => false) = true := by decide +kernel

private theorem direct_tb_pure_value_ops_admitted :
    (isPureValueCoreCallOpTb (.numSaturatingSub .i8 false) &&
     isPureValueCoreCallOpTb (.numSaturatingMul .i128 true) &&
     isPureValueCoreCallOpTb (.numCountZeros .i32 false) &&
     isPureValueCoreCallOpTb (.numSwapBytes .i16 true) &&
     isPureValueCoreCallOpTb (.numReverseBits .i64 false) &&
     isPureValueCoreCallOpTb (.numToLe .i32 false) &&
     isPureValueCoreCallOpTb (.numFromLe .i32 true) &&
     isPureValueCoreCallOpTb (.numToBe .isize false) &&
     isPureValueCoreCallOpTb (.numFromBe .i64 true)) = true := by decide +kernel
"#,
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "NumSatEndianBitsMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("num_sat_endian_bits_miri.rs");
    fs::write(
        &miri_src_path,
        format!("{NUM_SAT_ENDIAN_BITS_DEFS}\n{NUM_SAT_ENDIAN_BITS_MIRI_WRAPPERS}"),
    )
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
        .expect("execute live Miri batch for num_saturating_endian_bits probes");

    for probe in &probes {
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: probe.ret_kind,
            bits: probe.expected_bits,
        }));
        let miri_leg = observed_to_leg(&miri_outcomes[probe.id]);
        // `tools/anneal-mir-eval` does not model these `CoreCallOp`s yet, so
        // the optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_num_sat_endian_bits_op_lag".into());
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
