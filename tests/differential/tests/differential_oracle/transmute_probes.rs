// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for Profile v2
//! `CastKind::Transmute` across plain data, raw pointers, and same-extent
//! shared references:
//!
//! 1. Positive probes verify exact little-endian byte reinterpretation for
//!    integer-to-integer, byte-array-to-int/float, `usize <-> f64`, `bool`,
//!    `char`, `NonZero`, `Ordering`, `#[repr(C)]` structs (including ignoring
//!    padding when transmuting from `[u8; 4]`), fieldless enums, addressable
//!    `Option<bool>` and niche `Option<NonZeroU8>`, wide raw pointers
//!    (`*mut [u8] -> *const str -> *const [u8]`), same-extent shared
//!    references (`&u32 -> &[u8; 4]`, `&[u8] -> &str -> &[u8]`), and ZSTs.
//! 2. Deliberate-UB probes verify that invalid target bit patterns (`bool`
//!    outside `0..=1`, surrogate `char`, zero `NonZeroU32`, invalid `Ordering`
//!    or fieldless enum tags, uninitialized struct padding or `Option::None`
//!    payload bytes read as `[u8; N]`, invalid `Option<bool>` tag, and
//!    misaligned `&[u8; 4] -> &u32`) fault `.undefined` in Lean and trigger
//!    undefined behavior in live Miri.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const TRANSMUTE_FNS: &str = r#"
use core::cmp::Ordering;
use core::mem::transmute;
use core::num::{NonZeroU8, NonZeroU32};

#[repr(C)]
pub struct Words {
    pub lo: u16,
    pub hi: u16,
}

#[repr(C)]
pub struct PadStruct {
    pub a: u8,
    pub b: u16,
}

#[repr(C, align(4))]
pub struct UnalignedBytes {
    pub pad: u8,
    pub bytes: [u8; 4],
}

#[repr(u8)]
#[derive(Copy, Clone)]
pub enum Tag {
    A = 1,
    B = 5,
}

pub fn tm_u32_i32_roundtrip(x: u32) -> u32 {
    let s: i32 = unsafe { transmute(x) };
    unsafe { transmute(s) }
}

pub fn tm_bytes_to_u32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    let arr: [u8; 4] = [b0, b1, b2, b3];
    unsafe { transmute(arr) }
}

pub fn tm_usize_f64_u64(x: usize) -> u64 {
    let f: f64 = unsafe { transmute(x) };
    unsafe { transmute(f) }
}

pub fn tm_bytes_f32_u32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    let f: f32 = unsafe { transmute([b0, b1, b2, b3]) };
    unsafe { transmute(f) }
}

pub fn tm_u8_to_bool(x: u8) -> u8 {
    let b: bool = unsafe { transmute(x) };
    if b { 1 } else { 0 }
}

pub fn tm_u32_to_char(x: u32) -> u32 {
    let c: char = unsafe { transmute(x) };
    unsafe { transmute(c) }
}

pub fn tm_u32_to_nonzero(x: u32) -> u32 {
    let nz: NonZeroU32 = unsafe { transmute(x) };
    nz.get()
}

pub fn tm_u8_to_ordering(x: u8) -> u8 {
    let o: Ordering = unsafe { transmute(x) };
    unsafe { transmute(o) }
}

pub fn tm_words_to_u32(lo: u16, hi: u16) -> u32 {
    let w = Words { lo, hi };
    unsafe { transmute(w) }
}

pub fn tm_bytes_to_pad_struct(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    let s: PadStruct = unsafe { transmute([b0, b1, b2, b3]) };
    (s.a as u32) | ((s.b as u32) << 8)
}

pub fn tm_pad_struct_to_bytes_ub(a: u8, b: u16) -> u8 {
    let s = PadStruct { a, b };
    let bytes: [u8; 4] = unsafe { transmute(s) };
    let idx: usize = 1;
    bytes[idx]
}

pub fn tm_u8_to_tag(x: u8) -> u8 {
    let t: Tag = unsafe { transmute(x) };
    unsafe { transmute(t) }
}

pub fn tm_u8_to_opt_bool(x: u8) -> u8 {
    let o: Option<bool> = unsafe { transmute(x) };
    match o {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    }
}

pub fn tm_u8_to_opt_nonzero(x: u8) -> u8 {
    let o: Option<NonZeroU8> = unsafe { transmute(x) };
    match o {
        None => 0,
        Some(nz) => nz.get(),
    }
}

pub fn tm_opt_u8_none_to_bytes_ub() -> u8 {
    let o: Option<u8> = None;
    let bytes: [u8; 2] = unsafe { transmute(o) };
    let idx: usize = 1;
    bytes[idx]
}

pub fn tm_raw_wide_roundtrip(b0: u8, b1: u8) -> u8 {
    let mut buf: [u8; 2] = [b0, b1];
    let p: *mut [u8] = &raw mut buf;
    let s: *const str = unsafe { transmute(p) };
    let q: *const [u8] = unsafe { transmute(s) };
    let idx: usize = 1;
    unsafe { (*q)[idx] }
}

pub fn tm_ref_u32_to_bytes(x: u32) -> u8 {
    let r: &u32 = &x;
    let rb: &[u8; 4] = unsafe { transmute(r) };
    let arr: [u8; 4] = *rb;
    let idx: usize = 1;
    arr[idx]
}

pub fn tm_ref_slice_to_str(b0: u8, b1: u8) -> u8 {
    let buf: [u8; 2] = [b0, b1];
    let sl: &[u8] = &buf;
    let s: &str = unsafe { transmute(sl) };
    let back: &[u8] = unsafe { transmute(s) };
    let idx: usize = 1;
    back[idx]
}

pub fn tm_ref_misaligned_ub() -> u32 {
    let u = UnalignedBytes { pad: 0, bytes: [1, 2, 3, 4] };
    let r: &[u8; 4] = &u.bytes;
    let p: &u32 = unsafe { transmute(r) };
    *p
}

pub fn tm_zst_roundtrip() -> u8 {
    let a: [u8; 0] = unsafe { transmute(()) };
    let _u: () = unsafe { transmute(a) };
    1
}
"#;

#[derive(Clone, Copy)]
enum RetSpec {
    Ok { w: LeanIntWidth, kind: IntKind, rust: &'static str, bits: u128 },
    Ub { rust: &'static str },
}

#[test]
fn transmute_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-transmute-")
        .tempdir()
        .expect("create transmute differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("transmute_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("transmute_v2.rs");
    fs::write(&src_path, TRANSMUTE_FNS).expect("write transmute_v2.rs");
    let selected = [
        "tm_u32_i32_roundtrip",
        "tm_bytes_to_u32",
        "tm_usize_f64_u64",
        "tm_bytes_f32_u32",
        "tm_u8_to_bool",
        "tm_u32_to_char",
        "tm_u32_to_nonzero",
        "tm_u8_to_ordering",
        "tm_words_to_u32",
        "tm_bytes_to_pad_struct",
        "tm_pad_struct_to_bytes_ub",
        "tm_u8_to_tag",
        "tm_u8_to_opt_bool",
        "tm_u8_to_opt_nonzero",
        "tm_opt_u8_none_to_bytes_ub",
        "tm_raw_wide_roundtrip",
        "tm_ref_u32_to_bytes",
        "tm_ref_slice_to_str",
        "tm_ref_misaligned_ub",
        "tm_zst_roundtrip",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "transmute_v2", &src_path, &selected);

    struct Probe {
        id: &'static str,
        func: &'static str,
        args: Vec<(LeanIntWidth, u128, &'static str)>,
        ret: RetSpec,
    }

    let ok_u8 = |bits: u128| RetSpec::Ok { w: LeanIntWidth::I8, kind: IntKind::U8, rust: "u8", bits };
    let ok_u32 =
        |bits: u128| RetSpec::Ok { w: LeanIntWidth::I32, kind: IntKind::U32, rust: "u32", bits };
    let ok_u64 =
        |bits: u128| RetSpec::Ok { w: LeanIntWidth::I64, kind: IntKind::U64, rust: "u64", bits };

    let probes = vec![
        Probe {
            id: "u32_i32_sign_bit",
            func: "tm_u32_i32_roundtrip",
            args: vec![(LeanIntWidth::I32, 0xffff_fffe, "u32")],
            ret: ok_u32(0xffff_fffe),
        },
        Probe {
            id: "bytes_to_u32_le",
            func: "tm_bytes_to_u32",
            args: vec![
                (LeanIntWidth::I8, 0x78, "u8"),
                (LeanIntWidth::I8, 0x56, "u8"),
                (LeanIntWidth::I8, 0x34, "u8"),
                (LeanIntWidth::I8, 0x12, "u8"),
            ],
            ret: ok_u32(0x1234_5678),
        },
        Probe {
            id: "usize_f64_snan",
            func: "tm_usize_f64_u64",
            args: vec![(LeanIntWidth::Isize, 0x7ff0_0000_0000_0001, "usize")],
            ret: ok_u64(0x7ff0_0000_0000_0001),
        },
        Probe {
            id: "bytes_f32_one",
            func: "tm_bytes_f32_u32",
            args: vec![
                (LeanIntWidth::I8, 0x00, "u8"),
                (LeanIntWidth::I8, 0x00, "u8"),
                (LeanIntWidth::I8, 0x80, "u8"),
                (LeanIntWidth::I8, 0x3f, "u8"),
            ],
            ret: ok_u32(0x3f80_0000),
        },
        Probe {
            id: "u8_bool_true",
            func: "tm_u8_to_bool",
            args: vec![(LeanIntWidth::I8, 1, "u8")],
            ret: ok_u8(1),
        },
        Probe {
            id: "u8_bool_invalid_ub",
            func: "tm_u8_to_bool",
            args: vec![(LeanIntWidth::I8, 2, "u8")],
            ret: RetSpec::Ub { rust: "u8" },
        },
        Probe {
            id: "u32_char_ok",
            func: "tm_u32_to_char",
            args: vec![(LeanIntWidth::I32, 0x41, "u32")],
            ret: ok_u32(0x41),
        },
        Probe {
            id: "u32_char_surrogate_ub",
            func: "tm_u32_to_char",
            args: vec![(LeanIntWidth::I32, 0xd800, "u32")],
            ret: RetSpec::Ub { rust: "u32" },
        },
        Probe {
            id: "u32_nonzero_ok",
            func: "tm_u32_to_nonzero",
            args: vec![(LeanIntWidth::I32, 7, "u32")],
            ret: ok_u32(7),
        },
        Probe {
            id: "u32_nonzero_zero_ub",
            func: "tm_u32_to_nonzero",
            args: vec![(LeanIntWidth::I32, 0, "u32")],
            ret: RetSpec::Ub { rust: "u32" },
        },
        Probe {
            id: "u8_ordering_less",
            func: "tm_u8_to_ordering",
            args: vec![(LeanIntWidth::I8, 255, "u8")],
            ret: ok_u8(255),
        },
        Probe {
            id: "u8_ordering_invalid_ub",
            func: "tm_u8_to_ordering",
            args: vec![(LeanIntWidth::I8, 2, "u8")],
            ret: RetSpec::Ub { rust: "u8" },
        },
        Probe {
            id: "words_to_u32",
            func: "tm_words_to_u32",
            args: vec![(LeanIntWidth::I16, 0x3412, "u16"), (LeanIntWidth::I16, 0x7856, "u16")],
            ret: ok_u32(0x7856_3412),
        },
        Probe {
            id: "bytes_to_pad_struct_ok",
            func: "tm_bytes_to_pad_struct",
            args: vec![
                (LeanIntWidth::I8, 0x05, "u8"),
                (LeanIntWidth::I8, 0xee, "u8"),
                (LeanIntWidth::I8, 0x34, "u8"),
                (LeanIntWidth::I8, 0x12, "u8"),
            ],
            ret: ok_u32(0x0012_3405),
        },
        Probe {
            id: "pad_struct_to_bytes_ub",
            func: "tm_pad_struct_to_bytes_ub",
            args: vec![(LeanIntWidth::I8, 1, "u8"), (LeanIntWidth::I16, 2, "u16")],
            ret: RetSpec::Ub { rust: "u8" },
        },
        Probe {
            id: "u8_tag_ok",
            func: "tm_u8_to_tag",
            args: vec![(LeanIntWidth::I8, 5, "u8")],
            ret: ok_u8(5),
        },
        Probe {
            id: "u8_tag_invalid_ub",
            func: "tm_u8_to_tag",
            args: vec![(LeanIntWidth::I8, 3, "u8")],
            ret: RetSpec::Ub { rust: "u8" },
        },
        Probe {
            id: "u8_opt_bool_none",
            func: "tm_u8_to_opt_bool",
            args: vec![(LeanIntWidth::I8, 2, "u8")],
            ret: ok_u8(0),
        },
        Probe {
            id: "u8_opt_bool_invalid_ub",
            func: "tm_u8_to_opt_bool",
            args: vec![(LeanIntWidth::I8, 3, "u8")],
            ret: RetSpec::Ub { rust: "u8" },
        },
        Probe {
            id: "u8_opt_nonzero_none",
            func: "tm_u8_to_opt_nonzero",
            args: vec![(LeanIntWidth::I8, 0, "u8")],
            ret: ok_u8(0),
        },
        Probe {
            id: "u8_opt_nonzero_some",
            func: "tm_u8_to_opt_nonzero",
            args: vec![(LeanIntWidth::I8, 9, "u8")],
            ret: ok_u8(9),
        },
        Probe {
            id: "opt_u8_none_to_bytes_ub",
            func: "tm_opt_u8_none_to_bytes_ub",
            args: vec![],
            ret: RetSpec::Ub { rust: "u8" },
        },
        Probe {
            id: "raw_wide_roundtrip",
            func: "tm_raw_wide_roundtrip",
            args: vec![(LeanIntWidth::I8, 0xff, "u8"), (LeanIntWidth::I8, 0xaa, "u8")],
            ret: ok_u8(0xaa),
        },
        Probe {
            id: "ref_u32_to_bytes",
            func: "tm_ref_u32_to_bytes",
            args: vec![(LeanIntWidth::I32, 0x1234_5678, "u32")],
            ret: ok_u8(0x56),
        },
        Probe {
            id: "ref_slice_to_str",
            func: "tm_ref_slice_to_str",
            args: vec![(LeanIntWidth::I8, 0x41, "u8"), (LeanIntWidth::I8, 0x42, "u8")],
            ret: ok_u8(0x42),
        },
        Probe {
            id: "ref_misaligned_ub",
            func: "tm_ref_misaligned_ub",
            args: vec![],
            ret: RetSpec::Ub { rust: "u32" },
        },
        Probe {
            id: "zst_roundtrip",
            func: "tm_zst_roundtrip",
            args: vec![],
            ret: ok_u8(1),
        },
    ];

    let mk_query = |p: &Probe| LeanQuery {
        args: p.args.iter().map(|(w, v, _)| -> LeanVal { scalar_val(*w, *v) }).collect(),
        caller_mem: vec![],
    };

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for p in &probes {
        let q_lit = render_lean_query_literal(&mk_query(p));
        let check = match p.ret {
            RetSpec::Ok { w, bits, .. } => format!(
                "isScalar {} {bits} (runCase prog_{} {q_lit})",
                width_str(w).0,
                p.func
            ),
            RetSpec::Ub { .. } => format!("isUb (runCase prog_{} {q_lit})", p.func),
        };
        batch_lean.push_str(&format!("theorem case_{} : {check} = true := by decide +kernel\n", p.id));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "TransmuteMatrix.lean", &batch_lean);

    let mut miri_src = String::from(TRANSMUTE_FNS);
    for p in &probes {
        let args_str = p
            .args
            .iter()
            .map(|(_, v, r)| format!("core::hint::black_box({v:#x}_{r})"))
            .collect::<Vec<_>>()
            .join(", ");
        let ret_rust = match p.ret {
            RetSpec::Ok { rust, .. } | RetSpec::Ub { rust } => rust,
        };
        miri_src.push_str(&format!(
            "\npub fn miri_{}() -> {ret_rust} {{ {}({args_str}) }}\n",
            p.id, p.func
        ));
    }
    let miri_src_path = work_dir.join("transmute_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri transmute source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|p| match p.ret {
            RetSpec::Ok { kind, bits, .. } => mk_miri_case(
                p.id,
                &miri_src_path,
                &format!("miri_{}", p.id),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: kind, bits }),
            ),
            RetSpec::Ub { .. } => {
                mk_miri_case(p.id, &miri_src_path, &format!("miri_{}", p.id), Expectation::Ub, None)
            }
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for transmute probes");

    for p in &probes {
        let miri = &miri_outcomes[p.id];
        match p.ret {
            RetSpec::Ok { kind, bits, .. } => {
                let lean_leg =
                    LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind: kind, bits }));
                let miri_leg = observed_to_leg(miri);
                let mirror_leg = LegOutcome::Unsupported("mir_eval_transmute_lag".into());
                let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
                assert!(
                    !v.blocks_merge,
                    "three-way gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} \
                     mirror={mirror_leg:?} verdict={v:?}",
                    p.id
                );
                assert_eq!(
                    v.disposition,
                    ThreeWayDisposition::MirrorLag,
                    "{}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
                    p.id
                );
            }
            RetSpec::Ub { .. } => {
                assert!(
                    matches!(miri, ObservedOutcome::UndefinedBehavior { .. }),
                    "{}: Miri must report UB for invalid transmute, got {miri:?}",
                    p.id
                );
            }
        }
    }
}
