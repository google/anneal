// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for raw `*const str`
//! and `*mut str` pointers:
//!
//! 1. Casting `*mut [u8]` / `*const [u8]` carrying non-UTF-8 bytes to
//!    `*mut str` / `*const str` and back preserves `(ptr, byte_len)` without
//!    requiring UTF-8 validity.
//! 2. `core::mem::zeroed::<*mut str>()` exercises `decodeValV2` on
//!    `.rawPtr _ .str`, while the Lean matrix checks `encodeValV2`,
//!    `decodeValV2`, and `ptrOrRefAllocIds` (`UnOp.ptrMetadata` is
//!    covered in `StepRvaluesRefutations.lean`).
//! 3. Wide-to-thin `*const str as *const u8` drops length metadata and
//!    preserves the data pointer.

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

const RAW_STR_PTR_FNS: &str = r#"
pub fn non_utf8_raw_str_roundtrip_byte(b0: u8, b1: u8, b2: u8, b3: u8, idx: usize) -> u8 {
    let mut buf: [u8; 4] = [b0, b1, b2, b3];
    let slice_ptr: *mut [u8] = &raw mut buf;
    let str_mut: *mut str = slice_ptr as *mut str;
    let str_const: *const str = str_mut as *const str;
    let back_slice: *const [u8] = str_const as *const [u8];
    unsafe { (*back_slice)[idx] }
}

pub fn raw_str_zeroed_is_null() -> u8 {
    let p: *mut str = unsafe { core::mem::zeroed() };
    let thin: *mut u8 = p as *mut u8;
    if thin.is_null() { 1 } else { 0 }
}

pub fn raw_str_to_thin_read(b0: u8, b1: u8) -> u8 {
    let mut buf: [u8; 2] = [b0, b1];
    let slice_ptr: *mut [u8] = &raw mut buf;
    let str_ptr: *const str = (slice_ptr as *mut str) as *const str;
    let thin: *const u8 = str_ptr as *const u8;
    unsafe { *thin }
}
"#;

pub(super) fn raw_str_ptr_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-raw-str-ptr-")
        .tempdir()
        .expect("create raw str pointer differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("raw_str_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("raw_str_v2.rs");
    fs::write(&src_path, RAW_STR_PTR_FNS).expect("write raw_str_v2.rs");
    let selected =
        ["non_utf8_raw_str_roundtrip_byte", "raw_str_zeroed_is_null", "raw_str_to_thin_read"];
    let compiled = env.capture_and_compile_v2(&cap_dir, "raw_str_v2", &src_path, &selected);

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
            id: "non_utf8_byte_0",
            func: "non_utf8_raw_str_roundtrip_byte",
            args: vec![
                (LeanIntWidth::I8, 0xff, "u8"),
                (LeanIntWidth::I8, 0xfe, "u8"),
                (LeanIntWidth::I8, 0x80, "u8"),
                (LeanIntWidth::I8, 0xc3, "u8"),
                (LeanIntWidth::Isize, 0, "usize"),
            ],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 0xff,
        },
        Probe {
            id: "non_utf8_byte_2",
            func: "non_utf8_raw_str_roundtrip_byte",
            args: vec![
                (LeanIntWidth::I8, 0xff, "u8"),
                (LeanIntWidth::I8, 0xfe, "u8"),
                (LeanIntWidth::I8, 0x80, "u8"),
                (LeanIntWidth::I8, 0xc3, "u8"),
                (LeanIntWidth::Isize, 2, "usize"),
            ],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 0x80,
        },
        Probe {
            id: "raw_str_zeroed",
            func: "raw_str_zeroed_is_null",
            args: vec![],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 1,
        },
        Probe {
            id: "raw_str_thin",
            func: "raw_str_to_thin_read",
            args: vec![(LeanIntWidth::I8, 0xed, "u8"), (LeanIntWidth::I8, 0xa0, "u8")],
            ret_w: LeanIntWidth::I8,
            ret_kind: IntKind::U8,
            ret_rust: "u8",
            expected: 0xed,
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
    batch_lean.push_str(
        "private theorem raw_str_bytes_codec_and_alloc_ids :\n\
             ((encodeValV2 profileV2TargetEndian (.rawPtr .mut .str)\n\
                 (.slicePtr ⟨some 7, 16, .isize⟩ 5) >>=\n\
               decodeValV2 profileV2TargetEndian (.rawPtr .mut .str)) =\n\
                .ok (some (.slicePtr ⟨some 7, 16, .isize⟩ 5))) ∧\n\
              ptrOrRefAllocIds (.rawPtr .shared .str) (.slicePtr ⟨some 7, 16, .isize⟩ 5) = [7] :=\n\
             ⟨rfl, rfl⟩\n",
    );
    env.check_lean_file(&cap_dir, &compiled.lean_path, "RawStrPtrMatrix.lean", &batch_lean);

    let mut miri_src = String::from(RAW_STR_PTR_FNS);
    for p in &probes {
        let args_str = p
            .args
            .iter()
            .map(|(_, v, r)| format!("core::hint::black_box({v:#x}_{r})"))
            .collect::<Vec<_>>()
            .join(", ");
        miri_src.push_str(&format!(
            "\npub fn miri_{}() -> {} {{ {}({args_str}) }}\n",
            p.id, p.ret_rust, p.func
        ));
    }
    let miri_src_path = work_dir.join("raw_str_miri.rs");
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
    let miri_outcomes =
        env.miri_session.run_cases(&miri_cases).expect("execute live Miri batch for raw str ptr");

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
