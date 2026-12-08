// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for honest `StrictUbModelOnly` verdict separation,
//! mechanical `WitnessClass` classification, and pointer/buffer C11/C++20 and
//! Lean `CppMemory` replay harness generation.

#![forbid(unsafe_code)]

use anneal_cpp_diff::{
    compiler_leg::render_harness,
    corpus::{Category, CorpusCase, Language, ReturnType},
    lean_driver::{render_lean_query, try_render_batch_driver, PreparedLeanCase},
    report::{CaseReport, DiffReport, SuiteSummary},
    verdict::{
        classify_case, classify_witness, validate_c_ptr_type, CaseExpectation, CppBufferArg,
        CppScalarValue, LegOutcome, UnsupportedStage, Verdict, VerdictSpec, WitnessClass,
        MAX_BUFFER_ALIGN, MAX_BUFFER_BYTES,
    },
};

fn pointer_case(language: Language, args: Vec<CppScalarValue>) -> CorpusCase {
    CorpusCase {
        id: "ptr_case_0".to_owned(),
        category: Category::PointersAndBounds,
        language,
        entry: "entry_ptr".to_owned(),
        return_type: ReturnType::I32,
        args,
        extra_flags: Vec::new(),
        expectation: CaseExpectation::Defined,
        expected_return: Some(CppScalarValue::i32(42)),
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: "pointer replay test".to_owned(),
        source: "#include <stdint.h>\nint32_t entry_ptr(const uint8_t *p) { return p[0]; }\n"
            .to_owned(),
    }
}

#[test]
fn strict_ub_never_emits_confirmed_without_sanitizer_trap() {
    let lean_ub = LegOutcome::UndefinedBehavior { detail: "uninit read".into() };
    let cc_ret = LegOutcome::Returned { value: CppScalarValue::i32(0) };
    let cc_ub = LegOutcome::UndefinedBehavior { detail: "runtime error: overflow".into() };

    let beyond_spec = VerdictSpec {
        expectation: CaseExpectation::StrictUb,
        expected_return: None,
        ubsan_detectable: false,
        expected_unsupported_stage: None,
    };

    // Lean-only UB with no sanitizer trap must classify as StrictUbModelOnly.
    let model_only = classify_case(&beyond_spec, &lean_ub, &cc_ret, Some(&cc_ret));
    assert!(matches!(model_only, Verdict::StrictUbModelOnly { .. }), "got {model_only:?}");
    assert_eq!(model_only.tag(), "STRICT_UB_MODEL_ONLY");
    assert!(model_only.is_pass());
    assert!(!model_only.is_sanitizer_confirmed_ub());

    // Even when ubsan_detectable is false, if a sanitizer DOES fire (primary
    // or secondary), the verdict upgrades to StrictUbConfirmed.
    let confirmed_sec = classify_case(&beyond_spec, &lean_ub, &cc_ret, Some(&cc_ub));
    assert!(matches!(confirmed_sec, Verdict::StrictUbConfirmed { .. }), "got {confirmed_sec:?}");
    assert_eq!(confirmed_sec.tag(), "STRICT_UB_CONFIRMED");
    assert!(confirmed_sec.is_pass());
    assert!(confirmed_sec.is_sanitizer_confirmed_ub());

    // JSON serialization distinguishes strict_ub_model_only from
    // strict_ub_confirmed and never emits ubsan_confirmed: false.
    let json = serde_json::to_string(&model_only).expect("serialize model_only");
    assert!(json.contains("\"verdict\":\"strict_ub_model_only\""), "{json}");
    assert!(!json.contains("strict_ub_confirmed"), "{json}");
    let round_trip: Verdict = serde_json::from_str(&json).expect("deserialize model_only");
    assert_eq!(round_trip, model_only);

    // SuiteSummary tallies strict_ub_model_only separately from
    // strict_ub_confirmed.
    let report = DiffReport::new(
        "clang-19",
        None,
        vec![
            CaseReport {
                id: "c_confirmed".into(),
                category: Category::UbWitnesses,
                language: Language::C11,
                expectation: CaseExpectation::StrictUb,
                verdict: confirmed_sec,
                lean_outcome: lean_ub.clone(),
                primary_compiler_outcome: cc_ret.clone(),
                secondary_compiler_outcome: Some(cc_ub),
            },
            CaseReport {
                id: "c_model_only".into(),
                category: Category::ConstQualifiers,
                language: Language::C11,
                expectation: CaseExpectation::StrictUb,
                verdict: model_only,
                lean_outcome: lean_ub,
                primary_compiler_outcome: cc_ret,
                secondary_compiler_outcome: None,
            },
        ],
    );
    assert_eq!(
        report.summary,
        SuiteSummary {
            total: 2,
            passed: 2,
            failed: 0,
            defined_match: 0,
            defined_mismatch: 0,
            strict_ub_confirmed: 1,
            strict_ub_model_only: 1,
            expected_unsupported: 0,
            unexpected_error: 0,
        }
    );
    let human = report.format_human();
    assert!(human.contains("strict_ub_confirmed=1 strict_ub_model_only=1"), "{human}");
}

#[test]
fn witness_class_matrix_separates_confirmed_gap_model_only_and_inconclusive() {
    let ub = LegOutcome::UndefinedBehavior { detail: "ub".into() };
    let ret = LegOutcome::Returned { value: CppScalarValue::i32(1) };
    let unsup = LegOutcome::Unsupported { stage: UnsupportedStage::Step, detail: "unsup".into() };
    let err = LegOutcome::ToolError { detail: "boom".into() };
    let compile_err = LegOutcome::CompileError { detail: "ce".into() };

    let confirmed = classify_witness(&ub, &ub, None);
    assert_eq!(confirmed, WitnessClass::Confirmed);
    assert!(confirmed.is_reportable_ub());

    let confirmed_secondary = classify_witness(&ub, &ret, Some(&ub));
    assert_eq!(confirmed_secondary, WitnessClass::Confirmed);
    assert!(confirmed_secondary.is_reportable_ub());

    let gap = classify_witness(&ret, &ub, None);
    assert_eq!(gap, WitnessClass::ModelGap);
    assert!(!gap.is_reportable_ub());

    let model_only = classify_witness(&ub, &ret, Some(&ret));
    assert_eq!(model_only, WitnessClass::ModelOnly);
    assert!(!model_only.is_reportable_ub());

    let not_witness = classify_witness(&ret, &ret, None);
    assert_eq!(not_witness, WitnessClass::NotAWitness);
    assert!(!not_witness.is_reportable_ub());

    assert_eq!(classify_witness(&unsup, &ub, None), WitnessClass::Inconclusive);
    assert_eq!(classify_witness(&ub, &compile_err, None), WitnessClass::Inconclusive);
    assert_eq!(classify_witness(&ub, &ret, Some(&err)), WitnessClass::Inconclusive);
    assert_eq!(
        classify_witness(&LegOutcome::OutOfFuel { fuel: 10 }, &ret, None),
        WitnessClass::Inconclusive
    );
}

#[test]
fn pointer_type_and_buffer_validation_rejects_malformed_inputs() {
    for good in [
        "const uint8_t *",
        "int32_t *",
        "const void *",
        "struct Header *",
        "unsigned char **",
        "ns::Packet * const",
    ] {
        validate_c_ptr_type(good).unwrap_or_else(|e| panic!("expected valid {good:?}: {e}"));
    }

    for bad in [
        "",
        "   ",
        "uint8_t",
        "*",
        "* uint8_t",
        "const uint8_t *); system(\"id\"); //",
        "uint8_t *\n#include <unistd.h>",
        "ns:: *",
        "uint8_t * ;",
    ] {
        assert!(validate_c_ptr_type(bad).is_err(), "expected invalid pointer type {bad:?}");
    }

    assert!(CppBufferArg::new("uint8_t *", vec![1, 2]).with_offset(3).validate().is_err());
    assert!(CppBufferArg::new("uint8_t *", vec![1, 2]).with_align(0).validate().is_err());
    assert!(CppBufferArg::new("uint8_t *", vec![1, 2]).with_align(3).validate().is_err());
    assert!(CppBufferArg::new("uint8_t *", vec![1, 2])
        .with_align(MAX_BUFFER_ALIGN * 2)
        .validate()
        .is_err());
    assert!(CppBufferArg::new("uint8_t *", vec![0u8; MAX_BUFFER_BYTES + 1]).validate().is_err());

    // Valid one-past-the-end offset is permitted on non-empty buffers, while
    // empty buffers fail closed (no portable zero-sized object in C11/C++20).
    CppBufferArg::new("const uint8_t *", vec![1, 2]).with_offset(2).validate().unwrap();
    assert!(CppBufferArg::new("const int32_t *", vec![]).with_align(4).validate().is_err());

    // Standalone scalar helpers fail closed on Buffer args.
    let buf_val = CppScalarValue::buffer("const uint8_t *", vec![1, 2]);
    assert!(buf_val.to_c_expr().is_err());
    assert!(buf_val.try_to_lean_val().is_err());
    assert!(buf_val.to_string().contains("buf(const uint8_t *, len=2"));

    // NullPtr renders cleanly for both C and Lean.
    let null_val = CppScalarValue::null_ptr("const int32_t *");
    assert_eq!(null_val.to_c_expr().unwrap(), "((const int32_t *)0)");
    assert_eq!(null_val.try_to_lean_val().unwrap(), ".ptr none 0 none");
    assert_eq!(null_val.to_string(), "nullptr(const int32_t *)");
}

#[test]
fn c11_and_cpp20_buffer_harness_generation_and_alignment_edges() {
    // Non-empty C11 const-defined static buffer + mutable heap buffer + null.
    let c11_case = pointer_case(
        Language::C11,
        vec![
            CppScalarValue::buffer_arg(
                CppBufferArg::new("const uint8_t *", vec![0x0a, 0x14, 0x1e])
                    .with_offset(1)
                    .with_const(true),
            ),
            CppScalarValue::buffer_arg(
                CppBufferArg::new("uint8_t *", vec![0x01, 0x02]).with_offset(1),
            ),
            CppScalarValue::null_ptr("const int32_t *"),
        ],
    );
    let h_c11 = render_harness(&c11_case).expect("C11 buffer harness renders");
    assert!(h_c11.contains("#include <stdlib.h>"), "{h_c11}");
    assert!(h_c11.contains("#include <string.h>"), "{h_c11}");
    assert!(
        h_c11.contains(
            "_Alignas(1) static const uint8_t anneal_buf_0_const[3] = { 0x0au, 0x14u, 0x1eu };"
        ),
        "{h_c11}"
    );
    assert!(h_c11.contains("((const uint8_t *)(anneal_buf_0_const + 1u))"), "{h_c11}");
    assert!(h_c11.contains("malloc((size_t)2u)"), "{h_c11}");
    assert!(h_c11.contains("((uint8_t *)(anneal_buf_1 + 1u))"), "{h_c11}");
    assert!(h_c11.contains("((const int32_t *)0)"), "{h_c11}");
    assert!(h_c11.contains("free(anneal_buf_1);"), "{h_c11}");
    assert!(!h_c11.contains("free(anneal_buf_0"), "{h_c11}");

    // C++20 const-defined aligned buffer + >16B aligned mutable buffer.
    let cpp_case = pointer_case(
        Language::Cpp20,
        vec![
            CppScalarValue::buffer_arg(
                CppBufferArg::new("const int32_t *", vec![1, 0, 0, 0])
                    .with_align(4)
                    .with_const(true),
            ),
            CppScalarValue::buffer_arg(
                CppBufferArg::new("uint8_t *", vec![0x5a; 32]).with_align(32),
            ),
        ],
    );
    let h_cpp = render_harness(&cpp_case).expect("C++20 buffer harness renders");
    assert!(h_cpp.contains("#include <cstdlib>"), "{h_cpp}");
    assert!(h_cpp.contains("#include <cstring>"), "{h_cpp}");
    assert!(
        h_cpp.contains(
            "alignas(4) static const uint8_t anneal_buf_0_const[4] = { 0x01u, 0x00u, 0x00u, 0x00u };"
        ),
        "{h_cpp}"
    );
    assert!(h_cpp.contains("std::aligned_alloc((std::size_t)32u, (std::size_t)32u)"), "{h_cpp}");
    assert!(h_cpp.contains("std::free(anneal_buf_1);"), "{h_cpp}");

    // Empty buffers fail closed across validate, render_lean_query, and
    // render_harness.
    let empty_case = pointer_case(
        Language::C11,
        vec![CppScalarValue::buffer_arg(CppBufferArg::new("const uint8_t *", vec![]))],
    );
    assert!(empty_case.validate().is_err());
    assert!(render_lean_query(&empty_case.args).is_err());
    assert!(render_harness(&empty_case).is_err());

    // Mutable align > 16 with non-multiple size fails closed consistently in
    // CppBufferArg::validate, CorpusCase::validate, render_lean_query, and
    // render_harness.
    let bad_buf = CppBufferArg::new("uint8_t *", vec![1, 2, 3]).with_align(32);
    assert!(bad_buf.validate().is_err());
    let bad_align_case = pointer_case(Language::C11, vec![CppScalarValue::buffer_arg(bad_buf)]);
    assert!(bad_align_case.validate().is_err());
    assert!(render_lean_query(&bad_align_case.args).is_err());
    assert!(render_harness(&bad_align_case).is_err());

    // Const-defined static buffers with align > 16 and non-multiple size are
    // valid because static _Alignas/alignas does not use aligned_alloc.
    let const_align32 =
        CppBufferArg::new("const uint8_t *", vec![1, 2, 3]).with_align(32).with_const(true);
    const_align32.validate().expect("const align 32 is valid");
}

#[test]
fn lean_query_materializes_disjoint_aligned_allocations_and_fails_closed() {
    let args = vec![
        CppScalarValue::buffer_arg(
            CppBufferArg::new("const uint8_t *", vec![0x01, 0x02, 0x03])
                .with_offset(1)
                .with_align(1)
                .with_const(true),
        ),
        // Non-empty mutable buffer with align <= 16 mirrors malloc's 16-byte
        // LP64 alignment guarantee so Lean and native legs never diverge.
        CppScalarValue::buffer_arg(
            CppBufferArg::new("int32_t *", vec![0x04, 0x00, 0x00, 0x00]).with_align(8),
        ),
        CppScalarValue::null_ptr("const void *"),
        CppScalarValue::i32(7),
    ];

    let query = render_lean_query(&args).expect("render_lean_query");
    // Allocation 1 (const, align=1): baseAddr = 4096, size = 3, ptr = 4097.
    // Allocation 2 (mutable, effective_align=16): nextAddr = 4099 aligned up
    // to 16 -> baseAddr = 4112, size = 4, nextAddr = 4116.
    assert!(
        query.contains("args := [.ptr (some 1) 4097 none, .ptr (some 2) 4112 none, .ptr none 0 none, .int .w32 .signed 7]"),
        "{query}"
    );
    assert!(
        query.contains("allocId := 1, sizeBytes := 3, alignBytes := 1, live := true, isConst := true, bytes := [.data 0x01, .data 0x02, .data 0x03], baseAddr := 4096"),
        "{query}"
    );
    assert!(
        query.contains("allocId := 2, sizeBytes := 4, alignBytes := 16, live := true, isConst := false, bytes := [.data 0x04, .data 0x00, .data 0x00, .data 0x00], baseAddr := 4112"),
        "{query}"
    );
    assert!(query.contains("nextAllocId := 3, nextAddr := 4116"), "{query}");

    // Adjacent 1-byte const buffers receive consecutive disjoint addresses.
    let pair_q = render_lean_query(&[
        CppScalarValue::buffer_arg(
            CppBufferArg::new("const uint8_t *", vec![0x01]).with_const(true),
        ),
        CppScalarValue::buffer_arg(
            CppBufferArg::new("const uint8_t *", vec![0xff]).with_const(true),
        ),
    ])
    .expect("adjacent const buffers query");
    assert!(pair_q.contains("baseAddr := 4096"), "{pair_q}");
    assert!(pair_q.contains("baseAddr := 4097"), "{pair_q}");
    assert!(pair_q.contains("nextAllocId := 3, nextAddr := 4098"), "{pair_q}");

    // Balanced tree join for buffers exceeding LEAF_LEN (16 bytes), including
    // MAX_BUFFER_BYTES (4096 bytes), keeps Lean elaboration depth logarithmic.
    let big_q = render_lean_query(&[CppScalarValue::buffer(
        "const uint8_t *",
        vec![0xaa; MAX_BUFFER_BYTES],
    )])
    .expect("balanced tree buffer query at MAX_BUFFER_BYTES");
    assert!(big_q.contains("_root_.List.append"), "{big_q}");
    assert!(!big_q.contains(" ++ "), "flat ++ chains must not be emitted: {big_q}");

    // try_render_batch_driver fails closed on invalid buffer metadata.
    let bad = vec![PreparedLeanCase {
        case_id: "bad_buf".into(),
        module_name: "CppDiffCase0".into(),
        args: vec![CppScalarValue::buffer_arg(
            CppBufferArg::new("uint8_t *", vec![1]).with_offset(9),
        )],
    }];
    assert!(try_render_batch_driver(&bad, 100).is_err());
}
