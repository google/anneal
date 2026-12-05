// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-cpp-diff` scalar conversion, verdict matrix
//! classification, summary tallying, C/C++ harness rendering, and corpus rules.

#![forbid(unsafe_code)]

use anneal_cpp_diff::{
    compiler_leg::{classify_run_output, render_harness},
    corpus::{default_corpus, Category, CorpusCase, Language, ReturnType},
    report::{CaseReport, SuiteSummary},
    verdict::{
        classify_case, CaseExpectation, CppIntWidth, CppScalarValue, CppSign, LegOutcome,
        UnsupportedStage, Verdict, VerdictSpec,
    },
};

fn case_stub(language: Language, return_type: ReturnType, args: Vec<CppScalarValue>) -> CorpusCase {
    CorpusCase {
        language,
        entry: "entry_fn".into(),
        return_type,
        args,
        ..default_corpus().remove(0)
    }
}

fn spec_for<'a>(
    expectation: CaseExpectation,
    expected_return: Option<&'a CppScalarValue>,
    ubsan_detectable: bool,
    expected_unsupported_stage: Option<UnsupportedStage>,
) -> VerdictSpec<'a> {
    VerdictSpec { expectation, expected_return, ubsan_detectable, expected_unsupported_stage }
}

fn ret(v: CppScalarValue) -> LegOutcome {
    LegOutcome::Returned { value: v }
}

fn ub(detail: &str) -> LegOutcome {
    LegOutcome::UndefinedBehavior { detail: detail.into() }
}

fn ce(detail: &str) -> LegOutcome {
    LegOutcome::CompileError { detail: detail.into() }
}

fn unsup(stage: UnsupportedStage, detail: &str) -> LegOutcome {
    LegOutcome::Unsupported { stage, detail: detail.into() }
}

fn assert_mismatch(label: &str, verdict: Verdict, needle: &str) {
    match verdict {
        Verdict::DefinedMismatch { detail } => {
            assert!(detail.contains(needle), "[{label}] missing {needle:?} in {detail:?}");
        }
        other => panic!("[{label}] expected DefinedMismatch, got {other:?}"),
    }
}

fn assert_unexp(label: &str, verdict: Verdict, needle: &str) {
    match verdict {
        Verdict::UnexpectedError { detail } => {
            assert!(detail.contains(needle), "[{label}] missing {needle:?} in {detail:?}");
        }
        other => panic!("[{label}] expected UnexpectedError, got {other:?}"),
    }
}

fn assert_strict_ub(label: &str, verdict: Verdict, exp_ubsan: bool, needle: &str) {
    match verdict {
        Verdict::StrictUbConfirmed { ubsan_confirmed, detail } => {
            assert_eq!(ubsan_confirmed, exp_ubsan, "[{label}] unexpected ubsan_confirmed");
            assert!(detail.contains(needle), "[{label}] missing {needle:?} in {detail:?}");
        }
        other => panic!("[{label}] expected StrictUbConfirmed, got {other:?}"),
    }
}

#[test]
fn scalar_signed_i128_display_and_c_expr_w128_edges() {
    assert_eq!(CppScalarValue::signed_i128(CppIntWidth::W8, 0x180), -128);
    assert_eq!(CppScalarValue::signed_i128(CppIntWidth::W16, 0x1_8000), -32768);
    assert_eq!(CppScalarValue::signed_i128(CppIntWidth::W32, 0x1_8000_0000), i32::MIN as i128);
    assert_eq!(
        CppScalarValue::signed_i128(CppIntWidth::W64, 0x1_8000_0000_0000_0000),
        i64::MIN as i128
    );
    assert_eq!(CppScalarValue::signed_i128(CppIntWidth::W128, u128::MAX), -1);
    assert_eq!(CppScalarValue::signed_i128(CppIntWidth::W128, 1u128 << 127), i128::MIN);

    assert_eq!(CppScalarValue::i8(-1).to_lean_val(), ".int .w8 .signed 255");
    assert_eq!(CppScalarValue::i32(-1).to_lean_val(), ".int .w32 .signed 4294967295");
    assert_eq!(CppScalarValue::i64(-1).to_lean_val(), format!(".int .w64 .signed {}", u64::MAX));
    assert_eq!(CppScalarValue::u8(250).to_string(), "u8(250)");
    assert_eq!(CppScalarValue::i8(-5).to_string(), "i8(-5)");
    assert_eq!(CppScalarValue::u16(65530).to_string(), "u16(65530)");
    assert_eq!(CppScalarValue::u32(7).to_string(), "u32(7)");
    assert_eq!(CppScalarValue::i32(-1).to_string(), "i32(-1)");
    assert_eq!(CppScalarValue::u64(9).to_string(), "u64(9)");
    assert_eq!(CppScalarValue::i64(-9).to_string(), "i64(-9)");
    assert_eq!(CppScalarValue::bool_val(true).to_string(), "bool(true)");
    assert_eq!(CppScalarValue::Void.to_string(), "void");

    let w128 = CppScalarValue::Int {
        width: CppIntWidth::W128,
        sign: CppSign::Signed,
        unsigned_bits: u128::MAX,
    };
    let w128_err = w128.to_c_expr().expect_err("W128 to_c_expr must fail");
    assert!(w128_err.contains("128-bit"), "unexpected w128 err: {w128_err}");
    let void_err = CppScalarValue::Void.to_c_expr().expect_err("Void to_c_expr must fail");
    assert!(void_err.contains("void cannot be passed"), "unexpected void err: {void_err}");

    let dm = Verdict::DefinedMatch { value: CppScalarValue::i32(1) };
    let dmis = Verdict::DefinedMismatch { detail: "d".into() };
    let sub = Verdict::StrictUbConfirmed { ubsan_confirmed: true, detail: "u".into() };
    let euns = Verdict::ExpectedUnsupported { stage: UnsupportedStage::Step, detail: "s".into() };
    let uerr = Verdict::UnexpectedError { detail: "e".into() };
    assert!(dm.is_pass() && sub.is_pass() && euns.is_pass());
    assert!(!dmis.is_pass() && !uerr.is_pass());
    assert_eq!(
        [dm.tag(), dmis.tag(), sub.tag(), euns.tag(), uerr.tag()],
        [
            "DEFINED_MATCH",
            "DEFINED_MISMATCH",
            "STRICT_UB_CONFIRMED",
            "EXPECTED_UNSUPPORTED",
            "UNEXPECTED_ERROR",
        ]
    );
}

#[test]
fn verdict_matrix_covers_defined_strict_ub_and_unsupported_edges() {
    let v1 = CppScalarValue::i32(1);
    let v2 = CppScalarValue::i32(2);
    let rv1 = ret(v1.clone());
    let rv2 = ret(v2.clone());
    let fuel = LegOutcome::OutOfFuel { fuel: 5 };
    let def = spec_for(CaseExpectation::Defined, Some(&v1), false, None);

    assert_mismatch("def_p_ub", classify_case(&def, &rv1, &ub("t"), None), "unsound missed UB");
    assert_unexp(
        "def_both_ub",
        classify_case(&def, &ub("b"), &ub("t"), None),
        "defined case trapped",
    );
    assert_unexp(
        "def_p_ce",
        classify_case(&def, &rv1, &ce("bad"), None),
        "primary compiler failed",
    );
    assert_unexp(
        "def_p_unsup",
        classify_case(&def, &rv1, &unsup(UnsupportedStage::Step, "x"), None),
        "unexpected primary compiler outcome",
    );
    assert_mismatch(
        "def_s_ub",
        classify_case(&def, &rv1, &rv1, Some(&ub("s"))),
        "secondary compiler trapped",
    );
    assert_unexp(
        "def_s_ce",
        classify_case(&def, &rv1, &rv1, Some(&ce("s"))),
        "secondary compiler failed",
    );
    assert_unexp(
        "def_s_fuel",
        classify_case(&def, &rv1, &rv1, Some(&fuel)),
        "unexpected secondary compiler outcome",
    );
    assert_mismatch(
        "def_s_disagree",
        classify_case(&def, &rv1, &rv1, Some(&rv2)),
        "compiler legs disagreed",
    );
    assert_mismatch("def_pinned", classify_case(&def, &rv2, &rv2, None), "expected pinned value");
    assert_mismatch("def_lean_ub", classify_case(&def, &ub("fp"), &rv1, None), "false-positive UB");
    assert_unexp(
        "def_lean_unsup",
        classify_case(&def, &unsup(UnsupportedStage::Init, "u"), &rv1, None),
        "on defined case",
    );

    let ub_req = spec_for(CaseExpectation::StrictUb, None, true, None);
    let ub_lean = spec_for(CaseExpectation::StrictUb, None, false, None);
    assert_unexp(
        "ub_p_ce",
        classify_case(&ub_req, &ub("u"), &ce("c"), None),
        "primary compiler failed to compile strict_ub",
    );
    assert_unexp(
        "ub_s_ce",
        classify_case(&ub_req, &ub("u"), &rv1, Some(&ce("c"))),
        "secondary compiler failed to compile strict_ub",
    );
    assert_unexp(
        "ub_p_fuel",
        classify_case(&ub_req, &ub("u"), &fuel, None),
        "unexpected primary compiler outcome on strict_ub",
    );
    assert_unexp(
        "ub_s_fuel",
        classify_case(&ub_req, &ub("u"), &rv1, Some(&fuel)),
        "unexpected secondary compiler outcome on strict_ub",
    );
    assert_mismatch("ub_missed", classify_case(&ub_req, &rv1, &ub("t"), None), "unsound missed UB");
    assert_unexp("ub_vacuous", classify_case(&ub_req, &rv1, &rv1, None), "vacuous strict_ub case");
    assert_unexp("ub_not_fired", classify_case(&ub_req, &ub("u"), &rv1, None), "did not fire");
    assert_strict_ub(
        "ub_beyond",
        classify_case(&ub_lean, &ub("u"), &rv1, None),
        false,
        "beyond UBSan/ASan",
    );
    assert_strict_ub(
        "ub_sec_ok",
        classify_case(&ub_req, &ub("u"), &rv1, Some(&ub("s"))),
        true,
        "confirmed by compiler sanitizer",
    );
    assert_unexp(
        "ub_lean_unsup",
        classify_case(&ub_req, &unsup(UnsupportedStage::Step, "s"), &ub("u"), None),
        "on strict_ub case",
    );

    let exp_step =
        spec_for(CaseExpectation::ExpectedUnsupported, None, false, Some(UnsupportedStage::Step));
    assert_unexp(
        "eu_p_ce",
        classify_case(&exp_step, &unsup(UnsupportedStage::Step, "s"), &ce("c"), None),
        "primary compiler",
    );
    assert_unexp(
        "eu_s_ce",
        classify_case(&exp_step, &unsup(UnsupportedStage::Step, "s"), &rv1, Some(&ce("c"))),
        "secondary compiler",
    );
    assert_unexp(
        "eu_stage",
        classify_case(&exp_step, &unsup(UnsupportedStage::Init, "i"), &rv1, None),
        "expected Step",
    );
    assert_unexp("eu_ret", classify_case(&exp_step, &rv1, &rv1, None), "unexpectedly returned");
    assert_unexp(
        "eu_ub",
        classify_case(&exp_step, &ub("u"), &rv1, None),
        "unexpectedly faulted UB",
    );
}

#[test]
fn summary_and_compiler_leg_harness_edges() {
    let mk = |id: &str, verdict: Verdict| CaseReport {
        id: id.into(),
        category: Category::IntPromotionsAndWrap,
        language: Language::C11,
        expectation: CaseExpectation::Defined,
        verdict,
        lean_outcome: ret(CppScalarValue::Void),
        primary_compiler_outcome: ret(CppScalarValue::Void),
        secondary_compiler_outcome: None,
    };
    let passing = vec![
        mk("a", Verdict::DefinedMatch { value: CppScalarValue::Void }),
        mk("b", Verdict::StrictUbConfirmed { ubsan_confirmed: true, detail: "u".into() }),
        mk("b2", Verdict::StrictUbConfirmed { ubsan_confirmed: true, detail: "u2".into() }),
        mk("c", Verdict::StrictUbConfirmed { ubsan_confirmed: false, detail: "l".into() }),
        mk(
            "d",
            Verdict::ExpectedUnsupported { stage: UnsupportedStage::Lowering, detail: "x".into() },
        ),
    ];
    let pass_sum = SuiteSummary::from_cases(&passing);
    assert!(pass_sum.all_passed());
    let mut all = passing;
    all.push(mk("e", Verdict::DefinedMismatch { detail: "m".into() }));
    all.push(mk("f", Verdict::UnexpectedError { detail: "err".into() }));
    let full = SuiteSummary::from_cases(&all);
    assert!(!full.all_passed());
    let counts = [
        full.total,
        full.passed,
        full.failed,
        full.defined_match,
        full.defined_mismatch,
        full.strict_ub_confirmed,
        full.strict_ub_ubsan_confirmed,
        full.strict_ub_lean_beyond_ubsan,
        full.expected_unsupported,
        full.unexpected_error,
    ];
    assert_eq!(counts, [7, 5, 2, 1, 1, 3, 2, 1, 1, 1]);

    let c_void = render_harness(&case_stub(Language::C11, ReturnType::Void, vec![])).unwrap();
    assert!(c_void.contains("#include <stdio.h>"));
    assert!(c_void.contains("  printf(\"ANNEAL_CPP_DIFF_RET:void\\n\")"));
    let cpp_case =
        case_stub(Language::Cpp20, ReturnType::Bool, vec![CppScalarValue::bool_val(true)]);
    let cpp_bool = render_harness(&cpp_case).unwrap();
    assert!(cpp_bool.contains("#include <cstdio>"));
    assert!(cpp_bool.contains("  std::printf(\"ANNEAL_CPP_DIFF_RET:bool:%s\\n\""));
    assert!(cpp_bool.contains("entry_fn(1)"));

    let checks = [
        (ReturnType::I8, "int8_t ret =", "int:w8:signed:%\" PRIu8", "(uint8_t)ret"),
        (ReturnType::U8, "uint8_t ret =", "int:w8:unsigned:%\" PRIu8", ", ret"),
        (ReturnType::U16, "uint16_t ret =", "int:w16:unsigned:%\" PRIu16", ", ret"),
        (ReturnType::I32, "int32_t ret =", "int:w32:signed:%\" PRIu32", "(uint32_t)ret"),
        (ReturnType::U32, "uint32_t ret =", "int:w32:unsigned:%\" PRIu32", ", ret"),
        (ReturnType::I64, "int64_t ret =", "int:w64:signed:%\" PRIu64", "(uint64_t)ret"),
        (ReturnType::U64, "uint64_t ret =", "int:w64:unsigned:%\" PRIu64", ", ret"),
    ];
    for (rty, decl, tag, arg) in checks {
        let h = render_harness(&case_stub(Language::C11, rty, vec![])).unwrap();
        assert!(h.contains(decl) && h.contains(tag) && h.contains(arg), "bad {rty:?}:\n{h}");
    }
}

#[cfg(unix)]
#[test]
fn classify_run_output_unix_exit_and_signal_edges() {
    use std::{
        os::unix::process::ExitStatusExt,
        process::{ExitStatus, Output},
    };
    let mk_out = |raw: i32, out: &str, err: &str| Output {
        status: ExitStatus::from_raw(raw),
        stdout: out.as_bytes().to_vec(),
        stderr: err.as_bytes().to_vec(),
    };
    let ok_out = mk_out(0, "ANNEAL_CPP_DIFF_RET:int:w32:signed:42\n", "");
    assert_eq!(classify_run_output(&ok_out), ret(CppScalarValue::i32(42)));
    assert_ub_or_err("sig11", classify_run_output(&mk_out(11, "", "")), true, "signal 11");
    assert_ub_or_err("sig9", classify_run_output(&mk_out(9, "", "killed")), false, "non-UB signal");
    let ubsan_err = "runtime error: signed integer overflow";
    assert_ub_or_err("ubsan", classify_run_output(&mk_out(1 << 8, "", ubsan_err)), true, "runtime");
    let asan_init = "Shadow memory range interleaves";
    assert_ub_or_err(
        "asan_init",
        classify_run_output(&mk_out(1 << 8, "", asan_init)),
        false,
        "startup",
    );
}

#[cfg(unix)]
fn assert_ub_or_err(label: &str, outcome: LegOutcome, expect_ub: bool, needle: &str) {
    match (expect_ub, outcome) {
        (true, LegOutcome::UndefinedBehavior { detail }) => {
            assert!(detail.contains(needle), "[{label}] missing {needle:?} in {detail:?}");
        }
        (false, LegOutcome::ToolError { detail }) => {
            assert!(detail.contains(needle), "[{label}] missing {needle:?} in {detail:?}");
        }
        (_, other) => panic!("[{label}] unexpected outcome {other:?}"),
    }
}

#[test]
fn default_corpus_char_signedness_and_bitfield_invariants() {
    let corpus = default_corpus();
    assert!(corpus.len() >= 45);
    for c in &corpus {
        c.validate().unwrap_or_else(|e| panic!("invalid case {}: {e}", c.id));
    }
    let signed_c = corpus.iter().find(|c| c.id == "c11_signed_char_negative").unwrap();
    let unsigned_c = corpus.iter().find(|c| c.id == "c11_unsigned_char_positive").unwrap();
    assert!(signed_c.all_flags().iter().any(|f| f == "-fsigned-char"));
    assert_eq!(signed_c.expected_return, Some(CppScalarValue::i32(-1)));
    assert!(unsigned_c.all_flags().iter().any(|f| f == "-funsigned-char"));
    assert_eq!(unsigned_c.expected_return, Some(CppScalarValue::i32(255)));

    let bf_u = corpus.iter().find(|c| c.id == "c11_bitfield_unsigned_trunc").unwrap();
    let bf_s = corpus.iter().find(|c| c.id == "c11_bitfield_signed_sign_ext").unwrap();
    let bf_pad = corpus.iter().find(|c| c.id == "c11_bitfield_padded_init_unsupported").unwrap();
    assert_eq!(bf_u.category, Category::Bitfields);
    assert_eq!(bf_u.expected_return, Some(CppScalarValue::u32(201)));
    assert_eq!(bf_s.expected_return, Some(CppScalarValue::i32(-38)));
    assert_eq!(bf_pad.expectation, CaseExpectation::ExpectedUnsupported);
    assert_eq!(bf_pad.expected_unsupported_stage, Some(UnsupportedStage::Step));
}
