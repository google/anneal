// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case coverage for `anneal_cpp_diff`: C11/C++20 `render_harness` scalar
//! formatters, `classify_exit` signal/stderr/exit-code formatting,
//! `CorpusCase::validate` metadata rules, and `verdict` parser/renderer edges.

#![forbid(unsafe_code)]

use anneal_cpp_diff::{
    compiler_leg::{classify_exit, render_harness, COMPILER_RESULT_PREFIX},
    corpus::{Category, CorpusCase, Language, ReturnType},
    verdict::{CaseExpectation, CppIntWidth, CppScalarValue, CppSign, LegOutcome},
};

fn base_case(return_type: ReturnType, expected_return: Option<CppScalarValue>) -> CorpusCase {
    CorpusCase {
        id: "test_case_0".to_owned(),
        category: Category::IntPromotionsAndWrap,
        language: Language::C11,
        entry: "fn_entry".to_owned(),
        return_type,
        args: vec![],
        extra_flags: vec![],
        expectation: CaseExpectation::Defined,
        expected_return,
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: "synthetic case".to_owned(),
        source: "void fn_entry(void) {}".to_owned(),
    }
}

#[test]
fn render_harness_emits_void_bool_i8_u16_i64_and_u64_tags() {
    let mut c_void = base_case(ReturnType::Void, Some(CppScalarValue::Void));
    c_void.args = vec![CppScalarValue::i32(7)];
    c_void.source = "void fn_entry(int32_t x) { (void)x; }".to_owned();
    let h_void = render_harness(&c_void).expect("void harness renders");
    assert!(h_void.contains("\n  fn_entry(((int32_t)(7)));\n"), "missing call in:\n{h_void}");
    assert!(
        h_void.contains(&format!("printf(\"{COMPILER_RESULT_PREFIX}void\\n\");")),
        "missing void tag in:\n{h_void}"
    );

    let c_bool = base_case(ReturnType::Bool, Some(CppScalarValue::bool_val(true)));
    let h_bool = render_harness(&c_bool).expect("bool harness renders");
    assert!(
        h_bool.contains(&format!(
            "printf(\"{COMPILER_RESULT_PREFIX}bool:%s\\n\", ret ? \"true\" : \"false\");"
        )),
        "missing bool printf in:\n{h_bool}"
    );

    let mut c_i8 = base_case(ReturnType::I8, None);
    c_i8.language = Language::Cpp20;
    let h_i8 = render_harness(&c_i8).expect("i8 harness renders");
    assert!(
        h_i8.contains(&format!(
            "std::printf(\"{COMPILER_RESULT_PREFIX}int:w8:signed:%\" PRIu8 \"\\n\", (uint8_t)ret);"
        )),
        "missing i8 printf in:\n{h_i8}"
    );

    let h_u16 = render_harness(&base_case(ReturnType::U16, None)).expect("u16 harness renders");
    assert!(
        h_u16.contains(&format!(
            "printf(\"{COMPILER_RESULT_PREFIX}int:w16:unsigned:%\" PRIu16 \"\\n\", ret);"
        )),
        "missing u16 printf in:\n{h_u16}"
    );

    let h_i64 = render_harness(&base_case(ReturnType::I64, None)).expect("i64 harness renders");
    assert!(
        h_i64.contains(&format!(
            "printf(\"{COMPILER_RESULT_PREFIX}int:w64:signed:%\" PRIu64 \"\\n\", (uint64_t)ret);"
        )),
        "missing i64 printf in:\n{h_i64}"
    );

    let h_u64 = render_harness(&base_case(ReturnType::U64, None)).expect("u64 harness renders");
    assert!(
        h_u64.contains(&format!(
            "printf(\"{COMPILER_RESULT_PREFIX}int:w64:unsigned:%\" PRIu64 \"\\n\", ret);"
        )),
        "missing u64 printf in:\n{h_u64}"
    );
}

#[test]
fn classify_exit_formats_ub_signal_stderr_and_exit_code() {
    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly",
        target_os = "solaris",
        target_os = "illumos",
        target_os = "aix",
        target_os = "hurd",
    ))]
    {
        assert_eq!(
            classify_exit(None, Some(11), "", "   "),
            LegOutcome::UndefinedBehavior { detail: "terminated by signal 11".to_owned() }
        );
        assert_eq!(
            classify_exit(None, Some(11), "", "\n  null deref trap\nsecond line\n"),
            LegOutcome::UndefinedBehavior {
                detail: "terminated by signal 11: null deref trap".to_owned()
            }
        );
    }

    match classify_exit(Some(42), None, "", "unexpected exit stderr") {
        LegOutcome::ToolError { detail } => {
            assert!(detail.contains("exit code 42"), "missing exit code in `{detail}`");
            assert!(detail.contains("unexpected exit stderr"), "missing stderr in `{detail}`");
        }
        other => panic!("expected ToolError for non-zero exit code, got {other:?}"),
    }
}

#[test]
fn corpus_case_validate_checks_entry_source_and_void_bool_returns() {
    let ok_void = base_case(ReturnType::Void, Some(CppScalarValue::Void));
    assert!(ok_void.validate().is_ok());

    let mut ok_bool = base_case(ReturnType::Bool, Some(CppScalarValue::bool_val(false)));
    ok_bool.entry = "valid_entry_1".to_owned();
    assert!(ok_bool.validate().is_ok());

    let mut empty_entry = ok_void.clone();
    empty_entry.entry.clear();
    let err = empty_entry.validate().unwrap_err();
    assert!(err.contains("invalid entry"), "got: {err}");

    let mut bad_entry = ok_void.clone();
    bad_entry.entry = "bad-ident".to_owned();
    let err = bad_entry.validate().unwrap_err();
    assert!(err.contains("invalid entry"), "got: {err}");

    let mut blank_src = ok_void;
    blank_src.source = "   \n\t  ".to_owned();
    let err = blank_src.validate().unwrap_err();
    assert!(err.contains("empty source"), "got: {err}");
}

#[test]
fn verdict_scalar_width_sign_and_void_lean_rendering_edges() {
    assert_eq!(CppIntWidth::parse_lean_name("CppIntWidth.w128"), Ok(CppIntWidth::W128));
    assert_eq!(CppIntWidth::parse_lean_name("w128"), Ok(CppIntWidth::W128));
    let err = CppIntWidth::parse_lean_name("w99").unwrap_err();
    assert!(err.contains("unknown Lean CppIntWidth"), "got: {err}");

    assert_eq!(CppSign::parse_lean_name("Signedness.unsigned"), Ok(CppSign::Unsigned));
    let err = CppSign::parse_lean_name("Signedness.weird").unwrap_err();
    assert!(err.contains("unknown Lean Signedness"), "got: {err}");

    assert_eq!(CppScalarValue::Void.to_lean_val(), ".void");
}
