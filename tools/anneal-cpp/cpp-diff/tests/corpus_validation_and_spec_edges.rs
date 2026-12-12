// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Corpus validation, metadata, flags, and verdict-spec edge tests for
//! `anneal-cpp-diff`.

use std::{collections::BTreeSet, path::PathBuf};

use anneal_cpp_diff::{
    compiler_leg::CompilerLegConfig,
    corpus::{default_corpus, Category, CorpusCase, Language, ReturnType},
    lean_driver::LeanLegConfig,
    run_suite,
    verdict::{CaseExpectation, CppIntWidth, CppScalarValue, CppSign, UnsupportedStage},
    SuiteConfig,
};

fn base_case(id: &str) -> CorpusCase {
    CorpusCase {
        id: id.to_owned(),
        category: Category::IntPromotionsAndWrap,
        language: Language::C11,
        entry: "entry_fn".to_owned(),
        return_type: ReturnType::I32,
        args: vec![],
        extra_flags: vec![],
        expectation: CaseExpectation::Defined,
        expected_return: Some(CppScalarValue::i32(0)),
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: "synthetic validation case".to_owned(),
        source: "int entry_fn(void) { return 0; }".to_owned(),
    }
}

fn assert_invalid(case: &CorpusCase, needle: &str) {
    let err = case.validate().expect_err("expected validation failure");
    assert!(err.contains(needle), "missing `{needle}` in `{err}`");
}

#[test]
fn language_return_type_and_serde_roundtrip_edges() {
    assert_eq!(Language::C11.extension(), "c");
    assert_eq!(Language::Cpp20.extension(), "cpp");
    assert_eq!(Language::C11.default_flags(), &["-std=c11", "-fno-strict-aliasing"]);
    assert_eq!(
        Language::Cpp20.default_flags(),
        &["-std=c++20", "-fno-exceptions", "-fno-strict-aliasing"]
    );

    let rt_rows = [
        (ReturnType::Void, "void", None),
        (ReturnType::Bool, "bool", None),
        (ReturnType::I8, "int8_t", Some((CppIntWidth::W8, CppSign::Signed))),
        (ReturnType::U8, "uint8_t", Some((CppIntWidth::W8, CppSign::Unsigned))),
        (ReturnType::U16, "uint16_t", Some((CppIntWidth::W16, CppSign::Unsigned))),
        (ReturnType::I32, "int32_t", Some((CppIntWidth::W32, CppSign::Signed))),
        (ReturnType::U32, "uint32_t", Some((CppIntWidth::W32, CppSign::Unsigned))),
        (ReturnType::I64, "int64_t", Some((CppIntWidth::W64, CppSign::Signed))),
        (ReturnType::U64, "uint64_t", Some((CppIntWidth::W64, CppSign::Unsigned))),
    ];
    for (rt, c_ty, spec) in rt_rows {
        assert_eq!((rt.c_type(), rt.int_spec()), (c_ty, spec));
        let json = serde_json::to_string(&rt).unwrap();
        assert_eq!(serde_json::from_str::<ReturnType>(&json).unwrap(), rt);
    }

    let cats = [
        Category::IntPromotionsAndWrap,
        Category::CharSignedness,
        Category::Shifts,
        Category::DivisionAndModulo,
        Category::Bitfields,
        Category::StructPaddingAndUninit,
        Category::PointersAndBounds,
        Category::ControlFlowShortCircuit,
        Category::ConstQualifiers,
        Category::Cpp20Features,
        Category::SsenfAndPolicyBoundaries,
        Category::UbWitnesses,
    ];
    for cat in cats {
        let json = serde_json::to_string(&cat).unwrap();
        assert_eq!(serde_json::from_str::<Category>(&json).unwrap(), cat);
    }

    let mut c = base_case("rt_case");
    c.language = Language::Cpp20;
    c.extra_flags = vec!["-fwrapv".into()];
    c.expected_unsupported_stage = Some(UnsupportedStage::Lowering);
    c.expectation = CaseExpectation::ExpectedUnsupported;
    c.expected_return = None;
    let raw = serde_json::to_string(&c).unwrap();
    assert!(raw.contains("\"cpp20\""));
    let decoded: CorpusCase = serde_json::from_str(&raw).unwrap();
    assert_eq!(
        (decoded.id, decoded.language, decoded.expected_unsupported_stage),
        ("rt_case".to_owned(), Language::Cpp20, Some(UnsupportedStage::Lowering))
    );
}

#[test]
fn corpus_case_flags_verdict_spec_and_positive_validate_edges() {
    let mut c11 = base_case("A0_valid");
    c11.entry = "_entry_1".to_owned();
    c11.extra_flags = vec!["-fwrapv".into(), "-fsigned-char".into()];
    assert_eq!(
        c11.all_flags(),
        vec!["-std=c11", "-fno-strict-aliasing", "-fwrapv", "-fsigned-char"]
    );
    let vs1 = c11.verdict_spec();
    assert_eq!(vs1.expectation, CaseExpectation::Defined);
    assert_eq!(vs1.expected_return, Some(&CppScalarValue::i32(0)));
    assert!(!vs1.ubsan_detectable);
    assert_eq!(vs1.expected_unsupported_stage, None);
    c11.validate().unwrap();

    let mut cpp = base_case("cpp_ub");
    cpp.language = Language::Cpp20;
    cpp.expectation = CaseExpectation::StrictUb;
    cpp.expected_return = None;
    cpp.ubsan_detectable = true;
    assert_eq!(cpp.all_flags(), vec!["-std=c++20", "-fno-exceptions", "-fno-strict-aliasing"]);
    let vs2 = cpp.verdict_spec();
    assert_eq!(
        (vs2.expectation, vs2.expected_return, vs2.ubsan_detectable),
        (CaseExpectation::StrictUb, None, true)
    );
    cpp.validate().unwrap();

    let mut unsup = base_case("unsup_step");
    unsup.expectation = CaseExpectation::ExpectedUnsupported;
    unsup.expected_return = None;
    unsup.expected_unsupported_stage = Some(UnsupportedStage::Step);
    assert_eq!(unsup.verdict_spec().expected_unsupported_stage, Some(UnsupportedStage::Step));
    unsup.validate().unwrap();

    let valid_pairs = [
        (ReturnType::Void, CppScalarValue::Void),
        (ReturnType::Bool, CppScalarValue::bool_val(true)),
        (ReturnType::I8, CppScalarValue::i8(-1)),
        (ReturnType::U8, CppScalarValue::u8(200)),
        (ReturnType::U16, CppScalarValue::u16(500)),
        (ReturnType::I32, CppScalarValue::i32(-42)),
        (ReturnType::U32, CppScalarValue::u32(42)),
        (ReturnType::I64, CppScalarValue::i64(i64::MIN)),
        (ReturnType::U64, CppScalarValue::u64(u64::MAX)),
    ];
    for (rt, val) in valid_pairs {
        let mut ok = base_case("ok_ret");
        ok.return_type = rt;
        ok.expected_return = Some(val);
        ok.validate().unwrap();
    }
    let mut no_exp = base_case("ok_no_exp");
    no_exp.expected_return = None;
    no_exp.validate().unwrap();
}

#[test]
fn corpus_case_validate_and_run_suite_rejection_edges() {
    for bad_id in ["", "0abc", "_abc", "a-b", "a b"] {
        let c = base_case(bad_id);
        assert_invalid(&c, "invalid case id");
    }
    for bad_entry in ["", "fn-1", "fn 1"] {
        let mut c = base_case("bad_ent");
        c.entry = bad_entry.to_owned();
        assert_invalid(&c, "has invalid entry");
    }
    for bad_src in ["", "   \n\t  "] {
        let mut c = base_case("bad_src");
        c.source = bad_src.to_owned();
        assert_invalid(&c, "has empty source");
    }
    for exp in [CaseExpectation::StrictUb, CaseExpectation::ExpectedUnsupported] {
        let mut c = base_case("bad_exp");
        c.expectation = exp;
        c.expected_return = Some(CppScalarValue::i32(1));
        assert_invalid(&c, "sets expected_return but expectation is");
    }

    let bad_ret_pairs = [
        (ReturnType::Void, CppScalarValue::bool_val(false)),
        (ReturnType::Void, CppScalarValue::i32(0)),
        (ReturnType::Bool, CppScalarValue::Void),
        (ReturnType::Bool, CppScalarValue::u8(1)),
        (ReturnType::I8, CppScalarValue::u8(1)),
        (ReturnType::U8, CppScalarValue::i8(1)),
        (ReturnType::U16, CppScalarValue::u32(1)),
        (ReturnType::I32, CppScalarValue::u32(1)),
        (ReturnType::I32, CppScalarValue::i64(1)),
        (ReturnType::U32, CppScalarValue::i32(1)),
        (ReturnType::I64, CppScalarValue::u64(1)),
        (ReturnType::U64, CppScalarValue::i64(1)),
    ];
    for (rt, val) in bad_ret_pairs {
        let mut c = base_case("bad_ret");
        c.return_type = rt;
        c.expected_return = Some(val);
        assert_invalid(&c, "disagrees with return_type");
    }

    let cfg = SuiteConfig {
        lean: LeanLegConfig {
            repo_root: PathBuf::from("/nonexistent/repo"),
            clang_dump: PathBuf::from("/nonexistent/clang-dump"),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            lean_cache_dir: None,
            fuel: 100,
            batch_size: 8,
        },
        primary_compiler: CompilerLegConfig {
            label: "clang".into(),
            c_compiler: PathBuf::from("/nonexistent/clang"),
            cxx_compiler: PathBuf::from("/nonexistent/clang++"),
            enable_asan: false,
        },
        secondary_compiler: None,
        keep_temp: false,
    };
    let err_invalid = run_suite(&cfg, &[base_case("1bad")]).unwrap_err();
    assert!(err_invalid.contains("invalid case id"), "{err_invalid}");
    let err_dup = run_suite(&cfg, &[base_case("dup_id"), base_case("dup_id")]).unwrap_err();
    assert!(err_dup.contains("duplicate corpus case id"), "{err_dup}");
}

#[test]
fn default_corpus_flags_stages_and_beyond_ubsan_invariants() {
    let cases = default_corpus();
    let mut stages = BTreeSet::new();
    let mut flags_seen = BTreeSet::new();
    let mut beyond_ubsan = 0usize;
    let mut defined_with_exp = 0usize;

    for c in &cases {
        c.validate().unwrap();
        let all = c.all_flags();
        let def = c.language.default_flags();
        assert_eq!(&all[..def.len()], def);
        assert_eq!(&all[def.len()..], c.extra_flags.as_slice());
        for f in &c.extra_flags {
            flags_seen.insert(f.as_str());
        }
        let vs = c.verdict_spec();
        assert_eq!(vs.expectation, c.expectation);
        assert_eq!(vs.expected_return, c.expected_return.as_ref());
        assert_eq!(vs.ubsan_detectable, c.ubsan_detectable);
        assert_eq!(vs.expected_unsupported_stage, c.expected_unsupported_stage);

        match c.expectation {
            CaseExpectation::Defined => {
                if c.expected_return.is_some() {
                    defined_with_exp += 1;
                }
            }
            CaseExpectation::StrictUb => {
                assert!(c.expected_return.is_none());
                if !c.ubsan_detectable {
                    beyond_ubsan += 1;
                }
            }
            CaseExpectation::ExpectedUnsupported => {
                assert!(c.expected_return.is_none());
                if let Some(st) = c.expected_unsupported_stage {
                    stages.insert(format!("{st:?}"));
                }
            }
        }
    }

    assert!(defined_with_exp >= 20, "defined_with_exp={defined_with_exp}");
    assert!(beyond_ubsan >= 3, "beyond_ubsan={beyond_ubsan}");
    assert!(stages.contains("Lowering") && stages.contains("Init") && stages.contains("Step"));
    for f in ["-fwrapv", "-fsigned-char", "-funsigned-char", "-fstrict-aliasing"] {
        assert!(flags_seen.contains(f), "missing {f}");
    }
}
