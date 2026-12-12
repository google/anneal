// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-cpp-diff` return-type and language helpers,
//! `W16`/`W128` width conversions, `CorpusCase` and `run_suite` validation,
//! batch driver result prefixes, UBSan header detection, compiler sanitizer
//! flags, and `--fuel`/`--batch-size` CLI error handling.

#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_cpp_diff::{
    compiler_leg::{detect_sanitizer_ub, render_harness, run_compiler_case, CompilerLegConfig},
    corpus::{default_corpus, Category, CorpusCase, Language, ReturnType},
    lean_driver::{try_render_batch_driver, LeanLegConfig, PreparedLeanCase, LEAN_RESULT_PREFIX},
    run_suite,
    verdict::{
        CaseExpectation, CppIntWidth, CppScalarValue, CppSign, LegOutcome, UnsupportedStage,
    },
    SuiteConfig,
};

static NONCE: AtomicU64 = AtomicU64::new(0);

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Self {
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let pid = std::process::id();
        for _ in 0..16 {
            let seq = NONCE.fetch_add(1, Ordering::Relaxed);
            let dir = env::temp_dir().join(format!("cpp-diff-rt-{tag}-{pid}-{ns}-{seq}"));
            if fs::create_dir(&dir).is_ok() {
                return Self(dir);
            }
        }
        panic!("failed to create scoped temp dir for {tag}");
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScopedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn base_c11_case(return_type: ReturnType, expected_return: Option<CppScalarValue>) -> CorpusCase {
    CorpusCase {
        id: "return_type_edge_case".to_owned(),
        category: Category::IntPromotionsAndWrap,
        language: Language::C11,
        entry: "entry_fn".to_owned(),
        return_type,
        args: Vec::new(),
        extra_flags: Vec::new(),
        expectation: CaseExpectation::Defined,
        expected_return,
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: "synthetic return type edge case".to_owned(),
        source: "#include <stdint.h>\nint32_t entry_fn(void) { return 0; }\n".to_owned(),
    }
}

#[test]
fn corpus_case_validation_rejects_empty_source_and_mismatched_expected_return() {
    let mut empty_src = base_c11_case(ReturnType::I32, Some(CppScalarValue::i32(0)));
    empty_src.source = "   \n\t  ".to_owned();
    let err = empty_src.validate().expect_err("whitespace-only source must be rejected");
    assert!(err.contains("source"), "unexpected validation error: {err}");

    let mut non_defined_with_ret = base_c11_case(ReturnType::I32, Some(CppScalarValue::i32(0)));
    non_defined_with_ret.expectation = CaseExpectation::StrictUb;
    let err = non_defined_with_ret
        .validate()
        .expect_err("StrictUb case with expected_return must be rejected");
    assert!(err.contains("expected_return"), "unexpected validation error: {err}");

    let mut unsup_with_ret = base_c11_case(ReturnType::I32, Some(CppScalarValue::i32(0)));
    unsup_with_ret.expectation = CaseExpectation::ExpectedUnsupported;
    unsup_with_ret.expected_unsupported_stage = Some(UnsupportedStage::Lowering);
    let err = unsup_with_ret
        .validate()
        .expect_err("ExpectedUnsupported case with expected_return must be rejected");
    assert!(err.contains("expected_return"), "unexpected validation error: {err}");

    let wrong_type = base_c11_case(ReturnType::I32, Some(CppScalarValue::bool_val(true)));
    let err = wrong_type
        .validate()
        .expect_err("expected_return mismatched against ReturnType must be rejected");
    assert!(err.contains("expected_return"), "unexpected validation error: {err}");

    let wrong_width = base_c11_case(ReturnType::U16, Some(CppScalarValue::i32(1)));
    assert!(wrong_width.validate().is_err());
}

#[test]
fn run_suite_validates_cases_before_invoking_tools() {
    let mut bad = base_c11_case(ReturnType::I32, Some(CppScalarValue::i32(0)));
    bad.source.clear();
    let cfg = SuiteConfig {
        lean: LeanLegConfig {
            repo_root: PathBuf::from("/nonexistent-repo"),
            clang_dump: PathBuf::from("/nonexistent-clang-dump"),
            lean_bin: PathBuf::from("/nonexistent-lean"),
            lean_cache_dir: None,
            fuel: 100,
            batch_size: 4,
        },
        primary_compiler: CompilerLegConfig {
            label: "primary".to_owned(),
            c_compiler: PathBuf::from("/nonexistent-cc"),
            cxx_compiler: PathBuf::from("/nonexistent-cxx"),
            enable_asan: true,
        },
        secondary_compiler: None,
        keep_temp: false,
    };
    let err = run_suite(&cfg, &[bad]).expect_err("run_suite must validate cases upfront");
    assert!(err.contains("source"), "expected validation error, got: {err}");
}

#[test]
fn language_flags_extensions_and_default_corpus_const_cases() {
    assert_eq!(Language::C11.extension(), "c");
    assert_eq!(Language::Cpp20.extension(), "cpp");
    assert_eq!(Language::C11.default_flags(), &["-std=c11", "-fno-strict-aliasing"]);
    assert_eq!(
        Language::Cpp20.default_flags(),
        &["-std=c++20", "-fno-exceptions", "-fno-strict-aliasing"]
    );

    let corpus = default_corpus();
    let const_cases: Vec<&CorpusCase> =
        corpus.iter().filter(|c| c.category == Category::ConstQualifiers).collect();
    assert!(
        const_cases.len() >= 3,
        "expected const_cases helper entries in default_corpus, got {}",
        const_cases.len()
    );
    assert!(
        const_cases.iter().any(|c| c.id == "c11_const_local_read"),
        "missing c11_const_local_read from default_corpus"
    );
}

#[test]
fn return_types_and_width_helpers_match_c_and_lean_encodings() {
    let cases = [
        (ReturnType::I8, "int8_t", "int8_t entry_fn(void) { return -1; }\n"),
        (ReturnType::U8, "uint8_t", "uint8_t entry_fn(void) { return 1; }\n"),
        (ReturnType::U16, "uint16_t", "uint16_t entry_fn(void) { return 2; }\n"),
        (ReturnType::I64, "int64_t", "int64_t entry_fn(void) { return -3; }\n"),
        (ReturnType::U64, "uint64_t", "uint64_t entry_fn(void) { return 4; }\n"),
    ];
    for (rt, expected_c_ty, src) in cases {
        assert_eq!(rt.c_type(), expected_c_ty);
        let mut c = base_c11_case(rt, None);
        c.source = format!("#include <stdint.h>\n{src}");
        let harness = render_harness(&c).expect("render_harness succeeds");
        let decl = format!("{expected_c_ty} ret = entry_fn();");
        assert!(harness.contains(&decl), "missing `{decl}` in harness:\n{harness}");
    }

    assert_eq!(CppIntWidth::W16.lean_ctor(), ".w16");
    assert_eq!(CppIntWidth::W128.lean_ctor(), ".w128");
    assert_eq!(CppIntWidth::W128.bits(), 128);
    assert_eq!(CppIntWidth::W128.mask(), u128::MAX);
    assert_eq!(
        CppIntWidth::parse_lean_name("Trusted.CppAst.CppIntWidth.w128"),
        Ok(CppIntWidth::W128)
    );

    let val_u16 =
        CppScalarValue::Int { width: CppIntWidth::W16, sign: CppSign::Unsigned, unsigned_bits: 7 };
    assert_eq!(val_u16.try_to_lean_val().as_deref(), Ok(".int .w16 .unsigned 7"));

    let val_u128 =
        CppScalarValue::Int { width: CppIntWidth::W128, sign: CppSign::Unsigned, unsigned_bits: 9 };
    assert_eq!(val_u128.try_to_lean_val().as_deref(), Ok(".int .w128 .unsigned 9"));

    let parsed = CppScalarValue::parse_tagged("int:.w128:.unsigned:42").expect("parse w128");
    assert_eq!(
        parsed,
        CppScalarValue::Int {
            width: CppIntWidth::W128,
            sign: CppSign::Unsigned,
            unsigned_bits: 42,
        }
    );
}

#[test]
fn batch_driver_prints_result_prefix_and_ubsan_header_is_detected() {
    let cases = [PreparedLeanCase {
        case_id: "sample_case_id".to_owned(),
        module_name: "AnnealTest.Sample".to_owned(),
        args: vec![CppScalarValue::i32(5)],
    }];
    let driver = try_render_batch_driver(&cases, 128).expect("render batch driver");
    let expected_line = format!("IO.println s!\"{LEAN_RESULT_PREFIX}sample_case_id:");
    assert!(driver.contains(&expected_line), "missing `{expected_line}` in driver");

    let ubsan_only = "==99==ERROR: UndefinedBehaviorSanitizer: undefined-behavior test.c:1:1\n";
    let detected = detect_sanitizer_ub(ubsan_only).expect("standalone UBSan header must trigger");
    assert!(detected.contains("UndefinedBehaviorSanitizer"), "unexpected match: {detected}");
}

#[test]
fn cli_rejects_malformed_fuel_and_batch_size_values() {
    let bin = env!("CARGO_BIN_EXE_anneal-cpp-diff");

    let bad_fuel = Command::new(bin)
        .args(["--list", "--fuel", "not_a_number"])
        .output()
        .expect("spawn anneal-cpp-diff for --fuel");
    assert_eq!(bad_fuel.status.code(), Some(2), "malformed --fuel must exit 2");
    let stderr = String::from_utf8_lossy(&bad_fuel.stderr);
    assert!(
        stderr.contains("invalid --fuel \"not_a_number\""),
        "expected malformed --fuel diagnostic, got: {stderr}"
    );

    let bad_batch = Command::new(bin)
        .args(["--list", "--batch-size", "not_a_number"])
        .output()
        .expect("spawn anneal-cpp-diff for --batch-size");
    assert_eq!(bad_batch.status.code(), Some(2), "malformed --batch-size must exit 2");
    let stderr = String::from_utf8_lossy(&bad_batch.stderr);
    assert!(
        stderr.contains("invalid --batch-size \"not_a_number\""),
        "expected malformed --batch-size diagnostic, got: {stderr}"
    );
}

#[cfg(unix)]
#[test]
fn run_compiler_case_passes_no_sanitize_recover_flag() {
    use std::{io::Write as _, process::Stdio};

    let dir = ScopedDir::new("cc-flags");
    let log_path = dir.path().join("argv.log");
    let script_path = dir.path().join("fake_cc.sh");
    let body = format!(
        "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$*\" > '{}'\necho 'stub err' >&2\nexit 1\n",
        log_path.display()
    );
    let mut writer = Command::new("/bin/sh")
        .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh", script_path.to_str().expect("utf8")])
        .stdin(Stdio::piped())
        .spawn()
        .expect("spawn script writer");
    writer.stdin.take().expect("stdin").write_all(body.as_bytes()).expect("write script");
    assert!(writer.wait().expect("wait").success(), "script writer failed");

    let cfg = CompilerLegConfig {
        label: "stub".to_owned(),
        c_compiler: script_path.clone(),
        cxx_compiler: script_path,
        enable_asan: true,
    };
    let case = base_c11_case(ReturnType::I32, None);
    let outcome = run_compiler_case(&cfg, &case, dir.path());
    assert!(matches!(outcome, LegOutcome::CompileError { .. }), "got {outcome:?}");

    let logged = fs::read_to_string(&log_path).expect("read compiler argv log");
    assert!(
        logged.contains("-fno-sanitize-recover=all"),
        "expected -fno-sanitize-recover=all in compiler args: {logged}"
    );
    assert!(
        logged.contains("-fsanitize=undefined,address"),
        "expected ASan+UBSan flag in compiler args: {logged}"
    );
}
