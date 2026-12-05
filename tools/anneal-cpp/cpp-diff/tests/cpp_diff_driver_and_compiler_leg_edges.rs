// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_cpp_diff::{
    compiler_leg::{
        classify_exit, detect_sanitizer_ub, is_sanitizer_startup_error, render_harness,
        COMPILER_RESULT_PREFIX,
    },
    corpus::{default_corpus, Category, CorpusCase, Language, ReturnType},
    lean_driver::{
        absolutize_executable, absolutize_path, classify_lower_error, compute_trusted_cache_key,
        parse_driver_output, parse_single_payload, render_batch_driver, trusted_cache_is_fresh,
        PreparedLeanCase, LEAN_RESULT_PREFIX, TRUSTED_CACHE_STAMP_FILE, TRUSTED_CPP_MODULES,
    },
    verdict::{CaseExpectation, CppScalarValue, LegOutcome, UnsupportedStage},
};
use anneal_lower_cpp::LowerError;

static NEXT_TEMP_ID: AtomicU64 = AtomicU64::new(0);

struct ScratchDir {
    path: PathBuf,
}

impl ScratchDir {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let seq = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = env::temp_dir().join(format!("anneal-cpp-diff-{label}-{pid}-{nanos}-{seq}"));
        fs::create_dir_all(&path).unwrap();
        Self { path }
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn sample_case(
    language: Language,
    return_type: ReturnType,
    args: Vec<CppScalarValue>,
    source: &str,
) -> CorpusCase {
    CorpusCase {
        id: "sample_case".to_owned(),
        category: Category::IntPromotionsAndWrap,
        language,
        entry: "entry_fn".to_owned(),
        return_type,
        args,
        extra_flags: Vec::new(),
        expectation: CaseExpectation::Defined,
        expected_return: None,
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: "synthetic harness test".to_owned(),
        source: source.to_owned(),
    }
}

#[test]
fn compiler_leg_render_harness_languages_return_types_and_corpus() {
    // Check C11 vs C++20 headers, newline insertion, and arg errors.
    let c11_case = sample_case(
        Language::C11,
        ReturnType::Void,
        vec![CppScalarValue::i32(5), CppScalarValue::bool_val(true)],
        "void entry_fn(int32_t x, bool b) {}",
    );
    let c11_src = render_harness(&c11_case).unwrap();
    assert!(c11_src.contains("#include <inttypes.h>\n#include <stdbool.h>\n"));
    assert!(c11_src.contains("#include <stdint.h>\n#include <stdio.h>\n\n"));
    assert!(c11_src.contains("void entry_fn(int32_t x, bool b) {}\n\nint main(void) {\n"));
    assert!(c11_src.contains("  entry_fn(((int32_t)(5)), 1);\n"));
    assert!(c11_src.contains(&format!("  printf(\"{COMPILER_RESULT_PREFIX}void\\n\");\n")));
    assert!(!c11_src.contains("std::printf"));

    let cpp_body = "int32_t entry_fn() { return 1; }\n";
    let cpp_case = sample_case(Language::Cpp20, ReturnType::I32, vec![], cpp_body);
    let cpp_src = render_harness(&cpp_case).unwrap();
    assert!(cpp_src.contains("#include <cinttypes>\n#include <cstdint>\n#include <cstdio>\n\n"));
    assert!(!cpp_src.contains("<stdbool.h>"));
    assert!(cpp_src.contains("std::printf("));

    // Every ReturnType variant must emit its exact scalar tag format.
    let expected_formats = [
        (ReturnType::Void, "  entry_fn();", &format!("{COMPILER_RESULT_PREFIX}void\\n") as &str),
        (ReturnType::Bool, "bool ret = entry_fn();", "bool:%s"),
        (ReturnType::I8, "int8_t ret = entry_fn();", "int:w8:signed:%\" PRIu8 \""),
        (ReturnType::U8, "uint8_t ret = entry_fn();", "int:w8:unsigned:%\" PRIu8 \""),
        (ReturnType::U16, "uint16_t ret = entry_fn();", "int:w16:unsigned:%\" PRIu16 \""),
        (ReturnType::I32, "int32_t ret = entry_fn();", "int:w32:signed:%\" PRIu32 \""),
        (ReturnType::U32, "uint32_t ret = entry_fn();", "int:w32:unsigned:%\" PRIu32 \""),
        (ReturnType::I64, "int64_t ret = entry_fn();", "int:w64:signed:%\" PRIu64 \""),
        (ReturnType::U64, "uint64_t ret = entry_fn();", "int:w64:unsigned:%\" PRIu64 \""),
    ];
    for (ret_ty, decl_snippet, fmt_snippet) in expected_formats {
        let rendered = render_harness(&sample_case(Language::C11, ret_ty, vec![], "")).unwrap();
        assert!(rendered.contains(decl_snippet), "{ret_ty:?}: {rendered}");
        assert!(rendered.contains(fmt_snippet), "{ret_ty:?}: {rendered}");
    }

    let bad_arg = sample_case(Language::C11, ReturnType::I32, vec![CppScalarValue::Void], "");
    assert!(render_harness(&bad_arg).unwrap_err().contains("void cannot be passed"));

    // Check corpus IDs, both languages, all categories, and valid harnesses.
    let corpus = default_corpus();
    assert!(!corpus.is_empty());
    let mut seen_ids = BTreeSet::new();
    let mut categories = BTreeSet::new();
    let (mut saw_c11, mut saw_cpp20) = (false, false);
    for case in &corpus {
        case.validate().unwrap();
        assert!(seen_ids.insert(case.id.as_str()));
        categories.insert(format!("{:?}", case.category));
        saw_c11 |= case.language == Language::C11;
        saw_cpp20 |= case.language == Language::Cpp20;
        assert!(render_harness(case).is_ok(), "{}", case.id);
    }
    assert!(saw_c11 && saw_cpp20 && categories.len() == 12);
}

#[test]
fn compiler_leg_sanitizer_diagnostics_signals_and_exit_edges() {
    for startup_line in [
        "==1==Shadow memory range interleaves with mapping",
        "==1==ERROR: AddressSanitizer failed to allocate 0x1000",
        "Sanitizer: CHECK failed: common.cpp:10",
        "AddressSanitizer: failed to initialize shadow",
    ] {
        assert!(is_sanitizer_startup_error(startup_line), "{startup_line}");
        // Startup error overrides even a UB diagnostic on another line.
        let combined = format!("{startup_line}\nx.c:1: runtime error: signed overflow");
        assert_eq!(detect_sanitizer_ub(&combined), None);
        assert!(matches!(
            classify_exit(None, Some(6), "", &combined),
            LegOutcome::ToolError { detail } if detail.contains("sanitizer startup/internal")
        ));
    }
    assert!(!is_sanitizer_startup_error("normal warning: unused variable"));

    assert_eq!(
        detect_sanitizer_ub("note: ok\n  foo.c:9: runtime error: division by zero  \n"),
        Some("foo.c:9: runtime error: division by zero".to_owned())
    );
    assert_eq!(
        detect_sanitizer_ub("  ==9==ERROR: AddressSanitizer: use-after-poison  \n"),
        Some("==9==ERROR: AddressSanitizer: use-after-poison".to_owned())
    );
    assert_eq!(
        detect_sanitizer_ub("  ERROR: UndefinedBehaviorSanitizer: null-pointer  \n"),
        Some("ERROR: UndefinedBehaviorSanitizer: null-pointer".to_owned())
    );
    assert_eq!(detect_sanitizer_ub("benign compiler stderr"), None);

    // UB diagnostic wins even if exit_code happens to be Some(0).
    assert!(matches!(
        classify_exit(Some(0), None, "", "x.c:1: runtime error: shift exponent"),
        LegOutcome::UndefinedBehavior { detail } if detail.contains("runtime error:")
    ));

    // Hardware UB fault signals map to UndefinedBehavior; non-UB signals fail.
    for ub_sig in [4, 5, 7, 8, 11] {
        assert_eq!(
            classify_exit(None, Some(ub_sig), "", "  \n"),
            LegOutcome::UndefinedBehavior { detail: format!("terminated by signal {ub_sig}") }
        );
        assert_eq!(
            classify_exit(None, Some(ub_sig), "", "\n  fault line\nsecond line"),
            LegOutcome::UndefinedBehavior {
                detail: format!("terminated by signal {ub_sig}: fault line")
            }
        );
    }
    for non_ub_sig in [6, 9, 15] {
        assert!(matches!(
            classify_exit(None, Some(non_ub_sig), "", "killed"),
            LegOutcome::ToolError { detail }
                if detail.contains(&format!("non-UB signal (terminated by signal {non_ub_sig})"))
        ));
    }

    assert!(matches!(
        classify_exit(Some(1), None, "", "bad exit"),
        LegOutcome::ToolError { detail } if detail.contains("exit code 1")
    ));
    assert!(matches!(
        classify_exit(None, None, "", ""),
        LegOutcome::ToolError { detail } if detail.contains("abnormal termination")
    ));

    // Exit 0 handles noise, tagged scalars, bad tags, and missing prefix.
    let noisy_ok = format!("noise before\n{COMPILER_RESULT_PREFIX}int:w16:unsigned:513\n");
    assert_eq!(
        classify_exit(Some(0), None, &noisy_ok, ""),
        LegOutcome::Returned { value: CppScalarValue::u16(513) }
    );
    let bad_tag = format!("{COMPILER_RESULT_PREFIX}not_a_scalar\n");
    assert!(matches!(
        classify_exit(Some(0), None, &bad_tag, ""),
        LegOutcome::ToolError { detail } if detail.contains("failed to parse compiler output")
    ));
    assert!(matches!(
        classify_exit(Some(0), None, "plain stdout without marker\n", ""),
        LegOutcome::ToolError { detail }
            if detail.contains(&format!("harness succeeded without {COMPILER_RESULT_PREFIX}"))
    ));
}

#[test]
fn lean_driver_lower_error_batch_render_and_payload_parsing() {
    for err in [
        LowerError::UnsupportedLangPolicy { detail: "fast math".into() },
        LowerError::UnsequencedSideEffects { detail: "ssenf".into() },
        LowerError::UnsupportedConstruct { detail: "goto".into() },
    ] {
        assert!(matches!(
            classify_lower_error(&err),
            LegOutcome::Unsupported { stage: UnsupportedStage::Lowering, .. }
        ));
    }
    for err in [
        LowerError::Json { detail: "bad json".into() },
        LowerError::Schema { detail: "v0".into() },
        LowerError::AbiMismatch { detail: "sret".into() },
        LowerError::Malformed { detail: "dangling".into() },
    ] {
        assert!(matches!(
            classify_lower_error(&err),
            LegOutcome::ToolError { detail } if detail.contains("lower-cpp failed:")
        ));
    }

    let prepared = vec![
        PreparedLeanCase {
            case_id: "case_zero".to_owned(),
            module_name: "ModZero".to_owned(),
            args: vec![CppScalarValue::i32(7), CppScalarValue::bool_val(true)],
        },
        PreparedLeanCase {
            case_id: "case_one".to_owned(),
            module_name: "ModOne".to_owned(),
            args: vec![],
        },
    ];
    let driver = render_batch_driver(&prepared, 123);
    assert!(driver.contains("import Lean\nimport Trusted.CppSemantics\n"));
    assert!(driver.contains("import ModZero\nimport ModOne\n"));
    assert!(driver.contains(
        "private def query_0 : CppQuery := { args := [.int .w32 .signed 7, .bool true] }"
    ));
    assert!(driver.contains("private def query_1 : CppQuery := { args := [] }"));
    assert!(driver.contains("runCppProgram ``ModZero.program (mkConst ``query_0) 123"));
    assert!(driver.contains("runCppProgram ``ModOne.program (mkConst ``query_1) 123"));
    assert!(driver.contains(&format!("{LEAN_RESULT_PREFIX}case_zero:{{r_0}}")));
    assert!(driver.contains(&format!("{LEAN_RESULT_PREFIX}case_one:{{r_1}}")));

    assert!(matches!(
        parse_single_payload("  INIT_UB  "),
        LegOutcome::UndefinedBehavior { detail } if detail == "initCppState returned .undefined"
    ));
    assert!(matches!(
        parse_single_payload("INIT_UNSUPPORTED"),
        LegOutcome::Unsupported { stage: UnsupportedStage::Init, .. }
    ));
    assert_eq!(
        parse_single_payload("DONE:void:steps=42"),
        LegOutcome::Returned { value: CppScalarValue::Void }
    );
    assert_eq!(
        parse_single_payload("DONE:bool:true"),
        LegOutcome::Returned { value: CppScalarValue::bool_val(true) }
    );
    assert!(matches!(
        parse_single_payload("DONE:bogus"),
        LegOutcome::ToolError { detail } if detail.contains("failed to parse Lean return value")
    ));
    assert_eq!(
        parse_single_payload("FAULT:undefined:steps=9"),
        LegOutcome::UndefinedBehavior { detail: "evalStep faulted (undefined:steps=9)".into() }
    );
    assert!(matches!(
        parse_single_payload("FAULT:unsupported:steps=2"),
        LegOutcome::Unsupported { stage: UnsupportedStage::Step, .. }
    ));
    assert!(matches!(
        parse_single_payload("FAULT:other:bad"),
        LegOutcome::ToolError { detail } if detail.contains("unknown Lean fault payload:")
    ));
    assert_eq!(parse_single_payload("OUT_OF_FUEL: 99"), LegOutcome::OutOfFuel { fuel: 99 });
    assert_eq!(parse_single_payload("OUT_OF_FUEL:bad"), LegOutcome::OutOfFuel { fuel: 0 });
    assert!(matches!(
        parse_single_payload("BOGUS"),
        LegOutcome::ToolError { detail } if detail.contains("unexpected Lean driver payload:")
    ));

    let driver_stdout = format!(
        "unrelated line\n\
         {LEAN_RESULT_PREFIX}missing_colon_separator\n\
         {LEAN_RESULT_PREFIX}case_a:DONE:int:w8:unsigned:7:steps=1\n\
         {LEAN_RESULT_PREFIX}case_b:INIT_UB\n"
    );
    let parsed_map = parse_driver_output(&driver_stdout);
    assert_eq!(parsed_map.len(), 2);
    assert_eq!(
        parsed_map.get("case_a"),
        Some(&LegOutcome::Returned { value: CppScalarValue::u8(7) })
    );
    assert!(matches!(parsed_map.get("case_b"), Some(LegOutcome::UndefinedBehavior { .. })));
}

#[test]
fn lean_driver_path_resolution_and_trusted_cache_edges() {
    let cwd = Path::new("/work/cwd");
    assert_eq!(absolutize_path(Path::new("rel/dir"), cwd), PathBuf::from("/work/cwd/rel/dir"));
    assert_eq!(absolutize_path(Path::new("/abs/dir"), cwd), PathBuf::from("/abs/dir"));

    assert_eq!(absolutize_executable(Path::new("lean"), cwd), PathBuf::from("lean"));
    for (rel, joined) in
        [("./bin/lean", "/work/cwd/./bin/lean"), ("tools/lean", "/work/cwd/tools/lean")]
    {
        assert_eq!(absolutize_executable(Path::new(rel), cwd), PathBuf::from(joined));
    }
    assert_eq!(
        absolutize_executable(Path::new("/opt/bin/lean"), cwd),
        PathBuf::from("/opt/bin/lean")
    );

    let scratch = ScratchDir::new("cache-edges");
    let repo_root = scratch.path.join("repo");
    let cache_dir = scratch.path.join("cache");
    for module in TRUSTED_CPP_MODULES {
        let rel = module.replace('.', "/");
        let lean_src = repo_root.join("trusted/lean").join(format!("{rel}.lean"));
        fs::create_dir_all(lean_src.parent().unwrap()).unwrap();
        fs::write(&lean_src, format!("-- {module}\n")).unwrap();
        let olean_file = cache_dir.join(format!("{rel}.olean"));
        fs::create_dir_all(olean_file.parent().unwrap()).unwrap();
        fs::write(&olean_file, b"olean").unwrap();
    }

    // Without lean-toolchain, cache key is deterministic and trim-invariant.
    let key_base = compute_trusted_cache_key(&repo_root, "Lean 4.35.0").unwrap();
    assert_eq!(key_base, compute_trusted_cache_key(&repo_root, "  Lean 4.35.0 \n").unwrap());
    assert_ne!(key_base, compute_trusted_cache_key(&repo_root, "Lean 4.35.1").unwrap());

    // Adding or editing trusted/lean/lean-toolchain changes the cache key.
    let toolchain_path = repo_root.join("trusted/lean/lean-toolchain");
    fs::write(&toolchain_path, "leanprover/lean4:v4.35.0\n").unwrap();
    let key_with_tc = compute_trusted_cache_key(&repo_root, "Lean 4.35.0").unwrap();
    assert_ne!(key_with_tc, key_base);
    fs::write(&toolchain_path, "leanprover/lean4:v4.35.1\n").unwrap();
    assert_ne!(key_with_tc, compute_trusted_cache_key(&repo_root, "Lean 4.35.0").unwrap());

    // Check missing stamp, wrong key, valid key, and missing .olean.
    assert!(!trusted_cache_is_fresh(&cache_dir, &key_with_tc));
    let stamp_path = cache_dir.join(TRUSTED_CACHE_STAMP_FILE);
    fs::write(&stamp_path, "deadbeef\n").unwrap();
    assert!(!trusted_cache_is_fresh(&cache_dir, &key_with_tc));
    fs::write(&stamp_path, format!("{key_with_tc}\n")).unwrap();
    assert!(trusted_cache_is_fresh(&cache_dir, &key_with_tc));

    // A single-byte change in any trusted module invalidates the cache key.
    let step_lean = repo_root.join("trusted/lean/Trusted/CppSemantics/Step.lean");
    fs::write(&step_lean, "-- Trusted.CppSemantics.Step!\n").unwrap();
    assert_ne!(compute_trusted_cache_key(&repo_root, "Lean 4.35.0").unwrap(), key_with_tc);

    // Deleting a single cached .olean makes trusted_cache_is_fresh false.
    fs::remove_file(cache_dir.join("Trusted/CppSemantics/Eval.olean")).unwrap();
    assert!(!trusted_cache_is_fresh(&cache_dir, &key_with_tc));

    // Missing trusted source module returns a contextual read error.
    fs::remove_file(repo_root.join("trusted/lean/Trusted/CppAst.lean")).unwrap();
    let missing_err = compute_trusted_cache_key(&repo_root, "Lean 4.35.0").unwrap_err();
    assert!(missing_err.contains("cannot read trusted module"));
}
