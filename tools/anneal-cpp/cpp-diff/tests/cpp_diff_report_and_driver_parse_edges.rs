// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_cpp_diff::{
    corpus::{Category, CorpusCase, Language, ReturnType},
    lean_driver::{
        absolutize_executable, absolutize_path, classify_lower_error, compute_trusted_cache_key,
        parse_driver_output, parse_single_payload, render_batch_driver, run_lean_leg,
        trusted_cache_is_fresh, LeanLegConfig, PreparedLeanCase, LEAN_RESULT_PREFIX,
        TRUSTED_CACHE_STAMP_FILE, TRUSTED_CPP_MODULES,
    },
    report::{CaseReport, DiffReport, SuiteSummary, REPORT_SCHEMA},
    verdict::{CaseExpectation, CppScalarValue, LegOutcome, UnsupportedStage, Verdict},
};
use anneal_lower_cpp::LowerError;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        for _ in 0..64 {
            let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir()
                .join(format!("cpp_diff_edges_{tag}_{}_{ns}_{seq}", std::process::id()));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&dir) {
                Ok(()) => return Self { path: dir },
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(err) => panic!("create isolated test temp directory {dir:?}: {err}"),
            }
        }
        panic!("exhausted isolated test temp directory attempts for {tag}");
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn case_rep(id: &str, verdict: Verdict) -> CaseReport {
    let ok = LegOutcome::Returned { value: CppScalarValue::Void };
    CaseReport {
        id: id.to_string(),
        category: Category::IntPromotionsAndWrap,
        language: Language::C11,
        expectation: CaseExpectation::Defined,
        verdict,
        lean_outcome: ok.clone(),
        primary_compiler_outcome: ok,
        secondary_compiler_outcome: None,
    }
}

fn dummy_case(id: &str) -> CorpusCase {
    CorpusCase {
        id: id.to_string(),
        category: Category::IntPromotionsAndWrap,
        language: Language::C11,
        entry: "entry_ok".to_string(),
        return_type: ReturnType::Void,
        args: Vec::new(),
        extra_flags: Vec::new(),
        expectation: CaseExpectation::Defined,
        expected_return: Some(CppScalarValue::Void),
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: "mock case".to_string(),
        source: "void entry_ok(void) {}".to_string(),
    }
}

fn minimal_valid_bundle_json(entry: &str) -> String {
    format!(
        "{{\"schema_version\":1,\"tu_main_file\":\"t.c\",\
         \"target_triple\":\"x86_64-unknown-linux-gnu\",\
         \"lang_policy\":{{\"is_cplusplus\":false,\"lang_standard\":\"c11\",\
         \"pointer_width_bits\":64,\"char_is_signed\":true,\"strict_aliasing\":false,\
         \"signed_overflow\":\"iso_ub\",\"exceptions_enabled\":false,\
         \"fast_math\":false,\"little_endian\":true}},\"records\":[],\
         \"functions\":[{{\"symbol\":\"{entry}\",\"unmangled_name\":\"{entry}\",\
         \"is_definition\":true,\"return_ty\":{{\"kind\":\"void\"}},\"params\":[],\
         \"abi_witness\":{{\"cc\":\"c\",\"return_passing\":{{\"kind\":\"ignore\"}},\
         \"param_passing\":[]}},\"body_stmt\":{{\"kind\":\"compound\",\"stmts\":[]}}}}]}}"
    )
}

#[cfg(unix)]
fn write_exec(path: &Path, body: &str) {
    use std::{
        io::Write as _,
        process::{Command, Stdio},
    };
    // Write via child `/bin/sh` so sibling `fork()`s never inherit an
    // `O_WRONLY` descriptor and hit `ETXTBSY` on parallel execs.
    let mut child = Command::new("/bin/sh")
        .args(["-c", "cat > \"$1\" && chmod 700 \"$1\"", "sh", path.to_str().expect("utf8 path")])
        .stdin(Stdio::piped())
        .spawn()
        .expect("spawn script writer");
    child.stdin.take().expect("stdin").write_all(body.as_bytes()).expect("write mock script");
    assert!(child.wait().expect("wait script writer").success(), "script writer failed");
}

#[cfg(unix)]
fn write_lean_stub(path: &Path, pfx: &str, ver: &str, rest: &str) {
    let script = [
        "#!/bin/sh",
        "case \"$1\" in",
        &format!("  --print-prefix) {pfx} ;;"),
        &format!("  --version) {ver} ;;"),
        &format!("  *) {rest} ;;"),
        "esac\n",
    ]
    .join("\n");
    write_exec(path, &script);
}

fn assert_tool_err(outcome: &LegOutcome, needle: &str) {
    match outcome {
        LegOutcome::ToolError { detail } => {
            assert!(detail.contains(needle), "expected `{needle}` in `{detail}`");
        }
        other => panic!("expected ToolError containing `{needle}`, got {other:?}"),
    }
}

fn seed_trusted_tree(repo: &Path, lib_dir: Option<&Path>, version: &str) -> String {
    let lean_root = repo.join("trusted/lean");
    fs::create_dir_all(&lean_root).expect("create synthetic trusted/lean");
    fs::write(lean_root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n")
        .expect("write lean-toolchain");
    for module in TRUSTED_CPP_MODULES {
        let src = lean_root.join(format!("{}.lean", module.replace('.', "/")));
        fs::create_dir_all(src.parent().expect("parent")).expect("create module dir");
        fs::write(&src, format!("-- {module}\n")).expect("write module");
    }
    let key = compute_trusted_cache_key(repo, version).expect("compute cache key");
    if let Some(lib) = lib_dir {
        fs::create_dir_all(lib).expect("create trusted_lib");
        fs::write(lib.join(TRUSTED_CACHE_STAMP_FILE), format!("{key}\n")).expect("write stamp");
        for module in TRUSTED_CPP_MODULES {
            let olean = lib.join(format!("{}.olean", module.replace('.', "/")));
            fs::create_dir_all(olean.parent().expect("parent")).expect("create olean dir");
            fs::write(&olean, b"olean").expect("write synthetic olean");
        }
    }
    key
}

#[test]
fn suite_summary_and_diff_report_rendering_edges() {
    let empty = SuiteSummary::from_cases(&[]);
    assert_eq!(empty, SuiteSummary::default(), "empty slice must yield zero summary");
    assert!(!empty.all_passed(), "all_passed must be false when total == 0");

    let mut mismatch = case_rep("c_mismatch", Verdict::DefinedMismatch { detail: "diff".into() });
    mismatch.primary_compiler_outcome =
        LegOutcome::UndefinedBehavior { detail: "primary_ub".into() };
    mismatch.secondary_compiler_outcome = Some(LegOutcome::ToolError { detail: "sec_err".into() });

    let ub_hit = case_rep(
        "c_ub_ubsan",
        Verdict::StrictUbConfirmed { ubsan_confirmed: true, detail: "trap".into() },
    );
    let cases = vec![
        case_rep("c_match", Verdict::DefinedMatch { value: CppScalarValue::i32(7) }),
        ub_hit.clone(),
        ub_hit,
        case_rep(
            "c_ub_lean_only",
            Verdict::StrictUbConfirmed { ubsan_confirmed: false, detail: "stricter".into() },
        ),
        case_rep(
            "c_unsup",
            Verdict::ExpectedUnsupported {
                stage: UnsupportedStage::Lowering,
                detail: "volatile".into(),
            },
        ),
        mismatch,
        case_rep("c_err", Verdict::UnexpectedError { detail: "boom".into() }),
    ];

    let summary = SuiteSummary::from_cases(&cases);
    assert_eq!(summary.total, 7);
    assert_eq!((summary.passed, summary.failed), (5, 2));
    assert_eq!((summary.defined_match, summary.defined_mismatch), (1, 1));
    assert_eq!(summary.strict_ub_confirmed, 3);
    assert_eq!((summary.strict_ub_ubsan_confirmed, summary.strict_ub_lean_beyond_ubsan), (2, 1));
    assert_eq!((summary.expected_unsupported, summary.unexpected_error), (1, 1));
    assert!(!summary.all_passed());

    let pass_report = DiffReport::new("clang", None, cases[..4].to_vec());
    assert_eq!(pass_report.schema, REPORT_SCHEMA);
    let json = pass_report.to_json_pretty().expect("serialize passing report");
    assert!(!json.contains("secondary_compiler"), "None secondary must omit field: {json}");
    let human_pass = pass_report.format_human();
    assert!(human_pass.contains("total=4 passed=4 failed=0"));
    assert!(human_pass.contains("compilers: primary=clang\n"));
    assert!(human_pass.contains("(ubsan=2, lean_stricter=1)"));
    assert!(!human_pass.contains("FAILURES:"), "passing report must omit FAILURES");

    let fail_report = DiffReport::new("clang++", Some("g++".to_string()), cases);
    let human_fail = fail_report.format_human();
    assert!(human_fail.contains("compilers: primary=clang++, secondary=g++"));
    assert!(human_fail.contains("\nFAILURES:\n  [DEFINED_MISMATCH] c_mismatch:"));
    assert!(human_fail.contains("    lean:    Returned"));
    assert!(human_fail.contains("    primary: UndefinedBehavior"));
    assert!(human_fail.contains("    second:  ToolError"));
}

#[test]
fn classify_lower_error_covers_all_seven_variants() {
    for err in [
        LowerError::UnsupportedLangPolicy { detail: "exn".into() },
        LowerError::UnsequencedSideEffects { detail: "ssenf".into() },
        LowerError::UnsupportedConstruct { detail: "goto".into() },
    ] {
        let out = classify_lower_error(&err);
        assert!(matches!(
            &out,
            LegOutcome::Unsupported { stage: UnsupportedStage::Lowering, detail }
            if detail.contains(&err.to_string())
        ));
    }
    for err in [
        LowerError::Json { detail: "eof".into() },
        LowerError::Schema { detail: "missing".into() },
        LowerError::AbiMismatch { detail: "abi".into() },
        LowerError::Malformed { detail: "bad_cfg".into() },
    ] {
        assert_tool_err(&classify_lower_error(&err), "lower-cpp failed:");
    }
}

#[test]
fn batch_driver_render_and_output_payload_edges() {
    let prepared = [PreparedLeanCase {
        case_id: "k1".to_string(),
        module_name: "CppDiffCase0".to_string(),
        args: vec![CppScalarValue::i32(-3), CppScalarValue::bool_val(true)],
    }];
    let driver = render_batch_driver(&prepared, 99);
    assert!(driver.contains("open Trusted.CppAst Trusted.CppSemantics\n\n"));
    assert!(driver.contains("import CppDiffCase0\n"));
    assert!(driver.contains("args := [.int .w32 .signed 4294967293, .bool true]"));
    assert!(driver.contains("query_0) 99"));

    let stdout = format!(
        "unrelated line\n{LEAN_RESULT_PREFIX}missing_colon\n\
         {LEAN_RESULT_PREFIX}trimmed:  INIT_UB \t\n\
         {LEAN_RESULT_PREFIX}bad_ret:DONE:not_a_scalar:steps=5\n\
         {LEAN_RESULT_PREFIX}other_fault:FAULT:other:weird:steps=2\n\
         {LEAN_RESULT_PREFIX}fuel:OUT_OF_FUEL:42\n"
    );
    let parsed = parse_driver_output(&stdout);
    assert_eq!(parsed.len(), 4, "line without colon must be skipped: {parsed:?}");
    assert!(!parsed.contains_key("missing_colon"));
    assert!(matches!(parsed.get("trimmed"), Some(LegOutcome::UndefinedBehavior { .. })));
    assert!(matches!(parsed.get("bad_ret"), Some(LegOutcome::ToolError { .. })));
    assert!(matches!(parsed.get("other_fault"), Some(LegOutcome::ToolError { .. })));
    assert_eq!(parsed.get("fuel"), Some(&LegOutcome::OutOfFuel { fuel: 42 }));

    assert_eq!(
        parse_single_payload("  INIT_UB \n"),
        LegOutcome::UndefinedBehavior { detail: "initCppState returned .undefined".to_string() }
    );
    assert_eq!(
        parse_single_payload("DONE:bool:false"),
        LegOutcome::Returned { value: CppScalarValue::bool_val(false) }
    );
}

#[test]
fn trusted_cache_key_and_absolutize_edges() {
    let dir = TempDirGuard::new("cache_key");
    let repo = dir.path.join("repo");
    let lib_dir = dir.path.join("trusted_lib");

    let k1 = seed_trusted_tree(&repo, Some(&lib_dir), "Lean v4.35.0");
    assert_eq!(k1.len(), 64, "cache key must be sha256 hex");
    assert!(trusted_cache_is_fresh(&lib_dir, &k1), "seeded cache must be fresh");
    assert!(!trusted_cache_is_fresh(&lib_dir, "wrong"), "mismatched stamp must invalidate");

    let mod0 = repo.join("trusted/lean/Trusted/Framework.lean");
    let old_bytes = fs::read_to_string(&mod0).expect("read module");
    fs::write(&mod0, old_bytes.replace("Framework", "Framew0rk")).expect("edit module");
    let k2 = compute_trusted_cache_key(&repo, "Lean v4.35.0").expect("recompute key");
    assert_ne!(k1, k2, "module byte change must invalidate cache key");

    let cwd = Path::new("/tmp/root");
    assert_eq!(absolutize_path(Path::new("rel/a"), cwd), PathBuf::from("/tmp/root/rel/a"));
    assert_eq!(absolutize_executable(Path::new("lean"), cwd), PathBuf::from("lean"));
    assert_eq!(absolutize_executable(Path::new("./lean"), cwd), PathBuf::from("/tmp/root/./lean"));
}

#[cfg(unix)]
#[test]
fn run_lean_leg_prefix_stale_cleanup_and_batch_clamp_edges() {
    let dir = TempDirGuard::new("mock_leg");
    let repo = dir.path.join("repo");
    let lib_dir = dir.path.join("trusted_lib");
    let prefix = dir.path.join("lean_prefix");
    fs::create_dir_all(prefix.join("lib/lean")).expect("create prefix dir");
    seed_trusted_tree(&repo, Some(&lib_dir), "Lean v4.35.0");

    let pfx_str = prefix.display().to_string();
    let empty_pfx = dir.path.join("lean_empty_prefix.sh");
    write_lean_stub(&empty_pfx, ":", "echo v", "exit 0");
    let mut cfg = LeanLegConfig {
        repo_root: repo,
        clang_dump: dir.path.join("unused"),
        lean_bin: empty_pfx,
        lean_cache_dir: Some(lib_dir.clone()),
        fuel: 50,
        batch_size: 0,
    };
    let e_pfx = run_lean_leg(&cfg, &[], &dir.path.join("w0")).expect_err("empty prefix fails");
    assert!(e_pfx.contains("empty output"), "unexpected prefix err: {e_pfx}");

    let stale_lib = dir.path.join("stale_lib");
    let stale_file = stale_lib.join("Trusted/stale.olean");
    fs::create_dir_all(stale_file.parent().expect("parent")).expect("create stale dir");
    fs::write(&stale_file, b"stale").expect("write stale olean");
    let fail_build = dir.path.join("lean_fail_build.sh");
    write_lean_stub(
        &fail_build,
        &format!("echo '{pfx_str}'"),
        "echo 'Lean v4.35.0'",
        "echo err >&2; exit 2",
    );
    cfg.lean_bin = fail_build;
    cfg.lean_cache_dir = Some(stale_lib);
    let e_stale =
        run_lean_leg(&cfg, &[], &dir.path.join("w1")).expect_err("stale rebuild failure expected");
    assert!(e_stale.contains("compiling trusted module"), "unexpected rebuild err: {e_stale}");
    assert!(!stale_file.exists(), "stale Trusted artifacts must be removed on cache miss");

    let bundle_json = minimal_valid_bundle_json("entry_ok").replace('\'', "'\\''");
    let mock_clang = dir.path.join("clang_mock.sh");
    let clang_sh = format!(
        "#!/bin/sh\nout=''\nfor a in \"$@\"; do\n  \
         case \"$a\" in --output=*) out=${{a#--output=}} ;; esac\ndone\n\
         printf '%s' '{bundle_json}' > \"$out\"\n"
    );
    write_exec(&mock_clang, &clang_sh);
    let mock_lean = dir.path.join("lean_mock.sh");
    let lean_rest = format!(
        "last=''\nfor a in \"$@\"; do last=\"$a\"; done\ncase \"$last\" in\n\
         *BatchDriver_0*) echo '{LEAN_RESULT_PREFIX}c_ok:DONE:void:steps=1' ;;\n\
         *) exit 0 ;; esac"
    );
    write_lean_stub(&mock_lean, &format!("echo '{pfx_str}'"), "echo 'Lean v4.35.0'", &lean_rest);
    cfg.clang_dump = mock_clang;
    cfg.lean_bin = mock_lean;
    cfg.lean_cache_dir = Some(lib_dir);
    cfg.batch_size = 0;

    let outcomes = run_lean_leg(&cfg, &[dummy_case("c_ok")], &dir.path.join("w2"))
        .expect("batch_size == 0 must clamp to 1 instead of panicking");
    assert_eq!(outcomes["c_ok"], LegOutcome::Returned { value: CppScalarValue::Void });
}
