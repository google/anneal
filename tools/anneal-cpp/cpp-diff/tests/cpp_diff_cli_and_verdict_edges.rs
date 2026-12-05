// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_cpp_diff::{
    compiler_leg, corpus, lean_driver, report, run_suite,
    verdict::{
        classify_case, CaseExpectation as Expect, CppIntWidth as Width, CppScalarValue as Scalar,
        CppSign as Sign, LegOutcome as Outcome, UnsupportedStage as Stage, Verdict,
        VerdictSpec as Spec,
    },
    SuiteConfig,
};
use anneal_lower_cpp::LowerError;

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("acd-it-{tag}-{}-{id}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const BIN: &str = env!("CARGO_BIN_EXE_anneal-cpp-diff");

fn run_bin(args: &[&str], cwd: &Path) -> Output {
    let mut cmd = Command::new(BIN);
    cmd.args(args).current_dir(cwd).env("PATH", "").env("HOME", cwd);
    cmd.env_remove("ANNEAL_CLANG_DUMP").output().unwrap()
}

fn run_ok_stdout(args: &[&str], cwd: &Path) -> String {
    let out = run_bin(args, cwd);
    assert!(out.status.success() && out.stderr.is_empty(), "{args:?}: {out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn cli_err(args: &[&str], cwd: &Path, needle: &str) {
    let out = run_bin(args, cwd);
    assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains(needle), "{args:?}");
}

fn base_case(id: &str) -> corpus::CorpusCase {
    let mut case = corpus::default_corpus().remove(0);
    case.id = id.into();
    case
}

fn make_report(id: &str, verdict: Verdict, secondary: Option<Outcome>) -> report::CaseReport {
    let ok = Outcome::Returned { value: Scalar::i32(0) };
    report::CaseReport {
        id: id.into(),
        category: corpus::Category::IntPromotionsAndWrap,
        language: corpus::Language::C11,
        expectation: Expect::Defined,
        verdict,
        lean_outcome: ok.clone(),
        primary_compiler_outcome: ok,
        secondary_compiler_outcome: secondary,
    }
}

#[test]
fn cli_help_list_arg_errors_and_tool_discovery_fail_closed() {
    let tmp = TempDir::new("cli");
    assert!(run_ok_stdout(&["-h"], &tmp.0).contains("usage: anneal-cpp-diff [OPTIONS]"));
    assert!(run_ok_stdout(&["--help"], &tmp.0).contains("usage: anneal-cpp-diff [OPTIONS]"));
    let list_all = run_ok_stdout(&["--list"], &tmp.0);
    let tail = list_all.lines().last().unwrap();
    let total: usize =
        tail.strip_prefix("total: ").unwrap().strip_suffix(" cases").unwrap().parse().unwrap();
    let filt_out = run_ok_stdout(&["--list", "--filter", "c11_short_circuit"], &tmp.0);
    let fl: Vec<&str> = filt_out.lines().collect();
    assert!(total >= 45 && fl.len() >= 3 && fl.len() < total);
    assert!(fl[..fl.len() - 1].iter().all(|l| l.contains("c11_short_circuit")));
    assert_eq!(*fl.last().unwrap(), format!("total: {} cases", fl.len() - 1));
    assert_eq!(run_ok_stdout(&["--list", "--filter", "no_such_xyz"], &tmp.0), "total: 0 cases\n");

    let value_flags = "--filter --repo-root --clang-dump --lean --lean-cache-dir \
                       --cc --cxx --gcc --gxx --fuel --batch-size --json-out";
    for flag in value_flags.split_whitespace() {
        cli_err(&[flag], &tmp.0, &format!("missing value for {flag}"));
    }
    cli_err(&["--fuel", "x"], &tmp.0, "invalid --fuel \"x\"");
    cli_err(&["--batch-size", "x"], &tmp.0, "invalid --batch-size \"x\"");
    cli_err(&["--bogus"], &tmp.0, "unexpected argument \"--bogus\"");
    cli_err(&["--filter", "no_such_xyz"], &tmp.0, "no corpus cases matched filter");
    cli_err(&["--filter", "c11_const_local_read"], &tmp.0, "could not locate repo root");

    let repo = tmp.0.join("repo");
    fs::create_dir_all(repo.join("trusted/lean/Trusted")).unwrap();
    fs::write(repo.join("trusted/lean/Trusted/CppSemantics.lean"), "--\n").unwrap();
    let base = ["--filter", "c11_const_local_read", "--repo-root", repo.to_str().unwrap()];
    for (extra, needle) in [
        ("", "could not locate anneal-clang-dump"),
        ("--clang-dump cd", "could not locate lean binary"),
        ("--clang-dump cd --lean /no/lean", "could not locate a C compiler"),
        ("--clang-dump cd --lean /no/lean --cc cc", "could not locate a C++ compiler"),
        ("--clang-dump cd --lean /no/lean --cc cc --cxx cxx", "fatal error:"),
    ] {
        let args: Vec<&str> = base.into_iter().chain(extra.split_whitespace()).collect();
        cli_err(&args, &tmp.0, needle);
    }
}

#[cfg(unix)]
#[test]
fn cli_json_cache_and_exit_status_with_stub_tools() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = TempDir::new("stub");
    let repo = tmp.0.join("repo");
    for module in lean_driver::TRUSTED_CPP_MODULES {
        let path = repo.join("trusted/lean").join(format!("{}.lean", module.replace('.', "/")));
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, "--\n").unwrap();
    }
    let write_stub = |name: &str, body: &str| -> PathBuf {
        let path = tmp.0.join(name);
        fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        path
    };
    let lean_body = format!(
        "case \"$1\" in --print-prefix) printf '%s\\n' '{}'; exit 0;; \
         --version) printf 'Lean 4.35.0\\n'; exit 0;; esac\nprev=''\n\
         for a in \"$@\"; do [ \"$prev\" = '-o' ] && mkdir -p \"$(dirname \"$a\")\" \
         && printf ok > \"$a\"; prev=\"$a\"; done",
        tmp.0.display()
    );
    let lean_sh = write_stub("lean.sh", &lean_body);
    let dump_body =
        "out=''\nfor a in \"$@\"; do case \"$a\" in --output=*) out=\"${a#--output=}\";;\n\
         esac; done\nif [ \"$STUB_MODE\" = 'bad' ]; then printf '{' > \"$out\"; else \
         printf '{\"schema_version\":1,\"tu_main_file\":\"a.c\",\
         \"target_triple\":\"x86_64-unknown-linux-gnu\",\"records\":[],\"functions\":[],\
         \"lang_policy\":{\"is_cplusplus\":false,\"lang_standard\":\"c11\",\
         \"pointer_width_bits\":64,\"char_is_signed\":true,\"strict_aliasing\":true,\
         \"signed_overflow\":\"ub\",\"exceptions_enabled\":false,\"fast_math\":false,\
         \"little_endian\":true}}' > \"$out\"; fi";
    let dump_sh = write_stub("dump.sh", dump_body);
    let cc_log = tmp.0.join("cc.log");
    let cc_body = format!(
        "printf '%s\\n' \"$*\" >> '{}'\nout=''\nprev=''\n\
         for a in \"$@\"; do [ \"$prev\" = '-o' ] && out=\"$a\"; prev=\"$a\"; done\n\
         printf '#!/bin/sh\\nprintf \"{}int:w32:signed:0\\\\n\"\\n' \
         > \"$out\" && chmod 755 \"$out\"",
        cc_log.display(),
        compiler_leg::COMPILER_RESULT_PREFIX
    );
    let cc_sh = write_stub("cc.sh", &cc_body);
    let (cache, json_path) = (tmp.0.join("cache"), tmp.0.join("r.json"));
    let (rs, ls, cas, ccs) = (repo.display(), lean_sh.display(), cache.display(), cc_sh.display());
    let run_stub = |extra: &str, mode: &str, env_dump: bool| -> Output {
        let base = format!(
            "--filter c11_ssenf_unsequenced_mod_unsupported --repo-root {rs} \
             --lean {ls} --lean-cache-dir {cas} --cc {ccs} --cxx {ccs}"
        );
        let mut cmd = Command::new(BIN);
        cmd.args(base.split_whitespace()).args(extra.split_whitespace()).env("STUB_MODE", mode);
        cmd.envs(env_dump.then_some(("ANNEAL_CLANG_DUMP", &dump_sh))).output().unwrap()
    };

    let jp = json_path.display();
    let pass = run_stub(&format!("--no-gcc --no-asan --json --json-out {jp}"), "unsup", true);
    assert!(pass.status.success() && pass.stderr.is_empty(), "{pass:?}");
    let pass_out = String::from_utf8_lossy(&pass.stdout);
    assert_eq!(pass_out.trim(), fs::read_to_string(&json_path).unwrap().trim());
    let parsed: report::DiffReport = serde_json::from_str(&pass_out).unwrap();
    assert!(parsed.summary.all_passed() && parsed.secondary_compiler.is_none());
    assert_eq!(parsed.summary.expected_unsupported, 1);
    assert!(cache.join(lean_driver::TRUSTED_CACHE_STAMP_FILE).is_file());
    let cc_flags = fs::read_to_string(&cc_log).unwrap();
    assert!(cc_flags.contains("-fsanitize=undefined ") && !cc_flags.contains(",address"));

    let ds = dump_sh.display();
    let fail = run_stub(&format!("--clang-dump {ds} --gcc {ccs} --gxx {ccs}"), "bad", false);
    assert_eq!(fail.status.code(), Some(1), "{fail:?}");
    let fo = String::from_utf8_lossy(&fail.stdout);
    assert!(fo.contains("secondary=gcc-gxx") && fo.contains("[UNEXPECTED_ERROR]"));
    assert!(fo.contains("second:"));

    let bad_a = format!("--clang-dump {ds} --no-gcc --json-out {}/missing/r.json", tmp.0.display());
    let bad = run_stub(&bad_a, "unsup", false);
    assert_eq!(bad.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad.stderr).contains("cannot write"));
}

#[test]
fn report_summary_and_human_formatting_edges() {
    let empty = report::DiffReport::new("clang-19", None, vec![]);
    let eh = empty.format_human();
    assert_eq!(empty.schema, report::REPORT_SCHEMA);
    assert!(!empty.summary.all_passed() && !eh.contains("secondary=") && !eh.contains("FAILURES:"));

    let ub_v = |u| Verdict::StrictUbConfirmed { ubsan_confirmed: u, detail: "u".into() };
    let un_v = Verdict::ExpectedUnsupported { stage: Stage::Init, detail: "i".into() };
    let cases = vec![
        make_report("d", Verdict::DefinedMatch { value: Scalar::Void }, None),
        make_report("u1", ub_v(true), None),
        make_report("u2", ub_v(true), None),
        make_report("u3", ub_v(false), None),
        make_report("s", un_v, None),
    ];
    let ok_rep = report::DiffReport::new("clang-19", None, cases);
    let s = &ok_rep.summary;
    assert_eq!((s.total, s.passed, s.failed, s.defined_match, s.unexpected_error), (5, 5, 0, 1, 0));
    assert_eq!((s.strict_ub_confirmed, s.strict_ub_ubsan_confirmed), (3, 2));
    assert_eq!((s.strict_ub_lean_beyond_ubsan, s.expected_unsupported), (1, 1));
    let ok_human = ok_rep.format_human();
    assert!(s.all_passed() && ok_human.contains("(ubsan=2, lean_stricter=1)"));
    assert!(!ok_human.contains("FAILURES:"));

    let sec = Some(Outcome::CompileError { detail: "bad".into() });
    let err_v = Verdict::UnexpectedError { detail: "b".into() };
    let er = report::DiffReport::new("c", Some("g++".into()), vec![make_report("e", err_v, sec)]);
    let eh = er.format_human();
    assert!(er.summary.unexpected_error == 1 && eh.contains(", secondary=g++"));
    assert!(eh.contains("FAILURES:") && eh.contains("[UNEXPECTED_ERROR]"));
    assert!(eh.contains("second:"));
}

#[test]
fn verdict_and_scalar_edge_classification() {
    assert_eq!((Width::W128.bits(), Width::W128.mask()), (128, u128::MAX));
    assert_eq!(Width::parse_lean_name("Trusted.CppAst.CppIntWidth.w16"), Ok(Width::W16));
    assert!(Width::parse_lean_name("w256").is_err() && Sign::parse_lean_name("other").is_err());
    assert_eq!(Sign::parse_lean_name(".unsigned"), Ok(Sign::Unsigned));

    let big = Scalar::Int { width: Width::W128, sign: Sign::Unsigned, unsigned_bits: u128::MAX };
    assert_eq!(serde_json::from_str::<Scalar>(&serde_json::to_string(&big).unwrap()).unwrap(), big);
    assert!(big.to_c_expr().is_err());
    let i16n = Scalar::Int { width: Width::W16, sign: Sign::Signed, unsigned_bits: 0xffff };
    let cx = |v: Scalar| v.to_c_expr().unwrap();
    assert_eq!(cx(i16n), "((int16_t)(-1))");
    assert!(cx(Scalar::i8(-1)) == "((int8_t)(-1))" && cx(Scalar::u8(5)) == "((uint8_t)(5u))");
    assert!(cx(Scalar::u16(9)) == "((uint16_t)(9u))" && cx(Scalar::bool_val(true)) == "1");
    assert_eq!(Scalar::parse_tagged("bool:0"), Ok(Scalar::bool_val(false)));
    assert!(["bool:maybe", "int:w32:signed", "int:w32:signed:nan", "other:1"]
        .into_iter()
        .all(|b| Scalar::parse_tagged(b).is_err()));
    assert!(
        Scalar::Void.to_string() == "void" && Scalar::bool_val(false).to_string() == "bool(false)"
    );
    assert!(Scalar::i8(-3).to_string() == "i8(-3)" && Scalar::u16(7).to_string() == "u16(7)");

    let exp = Scalar::i32(42);
    let make_spec = |expectation, expected_return| Spec {
        expectation,
        expected_return,
        ubsan_detectable: true,
        expected_unsupported_stage: None,
    };
    let (def_spec, ub_spec, unsup_spec) = (
        make_spec(Expect::Defined, Some(&exp)),
        make_spec(Expect::StrictUb, None),
        make_spec(Expect::ExpectedUnsupported, None),
    );
    let (ret42, ret99) = (
        Outcome::Returned { value: Scalar::i32(42) },
        Outcome::Returned { value: Scalar::i32(99) },
    );
    let (tool_err, oof) =
        (Outcome::ToolError { detail: "t".into() }, Outcome::OutOfFuel { fuel: 5 });
    let comp_err = Outcome::CompileError { detail: "c".into() };
    let ub = Outcome::UndefinedBehavior { detail: "u".into() };
    let unsup = Outcome::Unsupported { stage: Stage::Init, detail: "i".into() };

    let verdict = classify_case(&def_spec, &oof, &ret42, None);
    assert!(matches!(verdict, Verdict::UnexpectedError { detail } if detail.contains("fuel")));
    let check_tag = |s: &Spec<'_>, l, p, sec, t| assert_eq!(classify_case(s, l, p, sec).tag(), t);
    check_tag(&def_spec, &tool_err, &ret42, None, "UNEXPECTED_ERROR");
    check_tag(&def_spec, &comp_err, &ret42, None, "UNEXPECTED_ERROR");
    check_tag(&def_spec, &ret42, &tool_err, None, "UNEXPECTED_ERROR");
    check_tag(&def_spec, &ret42, &ret42, Some(&tool_err), "UNEXPECTED_ERROR");
    check_tag(&def_spec, &ret99, &ret99, None, "DEFINED_MISMATCH");
    check_tag(&def_spec, &ret42, &ret42, Some(&ub), "DEFINED_MISMATCH");
    check_tag(&def_spec, &ret42, &ret42, Some(&comp_err), "UNEXPECTED_ERROR");
    check_tag(&def_spec, &ret42, &comp_err, None, "UNEXPECTED_ERROR");
    check_tag(&def_spec, &unsup, &ret42, None, "UNEXPECTED_ERROR");
    check_tag(&ub_spec, &ub, &ret42, Some(&ub), "STRICT_UB_CONFIRMED");
    check_tag(&ub_spec, &ret42, &ret42, None, "UNEXPECTED_ERROR");
    check_tag(&ub_spec, &unsup, &ub, None, "UNEXPECTED_ERROR");
    check_tag(&unsup_spec, &unsup, &ret42, None, "EXPECTED_UNSUPPORTED");
    check_tag(&unsup_spec, &ret42, &ret42, None, "UNEXPECTED_ERROR");
    check_tag(&unsup_spec, &ub, &ret42, None, "UNEXPECTED_ERROR");
}

#[test]
fn compiler_leg_lean_driver_corpus_and_run_suite_edges() {
    let mut case = base_case("c_u16");
    case.language = corpus::Language::Cpp20;
    case.return_type = corpus::ReturnType::U16;
    case.args = vec![Scalar::u64(1)];
    let harness = compiler_leg::render_harness(&case).unwrap();
    assert!(harness.contains("#include <cstdint>") && harness.contains("std::printf"));
    assert!(harness.contains("uint16_t ret") && harness.ends_with("return 0;\n}\n"));
    case.args = vec![Scalar::Void];
    assert!(compiler_leg::render_harness(&case).is_err());

    let startup_msg = "AddressSanitizer: CHECK failed\nruntime error: x";
    let init_msg = "AddressSanitizer: failed to initialize\nruntime error: x";
    assert!(compiler_leg::is_sanitizer_startup_error(startup_msg));
    assert!(compiler_leg::detect_sanitizer_ub(init_msg).is_none());
    let check_exit = |code, sig, out: &str, err: &str, is_ub, needle: &str| {
        let res = compiler_leg::classify_exit(code, sig, out, err);
        assert_eq!(matches!(res, Outcome::UndefinedBehavior { .. }), is_ub, "{res:?}");
        assert!(format!("{res:?}").contains(needle), "{res:?}");
    };
    for sig in [4, 5, 7, 8, 11] {
        check_exit(None, Some(sig), "", "boom\n", true, "boom");
    }
    check_exit(Some(2), None, "", "", false, "exit code 2");
    check_exit(None, None, "", "", false, "abnormal termination");
    let bad_prefix = format!("{}bad", compiler_leg::COMPILER_RESULT_PREFIX);
    check_exit(Some(0), None, &bad_prefix, "", false, "failed to parse");
    check_exit(Some(0), None, "plain\n", "", false, "without");

    let lower = lean_driver::classify_lower_error;
    let unsup_low = |e| matches!(lower(&e), Outcome::Unsupported { stage: Stage::Lowering, .. });
    assert!(unsup_low(LowerError::UnsupportedLangPolicy { detail: "".into() }));
    assert!(unsup_low(LowerError::UnsupportedConstruct { detail: "".into() }));
    let tool_err_pred = |e| matches!(lower(&e), Outcome::ToolError { .. });
    assert!(tool_err_pred(LowerError::Json { detail: "".into() }));
    assert!(tool_err_pred(LowerError::Schema { detail: "".into() }));
    assert!(tool_err_pred(LowerError::AbiMismatch { detail: "".into() }));

    let parse = lean_driver::parse_single_payload;
    assert!(matches!(parse("INIT_UB"), Outcome::UndefinedBehavior { .. }));
    assert_eq!(parse("DONE:void:steps=1"), Outcome::Returned { value: Scalar::Void });
    assert!(matches!(parse("DONE:bad:steps=1"), Outcome::ToolError { .. }));
    assert!(matches!(parse("FAULT:weird:steps=1"), Outcome::ToolError { .. }));
    assert_eq!(parse("OUT_OF_FUEL:bad"), Outcome::OutOfFuel { fuel: 0 });

    let cache_dir = TempDir::new("cache_partial");
    fs::write(cache_dir.0.join(lean_driver::TRUSTED_CACHE_STAMP_FILE), "k\n").unwrap();
    for module in &lean_driver::TRUSTED_CPP_MODULES[..lean_driver::TRUSTED_CPP_MODULES.len() - 1] {
        let path = cache_dir.0.join(format!("{}.olean", module.replace('.', "/")));
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, b"x").unwrap();
    }
    assert!(!lean_driver::trusted_cache_is_fresh(&cache_dir.0, "k"));

    let check_invalid = |edit: fn(&mut corpus::CorpusCase)| {
        let mut candidate = base_case("good_id");
        edit(&mut candidate);
        assert!(candidate.validate().is_err());
    };
    check_invalid(|c| c.id = "1bad".into());
    check_invalid(|c| c.entry = "".into());
    check_invalid(|c| c.source = "   ".into());
    check_invalid(|c| c.expectation = Expect::StrictUb);
    check_invalid(|c| c.expected_return = Some(Scalar::u32(1)));

    let lean = lean_driver::LeanLegConfig {
        repo_root: ".".into(),
        clang_dump: "d".into(),
        lean_bin: "l".into(),
        lean_cache_dir: None,
        fuel: 10,
        batch_size: 2,
    };
    let cc = compiler_leg::CompilerLegConfig {
        label: "c".into(),
        c_compiler: "c".into(),
        cxx_compiler: "x".into(),
        enable_asan: false,
    };
    let cfg =
        SuiteConfig { lean, primary_compiler: cc, secondary_compiler: None, keep_temp: false };
    let dup_err = run_suite(&cfg, &[base_case("d"), base_case("d")]).unwrap_err();
    assert!(dup_err.contains("duplicate corpus case id"));
}
