// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Hermetic integration tests for `anneal_cpp_diff::run_suite`, `run_lean_leg`,
//! `compute_trusted_cache_key`, `trusted_cache_is_fresh`, and
//! `run_compiler_case` using `/bin/sh` stubs and temporary directories.

#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_cpp_diff::{
    compiler_leg::{run_compiler_case, CompilerLegConfig},
    corpus::{Category, CorpusCase, Language, ReturnType},
    lean_driver::{
        compute_trusted_cache_key, run_lean_leg, trusted_cache_is_fresh, LeanLegConfig,
        TRUSTED_CACHE_STAMP_FILE, TRUSTED_CPP_MODULES,
    },
    run_suite,
    verdict::{CaseExpectation, CppScalarValue, LegOutcome, UnsupportedStage, Verdict},
    SuiteConfig,
};
use serde_json::json;

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = env::temp_dir().join(format!("cpp-diff-{tag}-{pid}-{ns}-{id}"));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_script(path: &Path, body: &str) -> PathBuf {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create script parent");
    }
    let text = format!("#!/bin/sh\nset -eu\n{body}\n");
    #[cfg(unix)]
    {
        use std::{
            io::Write as _,
            process::{Command, Stdio},
        };
        // Write via child `/bin/sh` so sibling `fork()`s never inherit an
        // `O_WRONLY` descriptor and hit `ETXTBSY` on parallel execs.
        let mut child = Command::new("/bin/sh")
            .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh", path.to_str().expect("utf8")])
            .stdin(Stdio::piped())
            .spawn()
            .expect("spawn script writer");
        child.stdin.take().expect("stdin").write_all(text.as_bytes()).expect("write script");
        assert!(child.wait().expect("wait").success(), "script writer failed");
    }
    #[cfg(not(unix))]
    fs::write(path, text).expect("write script");
    path.to_path_buf()
}

fn setup_env(tag: &str, fill_cache: bool) -> (TempDir, PathBuf, PathBuf, PathBuf) {
    let tmp = TempDir::new(tag);
    let (repo, cache, prefix) =
        (tmp.path().join("repo"), tmp.path().join("cache"), tmp.path().join("lean_prefix"));
    fs::create_dir_all(prefix.join("lib/lean")).expect("prefix");
    let lean_root = repo.join("trusted/lean");
    fs::create_dir_all(&lean_root).expect("lean root");
    fs::write(lean_root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").expect("tc");
    for module in TRUSTED_CPP_MODULES {
        let rel = module.replace('.', "/");
        let src = lean_root.join(format!("{rel}.lean"));
        fs::create_dir_all(src.parent().expect("parent")).expect("mkdir src");
        fs::write(&src, format!("-- {module}\n")).expect("write module");
        if fill_cache {
            let olean = cache.join(format!("{rel}.olean"));
            fs::create_dir_all(olean.parent().expect("parent")).expect("mkdir olean");
            fs::write(&olean, b"fake-olean").expect("write olean");
        }
    }
    if fill_cache {
        let key = compute_trusted_cache_key(&repo, "Lean (version 4.35.0)").expect("key");
        fs::write(cache.join(TRUSTED_CACHE_STAMP_FILE), format!("{key}\n")).expect("stamp");
    }
    (tmp, repo, cache, prefix)
}

fn c11_case(id: &str) -> CorpusCase {
    CorpusCase {
        id: id.to_owned(),
        category: Category::IntPromotionsAndWrap,
        language: Language::C11,
        entry: "entry_fn".to_owned(),
        return_type: ReturnType::I32,
        args: vec![],
        extra_flags: vec![],
        expectation: CaseExpectation::Defined,
        expected_return: Some(CppScalarValue::i32(42)),
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: id.to_owned(),
        source: "int entry_fn(void) { return 42; }\n".to_owned(),
    }
}

fn valid_bundle_json(variadic: bool) -> String {
    let i32_t = json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false});
    let rp = json!({"kind": "direct_int", "bits": 32});
    let ret = json!({
        "kind": "return", "expr": {
            "kind": "int_lit", "value_str": "42", "bits": 32,
            "signed": true, "ty": i32_t, "value_category": "prvalue"
        }
    });
    serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu", "tu_main_file": "c.c",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": false, "lang_standard": "c11"
        },
        "records": [],
        "functions": [{
            "symbol": "entry_fn", "unmangled_name": "entry_fn", "is_extern_c": true,
            "is_definition": true, "is_variadic": variadic, "return_ty": i32_t, "params": [],
            "abi_witness": {"cc": "c", "param_passing": [], "return_passing": rp},
            "body_stmt": {"kind": "compound", "stmts": [ret]}
        }]
    }))
    .expect("serialize bundle")
}

fn lean_cfg(r: &Path, d: PathBuf, l: PathBuf, c: Option<PathBuf>, b: usize) -> LeanLegConfig {
    LeanLegConfig {
        repo_root: r.to_path_buf(),
        clang_dump: d,
        lean_bin: l,
        lean_cache_dir: c,
        fuel: 50,
        batch_size: b,
    }
}

fn cc_cfg(label: &str, c_cc: PathBuf, cxx_cc: PathBuf, enable_asan: bool) -> CompilerLegConfig {
    CompilerLegConfig {
        label: label.to_owned(),
        c_compiler: c_cc,
        cxx_compiler: cxx_cc,
        enable_asan,
    }
}

fn assert_leg_err(outcome: &LegOutcome, compile: bool, needle: &str) {
    let ok = match (compile, outcome) {
        (true, LegOutcome::CompileError { detail }) => detail.contains(needle),
        (false, LegOutcome::ToolError { detail }) => detail.contains(needle),
        _ => false,
    };
    assert!(ok, "expected err(compile={compile}) `{needle}`, got {outcome:?}");
}

fn compiler_stub(dir: &Path, nm: &str, asan: bool, no_cpp: bool) -> PathBuf {
    let san = if asan {
        "case \"$*\" in *-fsanitize=undefined,address*) ;; *) exit 2 ;; esac"
    } else {
        "case \"$*\" in *-fsanitize=undefined,address*) exit 2 ;; esac\n\
         case \"$*\" in *-fsanitize=undefined*) ;; *) exit 2 ;; esac"
    };
    let cpp = if no_cpp { "case \"$*\" in *-std=c++20*) exit 9 ;; esac" } else { "" };
    let build = "out=''; prev=''\n\
         for a in \"$@\"; do [ \"$prev\" = '-o' ] && out=\"$a\"; prev=\"$a\"; done\n\
         case \"$out\" in\n\
           *cpp_ub.bin) printf '#!/bin/sh\\n\
             echo \"runtime error: signed overflow\" >&2\\nexit 1\\n' > \"$out\" ;;\n\
           *) printf '#!/bin/sh\\n\
             [ \"${UBSAN_OPTIONS:-}\" = \"print_stacktrace=0:halt_on_error=1\" ] || exit 3\\n\
             [ \"${ASAN_OPTIONS:-}\" = \"detect_leaks=0:abort_on_error=1\" ] || exit 4\\n\
             echo \"ANNEAL_CPP_DIFF_RET:int:w32:signed:42\"\\n' > \"$out\" ;;\n\
         esac\nchmod +x \"$out\"";
    write_script(&dir.join(nm), &format!("{san}\n{cpp}\n{build}"))
}

fn lean_stub(dir: &Path, nm: &str, pfx: &Path, comp: &str, batch: &str) -> PathBuf {
    write_script(
        &dir.join(nm),
        &format!(
            "case \"$1\" in\n\
             --print-prefix) echo '{}' ;; --version) echo 'Lean (version 4.35.0)' ;;\n\
             *) out=''; prev=''\n\
                for a in \"$@\"; do [ \"$prev\" = '-o' ] && out=\"$a\"; prev=\"$a\"; done\n\
                if [ -n \"$out\" ]; then\n\
                  case \"$*\" in *-DElab.async=false*-Ddebug.skipKernelTC=false*) ;;\n\
                    *) exit 2 ;; esac\n\
                  {}\nmkdir -p \"$(dirname \"$out\")\"; : > \"$out\"\n\
                else {}; fi ;;\n\
             esac",
            pfx.display(),
            if comp.is_empty() { ":" } else { comp },
            if batch.is_empty() { ":" } else { batch }
        ),
    )
}

fn dump_stub(dir: &Path, check_sep: bool, cases: &str) -> PathBuf {
    let chk = if check_sep { "[ \"$entry\" -eq 1 ] && [ \"$sep\" -eq 1 ] || exit 2" } else { "" };
    write_script(
        &dir.join("clang-dump"),
        &format!(
            "entry=0; sep=0; out=''\n\
             for a in \"$@\"; do\n\
               case \"$a\" in --entry=entry_fn) entry=1 ;;\n\
                 --output=*) out=\"${{a#--output=}}\" ;; --) sep=1 ;; esac\n\
             done\n{chk}\ncase \"$out\" in\n{cases}\nesac"
        ),
    )
}

#[test]
fn run_suite_validation_secondary_compiler_labels_and_clang_dump_edges() {
    let (tmp, repo, _, prefix) = setup_env("suite", false);
    let bundle_ok = valid_bundle_json(false);
    let dump_cases = format!(
        "*dump_fail.json) echo 'clang dump failure' >&2; exit 1 ;;\n\
         *missing_json.json) exit 0 ;;\n\
         *) printf '%s' '{bundle_ok}' > \"$out\" ;;"
    );
    let dump_bin = dump_stub(tmp.path(), true, &dump_cases);
    let batch_body = "case \"$2\" in\n\
        *BatchDriver_0.lean) grep -q 'import CppDiffCase0' \"$2\" || exit 2;\n\
          echo 'ANNEAL_CPP_DIFF_CASE:c_ok:DONE:int:w32:signed:42:steps=1' ;;\n\
        *BatchDriver_1.lean) grep -q 'import CppDiffCase1' \"$2\" || exit 2;\n\
          echo 'ANNEAL_CPP_DIFF_CASE:cpp_ub:FAULT:undefined:3' ;;\n\
        *) exit 2 ;; esac";
    let lean_bin = lean_stub(tmp.path(), "lean", &prefix, "", batch_body);
    let c_pri = compiler_stub(tmp.path(), "cc-pri", true, true);
    let cxx_pri = compiler_stub(tmp.path(), "cxx-pri", true, false);
    let c_sec = compiler_stub(tmp.path(), "cc-sec", false, true);
    let cxx_sec = compiler_stub(tmp.path(), "cxx-sec", false, false);

    let cfg = SuiteConfig {
        lean: lean_cfg(&repo, dump_bin, lean_bin, None, 0),
        primary_compiler: cc_cfg("pri-cc", c_pri, cxx_pri, true),
        secondary_compiler: Some(cc_cfg("sec-cc", c_sec, cxx_sec, false)),
        keep_temp: false,
    };

    let c1 = c11_case("c_ok");
    let dup_err = run_suite(&cfg, &[c1.clone(), c1.clone()]).expect_err("duplicate id");
    assert!(dup_err.contains("duplicate corpus case id"), "{dup_err}");

    let mut c2 = c11_case("cpp_ub");
    (c2.language, c2.expectation) = (Language::Cpp20, CaseExpectation::StrictUb);
    (c2.expected_return, c2.ubsan_detectable) = (None, true);
    let rep = run_suite(&cfg, &[c1, c2, c11_case("dump_fail"), c11_case("missing_json")])
        .expect("run_suite");

    assert_eq!(rep.primary_compiler, "pri-cc");
    assert_eq!(rep.secondary_compiler.as_deref(), Some("sec-cc"));
    assert_eq!(rep.cases[0].verdict, Verdict::DefinedMatch { value: CppScalarValue::i32(42) });
    let sec_ok = Some(LegOutcome::Returned { value: CppScalarValue::i32(42) });
    assert_eq!(rep.cases[0].secondary_compiler_outcome, sec_ok);
    let v1 = &rep.cases[1].verdict;
    assert!(matches!(v1, Verdict::StrictUbConfirmed { ubsan_confirmed: true, .. }));
    assert_leg_err(&rep.cases[2].lean_outcome, false, "anneal-clang-dump exited");
    assert_leg_err(&rep.cases[3].lean_outcome, false, "cannot read");
}

#[test]
fn lean_driver_lowering_elab_and_batch_failure_edges() {
    let (tmp, repo, cache, prefix) = setup_env("lean_leg", true);
    let (good, unsup) = (valid_bundle_json(false), valid_bundle_json(true));
    let dc = format!(
        "*bad_json.json) printf '{{not json' > \"$out\" ;;\n\
         *unsup.json) printf '%s' '{unsup}' > \"$out\" ;; *) printf '%s' '{good}' > \"$out\" ;;"
    );
    let dump_bin = dump_stub(tmp.path(), false, &dc);
    let elab_hook = "case \"$*\" in *CppDiffCase2.lean*) echo 'elab error' >&2; exit 1 ;; esac";
    let lean_elab = lean_stub(tmp.path(), "lean_elab", &prefix, elab_hook, "");
    let mut cfg = lean_cfg(&repo, dump_bin, lean_elab, Some(cache), 10);

    let mut c_unsup = c11_case("unsup");
    (c_unsup.expectation, c_unsup.expected_return) = (CaseExpectation::ExpectedUnsupported, None);
    let res =
        run_lean_leg(&cfg, &[c11_case("bad_json"), c_unsup, c11_case("elab_fail")], tmp.path())
            .expect("run_lean_leg");
    assert_leg_err(&res["bad_json"], false, "lower-cpp failed");
    let u = &res["unsup"];
    assert!(matches!(u, LegOutcome::Unsupported { stage: UnsupportedStage::Lowering, .. }));
    assert_leg_err(&res["elab_fail"], true, "elab error");

    // Batch failures: crash without lines, partial crash, and silent miss.
    let cases = [c11_case("partial_ok"), c11_case("partial_miss")];
    cfg.lean_bin = lean_stub(tmp.path(), "lean_crash", &prefix, "", "echo boom >&2; exit 1");
    let crash = run_lean_leg(&cfg, &cases[..1], tmp.path()).expect("crash batch");
    assert_leg_err(&crash["partial_ok"], false, "Lean batch driver failed");

    let p_body = "echo 'ANNEAL_CPP_DIFF_CASE:partial_ok:DONE:int:w32:signed:42:steps=1'\n\
                  echo die >&2; exit 1";
    cfg.lean_bin = lean_stub(tmp.path(), "lean_partial", &prefix, "", p_body);
    let part = run_lean_leg(&cfg, &cases, tmp.path()).expect("partial batch");
    assert_leg_err(&part["partial_miss"], false, "before printing partial_miss");
    cfg.lean_bin = lean_stub(tmp.path(), "lean_silent", &prefix, "", ":");
    let miss = run_lean_leg(&cfg, &cases[..1], tmp.path()).expect("silent batch");
    assert_leg_err(&miss["partial_ok"], false, "produced no output line");
}

#[test]
fn trusted_cache_key_freshness_prefix_version_and_rebuild_edges() {
    let (tmp, repo, cache, prefix) = setup_env("cache", true);
    let k1 = compute_trusted_cache_key(&repo, "Lean (version 4.35.0)").expect("k1");
    assert!(trusted_cache_is_fresh(&cache, &k1));
    fs::write(repo.join("trusted/lean/lean-toolchain"), "leanprover/lean4:v4.36.0\n").expect("tc");
    let k2 = compute_trusted_cache_key(&repo, "Lean (version 4.35.0)").expect("k2");
    assert_ne!(k1, k2);
    fs::remove_file(cache.join("Trusted/CppSemantics.olean")).expect("rm olean");
    assert!(!trusted_cache_is_fresh(&cache, &k1));
    // Stale stamp clears Trusted/, rebuilds modules, and writes the new stamp.
    let stale = cache.join("Trusted/stale.olean");
    fs::write(&stale, b"stale").expect("stale");
    let lean_ok = lean_stub(tmp.path(), "lean_ok", &prefix, "", "");
    let mut cfg = lean_cfg(&repo, tmp.path().join("unused"), lean_ok, Some(cache.clone()), 1);
    run_lean_leg(&cfg, &[], tmp.path()).expect("rebuild");
    assert!(!stale.exists());
    assert!(trusted_cache_is_fresh(&cache, &k2));
    // Fresh cache hit skips compilation.
    cfg.lean_bin = lean_stub(tmp.path(), "lean_noc", &prefix, "echo unexpected >&2; exit 1", "");
    run_lean_leg(&cfg, &[], tmp.path()).expect("cache hit");
    // Failed trusted module build surfaces module name and error.
    fs::remove_file(cache.join(TRUSTED_CACHE_STAMP_FILE)).expect("rm stamp");
    let bad_ast = "case \"$*\" in *CppAst.lean*) echo 'bad ast' >&2; exit 1 ;; esac";
    cfg.lean_bin = lean_stub(tmp.path(), "lean_fail", &prefix, bad_ast, "");
    let err = run_lean_leg(&cfg, &[], tmp.path()).expect_err("trusted fail");
    assert!(err.contains("compiling trusted module Trusted.CppAst failed"), "{err}");

    let pf = format!("case \"$1\" in --print-prefix) echo '{}' ;;", prefix.display());
    for (name, body, needle) in [
        ("pf", "case \"$1\" in --print-prefix) exit 1 ;; esac", "--print-prefix failed"),
        (
            "pe",
            "case \"$1\" in --print-prefix) echo '   ' ;; esac",
            "--print-prefix returned empty",
        ),
        ("vf", &format!("{pf} --version) exit 1 ;; esac"), "--version failed"),
        ("ve", &format!("{pf} --version) echo '' ;; esac"), "--version returned empty"),
    ] {
        cfg.lean_bin = write_script(&tmp.path().join(name), body);
        let e = run_lean_leg(&cfg, &[], tmp.path()).expect_err(name);
        assert!(e.contains(needle), "{name}: {e}");
    }

    fs::remove_file(repo.join("trusted/lean/Trusted/CppSemantics.lean")).expect("rm mod");
    let miss = compute_trusted_cache_key(&repo, "Lean (version 4.35.0)").expect_err("miss");
    assert!(miss.contains("cannot read trusted module"), "{miss}");
}

#[test]
fn compiler_leg_spawn_compile_and_exec_error_edges() {
    let tmp = TempDir::new("cc_leg");
    let case = c11_case("cc_case");
    let cfg_missing = cc_cfg("miss", tmp.path().join("no-cc"), tmp.path().join("no-cxx"), false);
    assert_leg_err(&run_compiler_case(&cfg_missing, &case, tmp.path()), false, "failed to spawn");
    let fail_cc = write_script(&tmp.path().join("fail-cc"), "echo 'compile error' >&2; exit 1");
    let cfg_fail = cc_cfg("fail", fail_cc.clone(), fail_cc, false);
    assert_leg_err(&run_compiler_case(&cfg_fail, &case, tmp.path()), true, "compile error");
    let noop_cc = write_script(&tmp.path().join("noop-cc"), "exit 0");
    let cfg_exec = cc_cfg("noop", noop_cc.clone(), noop_cc, false);
    assert_leg_err(&run_compiler_case(&cfg_exec, &case, tmp.path()), false, "failed to execute");
}
