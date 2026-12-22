// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-cpp-diff` covering verdict edge cases,
//! `run_compiler_case` filesystem/rendering failures, and hermetic CLI tool and
//! repository-root discovery.

#![forbid(unsafe_code)]

use std::{
    env,
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_cpp_diff::{
    compiler_leg::{run_compiler_case, CompilerLegConfig},
    corpus::{Category, CorpusCase, Language, ReturnType},
    lean_driver::{compute_trusted_cache_key, TRUSTED_CACHE_STAMP_FILE, TRUSTED_CPP_MODULES},
    verdict::{
        classify_case, CaseExpectation, CppIntWidth, CppScalarValue, CppSign, LegOutcome, Verdict,
        VerdictSpec,
    },
};
use serde_json::json;

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir =
            env::temp_dir().join(format!("cpp-diff-cli-{tag}-{}-{ns}-{id}", std::process::id()));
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

fn write_exec(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create stub parent");
    }
    let script = format!("#!/bin/sh\nset -eu\n{body}\n");
    #[cfg(unix)]
    {
        use std::io::Write as _;
        // Write via a separate child `/bin/sh` so concurrent test forks cannot
        // inherit a writable FD and trigger `ETXTBSY` on exec.
        let mut child = Command::new("/bin/sh")
            .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh", path.to_str().expect("utf8")])
            .stdin(Stdio::piped())
            .spawn()
            .expect("spawn script writer");
        child.stdin.take().expect("stdin").write_all(script.as_bytes()).expect("write script");
        assert!(child.wait().expect("wait script writer").success(), "script writer failed");
    }
    #[cfg(not(unix))]
    fs::write(path, script).expect("write script");
}

fn simple_case(id: &str, args: Vec<CppScalarValue>) -> CorpusCase {
    CorpusCase {
        id: id.to_owned(),
        category: Category::IntPromotionsAndWrap,
        language: Language::C11,
        entry: "entry_fn".to_owned(),
        return_type: ReturnType::I32,
        args,
        extra_flags: vec![],
        expectation: CaseExpectation::Defined,
        expected_return: Some(CppScalarValue::i32(42)),
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: id.to_owned(),
        source: "int entry_fn(void) { return 42; }\n".to_owned(),
    }
}

fn valid_add_i32_bundle() -> String {
    let i32_t = json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false});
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
            "symbol": "add_i32", "unmangled_name": "add_i32", "is_extern_c": true,
            "is_definition": true, "is_variadic": false, "return_ty": i32_t, "params": [],
            "abi_witness": {"cc": "c", "param_passing": [], "return_passing": {
                "kind": "direct_int", "bits": 32
            }},
            "body_stmt": {"kind": "compound", "stmts": [ret]}
        }]
    }))
    .expect("serialize bundle")
}

struct CliFixture {
    _tmp: TempDir,
    repo: PathBuf,
    cache: PathBuf,
    home: PathBuf,
    bin_dir: PathBuf,
    elan_lean: PathBuf,
    dump_stub: PathBuf,
    cc_stub: PathBuf,
    cxx_stub: PathBuf,
}

fn setup_cli_fixture(tag: &str) -> CliFixture {
    let tmp = TempDir::new(tag);
    let repo = tmp.path().join("repo");
    let cache = tmp.path().join("cache");
    let prefix = tmp.path().join("lean_prefix");
    let home = tmp.path().join("home");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(prefix.join("lib/lean")).expect("prefix");
    let lean_root = repo.join("trusted/lean");
    fs::create_dir_all(&lean_root).expect("lean root");
    fs::write(lean_root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").expect("toolchain");
    for module in TRUSTED_CPP_MODULES {
        let rel = module.replace('.', "/");
        let src = lean_root.join(format!("{rel}.lean"));
        fs::create_dir_all(src.parent().expect("src parent")).expect("mkdir src");
        fs::write(&src, format!("-- {module}\n")).expect("write module");
        let olean = cache.join(format!("{rel}.olean"));
        fs::create_dir_all(olean.parent().expect("olean parent")).expect("mkdir olean");
        fs::write(&olean, b"fake-olean").expect("write olean");
    }
    let key = compute_trusted_cache_key(&repo, "Lean (version 4.35.0)").expect("cache key");
    fs::write(cache.join(TRUSTED_CACHE_STAMP_FILE), format!("{key}\n")).expect("stamp");

    let elan_lean = home.join(".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean");
    let lean_body = format!(
        "case \"${{1:-}}\" in\n\
         --print-prefix) echo '{}' ;;\n\
         --version) echo 'Lean (version 4.35.0)' ;;\n\
         *) case \"$*\" in\n\
              *BatchDriver_0.lean*) echo 'ANNEAL_CPP_DIFF_CASE:c11_add_i32_defined:\
                DONE:int:w32:signed:42:steps=1' ;;\n\
              *) : ;;\n\
            esac ;;\n\
         esac",
        prefix.display()
    );
    write_exec(&elan_lean, &lean_body);

    let bundle = valid_add_i32_bundle();
    let dump_body = format!(
        "out=''\n\
         for a in \"$@\"; do case \"$a\" in --output=*) out=\"${{a#--output=}}\" ;; esac; done\n\
         printf '%s' '{bundle}' > \"$out\""
    );
    let dump_stub = bin_dir.join("anneal-clang-dump");
    write_exec(&dump_stub, &dump_body);

    let cc_body = "out=''; prev=''\n\
         for a in \"$@\"; do [ \"$prev\" = '-o' ] && out=\"$a\"; prev=\"$a\"; done\n\
         printf '#!/bin/sh\\necho \"ANNEAL_CPP_DIFF_RET:int:w32:signed:42\"\\n' > \"$out\"\n\
         /bin/chmod 755 \"$out\"";
    let cc_stub = bin_dir.join("clang-19");
    let cxx_stub = bin_dir.join("clang++-19");
    write_exec(&cc_stub, cc_body);
    write_exec(&cxx_stub, cc_body);

    CliFixture { _tmp: tmp, repo, cache, home, bin_dir, elan_lean, dump_stub, cc_stub, cxx_stub }
}

fn assert_unexpected_err(verdict: &Verdict, needle: &str) {
    match verdict {
        Verdict::UnexpectedError { detail } => {
            assert!(detail.contains(needle), "expected `{needle}` in `{detail}`");
        }
        other => panic!("expected UnexpectedError containing `{needle}`, got {other:?}"),
    }
}

#[test]
fn scalar_ctors_c_expr_and_verdict_classification_edges() {
    assert_eq!(CppIntWidth::W8.lean_ctor(), ".w8");
    assert_eq!(CppIntWidth::W16.lean_ctor(), ".w16");
    assert_eq!(CppIntWidth::W32.lean_ctor(), ".w32");
    assert_eq!(CppIntWidth::W64.lean_ctor(), ".w64");
    assert_eq!(CppIntWidth::W128.lean_ctor(), ".w128");
    assert_eq!(CppSign::Signed.lean_ctor(), ".signed");
    assert_eq!(CppSign::Unsigned.lean_ctor(), ".unsigned");
    assert_eq!(CppScalarValue::i64(-7).to_c_expr().as_deref(), Ok("((int64_t)(-7LL))"));

    let seven = CppScalarValue::i32(7);
    let ret_seven = LegOutcome::Returned { value: seven.clone() };
    let defined_unpinned = VerdictSpec {
        expectation: CaseExpectation::Defined,
        expected_return: None,
        ubsan_detectable: false,
        expected_unsupported_stage: None,
    };
    assert_eq!(
        classify_case(&defined_unpinned, &ret_seven, &ret_seven, None),
        Verdict::DefinedMatch { value: seven }
    );

    assert_unexpected_err(
        &classify_case(&defined_unpinned, &LegOutcome::OutOfFuel { fuel: 5 }, &ret_seven, None),
        "lean out of fuel (5 steps)",
    );
    assert_unexpected_err(
        &classify_case(
            &defined_unpinned,
            &LegOutcome::ToolError { detail: "io".into() },
            &ret_seven,
            None,
        ),
        "lean tool error: io",
    );
    assert_unexpected_err(
        &classify_case(
            &defined_unpinned,
            &LegOutcome::CompileError { detail: "syntax".into() },
            &ret_seven,
            None,
        ),
        "lean elaboration error: syntax",
    );

    let strict_ub = VerdictSpec {
        expectation: CaseExpectation::StrictUb,
        expected_return: None,
        ubsan_detectable: true,
        expected_unsupported_stage: None,
    };
    let ret_zero = LegOutcome::Returned { value: CppScalarValue::i32(0) };
    assert_unexpected_err(
        &classify_case(&strict_ub, &ret_zero, &ret_zero, None),
        "vacuous strict_ub case",
    );

    let exp_unsup = VerdictSpec {
        expectation: CaseExpectation::ExpectedUnsupported,
        expected_return: None,
        ubsan_detectable: false,
        expected_unsupported_stage: None,
    };
    assert_unexpected_err(
        &classify_case(&exp_unsup, &ret_zero, &ret_zero, None),
        "expected_unsupported case unexpectedly returned",
    );
    assert_unexpected_err(
        &classify_case(
            &exp_unsup,
            &LegOutcome::UndefinedBehavior { detail: "ub".into() },
            &ret_zero,
            None,
        ),
        "expected_unsupported case unexpectedly faulted UB",
    );
}

#[test]
fn compiler_leg_mkdir_harness_render_and_source_write_error_edges() {
    let tmp = TempDir::new("compiler_edges");
    let cfg = CompilerLegConfig {
        label: "lbl".to_owned(),
        c_compiler: tmp.path().join("unused-cc"),
        cxx_compiler: tmp.path().join("unused-cxx"),
        enable_asan: false,
    };

    let regular_file = tmp.path().join("not_a_dir");
    fs::write(&regular_file, b"file").expect("write regular file");
    let mkdir_err = run_compiler_case(&cfg, &simple_case("mkdir_case", vec![]), &regular_file);
    match &mkdir_err {
        LegOutcome::ToolError { detail } => assert!(detail.contains("cannot create "), "{detail}"),
        other => panic!("expected ToolError for cannot create, got {other:?}"),
    }

    let void_arg_case = simple_case("bad_arg", vec![CppScalarValue::Void]);
    let render_err = run_compiler_case(&cfg, &void_arg_case, tmp.path());
    match &render_err {
        LegOutcome::ToolError { detail } => assert!(detail.contains("void cannot"), "{detail}"),
        other => panic!("expected ToolError on render_harness failure, got {other:?}"),
    }

    let write_case = simple_case("write_case", vec![]);
    let blocking_src = tmp.path().join("cc_lbl").join("write_case.c");
    fs::create_dir_all(&blocking_src).expect("create dir at source file path");
    let write_err = run_compiler_case(&cfg, &write_case, tmp.path());
    match &write_err {
        LegOutcome::ToolError { detail } => assert!(detail.contains("cannot write "), "{detail}"),
        other => panic!("expected ToolError for cannot write, got {other:?}"),
    }
}

fn run_cli(
    label: &str,
    cwd: Option<&Path>,
    envs: &[(&str, &OsStr)],
    extra_args: &[&str],
    cache: &Path,
) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_anneal-cpp-diff"));
    cmd.env_clear();
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    for &(k, v) in envs {
        cmd.env(k, v);
    }
    let cache_s = cache.to_str().expect("utf8");
    let out = cmd
        .args(["--lean-cache-dir", cache_s, "--no-gcc", "--filter", "c11_add_i32_defined"])
        .args(extra_args)
        .output()
        .expect("run anneal-cpp-diff");
    assert!(
        out.status.success(),
        "{label} failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn cli_discovers_tools_via_path_repo_root_from_cwd_and_lean_via_elan() {
    let fx = setup_cli_fixture("cli_disc");
    let (repo, lean) = (fx.repo.to_str().expect("utf8"), fx.elan_lean.to_str().expect("utf8"));
    let (dump, cc, cxx) = (
        fx.dump_stub.to_str().expect("utf8"),
        fx.cc_stub.to_str().expect("utf8"),
        fx.cxx_stub.to_str().expect("utf8"),
    );

    // Discover `anneal-clang-dump`, `clang-19`, and `clang++-19` via `PATH`.
    run_cli(
        "PATH discovery",
        None,
        &[("PATH", fx.bin_dir.as_os_str())],
        &["--repo-root", repo, "--lean", lean],
        &fx.cache,
    );

    // Auto-detect `--repo-root` by walking up from a nested working directory.
    let nested_cwd = fx.repo.join("nested/sub");
    fs::create_dir_all(&nested_cwd).expect("create nested cwd");
    run_cli(
        "repo-root cwd discovery",
        Some(&nested_cwd),
        &[],
        &["--clang-dump", dump, "--lean", lean, "--cc", cc, "--cxx", cxx],
        &fx.cache,
    );

    // Auto-detect `--lean` via `lean-toolchain` slug inside `$HOME/.elan`.
    run_cli(
        "elan lean discovery",
        None,
        &[("HOME", fx.home.as_os_str()), ("PATH", OsStr::new(""))],
        &["--repo-root", repo, "--clang-dump", dump, "--cc", cc, "--cxx", cxx],
        &fx.cache,
    );
}
