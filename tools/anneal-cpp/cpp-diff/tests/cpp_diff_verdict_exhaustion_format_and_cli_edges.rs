// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-cpp-diff` scalar display
//! formatting, `verdict::classify_case` fail-closed error edges across
//! `Defined`, `StrictUb`, and `ExpectedUnsupported`, and CLI `--keep-temp`
//! scratch-directory retention.

#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_cpp_diff::{
    lean_driver::{compute_trusted_cache_key, TRUSTED_CACHE_STAMP_FILE, TRUSTED_CPP_MODULES},
    verdict::{
        classify_case, CaseExpectation, CppScalarValue, LegOutcome, UnsupportedStage, Verdict,
        VerdictSpec,
    },
};

static NONCE: AtomicU64 = AtomicU64::new(0);

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Self {
        let mut b = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            b.mode(0o700);
        }
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let pid = std::process::id();
        for _ in 0..16 {
            let seq = NONCE.fetch_add(1, Ordering::Relaxed);
            let dir = env::temp_dir().join(format!("cpp-diff-edge-{tag}-{pid}-{ns}-{seq}"));
            if b.create(&dir).is_ok() {
                return Self(dir);
            }
        }
        panic!("failed to create exclusive scoped temp directory for {tag}");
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

fn write_exec_script(dir: &Path, name: &str, body: &str) -> PathBuf {
    let dest = dir.join(name);
    let seq = NONCE.fetch_add(1, Ordering::Relaxed);
    let stage = dir.join(format!(".{name}.tmp.{}.{seq}", std::process::id()));
    let content = format!("#!/bin/sh\nset -eu\n{body}\n");
    fs::write(&stage, content).expect("write staged script");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&stage, fs::Permissions::from_mode(0o755)).expect("chmod 0755");
    }
    fs::rename(&stage, &dest).expect("atomic rename script");
    dest
}

fn spec(expectation: CaseExpectation, expected_return: Option<&CppScalarValue>) -> VerdictSpec<'_> {
    VerdictSpec {
        expectation,
        expected_return,
        ubsan_detectable: true,
        expected_unsupported_stage: None,
    }
}

fn ret_i32(v: i32) -> LegOutcome {
    LegOutcome::Returned { value: CppScalarValue::i32(v) }
}

#[test]
fn scalar_display_and_classify_case_error_exhaustion_edges() {
    // `Display for CppScalarValue` formats `Void`, `Bool`, and `Unsigned`.
    assert_eq!(CppScalarValue::Void.to_string(), "void");
    assert_eq!(CppScalarValue::bool_val(true).to_string(), "bool(true)");
    assert_eq!(CppScalarValue::bool_val(false).to_string(), "bool(false)");
    assert_eq!(CppScalarValue::u32(7).to_string(), "u32(7)");
    assert_eq!(CppScalarValue::u64(u64::MAX).to_string(), "u64(18446744073709551615)");
    assert_eq!(CppScalarValue::i32(-5).to_string(), "i32(-5)");

    let def = spec(CaseExpectation::Defined, None);
    let ok1 = ret_i32(1);

    // `classify_case`: Lean `CompileError` produces `UnexpectedError`.
    assert_eq!(
        classify_case(&def, &LegOutcome::CompileError { detail: "elab".into() }, &ok1, None),
        Verdict::UnexpectedError { detail: "lean elaboration error: elab".into() }
    );

    // `classify_defined`: primary `UndefinedBehavior` with non-return,
    // non-UB Lean outcome fails closed as `UnexpectedError`.
    let lean_unsup = LegOutcome::Unsupported { stage: UnsupportedStage::Step, detail: "op".into() };
    assert_eq!(
        classify_case(
            &def,
            &lean_unsup,
            &LegOutcome::UndefinedBehavior { detail: "ub".into() },
            None
        ),
        Verdict::UnexpectedError {
            detail: format!("defined case trapped in compiler (ub); Lean reported {lean_unsup:?}")
        }
    );

    // `classify_defined`: primary `CompileError` and unexpected outcome.
    assert_eq!(
        classify_case(&def, &ok1, &LegOutcome::CompileError { detail: "ce".into() }, None),
        Verdict::UnexpectedError {
            detail: "primary compiler failed to compile defined case: ce".into()
        }
    );
    let pri_fuel = LegOutcome::OutOfFuel { fuel: 9 };
    assert_eq!(
        classify_case(&def, &ok1, &pri_fuel, None),
        Verdict::UnexpectedError {
            detail: format!("unexpected primary compiler outcome on defined case: {pri_fuel:?}")
        }
    );

    // `classify_defined`: secondary `CompileError` and unexpected outcome.
    assert_eq!(
        classify_case(
            &def,
            &ok1,
            &ok1,
            Some(&LegOutcome::CompileError { detail: "sec_ce".into() })
        ),
        Verdict::UnexpectedError {
            detail: "secondary compiler failed to compile defined case: sec_ce".into()
        }
    );
    let sec_unsup = LegOutcome::Unsupported { stage: UnsupportedStage::Init, detail: "s".into() };
    assert_eq!(
        classify_case(&def, &ok1, &ok1, Some(&sec_unsup)),
        Verdict::UnexpectedError {
            detail: format!("unexpected secondary compiler outcome on defined case: {sec_unsup:?}")
        }
    );

    // `classify_defined`: matching Lean and primary values disagreeing with
    // pinned `expected_return` yield `DefinedMismatch`.
    let pin = CppScalarValue::i32(99);
    assert_eq!(
        classify_case(&spec(CaseExpectation::Defined, Some(&pin)), &ok1, &ok1, None),
        Verdict::DefinedMismatch {
            detail: "both legs returned i32(1), expected pinned value i32(99)".into()
        }
    );

    // `classify_defined`: Lean `Unsupported` yields `UnexpectedError`.
    assert_eq!(
        classify_case(&def, &lean_unsup, &ok1, None),
        Verdict::UnexpectedError {
            detail: "unexpected Step unsupported on defined case: op".into()
        }
    );

    // `classify_strict_ub`: Lean `Unsupported` yields `UnexpectedError`.
    let ub_spec = spec(CaseExpectation::StrictUb, None);
    let lean_init_unsup =
        LegOutcome::Unsupported { stage: UnsupportedStage::Init, detail: "init".into() };
    assert_eq!(
        classify_case(
            &ub_spec,
            &lean_init_unsup,
            &LegOutcome::UndefinedBehavior { detail: "ub".into() },
            None
        ),
        Verdict::UnexpectedError {
            detail: "unexpected Init unsupported on strict_ub case: init".into()
        }
    );

    // `classify_expected_unsupported`: primary `CompileError` yields
    // `UnexpectedError`.
    let exp_unsup = spec(CaseExpectation::ExpectedUnsupported, None);
    assert_eq!(
        classify_case(
            &exp_unsup,
            &lean_unsup,
            &LegOutcome::CompileError { detail: "bad".into() },
            None
        ),
        Verdict::UnexpectedError {
            detail: "expected_unsupported case failed to compile in primary compiler: bad".into()
        }
    );

    // `classify_expected_unsupported`: Lean `Returned` and `UndefinedBehavior`
    // both fail closed as `UnexpectedError`.
    assert_eq!(
        classify_case(&exp_unsup, &ok1, &ok1, None),
        Verdict::UnexpectedError {
            detail: "expected_unsupported case unexpectedly returned i32(1)".into()
        }
    );
    assert_eq!(
        classify_case(
            &exp_unsup,
            &LegOutcome::UndefinedBehavior { detail: "ub".into() },
            &ok1,
            None
        ),
        Verdict::UnexpectedError {
            detail: "expected_unsupported case unexpectedly faulted UB (ub)".into()
        }
    );
}

#[test]
fn cli_keep_temp_preserves_scratch_dir_and_default_removes_it() {
    let root = ScopedDir::new("cli-keep-temp");
    let repo = root.path().join("repo");
    let cache = root.path().join("cache");
    let tools = root.path().join("tools");
    let tmp_nokeep = root.path().join("tmp_nokeep");
    let tmp_keep = root.path().join("tmp_keep");
    fs::create_dir_all(&tools).expect("mkdir tools");
    fs::create_dir_all(&tmp_nokeep).expect("mkdir tmp_nokeep");
    fs::create_dir_all(&tmp_keep).expect("mkdir tmp_keep");

    let lean_root = repo.join("trusted/lean");
    fs::create_dir_all(&lean_root).expect("mkdir lean root");
    fs::write(lean_root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").expect("write tc");
    for module in TRUSTED_CPP_MODULES {
        let rel = module.replace('.', "/");
        let src = lean_root.join(format!("{rel}.lean"));
        let olean = cache.join(format!("{rel}.olean"));
        fs::create_dir_all(src.parent().expect("src parent")).expect("mkdir src");
        fs::create_dir_all(olean.parent().expect("olean parent")).expect("mkdir olean");
        fs::write(&src, format!("-- {module}\n")).expect("write module");
        fs::write(&olean, b"fake-olean").expect("write olean");
    }
    let key = compute_trusted_cache_key(&repo, "Lean (version 4.35.0)").expect("cache key");
    fs::write(cache.join(TRUSTED_CACHE_STAMP_FILE), format!("{key}\n")).expect("write stamp");

    let dump_json = sample_bundle_json();
    let dump_bin = write_exec_script(
        &tools,
        "clang-dump",
        &format!(
            "out=''\n\
             for a in \"$@\"; do\n\
               case \"$a\" in --output=*) out=\"${{a#--output=}}\" ;; esac\n\
             done\n\
             printf '%s' '{dump_json}' > \"$out\""
        ),
    );
    let prefix = root.path().join("lean_prefix");
    fs::create_dir_all(prefix.join("lib/lean")).expect("mkdir prefix");
    let lean_out = "ANNEAL_CPP_DIFF_CASE:c11_add_i32_defined:DONE:int:w32:signed:42:steps=1";
    let lean_bin = write_exec_script(
        &tools,
        "lean",
        &format!(
            "case \"$1\" in\n\
               --print-prefix) echo '{}' ;;\n\
               --version) echo 'Lean (version 4.35.0)' ;;\n\
               *) echo '{lean_out}' ;;\n\
             esac",
            prefix.display()
        ),
    );
    let cc_bin = write_exec_script(
        &tools,
        "cc",
        "out=''; prev=''\n\
         for a in \"$@\"; do [ \"$prev\" = '-o' ] && out=\"$a\"; prev=\"$a\"; done\n\
         printf '#!/bin/sh\\necho \"ANNEAL_CPP_DIFF_RET:int:w32:signed:42\"\\n' > \"$out\"\n\
         chmod +x \"$out\"",
    );

    let bin = env!("CARGO_BIN_EXE_anneal-cpp-diff");
    let run_cli = |tmpdir: &Path, keep: bool| {
        let mut cmd = Command::new(bin);
        cmd.env("TMPDIR", tmpdir).args([
            "--repo-root",
            repo.to_str().expect("utf8"),
            "--clang-dump",
            dump_bin.to_str().expect("utf8"),
            "--lean",
            lean_bin.to_str().expect("utf8"),
            "--lean-cache-dir",
            cache.to_str().expect("utf8"),
            "--cc",
            cc_bin.to_str().expect("utf8"),
            "--cxx",
            cc_bin.to_str().expect("utf8"),
            "--no-gcc",
            "--no-asan",
            "--filter",
            "c11_add_i32_defined",
            "--json",
        ]);
        if keep {
            cmd.arg("--keep-temp");
        }
        let out = cmd.output().expect("run anneal-cpp-diff");
        assert!(
            out.status.success(),
            "status={:?}\nstdout={}\nstderr={}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    };

    // Without `--keep-temp`, the temporary work directory is deleted on exit.
    run_cli(&tmp_nokeep, false);
    let nokeep_entries: Vec<_> =
        fs::read_dir(&tmp_nokeep).expect("read tmp_nokeep").map(|e| e.unwrap().path()).collect();
    assert!(nokeep_entries.is_empty(), "expected cleanup, left {nokeep_entries:?}");

    // With `--keep-temp`, the `anneal-cpp-diff-*` work dir remains on disk.
    run_cli(&tmp_keep, true);
    let keep_entries: Vec<_> =
        fs::read_dir(&tmp_keep).expect("read tmp_keep").map(|e| e.unwrap().path()).collect();
    assert_eq!(keep_entries.len(), 1, "expected 1 kept dir, got {keep_entries:?}");
    let kept = &keep_entries[0];
    assert!(
        kept.is_dir()
            && kept
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("anneal-cpp-diff-")),
        "unexpected kept entry: {kept:?}"
    );
}

fn sample_bundle_json() -> String {
    let i32_t =
        serde_json::json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false});
    let dp = serde_json::json!({"kind": "direct_int", "bits": 32});
    let ret = serde_json::json!({
        "kind": "return",
        "expr": {
            "kind": "int_lit", "value_str": "42", "bits": 32,
            "signed": true, "ty": i32_t, "value_category": "prvalue"
        }
    });
    serde_json::json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu", "tu_main_file": "c.c",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": false, "lang_standard": "c11"
        },
        "records": [],
        "functions": [{
            "symbol": "add_i32", "unmangled_name": "add_i32", "is_extern_c": true,
            "is_definition": true, "is_variadic": false, "return_ty": i32_t,
            "params": [
                {"name": "a", "ty": i32_t, "is_const": false},
                {"name": "b", "ty": i32_t, "is_const": false}
            ],
            "abi_witness": {"cc": "c", "param_passing": [dp, dp], "return_passing": dp},
            "body_stmt": {"kind": "compound", "stmts": [ret]}
        }]
    })
    .to_string()
}
