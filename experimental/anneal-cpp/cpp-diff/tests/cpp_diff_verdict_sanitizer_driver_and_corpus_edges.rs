// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal-cpp-diff`: scalar `to_c_expr` / `parse_tagged`,
//! buffer alignment caps, secondary `ToolError` classification, sanitizer
//! startup errors, corpus metadata validation, cache framing, and CLI driver
//! discovery/exit-code paths.

#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_cpp_diff::{
    compiler_leg::{classify_exit, is_sanitizer_startup_error},
    corpus::default_corpus,
    lean_driver::{compute_trusted_cache_key, TRUSTED_CACHE_STAMP_FILE, TRUSTED_CPP_MODULES},
    verdict::{
        classify_case, CaseExpectation, CppBufferArg, CppIntWidth, CppScalarValue, CppSign,
        LegOutcome, UnsupportedStage, Verdict, VerdictSpec, MAX_BUFFER_ALIGN,
    },
};
use serde_json::json;

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("cpp-diff-{tag}-{}-{ns}-{id}", std::process::id()));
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

fn setup_repo(root: &Path, toolchain: Option<&str>, overrides: &[(&str, &str)]) {
    let lean_root = root.join("trusted/lean");
    fs::create_dir_all(&lean_root).expect("lean root");
    if let Some(tc) = toolchain {
        fs::write(lean_root.join("lean-toolchain"), format!("{tc}\n")).expect("write toolchain");
    }
    for module in TRUSTED_CPP_MODULES {
        let src = lean_root.join(format!("{}.lean", module.replace('.', "/")));
        fs::create_dir_all(src.parent().expect("parent")).expect("mkdir src");
        let body = overrides
            .iter()
            .find(|(m, _)| m == module)
            .map(|(_, text)| (*text).to_owned())
            .unwrap_or_else(|| format!("-- {module}\n"));
        fs::write(&src, body).expect("write module");
    }
}

#[cfg(unix)]
fn write_script(path: &Path, body: &str) -> PathBuf {
    use std::{io::Write as _, process::Stdio};
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create script parent");
    }
    let text = format!("#!/bin/sh\nset -eu\n{body}\n");
    let mut child = Command::new("/bin/sh")
        .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh", path.to_str().expect("utf8")])
        .stdin(Stdio::piped())
        .spawn()
        .expect("spawn script writer");
    child.stdin.take().expect("stdin").write_all(text.as_bytes()).expect("write script");
    assert!(child.wait().expect("wait").success(), "script writer failed");
    path.to_path_buf()
}

#[cfg(unix)]
fn write_fake_clang_dump(path: &Path) -> PathBuf {
    let i32_ty = json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false});
    let rp = json!({"kind": "direct_int", "bits": 32});
    let body = json!({
        "kind": "compound",
        "stmts": [{
            "kind": "return",
            "expr": {
                "kind": "int_lit", "value_str": "42", "bits": 32, "signed": true,
                "ty": i32_ty, "value_category": "prvalue"
            }
        }]
    });
    let bundle = serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu", "tu_main_file": "c.c",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": false, "lang_standard": "c11"
        },
        "records": [],
        "functions": [{
            "symbol": "add_i32", "unmangled_name": "add_i32", "is_extern_c": true,
            "is_definition": true, "is_variadic": false, "return_ty": i32_ty,
            "params": [
                {"name": "a", "ty": i32_ty, "is_const": false},
                {"name": "b", "ty": i32_ty, "is_const": false}
            ],
            "abi_witness": {
                "cc": "c", "param_passing": [rp.clone(), rp.clone()], "return_passing": rp
            },
            "body_stmt": body
        }]
    }))
    .expect("serialize bundle");
    let script = format!(
        "out=\n\
         for a in \"$@\"; do\n\
           case \"$a\" in --output=*) out=\"${{a#--output=}}\" ;; esac\n\
         done\n\
         printf '%s\\n' '{}' > \"$out\"\n\
         exit 0",
        bundle.replace('\'', "'\"'\"'")
    );
    write_script(path, &script)
}

#[cfg(unix)]
fn write_fake_lean(path: &Path, prefix: &Path) -> PathBuf {
    let script = format!(
        "PATH=/usr/bin:/bin\n\
         for a in \"$@\"; do\n\
           if [ \"$a\" = \"--print-prefix\" ]; then printf '%s\\n' '{}'; exit 0; fi\n\
           if [ \"$a\" = \"--version\" ]; then printf 'Lean (version 4.35.0)\\n'; exit 0; fi\n\
         done\n\
         out=\n\
         prev=\n\
         drv=\n\
         for a in \"$@\"; do\n\
           if [ \"$prev\" = \"-o\" ]; then out=\"$a\"; fi\n\
           case \"$a\" in *BatchDriver_*.lean) drv=\"$a\" ;; esac\n\
           prev=\"$a\"\n\
         done\n\
         if [ -n \"$out\" ]; then\n\
           mkdir -p \"$(dirname \"$out\")\" && : > \"$out\"\n\
           exit 0\n\
         fi\n\
         if [ -n \"$drv\" ]; then\n\
           printf 'ANNEAL_CPP_DIFF_CASE:c11_add_i32_defined:DONE:int:w32:signed:42:steps=1\\n'\n\
           exit 0\n\
         fi\n\
         exit 1",
        prefix.display(),
    );
    write_script(path, &script)
}

#[cfg(unix)]
fn write_fake_cc(path: &Path, ret_val: i32) -> PathBuf {
    let script = format!(
        "PATH=/usr/bin:/bin\n\
         out=\n\
         prev=\n\
         for a in \"$@\"; do\n\
           if [ \"$prev\" = \"-o\" ]; then out=\"$a\"; fi\n\
           prev=\"$a\"\n\
         done\n\
         printf '#!/bin/sh\\nprintf \"ANNEAL_CPP_DIFF_RET:' > \"$out\"\n\
         printf 'int:w32:signed:{ret_val}\\\\n\"\\nexit 0\\n' >> \"$out\"\n\
         chmod 755 \"$out\"\n\
         exit 0"
    );
    write_script(path, &script)
}

#[cfg(unix)]
fn run_cli(repo: &Path, cc: &Path, filter: &str, extra: &[&str], envs: &[(&str, &str)]) -> Output {
    let (r, c) = (repo.to_str().expect("utf8"), cc.to_str().expect("utf8"));
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_anneal-cpp-diff"));
    cmd.env("PATH", "");
    for &(k, v) in envs {
        cmd.env(k, v);
    }
    cmd.args(["--repo-root", r, "--cc", c, "--cxx", c, "--no-gcc", "--filter", filter])
        .args(extra)
        .output()
        .expect("spawn anneal-cpp-diff")
}

#[test]
fn verdict_scalar_c_expr_parse_buffer_align_and_secondary_tool_error() {
    let bad_buf = CppBufferArg::new("uint8_t *", vec![0u8; 4])
        .with_const(true)
        .with_align(MAX_BUFFER_ALIGN * 2);
    assert!(bad_buf.validate().unwrap_err().contains("power of two in 1..="));

    assert_eq!(CppScalarValue::parse_tagged("bool:0"), Ok(CppScalarValue::bool_val(false)));
    assert!(CppScalarValue::parse_tagged("int:w32:signed:42:99")
        .unwrap_err()
        .contains("expected int:<width>:<sign>:<bits>"));

    let i16_neg = CppScalarValue::Int {
        width: CppIntWidth::W16,
        sign: CppSign::Signed,
        unsigned_bits: ((-123i16) as u16) as u128,
    };
    let expr_cases = [
        (CppScalarValue::i8(-7), "((int8_t)(-7))"),
        (CppScalarValue::u8(200), "((uint8_t)(200u))"),
        (i16_neg, "((int16_t)(-123))"),
        (CppScalarValue::u16(60000), "((uint16_t)(60000u))"),
        (CppScalarValue::i32(-5), "((int32_t)(-5))"),
        (CppScalarValue::i32(i32::MIN), "(-2147483647 - 1)"),
        (CppScalarValue::u32(42), "((uint32_t)(42u))"),
        (CppScalarValue::i64(-5), "((int64_t)(-5LL))"),
        (CppScalarValue::i64(i64::MIN), "(-9223372036854775807LL - 1LL)"),
        (CppScalarValue::u64(42), "((uint64_t)(42ULL))"),
    ];
    for (val, expected) in expr_cases {
        assert_eq!(val.to_c_expr().expect("to_c_expr"), expected);
    }

    let spec = VerdictSpec {
        expectation: CaseExpectation::ExpectedUnsupported,
        expected_return: None,
        ubsan_detectable: false,
        expected_unsupported_stage: None,
    };
    let lean = LegOutcome::Unsupported { stage: UnsupportedStage::Step, detail: "step".to_owned() };
    let primary = LegOutcome::Returned { value: CppScalarValue::i32(0) };
    let secondary = LegOutcome::ToolError { detail: "gcc crashed".to_owned() };
    let v = classify_case(&spec, &lean, &primary, Some(&secondary));
    let Verdict::UnexpectedError { detail } = v else {
        panic!("expected UnexpectedError for secondary ToolError, got {v:?}");
    };
    assert!(detail.contains("secondary compiler tool error"), "unexpected detail: {detail}");
}

#[test]
fn compiler_leg_sanitizer_startup_and_corpus_id_entry_validation_edges() {
    for phrase in ["ASAN: failed to initialize", "Sanitizer CHECK failed"] {
        let stderr = format!("runtime error: signed integer overflow\n{phrase}");
        assert!(is_sanitizer_startup_error(&stderr), "missing startup match for {phrase}");
        let outcome = classify_exit(None, Some(6), "", &stderr);
        assert!(
            matches!(
                outcome,
                LegOutcome::ToolError { ref detail }
                    if detail.contains("sanitizer startup/internal failure")
            ),
            "expected ToolError for {phrase}, got {outcome:?}"
        );
    }

    let base = default_corpus().into_iter().next().expect("non-empty corpus");
    for bad_id in ["1bad", "_bad"] {
        let mut c = base.clone();
        c.id = bad_id.to_owned();
        assert!(c.validate().unwrap_err().contains("invalid case id"), "accepted {bad_id}");
    }
    let mut bad_entry = base;
    bad_entry.entry = "foo;bar".to_owned();
    assert!(bad_entry.validate().unwrap_err().contains("invalid entry"));
}

#[cfg(unix)]
#[test]
fn lean_driver_cache_key_framing_and_custom_cache_dir_forwarding() {
    let tmp = TempDir::new("cache-edges");
    let (repo1, repo2) = (tmp.path().join("r1"), tmp.path().join("r2"));
    let second_mod = TRUSTED_CPP_MODULES[1];
    for sep in ["", ":0", ":"] {
        let first_with_boundary = format!("A\n{second_mod}{sep}:B");
        let second_with_boundary = format!("B\n{second_mod}{sep}:C");
        setup_repo(
            &repo1,
            None,
            &[(TRUSTED_CPP_MODULES[0], &first_with_boundary), (second_mod, "C")],
        );
        setup_repo(
            &repo2,
            None,
            &[(TRUSTED_CPP_MODULES[0], "A"), (second_mod, &second_with_boundary)],
        );
        let k1 = compute_trusted_cache_key(&repo1, "Lean 4.35.0").expect("k1");
        let k2 = compute_trusted_cache_key(&repo2, "Lean 4.35.0").expect("k2");
        assert_ne!(k1, k2, "cache key must frame module byte lengths across boundaries");
    }

    let (repo, prefix, custom_cache) =
        (tmp.path().join("repo"), tmp.path().join("prefix"), tmp.path().join("custom_cache"));
    fs::create_dir_all(prefix.join("lib/lean")).expect("prefix lib");
    setup_repo(&repo, Some("leanprover/lean4:v4.35.0"), &[]);
    let dump = write_fake_clang_dump(&tmp.path().join("bin/anneal-clang-dump"));
    let lean = write_fake_lean(&tmp.path().join("bin/lean"), &prefix);
    let cc = write_fake_cc(&tmp.path().join("bin/cc"), 42);

    let (d_s, l_s, c_s) = (
        dump.to_str().expect("utf8"),
        lean.to_str().expect("utf8"),
        custom_cache.to_str().expect("utf8"),
    );
    let out = run_cli(
        &repo,
        &cc,
        "c11_add_i32_defined",
        &["--clang-dump", d_s, "--lean", l_s, "--lean-cache-dir", c_s],
        &[],
    );
    assert!(
        out.status.success(),
        "code={:?} stdout={} stderr={}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(custom_cache.join(TRUSTED_CACHE_STAMP_FILE).is_file());
    assert!(custom_cache.join("Trusted/CppSemantics.olean").is_file());
}

#[cfg(unix)]
#[test]
fn cli_empty_filter_failure_exit_code_clang_dump_env_and_elan_discovery() {
    let tmp = TempDir::new("cli-edges");
    let (repo, prefix, home) =
        (tmp.path().join("repo"), tmp.path().join("prefix"), tmp.path().join("home"));
    fs::create_dir_all(prefix.join("lib/lean")).expect("prefix lib");
    setup_repo(&repo, Some("leanprover/lean4:v4.20.0"), &[]);

    let dump = write_fake_clang_dump(&tmp.path().join("bin/anneal-clang-dump"));
    let elan_lean = write_fake_lean(
        &home.join(".elan/toolchains/leanprover--lean4---v4.20.0/bin/lean"),
        &prefix,
    );
    let cc_ok = write_fake_cc(&tmp.path().join("bin/cc_ok"), 42);
    let cc_bad = write_fake_cc(&tmp.path().join("bin/cc_bad"), 0);
    let (d_s, l_s) = (dump.to_str().expect("utf8"), elan_lean.to_str().expect("utf8"));

    let empty = run_cli(
        &repo,
        &cc_ok,
        "__no_such_case_in_corpus__",
        &["--clang-dump", d_s, "--lean", l_s],
        &[],
    );
    assert_eq!(empty.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&empty.stderr).contains("no corpus cases matched filter"));

    let fail =
        run_cli(&repo, &cc_bad, "c11_add_i32_defined", &["--clang-dump", d_s, "--lean", l_s], &[]);
    assert_eq!(fail.status.code(), Some(1), "mismatch must exit 1");
    assert!(String::from_utf8_lossy(&fail.stdout).contains("DEFINED_MISMATCH"));

    let discovered = run_cli(
        &repo,
        &cc_ok,
        "c11_add_i32_defined",
        &[],
        &[("ANNEAL_CLANG_DUMP", d_s), ("HOME", home.to_str().expect("utf8"))],
    );
    assert!(
        discovered.status.success(),
        "env/elan discovery failed: {}",
        String::from_utf8_lossy(&discovered.stderr)
    );
}
