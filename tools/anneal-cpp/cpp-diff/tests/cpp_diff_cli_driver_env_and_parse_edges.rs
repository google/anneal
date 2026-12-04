// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-cpp-diff` CLI discovery and default flags,
//! relative `LeanLegConfig` path resolution, child `LEAN_PATH`/`LEAN_SYSROOT`
//! environments, and `verdict` parsing whitespace/boolean edges.

#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Component, Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_cpp_diff::{
    corpus::{Category, CorpusCase, Language, ReturnType},
    lean_driver::{run_lean_leg, LeanLegConfig, TRUSTED_CPP_MODULES},
    verdict::{CaseExpectation, CppIntWidth, CppScalarValue, CppSign, LegOutcome},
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

fn setup_repo(root: &Path, with_toolchain: bool) {
    let lean_root = root.join("trusted/lean");
    fs::create_dir_all(&lean_root).expect("lean root");
    if with_toolchain {
        fs::write(lean_root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").expect("tc");
    }
    for module in TRUSTED_CPP_MODULES {
        let rel = module.replace('.', "/");
        let src = lean_root.join(format!("{rel}.lean"));
        fs::create_dir_all(src.parent().expect("parent")).expect("mkdir src");
        fs::write(&src, format!("-- {module}\n")).expect("write module");
    }
}

#[cfg(unix)]
fn write_fake_clang_dump(path: &Path) -> PathBuf {
    let u32_json = json!({"kind": "int", "bits": 32, "signed": false, "is_char_like": false});
    let rp_json = json!({"kind": "direct_int", "bits": 32});
    let body_json = json!({
        "kind": "compound",
        "stmts": [{
            "kind": "return",
            "expr": {
                "kind": "int_lit", "value_str": "0", "bits": 32, "signed": false,
                "ty": u32_json, "value_category": "prvalue"
            }
        }]
    });
    let bundle_prefix = serde_json::to_string(&json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu", "tu_main_file": "c.c",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": false, "lang_standard": "c11"
        },
        "records": [],
        "functions": [{
            "symbol": "__ENTRY__", "unmangled_name": "__ENTRY__", "is_extern_c": true,
            "is_definition": true, "is_variadic": false, "return_ty": u32_json,
            "params": [{"name": "a", "ty": u32_json, "is_const": false},
                       {"name": "b", "ty": u32_json, "is_const": false}],
            "abi_witness": {
                "cc": "c", "param_passing": [rp_json.clone(), rp_json.clone()],
                "return_passing": rp_json
            },
            "body_stmt": body_json
        }]
    }))
    .expect("serialize bundle");
    let (pre, post) = bundle_prefix.split_once("__ENTRY__").expect("split entry");
    let (mid, tail) = post.split_once("__ENTRY__").expect("split entry 2");
    let script = format!(
        "entry=entry_fn\n\
         out=\n\
         for a in \"$@\"; do\n\
           case \"$a\" in\n\
             --entry=*) entry=\"${{a#--entry=}}\" ;;\n\
             --output=*) out=\"${{a#--output=}}\" ;;\n\
           esac\n\
         done\n\
         printf '%s%s%s%s%s\\n' '{}' \"$entry\" '{}' \"$entry\" '{}' > \"$out\"\n\
         exit 0",
        pre.replace('\'', "'\"'\"'"),
        mid.replace('\'', "'\"'\"'"),
        tail.replace('\'', "'\"'\"'")
    );
    write_script(path, &script)
}

#[cfg(unix)]
fn write_fake_cc(path: &Path) -> PathBuf {
    write_script(
        path,
        "out=\n\
         src=\n\
         prev=\n\
         for a in \"$@\"; do\n\
           if [ \"$prev\" = \"-o\" ]; then out=\"$a\"; fi\n\
           case \"$a\" in *.c|*.cpp) src=\"$a\" ;; esac\n\
           prev=\"$a\"\n\
         done\n\
         val=4294967295\n\
         if grep -q 'wrap_u32_add' \"$src\"; then val=4; fi\n\
         printf '#!/bin/sh\\nprintf \"ANNEAL_CPP_DIFF_RET:int:w32:unsigned:%s\\\\n\"\\n' \\\n\
           \"$val\" > \"$out\"\n\
         chmod 755 \"$out\"\n\
         exit 0",
    )
}

#[cfg(unix)]
fn write_fake_lean(path: &Path, prefix: &Path, log: &Path, driver_copy: Option<&Path>) -> PathBuf {
    let copy_cmd = match driver_copy {
        Some(dst) => format!("cp \"$drv\" '{}'\n", dst.display()),
        None => String::new(),
    };
    let script = format!(
        "for a in \"$@\"; do\n\
           if [ \"$a\" = \"--print-prefix\" ]; then\n\
             printf '%s\\n' '{}'\n\
             exit 0\n\
           fi\n\
           if [ \"$a\" = \"--version\" ]; then\n\
             printf 'Lean (version 4.35.0)\\n'\n\
             exit 0\n\
           fi\n\
         done\n\
         out=\n\
         prev=\n\
         drv=\n\
         for a in \"$@\"; do\n\
           if [ \"$prev\" = \"-o\" ]; then out=\"$a\"; fi\n\
           case \"$a\" in\n\
             *BatchDriver_*.lean) drv=\"$a\" ;;\n\
           esac\n\
           prev=\"$a\"\n\
         done\n\
         if [ -n \"$out\" ]; then\n\
           case \"$out\" in\n\
             */lean_cases/*) ;;\n\
             *) printf 'TRUSTED|LP=%s|LS=%s\\n' \"${{LEAN_PATH:-}}\" \"${{LEAN_SYSROOT:-}}\" \\\n\
                  >> '{}' ;;\n\
           esac\n\
           mkdir -p \"$(dirname \"$out\")\" && : > \"$out\"\n\
           exit 0\n\
         fi\n\
         if [ -n \"$drv\" ]; then\n\
           printf 'BATCH|DRV=%s|LP=%s|LS=%s\\n' \\\n\
             \"$drv\" \"${{LEAN_PATH:-}}\" \"${{LEAN_SYSROOT:-}}\" >> '{}'\n\
           {copy_cmd}\
           printf 'ANNEAL_CPP_DIFF_CASE:single_case:DONE:int:w32:unsigned:0\\n'\n\
           printf 'ANNEAL_CPP_DIFF_CASE:c11_u32_wrap_add:DONE:int:w32:unsigned:4\\n'\n\
           printf 'ANNEAL_CPP_DIFF_CASE:c11_u32_wrap_sub:DONE:int:w32:unsigned:4294967295\\n'\n\
           exit 0\n\
         fi\n\
         exit 1",
        prefix.display(),
        log.display(),
        log.display(),
    );
    write_script(path, &script)
}

fn relativize_from_cwd(cwd: &Path, abs_target: &Path) -> PathBuf {
    let up = cwd.components().filter(|c| matches!(c, Component::Normal(_))).count();
    let mut rel = PathBuf::new();
    for _ in 0..up.max(1) {
        rel.push("..");
    }
    for c in abs_target.components() {
        if let Component::Normal(seg) = c {
            rel.push(seg);
        }
    }
    rel
}

#[test]
fn verdict_parse_sign_and_tagged_whitespace_edges() {
    assert_eq!(CppSign::parse_lean_name("Trusted.Signedness. signed "), Ok(CppSign::Signed));
    assert_eq!(CppSign::parse_lean_name(" unsigned "), Ok(CppSign::Unsigned));

    assert_eq!(CppScalarValue::parse_tagged("  void  "), Ok(CppScalarValue::Void));
    assert_eq!(
        CppScalarValue::parse_tagged("  bool:true  "),
        Ok(CppScalarValue::Bool { value: true })
    );
    assert_eq!(
        CppScalarValue::parse_tagged("bool: true "),
        Ok(CppScalarValue::Bool { value: true })
    );
    assert_eq!(CppScalarValue::parse_tagged("bool:1"), Ok(CppScalarValue::Bool { value: true }));
    assert_eq!(
        CppScalarValue::parse_tagged("int:w32:signed: 42 "),
        Ok(CppScalarValue::Int {
            width: CppIntWidth::W32,
            sign: CppSign::Signed,
            unsigned_bits: 42
        })
    );
}

#[cfg(unix)]
#[test]
fn lean_driver_relative_paths_and_child_envs_for_cache_and_batch() {
    let tmp = TempDir::new("lean-rel");
    let (repo, prefix, cache) =
        (tmp.path().join("repo"), tmp.path().join("lean_prefix"), tmp.path().join("rel_cache"));
    fs::create_dir_all(prefix.join("lib/lean")).expect("prefix lib");
    setup_repo(&repo, true);

    let log = tmp.path().join("lean_env.log");
    let lean_bin = write_fake_lean(&tmp.path().join("bin/lean"), &prefix, &log, None);
    let clang_dump = write_fake_clang_dump(&tmp.path().join("bin/clang_dump"));

    // Nest work_dir deeper than cwd so non-absolutized `..` fails there.
    let cwd = env::current_dir().expect("cwd");
    let cwd_depth = cwd.components().filter(|c| matches!(c, Component::Normal(_))).count();
    let mut work_dir = tmp.path().join("work_nest");
    for i in 0..(cwd_depth + 4) {
        work_dir.push(format!("d{i}"));
    }
    fs::create_dir_all(&work_dir).expect("create nested work_dir");

    let rel_lean_bin = relativize_from_cwd(&cwd, &lean_bin);
    let rel_cache_dir = relativize_from_cwd(&cwd, &cache);
    assert!(rel_lean_bin.is_relative() && rel_cache_dir.is_relative());

    let cfg = LeanLegConfig {
        repo_root: repo.clone(),
        clang_dump,
        lean_bin: rel_lean_bin,
        lean_cache_dir: Some(rel_cache_dir),
        fuel: 40,
        batch_size: 4,
    };
    let case = CorpusCase {
        id: "single_case".to_owned(),
        category: Category::IntPromotionsAndWrap,
        language: Language::C11,
        entry: "single_entry".to_owned(),
        return_type: ReturnType::U32,
        args: vec![CppScalarValue::u32(1), CppScalarValue::u32(2)],
        extra_flags: vec![],
        expectation: CaseExpectation::Defined,
        expected_return: Some(CppScalarValue::u32(0)),
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: "single".to_owned(),
        source: "unsigned single_entry(unsigned a, unsigned b) { return 0; }\n".to_owned(),
    };

    let out = run_lean_leg(&cfg, &[case], &work_dir).expect("run_lean_leg succeeds");
    assert_eq!(
        out.get("single_case"),
        Some(&LegOutcome::Returned { value: CppScalarValue::u32(0) })
    );

    let entries = fs::read_to_string(&log).expect("read lean env log");
    let trusted_lines: Vec<&str> = entries.lines().filter(|l| l.starts_with("TRUSTED|")).collect();
    let batch_lines: Vec<&str> = entries.lines().filter(|l| l.starts_with("BATCH|")).collect();
    assert_eq!(trusted_lines.len(), TRUSTED_CPP_MODULES.len());
    assert_eq!(batch_lines.len(), 1);

    let prefix_str = prefix.to_str().expect("utf8 prefix");
    let prefix_lib = prefix.join("lib/lean");
    let cases_dir_str = work_dir.join("lean_cases").to_string_lossy().into_owned();

    for line in trusted_lines.iter().copied().chain(batch_lines.iter().copied()) {
        let lp = line.split("LP=").nth(1).and_then(|s| s.split('|').next()).expect("lp");
        let ls = line.split("LS=").nth(1).expect("ls");
        assert_eq!(ls, prefix_str, "LEAN_SYSROOT mismatch on {line}");
        let parts: Vec<PathBuf> = env::split_paths(lp).collect();
        assert!(parts.iter().all(|p| p.is_absolute()), "LEAN_PATH must be absolute: {lp}");
        assert!(parts.iter().any(|p| p == &prefix_lib), "missing prefix lib in {lp}");
        if line.starts_with("BATCH|") {
            assert!(lp.contains(&cases_dir_str), "batch LEAN_PATH missing cases_dir: {lp}");
        }
    }
}

#[cfg(unix)]
#[test]
fn cli_default_fuel_shared_batch_and_path_lookup_skipping_dir() {
    let tmp = TempDir::new("cli-defaults");
    let (repo, prefix, cache, home_empty) = (
        tmp.path().join("repo"),
        tmp.path().join("lean_prefix"),
        tmp.path().join("cache"),
        tmp.path().join("home"),
    );
    fs::create_dir_all(prefix.join("lib/lean")).expect("prefix");
    fs::create_dir_all(&home_empty).expect("home");
    setup_repo(&repo, false);

    // Put a directory named `lean` ahead of the real `lean` executable on PATH.
    let dir_first = tmp.path().join("path_first");
    let dir_second = tmp.path().join("path_second");
    fs::create_dir_all(dir_first.join("lean")).expect("dir named lean");
    fs::create_dir_all(&dir_second).expect("second path dir");

    let log = tmp.path().join("cli_lean.log");
    let driver_copy = tmp.path().join("copied_batch_driver.lean");
    write_fake_lean(&dir_second.join("lean"), &prefix, &log, Some(&driver_copy));

    let clang_dump = write_fake_clang_dump(&tmp.path().join("bin/clang_dump"));
    let fake_cc = write_fake_cc(&tmp.path().join("bin/cc"));

    let paths =
        [dir_first.as_path(), dir_second.as_path(), Path::new("/usr/bin"), Path::new("/bin")];
    let path_env = env::join_paths(paths).expect("join PATH");
    let out = Command::new(env!("CARGO_BIN_EXE_anneal-cpp-diff"))
        .env("PATH", &path_env)
        .env("HOME", &home_empty)
        .env_remove("ANNEAL_CLANG_DUMP")
        .args(["--repo-root".as_ref(), repo.as_os_str(), "--clang-dump".as_ref()])
        .args([clang_dump.as_os_str(), "--lean-cache-dir".as_ref(), cache.as_os_str()])
        .args(["--cc".as_ref(), fake_cc.as_os_str(), "--cxx".as_ref(), fake_cc.as_os_str()])
        .args(["--no-gcc", "--no-asan", "--filter", "c11_u32_wrap_"])
        .output()
        .expect("run anneal-cpp-diff CLI");
    assert!(
        out.status.success(),
        "CLI failed: stdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let log_text = fs::read_to_string(&log).expect("read cli lean log");
    let batch_lines: Vec<&str> = log_text.lines().filter(|l| l.starts_with("BATCH|")).collect();
    // Both filtered `c11_u32_wrap_` cases must share one batch (proving
    // default `batch_size >= 2` and killing a `batch_size = 1` regression).
    assert_eq!(
        batch_lines.len(),
        1,
        "expected both filtered cases in one batch (default batch_size >= 2): {log_text}"
    );
    assert!(batch_lines[0].contains("BatchDriver_0.lean"));

    let driver_src = fs::read_to_string(&driver_copy).expect("read copied driver");
    assert!(driver_src.contains("query_0) 2000\n"), "missing default fuel 2000:\n{driver_src}");
    assert!(driver_src.contains("query_1) 2000\n"), "missing second case in batch:\n{driver_src}");
}
