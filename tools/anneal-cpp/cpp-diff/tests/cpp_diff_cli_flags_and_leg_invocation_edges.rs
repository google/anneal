// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Hermetic integration tests for `anneal-cpp-diff` CLI flag propagation,
//! compiler auto-detection precedence, output routing, and compiler / Lean leg
//! invocation arguments.

#![cfg(unix)]
#![forbid(unsafe_code)]

use std::{
    env, fs,
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_cpp_diff::{
    compiler_leg::{run_compiler_case, CompilerLegConfig},
    corpus::{default_corpus, CorpusCase, Language},
    lean_driver::{
        compute_trusted_cache_key, run_lean_leg, LeanLegConfig, TRUSTED_CACHE_STAMP_FILE,
        TRUSTED_CPP_MODULES,
    },
    verdict::{CppScalarValue, LegOutcome},
};
use serde_json::Value;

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
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn s(p: &Path) -> &str {
    p.to_str().expect("utf8 path")
}

fn has(args: &[String], val: &str) -> bool {
    args.iter().any(|a| a == val)
}

fn write_script(path: &Path, body: &str) -> PathBuf {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create script parent");
    }
    let text = format!("#!/bin/sh\nset -eu\nPATH=\"/usr/bin:/bin:${{PATH:-}}\"\n{body}\n");
    // Stage executable scripts via child `/bin/sh` so sibling `fork()`s never
    // inherit an open write descriptor and hit `ETXTBSY`.
    let mut child = Command::new("/bin/sh")
        .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh", s(path)])
        .stdin(Stdio::piped())
        .spawn()
        .expect("spawn script writer");
    child.stdin.take().expect("stdin").write_all(text.as_bytes()).expect("write script");
    assert!(child.wait().expect("wait").success(), "script writer failed");
    path.to_path_buf()
}

fn write_bundles(dir: &Path) {
    fs::create_dir_all(dir).expect("json dir");
    for (entry, cpp, std_s) in [
        ("add_i32", false, "c11"),
        ("promo_i8", false, "c11"),
        ("promo_u16_sub", false, "c11"),
        ("ref_mutate_entry", true, "c++20"),
    ] {
        let json = format!(
            "{{\"schema_version\":1,\"target_triple\":\"x86_64-unknown-linux-gnu\",\
             \"tu_main_file\":\"c.c\",\"lang_policy\":{{\"pointer_width_bits\":64,\
             \"char_is_signed\":true,\"strict_aliasing\":true,\"signed_overflow\":\"iso_ub\",\
             \"fast_math\":false,\"exceptions_enabled\":false,\"little_endian\":true,\
             \"is_cplusplus\":{cpp},\"lang_standard\":\"{std_s}\"}},\"records\":[],\
             \"functions\":[{{\"symbol\":\"{entry}\",\"unmangled_name\":\"{entry}\",\
             \"is_extern_c\":true,\"is_definition\":true,\"is_variadic\":false,\
             \"return_ty\":{{\"kind\":\"int\",\"bits\":32,\"signed\":true,\
             \"is_char_like\":false}},\"params\":[],\"abi_witness\":{{\"cc\":\"c\",\
             \"param_passing\":[],\"return_passing\":{{\"kind\":\"direct_int\",\"bits\":32}}}},\
             \"body_stmt\":{{\"kind\":\"compound\",\"stmts\":[{{\"kind\":\"return\",\
             \"expr\":{{\"kind\":\"int_lit\",\"value_str\":\"42\",\"bits\":32,\"signed\":true,\
             \"ty\":{{\"kind\":\"int\",\"bits\":32,\"signed\":true,\"is_char_like\":false}},\
             \"value_category\":\"prvalue\"}}}}]}}}}]}}"
        );
        fs::write(dir.join(format!("{entry}.json")), json).expect("write bundle");
    }
}

struct CliHarness {
    tmp: TempDir,
    empty_path: PathBuf,
    repo: PathBuf,
    cache: PathBuf,
    dump_bin: PathBuf,
    lean_bin: PathBuf,
    driver_log: PathBuf,
    dump_log: PathBuf,
    pwd_log: PathBuf,
}

impl CliHarness {
    fn new(tag: &str) -> Self {
        let tmp = TempDir::new(tag);
        let root = &tmp.0;
        let (repo, cache, prefix) =
            (root.join("repo"), root.join("cache"), root.join("lean_prefix"));
        let (tools, json_dir, driver_log) =
            (root.join("tools"), root.join("bundles"), root.join("drivers"));
        let (dump_log, pwd_log) = (root.join("dump_argv.log"), root.join("driver_pwd.log"));
        let empty_path = root.join("empty_path");
        for d in [&prefix.join("lib/lean"), &driver_log, &empty_path] {
            fs::create_dir_all(d).expect("mkdir");
        }

        let lean_root = repo.join("trusted/lean");
        fs::create_dir_all(&lean_root).expect("lean root");
        fs::write(lean_root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").expect("tc");
        for module in TRUSTED_CPP_MODULES {
            let rel = module.replace('.', "/");
            let (src, olean) =
                (lean_root.join(format!("{rel}.lean")), cache.join(format!("{rel}.olean")));
            fs::create_dir_all(src.parent().expect("src parent")).expect("mkdir src");
            fs::create_dir_all(olean.parent().expect("olean parent")).expect("mkdir olean");
            fs::write(&src, format!("-- {module}\n")).expect("write module");
            fs::write(&olean, b"fake-olean").expect("write olean");
        }
        let key = compute_trusted_cache_key(&repo, "Lean (version 4.35.0)").expect("key");
        fs::write(cache.join(TRUSTED_CACHE_STAMP_FILE), format!("{key}\n")).expect("stamp");
        write_bundles(&json_dir);

        let dump_bin = write_script(
            &tools.join("clang-dump"),
            &format!(
                "printf '%s\\n' \"$@\" > \"{dl}\"\nentry=''; out=''\nfor a in \"$@\"; do\n  \
                 case \"$a\" in --entry=*) entry=\"${{a#--entry=}}\" ;; \
                 --output=*) out=\"${{a#--output=}}\" ;; esac\ndone\n\
                 cp \"{jd}/$entry.json\" \"$out\"",
                dl = dump_log.display(),
                jd = json_dir.display()
            ),
        );
        let lean_bin = write_script(
            &tools.join("lean"),
            &format!(
                "case \"$1\" in\n  --print-prefix) echo '{pfx}' ;;\n  \
                 --version) echo 'Lean (version 4.35.0)' ;;\n  \
                 *) out=''; prev=''; last=''\n     \
                 for a in \"$@\"; do [ \"$prev\" = '-o' ] && out=\"$a\"; prev=\"$a\"; \
                 last=\"$a\"; done\n     \
                 if [ -n \"$out\" ]; then mkdir -p \"$(dirname \"$out\")\"; : > \"$out\"; \
                 else\n       pwd > \"{pw}\"\n       cp \"$last\" \"{dr}/$(basename \"$last\")\"\n\
                 for p in c11_add_i32_defined:42 c11_i8_int_promotion:200 \\\n         \
                 c11_u16_int_promotion_sub:4294967295 cpp20_ref_param_mutate:42 \\\n         \
                 dump_probe:42; do\n         cid=\"${{p%%:*}}\"; val=\"${{p#*:}}\"\n         \
                 if grep -q \"$cid\" \"$last\"; then \\\n           \
                 echo \"ANNEAL_CPP_DIFF_CASE:$cid:DONE:int:w32:signed:$val:steps=1\"; \\\n         \
                 fi\n       done\n       exit 0\n     fi ;;\nesac",
                pfx = prefix.display(),
                pw = pwd_log.display(),
                dr = driver_log.display(),
            ),
        );
        Self { tmp, empty_path, repo, cache, dump_bin, lean_bin, driver_log, dump_log, pwd_log }
    }

    fn run_cli(
        &self,
        path_env: &Path,
        pri: Option<(&Path, &Path)>,
        sec: Option<(&Path, &Path)>,
        extra: &[&str],
    ) -> (String, Value) {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_anneal-cpp-diff"));
        cmd.env("PATH", path_env)
            .args(["--repo-root", s(&self.repo), "--clang-dump", s(&self.dump_bin)])
            .args(["--lean", s(&self.lean_bin), "--lean-cache-dir", s(&self.cache)]);
        if let Some((cc, cxx)) = pri {
            cmd.args(["--cc", s(cc), "--cxx", s(cxx)]);
        }
        match sec {
            Some((gcc, gxx)) => cmd.args(["--gcc", s(gcc), "--gxx", s(gxx)]),
            None => cmd.arg("--no-gcc"),
        };
        let out = cmd.args(extra).output().expect("run anneal-cpp-diff");
        assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
        let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
        let parsed = serde_json::from_str(&stdout).unwrap_or(Value::Null);
        (stdout, parsed)
    }
}

fn compiler_stub(path: &Path, argv_log: Option<&Path>, name_log: Option<&Path>) -> PathBuf {
    let argv_line = argv_log
        .map_or_else(String::new, |p| format!("printf '%s\\n' \"$@\" >> \"{}\"", p.display()));
    let name_line = name_log.map_or_else(String::new, |p| {
        let nm = path.file_name().and_then(|n| n.to_str()).expect("name");
        format!("printf '{nm}\\n' >> \"{}\"", p.display())
    });
    write_script(
        path,
        &format!(
            "{name_line}\n{argv_line}\nout=''; prev=''\n\
             for a in \"$@\"; do [ \"$prev\" = '-o' ] && out=\"$a\"; prev=\"$a\"; done\n\
             case \"$out\" in\n  *c11_i8_int_promotion.bin) val=200 ;;\n  \
             *c11_u16_int_promotion_sub.bin) val=4294967295 ;; *) val=42 ;;\nesac\n\
             printf '#!/bin/sh\\necho \"ANNEAL_CPP_DIFF_RET:int:w32:signed:%s\"\\n' \
             \"$val\" > \"$out\"\nchmod +x \"$out\""
        ),
    )
}

fn read_lines(path: &Path) -> Vec<String> {
    fs::read_to_string(path).expect("read log").lines().map(str::to_owned).collect()
}

fn make_case(id: &str, language: Language, flag: &str) -> CorpusCase {
    let mut c = default_corpus().into_iter().find(|c| c.id == "c11_add_i32_defined").unwrap();
    (c.id, c.language, c.extra_flags) = (id.to_owned(), language, vec![flag.to_owned()]);
    c
}

#[test]
fn cli_fuel_batch_size_and_json_out_routing_edges() {
    let h = CliHarness::new("cli-fuel-batch");
    let cc = compiler_stub(&h.tmp.0.join("cc"), None, None);
    let json_out = h.tmp.0.join("report.json");

    // Passing `--json-out` without `--json` must write JSON to disk while
    // keeping human summary output on stdout, and pass `--fuel 7`.
    let args1 = ["--filter", "c11_add_i32_defined", "--fuel", "7", "--json-out", s(&json_out)];
    let (stdout1, _) = h.run_cli(&h.empty_path, Some((&cc, &cc)), None, &args1);
    assert!(stdout1.starts_with("anneal-cpp-diff (anneal-cpp-diff/v1)"), "stdout={stdout1}");
    let fv: Value = serde_json::from_str(&fs::read_to_string(&json_out).unwrap()).unwrap();
    assert_eq!(fv["schema"], "anneal-cpp-diff/v1");
    assert_eq!(fv["summary"]["defined_match"], 1);

    let driver0 = fs::read_to_string(h.driver_log.join("BatchDriver_0.lean")).expect("driver 0");
    assert!(driver0.contains("query_0) 7"), "expected fuel 7:\n{driver0}");
    assert!(!driver0.contains("query_0) 2000"), "unexpected default fuel 2000");

    // `--batch-size 1` over two matching cases must emit two batch drivers.
    let _ = fs::remove_file(h.driver_log.join("BatchDriver_0.lean"));
    let args2 = ["--filter", "int_promotion", "--batch-size", "1", "--json"];
    let (_, rep2) = h.run_cli(&h.empty_path, Some((&cc, &cc)), None, &args2);
    assert_eq!(rep2["summary"]["total"], 2);
    assert_eq!(rep2["summary"]["passed"], 2);
    assert!(h.driver_log.join("BatchDriver_0.lean").is_file());
    assert!(h.driver_log.join("BatchDriver_1.lean").is_file());
}

#[test]
fn cli_explicit_secondary_compilers_and_sanitizer_flag_edges() {
    let h = CliHarness::new("cli-sec-asan");
    let ext = h.tmp.0.join("ext_tools");
    let (pri_c_log, pri_cxx_log) = (h.tmp.0.join("pri_c.log"), h.tmp.0.join("pri_x.log"));
    let (sec_c_log, sec_cxx_log) = (h.tmp.0.join("sec_c.log"), h.tmp.0.join("sec_x.log"));
    let pri_c = compiler_stub(&ext.join("my-custom-clang"), Some(&pri_c_log), None);
    let pri_cxx = compiler_stub(&ext.join("my-custom-clangxx"), Some(&pri_cxx_log), None);
    let sec_c = compiler_stub(&ext.join("custom-gcc"), Some(&sec_c_log), None);
    let sec_cxx = compiler_stub(&ext.join("custom-gxx"), Some(&sec_cxx_log), None);

    for filter in ["c11_add_i32_defined", "cpp20_ref_param_mutate"] {
        let args = ["--filter", filter, "--json"];
        let (_, rep) =
            h.run_cli(&h.empty_path, Some((&pri_c, &pri_cxx)), Some((&sec_c, &sec_cxx)), &args);
        assert_eq!(rep["primary_compiler"], "my-custom-clang");
        assert_eq!(rep["secondary_compiler"], "gcc-gxx");
    }

    for log in [&pri_c_log, &pri_cxx_log] {
        let args = read_lines(log);
        assert!(has(&args, "-fsanitize=undefined,address"), "missing asan: {args:?}");
    }
    for log in [&sec_c_log, &sec_cxx_log] {
        let args = read_lines(log);
        assert!(has(&args, "-fsanitize=undefined"), "missing ubsan: {args:?}");
        assert!(!has(&args, "-fsanitize=undefined,address"), "unexpected asan");
    }
}

#[test]
fn cli_compiler_autodetection_precedence_edges() {
    let h = CliHarness::new("cli-autodetect");
    let path_dir = h.tmp.0.join("bin_path");
    let invoked = h.tmp.0.join("invoked.log");
    for name in ["clang-19", "clang", "gcc", "clang++-19", "clang++", "g++"] {
        compiler_stub(&path_dir.join(name), None, Some(&invoked));
    }

    let c_args = ["--filter", "c11_add_i32_defined", "--json"];
    let cpp_args = ["--filter", "cpp20_ref_param_mutate", "--json"];
    let (_, rep1) = h.run_cli(&path_dir, None, None, &c_args);
    assert_eq!(rep1["primary_compiler"], "clang-19");
    assert_eq!(read_lines(&invoked), vec!["clang-19"]);

    fs::remove_file(path_dir.join("clang-19")).unwrap();
    fs::write(&invoked, "").unwrap();
    let (_, rep2) = h.run_cli(&path_dir, None, None, &c_args);
    assert_eq!(rep2["primary_compiler"], "clang");
    assert_eq!(read_lines(&invoked), vec!["clang"]);

    fs::write(&invoked, "").unwrap();
    let _ = h.run_cli(&path_dir, None, None, &cpp_args);
    assert_eq!(read_lines(&invoked), vec!["clang++-19"]);

    fs::remove_file(path_dir.join("clang++-19")).unwrap();
    fs::write(&invoked, "").unwrap();
    let _ = h.run_cli(&path_dir, None, None, &cpp_args);
    assert_eq!(read_lines(&invoked), vec!["clang++"]);
}

#[test]
fn compiler_leg_extension_opt_level_and_flag_forwarding_edges() {
    let tmp = TempDir::new("compiler-leg");
    let (c_log, cxx_log) = (tmp.0.join("c_argv.log"), tmp.0.join("cxx_argv.log"));
    let cfg = CompilerLegConfig {
        label: "stub".to_owned(),
        c_compiler: compiler_stub(&tmp.0.join("cc"), Some(&c_log), None),
        cxx_compiler: compiler_stub(&tmp.0.join("cxx"), Some(&cxx_log), None),
        enable_asan: true,
    };

    let c_case = make_case("sample_c", Language::C11, "-DTEST_C_FLAG=1");
    let ok = LegOutcome::Returned { value: CppScalarValue::i32(42) };
    assert_eq!(run_compiler_case(&cfg, &c_case, &tmp.0), ok);
    let c_args = read_lines(&c_log);
    assert!(has(&c_args, "-O0") && !has(&c_args, "-O2"), "opt mismatch: {c_args:?}");
    assert!(has(&c_args, "-fno-sanitize-recover=all"), "missing recover flag");
    assert!(has(&c_args, "-std=c11") && has(&c_args, "-DTEST_C_FLAG=1"), "flags: {c_args:?}");

    let cpp_case = make_case("sample_cpp", Language::Cpp20, "-DTEST_CPP_FLAG=1");
    assert_eq!(run_compiler_case(&cfg, &cpp_case, &tmp.0), ok);
    let cxx_args = read_lines(&cxx_log);
    assert!(cxx_args.iter().any(|a| a.ends_with(".cpp")), "expected .cpp: {cxx_args:?}");
    assert!(!cxx_args.iter().any(|a| a.ends_with(".c")), "unexpected .c: {cxx_args:?}");
    assert!(has(&cxx_args, "-std=c++20") && has(&cxx_args, "-DTEST_CPP_FLAG=1"));
}

#[test]
fn lean_leg_dump_flags_and_batch_driver_cwd_edges() {
    let h = CliHarness::new("lean-leg");
    let cfg = LeanLegConfig {
        repo_root: h.repo,
        clang_dump: h.dump_bin,
        lean_bin: h.lean_bin,
        lean_cache_dir: Some(h.cache),
        fuel: 25,
        batch_size: 4,
    };
    let case = make_case("dump_probe", Language::C11, "-DTEST_DUMP_FLAG=1");
    let work_dir = h.tmp.0.join("work");
    let res = run_lean_leg(&cfg, &[case], &work_dir).expect("run_lean_leg");
    assert_eq!(
        res.get("dump_probe"),
        Some(&LegOutcome::Returned { value: CppScalarValue::i32(42) })
    );

    let dump_args = read_lines(&h.dump_log);
    let sep = dump_args.iter().position(|a| a == "--").expect("missing -- separator");
    let tail = &dump_args[sep + 1..];
    assert!(has(tail, "-std=c11") && has(tail, "-DTEST_DUMP_FLAG=1"), "tail: {tail:?}");

    let pwd = fs::read_to_string(&h.pwd_log).expect("read pwd");
    assert_eq!(
        fs::canonicalize(pwd.trim()).unwrap(),
        fs::canonicalize(work_dir.join("lean_cases")).unwrap()
    );
}
