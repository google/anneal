// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for cache-root fallback, checkout boundaries, path
//! normalization, engine setup, strict probing, metamorphic precedence, and
//! two-tier shrinker oracle dispatch.

#![forbid(unsafe_code)]
#![cfg(unix)]

use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
};

use anneal_itree_diff::{
    DifferentialConfig, DifferentialEngine, checkout_boundary_root,
    fuzzer::{FuzzProgram, FuzzStep},
    lean_trace_runner::{LeanTraceMode, LeanTraceSession},
    miri_runner::{MiriRunner, MiriSysrootIdentity},
    normalize_configured_path,
    outcome::{MetamorphicStatus, SpineCompareMode, TraceVerdict},
    resolve_default_cache_root_with_env,
    rustc_runner::RustcRunner,
    shrink::ShrinkFailureSignature,
    spec::{LeanProgramSpec, MetamorphicTwin, ReturnShape, TraceTestCase},
    strip_env_schedule_for_strict_probe,
    trace_observer::{EnvAction, EnvSchedule},
    validate_cache_root_outside_checkout,
};
use tempfile::TempDir;

fn base_fuzz_program(steps: Vec<FuzzStep>) -> FuzzProgram {
    FuzzProgram { seed: 1, index: 0, input_x: 1, input_y: 2, steps, applied_mutators: vec![] }
}

fn make_test_case(
    external_callees: Option<&[&str]>,
    env_schedule: EnvSchedule,
    twin_entry_fn: Option<&str>,
) -> TraceTestCase {
    let mut case = base_fuzz_program(vec![]).to_trace_test_case();
    case.lean_program_spec = external_callees.map_or_else(
        || LeanProgramSpec::CapturedRust { crate_name: "c".into(), select_fn: "main".into() },
        |callees| LeanProgramSpec::SyntheticMirAst {
            program_lean_expr: "Program.empty".into(),
            external_callees: callees.iter().map(|s| (*s).into()).collect(),
        },
    );
    case.env_schedule = env_schedule;
    case.metamorphic_inlined_twin = twin_entry_fn.map(|entry_fn| MetamorphicTwin {
        crate_name: "t".into(),
        pure_rust_source: String::new(),
        entry_fn: entry_fn.into(),
    });
    case.rust_arg_exprs = Vec::new();
    case.lean_args = Vec::new();
    case.ret_shape = ReturnShape::Unit;
    case.spine_mode = SpineCompareMode::OutcomeOnly;
    case
}

#[test]
fn resolved_cache_root_boundary_and_strip_edges() {
    let tmp = TempDir::new().expect("tempdir");
    let canon_root = fs::canonicalize(tmp.path()).expect("canonicalize tempdir");
    let anneal_dir = canon_root.join("anneal_only");
    fs::create_dir_all(&anneal_dir).unwrap();

    let resolve_env = |pairs: &[(&str, &Path)], base_dir: &Path| {
        let lookup = |key: &str| pairs.iter().find(|p| p.0 == key).map(|p| OsString::from(p.1));
        resolve_default_cache_root_with_env(&anneal_dir, lookup, base_dir)
    };

    let (explicit_dir, other_dir) = (canon_root.join("exp"), canon_root.join("oth"));
    let (xdg_dir, home_dir, target_dir) =
        (canon_root.join("xdg"), canon_root.join("home"), canon_root.join("ctd"));

    let resolved = resolve_env(&[("ANNEAL_ITREE_CACHE_DIR", &explicit_dir)], &canon_root);
    let (explicit_ref, other_ref): (&Path, &Path) = (&explicit_dir, &other_dir);
    assert!(resolved == explicit_dir, "ResolvedCacheRoot == PathBuf");
    assert!(resolved != other_dir, "ResolvedCacheRoot != other PathBuf");
    assert!(resolved == *explicit_ref, "ResolvedCacheRoot == Path");
    assert!(resolved != *other_ref, "ResolvedCacheRoot != other Path");
    assert!(resolved == explicit_ref, "ResolvedCacheRoot == &Path");
    assert!(resolved != other_ref, "ResolvedCacheRoot != other &Path");
    assert_eq!(format!("{resolved}"), explicit_dir.display().to_string(), "Display impl");

    let assert_fallback = |pairs: &[(&str, &Path)], expected: PathBuf, label: &str| {
        assert_eq!(resolve_env(pairs, &canon_root).as_path(), expected, "{label}");
    };
    let (in_tgt, in_xdg) = (anneal_dir.join("ic"), anneal_dir.join("ix"));
    assert_fallback(
        &[("CARGO_TARGET_DIR", &target_dir), ("XDG_CACHE_HOME", &xdg_dir)],
        target_dir.join("anneal-itree-diff-cache"),
        "CARGO_TARGET_DIR overrides XDG_CACHE_HOME",
    );
    assert_fallback(
        &[("CARGO_TARGET_DIR", &in_tgt), ("XDG_CACHE_HOME", &xdg_dir)],
        xdg_dir.join("anneal-itree-diff"),
        "in-checkout CARGO_TARGET_DIR falls back to XDG_CACHE_HOME",
    );
    assert_fallback(
        &[("XDG_CACHE_HOME", &in_xdg), ("HOME", &home_dir)],
        home_dir.join(".cache/anneal-itree-diff"),
        "in-checkout XDG_CACHE_HOME falls back to HOME/.cache",
    );

    let (sys_base, file_base, in_checkout_sys) =
        (canon_root.join("sys_tmp"), canon_root.join("file_base"), anneal_dir.join("in_sys"));
    fs::create_dir_all(&sys_base).unwrap();
    fs::write(&file_base, b"f").unwrap();

    let first_sys = resolve_env(&[], &sys_base);
    assert_eq!(first_sys.as_path(), resolve_env(&[], &sys_base).as_path(), "stable temp dir");
    fs::remove_dir_all(first_sys.as_path()).unwrap();
    let recreated_sys = resolve_env(&[], &sys_base);
    let in_ck = resolve_env(&[], &in_checkout_sys);
    assert_ne!(recreated_sys.as_path(), first_sys.as_path(), "removed temp dir gets fresh path");
    assert!(recreated_sys.as_path().is_dir(), "recreated temp dir exists");
    assert!(!in_checkout_sys.exists(), "in-checkout sys_temp_dir base rejected");
    assert!(in_ck.as_path().is_dir(), "in-checkout sys_temp_dir fallback creates dir");
    assert!(!in_ck.starts_with(&anneal_dir), "in-checkout sys_temp_dir fallback outside checkout");

    let recovered = resolve_env(&[("HOME", &anneal_dir.join("h"))], &file_base);
    assert!(recovered.as_path().is_dir(), "file-base fallback creates dir");
    assert!(!recovered.starts_with(&file_base), "fallback outside file_base");
    assert!(!recovered.starts_with(&anneal_dir), "fallback outside checkout");

    for (tag, marker) in [("gh", ".github"), ("ci", "ci")] {
        let repo_root = canon_root.join(tag);
        fs::create_dir_all(repo_root.join(marker)).unwrap();
        fs::create_dir_all(repo_root.join("anneal")).unwrap();
        assert_eq!(checkout_boundary_root(&repo_root.join("anneal")), repo_root, "{marker}");
    }
    assert!(normalize_configured_path(Path::new("rel/p")).is_absolute(), "relative path anchored");
    assert_eq!(normalize_configured_path(Path::new("/..")), Path::new("/"), "root .. norm");
    assert_eq!(checkout_boundary_root(Path::new("/..")), Path::new("/"), "root .. boundary");

    let (mut sched_callee, mut sched_global) = (EnvSchedule::default(), EnvSchedule::default());
    sched_callee.push_callee("foo", EnvAction::ReturnBytes(vec![1]));
    sched_global.push_global(EnvAction::Abort { reason: "h".into() });
    for (callees, sched, expected) in [
        (&[][..], sched_callee, "foo"),
        (&[][..], sched_global.clone(), "*"),
        (&["*"], sched_global, "*"),
    ] {
        let case = make_test_case(Some(callees), sched, None);
        let spec = strip_env_schedule_for_strict_probe(&case).lean_program_spec;
        let LeanProgramSpec::SyntheticMirAst { external_callees, .. } = spec else {
            panic!("strip_env_schedule should return SyntheticMirAst");
        };
        assert_eq!(external_callees, [expected], "strip_env_schedule yields `{expected}`");
    }
}

fn write_exec(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::create_dir_all(path.parent().expect("parent")).unwrap();
    fs::write(path, body).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

#[test]
fn symlink_resolution_boundary_and_miri_target_skew() {
    use std::os::unix::fs::symlink;
    let tmp = TempDir::new().expect("tempdir");
    let canon_root = fs::canonicalize(tmp.path()).expect("canonicalize tempdir");
    let real_sub = canon_root.join("real_sub");
    fs::create_dir_all(&real_sub).unwrap();
    symlink(&real_sub, canon_root.join("link_sub")).unwrap();

    let check_boundary = |rel: &str, expected: PathBuf, label: &str| {
        assert_eq!(checkout_boundary_root(&canon_root.join(rel)), expected, "{label}");
    };
    check_boundary("link_sub/leaf", real_sub.join("leaf"), "symlink segment resolves");
    check_boundary("link_sub/m/../leaf", real_sub.join("leaf"), "symlink + .. resolves");

    symlink(canon_root.join("missing_end"), canon_root.join("hop40")).unwrap();
    for idx in (1..40).rev() {
        symlink(canon_root.join(format!("hop{}", idx + 1)), canon_root.join(format!("hop{idx}")))
            .unwrap();
    }
    symlink(canon_root.join("hop1"), canon_root.join("hop41")).unwrap();
    check_boundary("hop1/m/../t", canon_root.join("missing_end/t"), "40-hop symlink resolves");
    check_boundary("hop41/m/../t", canon_root.join("hop40/t"), "41-hop stops at hop-40 bound");

    let (real_anneal, outside) = (canon_root.join("r/anneal"), canon_root.join("out"));
    let (alias_link, alias_link2) = (canon_root.join("al"), canon_root.join("l2"));
    fs::create_dir_all(&real_anneal).unwrap();
    fs::create_dir_all(&outside).unwrap();
    for (src, dst) in [
        (&outside, &real_anneal.join("esc")),
        (&real_anneal, &alias_link),
        (&real_anneal, &alias_link2),
    ] {
        symlink(src, dst).unwrap();
    }
    for candidate in [alias_link2.join("s"), real_anneal.join("esc"), alias_link.join("esc")] {
        let res = validate_cache_root_outside_checkout(&alias_link, &candidate);
        assert!(res.is_err(), "alias/escape `{}` rejected", candidate.display());
    }

    if cfg!(any(target_os = "linux", target_os = "macos")) {
        let os_suffix =
            if cfg!(target_os = "macos") { "apple-darwin" } else { "unknown-linux-gnu" };
        let native_triple = format!("{}-{os_suffix}", std::env::consts::ARCH);
        let other_arch = if std::env::consts::ARCH == "x86_64" { "aarch64" } else { "x86_64" };
        let foreign_triple = format!("{other_arch}-{os_suffix}");

        let (sysroot, cache) = (canon_root.join("sr"), canon_root.join("cache"));
        let (root, miri_sysroot) = (canon_root.join("anneal"), canon_root.join("msr"));
        let msr_lib = miri_sysroot.join(format!("lib/rustlib/{foreign_triple}/lib"));
        let rust_src = sysroot.join("lib/rustlib/src/rust");
        for dir in [&cache, &root, &msr_lib] {
            fs::create_dir_all(dir).unwrap();
        }
        for crate_name in ["core", "alloc"] {
            fs::create_dir_all(rust_src.join("library").join(crate_name)).unwrap();
            fs::write(rust_src.join("library").join(crate_name).join("Cargo.toml"), b"[p]\n")
                .unwrap();
        }
        fs::write(rust_src.join("Cargo.lock"), b"").unwrap();

        let sysroot_str = sysroot.display().to_string();
        let rustc_stub = |extra: &str| {
            r#"#!/bin/sh
[ "$1" = "--print" ] && echo "__SYSROOT__" && exit 0
__EXTRA__
"#
            .replace("__SYSROOT__", &sysroot_str)
            .replace("__EXTRA__", extra)
        };
        let version_stub =
            |host: &str| rustc_stub(&format!("echo 'rustc 1.9'\necho 'host: {host}'"));
        let (miri_bin, wrapper_rustc) = (sysroot.join("bin/miri"), canon_root.join("wrc"));
        write_exec(&sysroot.join("bin/rustc"), &version_stub(&foreign_triple));
        write_exec(&wrapper_rustc, &version_stub(&native_triple));
        write_exec(&miri_bin, &rustc_stub("echo 'miri 0.1'"));
        fs::write(msr_lib.join("libcore.rlib"), b"x").unwrap();

        let identity =
            MiriSysrootIdentity::compute(&sysroot, &miri_bin, None).expect("miri identity");
        identity.write_built_artifacts_manifest(&miri_sysroot).unwrap();
        identity.write_ready_stamp(&miri_sysroot.join(".anneal-itree-miri-ready")).unwrap();

        let mut config = DifferentialConfig::for_workspace_with_cache(root, Some(cache));
        config.enable_lean = false;
        config.require_miri = true;
        let env_lookup = |key: &str| match key {
            "ANNEAL_ITREE_RUSTC" => Some(wrapper_rustc.as_os_str().into()),
            "ANNEAL_ITREE_MIRI_BIN" => Some(miri_bin.as_os_str().into()),
            "ANNEAL_ITREE_MIRI_SYSROOT" => Some(miri_sysroot.as_os_str().into()),
            _ => None,
        };
        let err = DifferentialEngine::prepare_with_env(config, env_lookup)
            .err()
            .expect("target skew should fail");
        assert!(err.contains("target skew"), "unexpected prepare error: {err}");
    }
}

fn json_trace_line(is_lean: bool, ret_json: Option<&str>, slots: &str, has_call: bool) -> String {
    let prefix = if is_lean { "ANNEAL_LEAN_ITREE_JSON:" } else { "ANNEAL_ITREE_TRACE_JSON:" };
    let (kind, ret, detail) = ret_json.map_or(
        ("fault_undefined", "null", "pointer deref: Trusted.MirSemantics.FaultKind.undefined"),
        |val| ("returned", val, ""),
    );
    let call_ev = r#"[{"kind":"call_enter","callee":"foo","arg_bytes":[],"arg_reprs":[]}]"#;
    let events = if has_call { call_ev } else { "[]" };
    let head = format!(r#"{prefix}{{"outcome_kind":"{kind}","ret":{ret},"detail":"{detail}","#);
    let mid = format!(r#""fuel":1,"boundary_slots":{slots},"caller_locals_preserved":true,"#);
    let flags = r#""untouched_alloc_bytes_preserved":true,"padding_mask_respected":true,"#;
    format!(r#"{head}{mid}{flags}"violations":[],"events":{events}}}"#) + "\n"
}

fn build_stub_engine(dir: &Path) -> DifferentialEngine {
    let dir_str = dir.display().to_string();
    let (anneal_root, cache_root, sysroot) =
        (dir.join("anneal"), dir.join("cache"), dir.join("sr"));
    for sub in ["sr/bin", "sr/lib", "anneal", "cache"] {
        fs::create_dir_all(dir.join(sub)).unwrap();
    }
    let (rustc_bin, rustc_runner_bin, miri_bin, capture_bin, lean_bin) =
        (dir.join("rc"), dir.join("rr"), dir.join("mr"), dir.join("cp"), dir.join("ln"));

    write_exec(&rustc_runner_bin, &format!("#!/bin/sh\ncat \"{dir_str}/rustc_out\"\n"));
    let rustc_script = r#"#!/bin/sh
echo c>>"__DIR__/rustc.c"; n=$(wc -l<"__DIR__/rustc.c"); out=""; prev=""
for a in "$@"; do [ "$prev" = "-o" ] && out="$a"; prev="$a"; done
[ -f "__DIR__/o0_compile_error_after_seed" ] && [ "$n" -gt 1 ] &&
  printf '%s' "$*" | grep -q 'opt-level=0' && exit 1
[ -n "$out" ] && cp "__DIR__/rr" "$out" && chmod 755 "$out"
"#
    .replace("__DIR__", &dir_str);

    let miri_script = r#"#!/bin/sh
echo c>>"__DIR__/miri.c"; n=$(wc -l<"__DIR__/miri.c"); tok=""
for a in "$@"; do case "$a" in *__anneal_miri_auth_*) tok="${a##*=}";; esac; done
if [ -f "__DIR__/miri_ub_on_first_call" ] && [ "$n" -eq 1 ]; then
  printf 'ANNEAL_ITREE_PRE_ENTRY:{"boundary_slots":[[],[]]}\n'
  msg='Undefined Behavior: Tree Borrows: write access'
  hlp='this indicates a bug in the program: it performed an invalid operation, '
  hlp="${hlp}and caused Undefined Behavior"
  printf '{"$message_type":"diagnostic","message":"%s","level":"error",' "$msg" >&2
  printf '"spans":[{"file_name":"%s/harness.rs"}],' "$tok" >&2
  printf '"children":[{"level":"help","message":"%s","spans":[]}]}\n' "$hlp" >&2
  printf '{"$message_type":"diagnostic","message":"aborting due to 1 previous error",' >&2
  printf '"level":"error","spans":[],"children":[]}\n' >&2
  exit 1
fi
if [ -f "__DIR__/miri_bool_on_first_call" ] && [ "$n" -eq 1 ]; then cat "__DIR__/m_alt"
else cat "__DIR__/miri_out"; fi
"#
    .replace("__DIR__", &dir_str);

    let capture_script = r#"#!/bin/sh
out=""; prev=""
for a in "$@"; do [ "$prev" = "--out-dir" ] && out="$a"; prev="$a"; done
mkdir -p "$out"; echo "-- c">"$out/Captured.lean"; bodies=""
for x in main inlined_main fuzz_helper_0 fuzz_helper_1 fuzz_helper_2 \
  fuzz_ext_unwind fuzz_ext_probe; do
  bodies="$bodies${bodies:+,}{\"identity\":\"$x\"}"
done
printf '{"program":{"bodies":[%s]}}' "$bodies">"$out/capture.json"
printf '{"status":"captured","capture":"%s/capture.json",' "$out"
printf '"lean":"%s/Captured.lean"}\n' "$out"
"#;

    let lean_script = r#"#!/bin/sh
src=""; out=""; prev=""
for a in "$@"; do [ "$prev" = "-o" ] && out="$a"; prev="$a"; src="$a"; done
[ -n "$out" ] && echo x>"$out" && exit 0
echo c>>"__DIR__/lean.c"; n=$(wc -l<"__DIR__/lean.c")
grep -oE '(strictVerbatim|returnBytes|"foo"|entryDefId := [01])' "$src" |
  tr '\n' ','>>"__DIR__/lean.p"
echo>>"__DIR__/lean.p"
if [ -f "__DIR__/lean_ub_on_first_call" ] && [ "$n" -eq 1 ]; then cat "__DIR__/lean_ub"
elif grep -q 'entryDefId := 1' "$src"; then cat "__DIR__/lean_twin"
elif grep -q 'strictVerbatim' "$src"; then cat "__DIR__/lean_strict"
else cat "__DIR__/lean_pri"; fi
"#
    .replace("__DIR__", &dir_str);

    write_exec(&rustc_bin, &rustc_script);
    write_exec(&miri_bin, &miri_script);
    write_exec(&capture_bin, capture_script);
    write_exec(&lean_bin, &lean_script);

    let mut config =
        DifferentialConfig::for_workspace_with_cache(anneal_root.clone(), Some(cache_root.clone()));
    config.shrink_on_divergence = false;
    let target = "x86_64-unknown-linux-gnu".to_string();
    let child_path = std::env::var_os("PATH").unwrap_or_else(|| OsString::from("/usr/bin:/bin"));
    DifferentialEngine {
        config,
        rustc: RustcRunner {
            rustc_bin,
            sysroot: Some(sysroot.clone()),
            host_target: target.clone(),
        },
        miri: Some(MiriRunner {
            label: "s".into(),
            target: target.clone(),
            miri_bin,
            cargo_bin: None,
            rust_sysroot: sysroot.clone(),
            miri_sysroot: sysroot.clone(),
        }),
        miri_status: "available".into(),
        lean: Some(LeanTraceSession {
            anneal_root,
            cache_root,
            capture_bin,
            capture_bin_sha256: "0".into(),
            rust_sysroot: sysroot,
            host_target: target,
            rustc_version_digest: "0".into(),
            lean_bin,
            lean_driver_digest: "0".into(),
            olean_paths: vec![],
            dylib_search_path: OsString::new(),
            child_path,
        }),
        mir_eval: None,
        mir_eval_status: "disabled".into(),
    }
}

#[derive(Clone, Copy)]
enum ExpectedMetamorphicVerdict {
    ToolError,
    UnsoundAcceptMeta,
    UnsoundAcceptNonMeta,
}

struct ShrinkDispatchCase {
    name: &'static str,
    stub_flag: &'static str,
    watched_counter: &'static str,
    inject_o0_compile_error: bool,
}

#[test]
fn engine_run_case_dispatch_strict_metamorphic_and_shrink_edges() {
    use ExpectedMetamorphicVerdict as Expected;
    let tmp = TempDir::new().expect("tempdir");
    let work_dir = fs::canonicalize(tmp.path()).expect("canonicalize tempdir");
    let mut engine = build_stub_engine(&work_dir);

    let (unit_json, bool_json) = (r#"{"kind":"unit"}"#, r#"{"kind":"bool","value":true}"#);
    let ok_rustc_unit = json_trace_line(false, Some(unit_json), "[[16]]", false);
    let ok_lean_unit = json_trace_line(true, Some(unit_json), "[[16]]", false);
    let bad_lean_bool = json_trace_line(true, Some(bool_json), "[[16,1]]", false);
    let call_lean_unit = json_trace_line(true, Some(unit_json), "[[16]]", true);

    let write_stub = |name: &str, content: &str| fs::write(work_dir.join(name), content).unwrap();
    let stub_output_files = ["rustc_out", "miri_out", "lean_pri", "lean_strict", "lean_twin"];
    let write_all_outputs = |vals: [&str; 5]| {
        stub_output_files.iter().zip(vals).for_each(|(name, val)| write_stub(name, val));
    };
    let ok_all: [&str; 5] =
        [&ok_rustc_unit, &ok_rustc_unit, &ok_lean_unit, &ok_lean_unit, &ok_lean_unit];
    write_all_outputs(ok_all);

    let mut sched = EnvSchedule::default();
    sched.push_callee("foo", EnvAction::ReturnBytes(vec![1]));
    let syn_case = make_test_case(Some(&[]), sched.clone(), Some("inlined_main"));
    let cap_case = make_test_case(None, sched, None);
    let read_lean_prompts = || fs::read_to_string(work_dir.join("lean.p")).unwrap();

    // `StrictVerbatim` runs 3 Lean calls across `syn_case` and `cap_case`:
    // [0] `syn_case` primary (schedule stripped to `"foo"`, no `returnBytes`),
    // [1] `syn_case` inlined twin, [2] `cap_case` primary (unstripped).
    engine.config.lean_mode = LeanTraceMode::StrictVerbatim;
    let (syn_strict_rep, cap_strict_rep) = (engine.run_case(&syn_case), engine.run_case(&cap_case));
    assert!(syn_strict_rep.lean_strict_probe.is_none(), "StrictVerbatim syn skips strict probe");
    assert!(cap_strict_rep.lean_strict_probe.is_none(), "StrictVerbatim cap skips strict probe");
    let strict_prompts: Vec<String> = read_lean_prompts().lines().map(Into::into).collect();
    assert_eq!(strict_prompts.len(), 3, "StrictVerbatim runs syn primary, syn twin, cap primary");
    assert!(strict_prompts[0].contains("strictVerbatim"), "syn primary uses strictVerbatim");
    assert!(strict_prompts[0].contains("\"foo\""), "syn primary strips schedule to foo");
    assert!(!strict_prompts[0].contains("returnBytes"), "syn primary omits returnBytes");
    assert!(strict_prompts[1].contains("strictVerbatim"), "syn twin uses strictVerbatim");
    assert!(strict_prompts[1].contains("entryDefId := 1"), "syn twin selects inlined_main");
    assert!(!strict_prompts[1].contains("returnBytes"), "syn twin clears env_schedule");
    assert!(strict_prompts[2].contains("strictVerbatim"), "cap primary uses strictVerbatim");
    assert!(strict_prompts[2].contains("entryDefId := 0"), "cap primary selects main");
    assert!(strict_prompts[2].contains("returnBytes"), "cap primary preserves returnBytes");

    engine.config.lean_mode = LeanTraceMode::CompositionalITree;
    assert!(engine.run_case(&cap_case).lean_strict_probe.is_none(), "CapturedRust skips probe");
    write_stub("lean.p", "");
    write_stub("lean_pri", &call_lean_unit);
    let strict_rep = engine.run_case(&syn_case);
    assert!(strict_rep.lean_strict_probe.is_some(), "SyntheticMirAst runs strict probe");
    let comp_prompts: Vec<String> = read_lean_prompts().lines().map(Into::into).collect();
    assert!(comp_prompts[0].contains("returnBytes"), "comp primary preserves returnBytes");
    assert!(comp_prompts[1].contains("strictVerbatim"), "strict probe uses strictVerbatim");
    assert!(comp_prompts[1].contains("\"foo\""), "strict probe strips schedule to foo");
    assert!(!comp_prompts[1].contains("returnBytes"), "strict probe omits returnBytes");
    let TraceVerdict::UnsoundAccept { ref detail } = strict_rep.verdict else {
        panic!("expected UnsoundAccept for unrefused strict probe, got {:?}", strict_rep.verdict);
    };
    assert!(
        detail.contains("StrictVerbatim failed to conservatively refuse"),
        "unexpected strict probe detail: {detail}"
    );

    let assert_meta = |label: &str, pri: &str, strict: &str, twin: &str, expected: Expected| {
        write_all_outputs([&ok_rustc_unit, &ok_rustc_unit, pri, strict, twin]);
        let verdict = engine.run_case(&syn_case).verdict;
        match expected {
            Expected::ToolError => {
                assert!(matches!(verdict, TraceVerdict::ToolError { .. }), "{label}: {verdict:?}");
            }
            Expected::UnsoundAcceptMeta => {
                let TraceVerdict::UnsoundAccept { ref detail } = verdict else {
                    panic!("{label}: expected UnsoundAccept, got {verdict:?}");
                };
                assert!(
                    detail.contains("metamorphic_duality"),
                    "{label}: expected metamorphic_duality detail, got {detail}"
                );
            }
            Expected::UnsoundAcceptNonMeta => {
                let TraceVerdict::UnsoundAccept { ref detail } = verdict else {
                    panic!("{label}: expected UnsoundAccept, got {verdict:?}");
                };
                assert!(
                    !detail.contains("metamorphic_duality"),
                    "{label}: unexpected metamorphic_duality detail: {detail}"
                );
            }
        }
    };
    assert_meta(
        "pri_fail_twin_err",
        &bad_lean_bool,
        "no\n",
        "no\n",
        Expected::UnsoundAcceptNonMeta,
    );
    assert_meta(
        "pri_fail_twin_ok",
        &bad_lean_bool,
        "no\n",
        &ok_lean_unit,
        Expected::UnsoundAcceptNonMeta,
    );
    assert_meta("pri_ok_twin_err", &ok_lean_unit, &ok_lean_unit, "no\n", Expected::ToolError);
    assert_meta(
        "pri_ok_twin_fail",
        &ok_lean_unit,
        &ok_lean_unit,
        &bad_lean_bool,
        Expected::UnsoundAcceptMeta,
    );
    write_all_outputs(ok_all);
    let agree_rep = engine.run_case(&syn_case);
    assert_eq!(agree_rep.verdict, TraceVerdict::Agree, "clean metamorphic run agrees");
    assert_eq!(agree_rep.metamorphic.unwrap().status, MetamorphicStatus::Passed, "meta passed");

    let ok_u_3slots = json_trace_line(false, Some(unit_json), "[[],[],[16]]", false);
    let ok_b_3slots = json_trace_line(false, Some(bool_json), "[[],[],[16,1]]", false);
    let lean_u_3slots = json_trace_line(true, Some(unit_json), "[[],[],[16]]", false);
    let lean_ub_2slots = json_trace_line(true, None, "[[],[]]", false);
    write_all_outputs([&ok_u_3slots, &ok_u_3slots, &lean_u_3slots, &lean_u_3slots, &lean_u_3slots]);
    write_stub("m_alt", &ok_b_3slots);
    write_stub("lean_ub", &lean_ub_2slots);

    engine.config.lean_mode = LeanTraceMode::StrictVerbatim;
    let prog = base_fuzz_program(vec![FuzzStep::UnwindProbe { trigger_unwind: true }]);
    let prog_case = prog.to_trace_test_case();
    let line_count = |file: &str| {
        fs::read_to_string(work_dir.join(file)).map(|s| s.lines().count()).unwrap_or(0)
    };
    let reset_counters_and_flag = |flag: &str| {
        for name in [
            "rustc.c",
            "miri.c",
            "lean.c",
            "o0_compile_error_after_seed",
            "miri_ub_on_first_call",
            "miri_bool_on_first_call",
            "lean_ub_on_first_call",
        ] {
            let _ = fs::remove_file(work_dir.join(name));
        }
        if !flag.is_empty() {
            write_stub(flag, "1");
        }
    };

    // Each case triggers UnwindProbe so `twin == None`. In shrinking:
    // seen=0 runs full_eval (1 `watched_counter` call); seen=1 fast-leg rejects
    // without calling `watched_counter`; final +1 re-eval calls it => count=2.
    let dispatch_cases = [
        // Seed: `ref_outcome_kind="fault_ub"` -> `MiriUbFirst`; call 2 returns
        // unit (no UB) so fast leg rejects without invoking Lean.
        ShrinkDispatchCase {
            name: "mub",
            stub_flag: "miri_ub_on_first_call",
            watched_counter: "lean.c",
            inject_o0_compile_error: false,
        },
        // Seed: `undeclared_ub_fault` + `lean_ub_class` -> `LeanUbFirst`;
        // call 2 returns unit (no UB) so fast leg rejects without Miri.
        ShrinkDispatchCase {
            name: "lub",
            stub_flag: "lean_ub_on_first_call",
            watched_counter: "miri.c",
            inject_o0_compile_error: false,
        },
        // Seed: `mismatch_category="miri_vs_rustc"` -> `MiriAndRustcFirst`;
        // call 2 returns unit matching rustc -O0 so fast leg rejects pre-Lean.
        ShrinkDispatchCase {
            name: "meq",
            stub_flag: "miri_bool_on_first_call",
            watched_counter: "lean.c",
            inject_o0_compile_error: false,
        },
        // Seed: `mismatch_category="miri_vs_rustc"` -> `MiriAndRustcFirst`;
        // rustc -O0 compile error (`o0.tool_error`) fails fast leg pre-Lean.
        ShrinkDispatchCase {
            name: "mer",
            stub_flag: "miri_bool_on_first_call",
            watched_counter: "lean.c",
            inject_o0_compile_error: true,
        },
    ];
    for case in &dispatch_cases {
        reset_counters_and_flag(case.stub_flag);
        let seed_rep = engine.run_case(&prog_case);
        let sig = ShrinkFailureSignature::from_case_report(&seed_rep).expect("sig");
        reset_counters_and_flag(case.stub_flag);
        if case.inject_o0_compile_error {
            write_stub("o0_compile_error_after_seed", "1");
        }
        let (witness, _) =
            engine.shrink_fuzz_program_fast_first(case.name, &prog, &seed_rep.verdict, &sig);
        assert!(
            witness.shrink.pass_stats.fast_leg_rejections > 0,
            "{}: fast-leg rejected",
            case.name
        );
        assert_eq!(
            line_count(case.watched_counter),
            2,
            "{}: expected 2 {} calls",
            case.name,
            case.watched_counter
        );
    }

    // `mr_div` (`miri_out != rustc_out`) uses `MiriAndRustcFirst` with no
    // rejections: seen=0 (`twin == None`) runs 1 Miri; each of `N` fast-leg
    // evals (`twin == Some`) runs 1 fast-leg + 1 twin Miri; final +1 re-eval
    // runs 1 primary + 1 twin Miri => `2 * fast_leg_evaluations + 3`.
    reset_counters_and_flag("");
    write_stub("miri_out", &ok_b_3slots);
    let div_rep = engine.run_case(&prog_case);
    let div_sig = ShrinkFailureSignature::from_case_report(&div_rep).expect("div sig");
    reset_counters_and_flag("");
    let (div_witness, div_err) =
        engine.shrink_fuzz_program_fast_first("mr_div", &prog, &div_rep.verdict, &div_sig);
    let stats = &div_witness.shrink.pass_stats;
    assert!(div_err.is_none(), "mr_div: unexpected shrink error");
    assert_eq!(stats.fast_leg_rejections, 0, "mr_div: zero fast-leg rejections");
    assert!(stats.full_oracle_evaluations >= 3, "mr_div: >= 3 full-oracle evals");
    assert_eq!(line_count("miri.c"), 2 * stats.fast_leg_evaluations + 3, "mr_div: miri call count");

    write_all_outputs(ok_all);
    engine.lean = None;
    let no_lean_rep = engine.run_case(&syn_case);
    assert!(matches!(no_lean_rep.verdict, TraceVerdict::DegradedNoLean { .. }), "DegradedNoLean");
    assert!(no_lean_rep.lean.is_none(), "missing Lean has no primary result");
    assert!(no_lean_rep.lean_strict_probe.is_none(), "missing Lean has no strict probe");
}
