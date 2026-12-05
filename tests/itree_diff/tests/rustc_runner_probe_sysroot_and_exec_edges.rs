// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case integration tests for `rustc_runner` discovery probes, sysroot
//! backing/rustup resolution, dual `-O0`/`-O2` execution, supervised scratch
//! temp defaults, and `anneal-mir-eval` CLI argument formatting.

#![cfg(unix)]
#![forbid(unsafe_code)]

use std::{ffi::OsString, fs, os::unix::fs::symlink, path::Path, process::Command};

use anneal_itree_diff::{
    mir_eval_adapter::MirEvalAdapter,
    outcome::{SpineCompareMode, TerminalOutcome, TraceVal},
    rustc_runner::{
        RustcRunner, compiler_matches_pinned_sysroot_with_suffix, query_rustc_host_target,
        resolve_rustup_env_for_sysroot_with_env, resolve_verified_backing_sysroot_with_suffix,
        run_probe_supervised_with_env_and_timeout, run_supervised_with_prefix,
    },
    spec::{CaseCategory, ExpectedCaseClass, LeanProgramSpec, ReturnShape, TraceTestCase},
    trace_observer::EnvSchedule,
};
use anneal_testkit::{Invocation, Termination};

fn host_triple() -> String {
    let os = if cfg!(target_os = "macos") { "apple-darwin" } else { "unknown-linux-gnu" };
    format!("{}-{os}", std::env::consts::ARCH)
}

fn write_stub(path: &Path, body: &str) {
    if let Some(p) = path.parent() {
        fs::create_dir_all(p).unwrap();
    }
    let st = Command::new("/bin/sh")
        .args(["-c", "printf '%s' \"$2\" > \"$1\" && chmod 0755 \"$1\"", "stub"])
        .arg(path)
        .arg(body)
        .status()
        .unwrap();
    assert!(st.success(), "stub write failed for {}", path.display());
}

fn make_rustc_stub(path: &Path, sysroot_out: &Path, host: &str) {
    let sr = sysroot_out.to_string_lossy();
    let body = format!(
        "#!/bin/sh\nPATH=/bin:/usr/bin\nif [ \"${{1:-}}\" = \"--print\" ]; then\n  \
         printf '%s\\n' \"{sr}\"\nelse\n  printf 'rustc 1.90.0-nightly\\nhost: {host}\\n'\nfi\n"
    );
    write_stub(path, &body);
}

#[test]
fn probe_bare_executable_and_symlink_parent_canon_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let miss_bare = run_probe_supervised_with_env_and_timeout(
        Path::new("nonexistent_bare_tool"),
        &[],
        None,
        false,
        10,
        |_| None,
    )
    .unwrap_err();
    assert!(miss_bare.contains("not found on PATH"), "{miss_bare}");

    for non_bare in [".", "/no/such/probe"] {
        let err = run_probe_supervised_with_env_and_timeout(
            Path::new(non_bare),
            &[],
            None,
            false,
            10,
            |_| None,
        )
        .unwrap_err();
        assert!(!err.contains("not found on PATH"), "unexpected PATH msg for {non_bare}: {err}");
    }

    let real_dir = tmp.path().join("real_dir");
    let sym_dir = tmp.path().join("sym_dir");
    let exe = real_dir.join("echo_self");
    write_stub(&exe, "#!/bin/sh\nPATH=/bin:/usr/bin\nprintf '%s\\n' \"$0\"\n");
    symlink(&real_dir, &sym_dir).unwrap();

    let out = run_probe_supervised_with_env_and_timeout(
        &sym_dir.join("echo_self"),
        &[],
        None,
        false,
        10,
        |_| None,
    )
    .unwrap();
    assert!(out.status.success());
    let expected = fs::canonicalize(&real_dir).unwrap().join("echo_self");
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected.to_string_lossy());
}

#[test]
fn rustup_env_inference_and_backing_dedup_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();

    // Missing toolchain path (empty canonical candidates list).
    let missing_sr = base.join("rustup_a/toolchains/tc-missing");
    let (h_a, t_a) = resolve_rustup_env_for_sysroot_with_env(&missing_sr, |_| None);
    assert_eq!(h_a, Some(base.join("rustup_a").into_os_string()));
    assert_eq!(t_a, Some(OsString::from("tc-missing")));

    // Symlink under toolchains/ pointing outside toolchains/.
    let store = base.join("store_dir");
    fs::create_dir_all(&store).unwrap();
    let link_sr = base.join("rustup_b/toolchains/tc-link");
    fs::create_dir_all(link_sr.parent().unwrap()).unwrap();
    symlink(&store, &link_sr).unwrap();
    let (h_b, t_b) = resolve_rustup_env_for_sysroot_with_env(&link_sr, |_| None);
    assert_eq!(h_b, Some(base.join("rustup_b").into_os_string()));
    assert_eq!(t_b, Some(OsString::from("tc-link")));

    // Wrapper sysroot outside toolchains/ with backing dir under toolchains/.
    let tc_back = base.join("rustup_c/toolchains/tc-back");
    fs::create_dir_all(tc_back.join("lib")).unwrap();
    let host = host_triple();
    make_rustc_stub(&tc_back.join("bin/rustc"), &tc_back, &host);
    fs::write(tc_back.join("lib/libstd.so"), "so").unwrap();

    let wrap_sr = base.join("wrap_sr");
    fs::create_dir_all(wrap_sr.join("bin")).unwrap();
    fs::create_dir_all(wrap_sr.join("lib")).unwrap();
    symlink(tc_back.join("bin/rustc"), wrap_sr.join("bin/rustc")).unwrap();
    symlink(tc_back.join("lib/libstd.so"), wrap_sr.join("lib/libstd.so")).unwrap();

    let (h_c, t_c) = resolve_rustup_env_for_sysroot_with_env(&wrap_sr, |_| None);
    assert_eq!(h_c, Some(base.join("rustup_c").into_os_string()));
    assert_eq!(t_c, Some(OsString::from("tc-back")));
}

#[test]
fn sysroot_backing_compiler_match_and_infer_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let host = host_triple();

    // Backing directory missing `lib/` must fail verification.
    let back_nolib = base.join("back_nolib");
    fs::create_dir_all(&back_nolib).unwrap();
    fs::write(back_nolib.join("ext.so"), "so").unwrap();
    let w_nolib = base.join("w_nolib");
    fs::create_dir_all(w_nolib.join("lib")).unwrap();
    make_rustc_stub(&w_nolib.join("bin/rustc"), &back_nolib, &host);
    symlink(back_nolib.join("ext.so"), w_nolib.join("lib/ext.so")).unwrap();
    assert_eq!(resolve_verified_backing_sysroot_with_suffix(&w_nolib, "").unwrap(), None);

    // Unrelated compiler must not match a verified wrapper's backing compiler.
    let back_ok = base.join("back_ok");
    fs::create_dir_all(back_ok.join("lib")).unwrap();
    make_rustc_stub(&back_ok.join("bin/rustc"), &back_ok, &host);
    fs::write(back_ok.join("lib/libstd.so"), "so").unwrap();

    let w_ok = base.join("w_ok");
    fs::create_dir_all(w_ok.join("lib")).unwrap();
    make_rustc_stub(&w_ok.join("bin/rustc"), &back_ok, &host);
    symlink(back_ok.join("lib/libstd.so"), w_ok.join("lib/libstd.so")).unwrap();

    let other_rustc = base.join("other_rustc");
    make_rustc_stub(&other_rustc, &back_ok, &host);
    assert!(!compiler_matches_pinned_sysroot_with_suffix(&other_rustc, &w_ok, "").unwrap());
    assert!(
        compiler_matches_pinned_sysroot_with_suffix(&back_ok.join("bin/rustc"), &w_ok, "").unwrap()
    );

    // Also verify symlinked Cargo.lock fallback outside wrapper sysroot.
    let w_lock = base.join("w_lock");
    fs::create_dir_all(w_lock.join("lib/rustlib/src/rust")).unwrap();
    fs::create_dir_all(back_ok.join("lib/rustlib/src/rust")).unwrap();
    fs::write(back_ok.join("lib/rustlib/src/rust/Cargo.lock"), "# lock\n").unwrap();
    make_rustc_stub(&w_lock.join("bin/rustc"), &back_ok, &host);
    symlink(
        back_ok.join("lib/rustlib/src/rust/Cargo.lock"),
        w_lock.join("lib/rustlib/src/rust/Cargo.lock"),
    )
    .unwrap();
    assert_eq!(
        resolve_verified_backing_sysroot_with_suffix(&w_lock, "").unwrap().as_deref(),
        Some(back_ok.as_path())
    );

    // Infer sysroot when parent is "bin", and skip when parent is not "bin".
    let infer_sr = base.join("infer_sr");
    let infer_lib = infer_sr.join("lib");
    fs::create_dir_all(&infer_lib).unwrap();
    let lib_s = infer_lib.to_string_lossy();
    if !cfg!(target_os = "macos") {
        let require_lib_script = format!(
            "#!/bin/sh\nPATH=/bin:/usr/bin\n\
             case \"${{LD_LIBRARY_PATH:-}}${{DYLD_LIBRARY_PATH:-}}\" in\n  \
             *{lib_s}*) printf 'rustc 1.90.0-nightly\\nhost: {host}\\n' ;;\n  *) exit 1 ;;\nesac\n"
        );
        let bin_rustc = infer_sr.join("bin/rustc");
        write_stub(&bin_rustc, &require_lib_script);
        assert_eq!(query_rustc_host_target(&bin_rustc, None).unwrap(), host);
    }

    let forbid_lib_script = format!(
        "#!/bin/sh\nPATH=/bin:/usr/bin\n\
         case \"${{LD_LIBRARY_PATH:-}}${{DYLD_LIBRARY_PATH:-}}\" in\n  \
         *{lib_s}*) exit 1 ;;\n  *) printf 'rustc 1.90.0-nightly\\nhost: {host}\\n' ;;\nesac\n"
    );
    let custom_rustc = infer_sr.join("custom/rustc");
    write_stub(&custom_rustc, &forbid_lib_script);
    assert_eq!(query_rustc_host_target(&custom_rustc, None).unwrap(), host);
}

#[test]
fn host_target_windows_suffix_and_wrapper_reject_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let host = host_triple();

    let sr = base.join("sr");
    fs::create_dir_all(sr.join("lib")).unwrap();
    make_rustc_stub(&sr.join("bin/rustc"), &sr, &host);

    let unix_runner = RustcRunner::discover_with_env_and_suffix(Some(&sr), |_| None, "").unwrap();
    assert_eq!(unix_runner.host_target, host);

    // Reject explicit compiler wrapper even when `--print sysroot` matches.
    let wrapper = base.join("wrapper_rustc");
    make_rustc_stub(&wrapper, &sr, &host);
    let err = RustcRunner::discover_with_env(Some(&sr), |k| {
        if k == "ANNEAL_ITREE_RUSTC" { Some(wrapper.clone().into_os_string()) } else { None }
    })
    .unwrap_err();
    assert!(err.contains("compiler mismatch"), "{err}");

    let win_sr = base.join("win_sr");
    fs::create_dir_all(win_sr.join("lib")).unwrap();
    let win_host = format!("{}-pc-windows-msvc", std::env::consts::ARCH);
    let win_rustc = win_sr.join("bin/rustc.exe");
    make_rustc_stub(&win_rustc, &win_sr, &win_host);
    let win_runner = RustcRunner::discover_with_env_and_suffix(
        None,
        |k| if k == "ANNEAL_ITREE_RUSTC" { Some(win_rustc.clone().into_os_string()) } else { None },
        ".exe",
    )
    .unwrap();
    assert_eq!(win_runner.host_target, win_host);
}

#[test]
fn run_dual_exec_supervised_tmp_and_mir_eval_args_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();

    // Empty TMPDIR/TEMP/TMP must fall back to child scratch `/tmp`.
    let env_probe = base.join("print_tmp");
    write_stub(
        &env_probe,
        "#!/bin/sh\nPATH=/bin:/usr/bin\nprintf '%s\\n%s\\n%s\\n' \"${TMPDIR:-}\" \"${TEMP:-}\" \
         \"${TMP:-}\"\n",
    );
    let inv = Invocation::new(&env_probe, &[]).env("TMPDIR", "").env("TEMP", "").env("TMP", "");
    let tmp_out = run_supervised_with_prefix("anneal-tmp-probe-", &inv, None, 10).unwrap();
    assert!(matches!(tmp_out.termination, Termination::Exited(s) if s.success()));
    let tmp_txt = String::from_utf8_lossy(&tmp_out.stdout);
    let tmp_vals: Vec<&str> = tmp_txt.lines().collect();
    assert_eq!(tmp_vals.len(), 3, "{tmp_txt:?}");
    assert_eq!(tmp_vals[0], tmp_vals[1]);
    assert_eq!(tmp_vals[1], tmp_vals[2]);
    assert!(tmp_vals[0].contains("anneal-tmp-probe-"), "{}", tmp_vals[0]);
    assert!(tmp_vals[0].ends_with("/tmp"), "{}", tmp_vals[0]);

    // Fake rustc compiler writing shell harnesses for O0 vs O2 edge cases.
    let fake_rustc = base.join("fake_rustc");
    let rustc_script = "\
#!/bin/sh
PATH=/bin:/usr/bin
set -eu
opt=\"\"; out=\"\"; src=\"\"
while [ \"$#\" -gt 0 ]; do case \"$1\" in
  -C) case \"$2\" in opt-level=*) opt=\"$2\" ;; esac; shift 2 ;;
  -o) out=\"$2\"; shift 2 ;;
  *.rs) src=\"$1\"; shift ;;
  *) shift ;;
esac; done
if grep -q 'O2_COMPILE_FAIL' \"$src\" && [ \"$opt\" = \"opt-level=2\" ]; then
  echo o2 fail >&2; exit 1
fi
slot_ok='{\"kind\":\"unit\"}'; bslot='[[16]]'; f_ok=true
if grep -q 'O0_O2_DIFF' \"$src\" && [ \"$opt\" = \"opt-level=2\" ]; then
  slot_ok='{\"kind\":\"scalar\",\"kind_id\":\"u32\",\"bits\":\"2\"}'; bslot='[[16,2,0,0,0]]'
elif grep -q 'O0_O2_DIFF' \"$src\"; then
  slot_ok='{\"kind\":\"scalar\",\"kind_id\":\"u32\",\"bits\":\"1\"}'; bslot='[[16,1,0,0,0]]'
fi
if grep -q 'O2_FRAME_FAIL' \"$src\" && [ \"$opt\" = \"opt-level=2\" ]; then f_ok=false; fi
cat > \"$out\" <<EOF
#!/bin/sh
printf 'ANNEAL_ITREE_TRACE_JSON:{\"outcome_kind\":\"returned\",\"ret\":$slot_ok,\"detail\":\"\",\
\"boundary_slots\":$bslot,\"caller_locals_preserved\":$f_ok,\
\"untouched_alloc_bytes_preserved\":true,\"padding_mask_respected\":true,\
\"violations\":[],\"events\":[]}\\n'
EOF
chmod 0755 \"$out\"
";
    write_stub(&fake_rustc, rustc_script);

    let runner = RustcRunner { rustc_bin: fake_rustc, sysroot: None, host_target: host_triple() };
    let mk_case = |tag: &str| TraceTestCase {
        id: tag.to_string(),
        category: CaseCategory::BranchLoopCfg,
        pure_rust_source: format!("pub fn f() {{ /* {tag} */ }}"),
        traced_rust_source: None,
        entry_fn: "f".into(),
        rust_arg_exprs: Vec::new(),
        lean_args: Vec::new(),
        ret_shape: ReturnShape::Unit,
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name: "c".into(),
            select_fn: "f".into(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 16,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: ExpectedCaseClass::Agree,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    };

    let ok = runner.run_dual(&mk_case("O0_O2_MATCH"));
    assert!(ok.parity_ok, "{ok:?}");

    let fail_cmp = runner.run_dual(&mk_case("O2_COMPILE_FAIL"));
    assert!(!fail_cmp.parity_ok && fail_cmp.o0.tool_error.is_none());
    assert!(
        fail_cmp.o2.tool_error.as_deref().is_some_and(|e| e.contains("compile failed")),
        "{fail_cmp:?}"
    );
    assert!(
        fail_cmp.mismatch_detail.as_deref().is_some_and(|d| d.contains("tool error:")),
        "{fail_cmp:?}"
    );

    let diff = runner.run_dual(&mk_case("O0_O2_DIFF"));
    assert!(
        !diff.parity_ok
            && diff.mismatch_detail.as_deref().is_some_and(|d| d.contains("outcome mismatch"))
    );

    let frame = runner.run_dual(&mk_case("O2_FRAME_FAIL"));
    assert!(
        !frame.parity_ok
            && frame.mismatch_detail.as_deref().is_some_and(|d| d.contains("caller frame law"))
    );

    // Exercise MirEvalAdapter argument formatting ("u32:7", "bool:true").
    let fake_eval = base.join("fake_mir_eval");
    let eval_script = "\
#!/bin/sh
PATH=/bin:/usr/bin
[ \"$8\" = \"--arg\" ] && [ \"$9\" = \"u32:7\" ] && [ \"${10}\" = \"--arg\" ] \
&& [ \"${11}\" = \"bool:true\" ] || exit 1
printf '{\"outcome\":{\"kind\":\"returned\",\"value\":\
{\"kind\":\"returned\",\"ret\":{\"kind\":\"unit\"}}}}\\n'
";
    write_stub(&fake_eval, eval_script);
    let cap_json = base.join("cap.json");
    fs::write(&cap_json, "{}").unwrap();
    let ev = MirEvalAdapter { binary: fake_eval }.eval_captured(
        &cap_json,
        0,
        10,
        &[TraceVal::u32(7), TraceVal::Bool { value: true }],
    );
    assert!(ev.tool_error.is_none(), "{ev:?}");
    assert!(matches!(ev.outcome, TerminalOutcome::Returned { ret: TraceVal::Unit, .. }));
}
