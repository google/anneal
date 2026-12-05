// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `RustcSession` preparation, wrapper sysroot
//! probing, confined library symlink resolution, `/proc/self/fd` executable
//! staging, Lean standalone staging, and batch vs. isolated harness execution.

#![forbid(unsafe_code)]
#![cfg(unix)]

use std::{
    fs::{self, File},
    io,
    os::unix::{
        fs::{PermissionsExt, symlink},
        io::AsRawFd,
    },
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use anneal_differential_tests::{
    r#gen::{GenConfig, GenProgram, generate_campaign, render_batch_crate},
    lean_runner::LeanSession,
    mir_eval_runner::stage_mir_eval_bin_no_links,
    rustc_runner::{FuzzExecCase, RustcSession},
    verdict::{IntKind, MirValue, ObservedOutcome},
};
use anneal_testkit::ToolchainEnv;
use tempfile::TempDir;

struct ModeRestoreGuard {
    entries: Vec<(PathBuf, u32)>,
}

impl ModeRestoreGuard {
    fn new() -> Self {
        Self { entries: Vec::new() }
    }

    fn set_mode(&mut self, path: &Path, new_mode: u32, restore_mode: u32) {
        fs::set_permissions(path, fs::Permissions::from_mode(new_mode)).unwrap();
        self.entries.push((path.to_path_buf(), restore_mode));
    }
}

impl Drop for ModeRestoreGuard {
    fn drop(&mut self) {
        // Restore parent directories (pushed last) before children.
        for (path, mode) in self.entries.iter().rev() {
            let _ = fs::set_permissions(path, fs::Permissions::from_mode(*mode));
        }
    }
}

fn write_exec(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, body).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

fn make_exec_cases(progs: &[GenProgram], clean: bool) -> Vec<FuzzExecCase> {
    progs
        .iter()
        .map(|p| FuzzExecCase {
            case_id: p.case_id.clone(),
            fn_name: p.fn_name.clone(),
            args: p.args(),
            ret_shape: p.ret_shape(),
            fuel: p.fuel,
            expected_clean_batch: clean,
        })
        .collect()
}

fn build_stub_sysroot(root: &Path) -> PathBuf {
    let sysroot = root.join("sysroot");
    let state = root.join("stub_state");
    fs::create_dir_all(sysroot.join("lib")).unwrap();
    fs::create_dir_all(&state).unwrap();

    let state_str = state.display().to_string();
    let rustc_script = r#"#!/bin/sh
state="__STATE__"
echo call >> "$state/rustc_calls"
out=""
prev=""
has_sysroot=0
print_arg=""
for a in "$@"; do
  [ "$prev" = "-o" ] && out="$a"
  [ "$prev" = "--print" ] && print_arg="$a"
  [ "$a" = "--sysroot" ] && has_sysroot=1
  prev="$a"
done
if [ "$print_arg" = "sysroot" ]; then
  if [ "$has_sysroot" -eq 1 ] && [ -f "$state/reject_sysroot_flag" ]; then
    echo "unsupported --sysroot" >&2
    exit 1
  fi
  if [ -f "$state/no_flag_sysroot_out" ]; then
    cat "$state/no_flag_sysroot_out"
  else
    echo "__SYSROOT__"
  fi
  exit 0
fi
if [ "$print_arg" = "cfg" ]; then
  if [ -f "$state/cfg_out" ]; then cat "$state/cfg_out"; else echo 'target_pointer_width="64"'; fi
  if [ -f "$state/cfg_fail" ]; then exit 1; fi
  exit 0
fi
if [ -f "$state/compile_err" ]; then
  cat "$state/compile_err" >&2
  exit 1
fi
if [ -n "$out" ]; then
  cp "$state/harness_tpl" "$out"
  chmod 755 "$out"
fi
"#
    .replace("__STATE__", &state_str)
    .replace("__SYSROOT__", &sysroot.display().to_string());

    let harness_script = r#"#!/bin/sh
state="__STATE__"
if [ "$1" = "__BATCH__" ]; then
  shift
  if [ -f "$state/fail_batch_with_valid_stdout" ]; then
    for id in "$@"; do
      echo "ANNEAL_RUSTC_RUN:$id:fuzz_case_${id##*_c}"
      echo "ANNEAL_RUSTC_CASE:$id:INT:u32:42"
    done
    exit 9
  fi
  for id in "$@"; do
    echo "ANNEAL_RUSTC_RUN:$id:fuzz_case_${id##*_c}"
    echo "ANNEAL_RUSTC_CASE:$id:INT:u32:42"
  done
  exit 0
fi
id="$1"
echo "ANNEAL_RUSTC_RUN:$id:fuzz_case_${id##*_c}"
echo "ANNEAL_RUSTC_CASE:$id:INT:u32:99"
"#
    .replace("__STATE__", &state_str);

    write_exec(&sysroot.join("bin/rustc"), &rustc_script);
    write_exec(&state.join("harness_tpl"), &harness_script);
    sysroot
}

#[test]
fn rustc_session_prepare_sysroot_cfg_and_wrapper_edges() {
    let tmp = TempDir::new().expect("tempdir");
    let root = fs::canonicalize(tmp.path()).expect("canon");
    let sysroot = build_stub_sysroot(&root);
    let state = root.join("stub_state");

    // Failing `--print cfg` must return probe error even with valid stdout.
    fs::write(state.join("cfg_fail"), b"1").unwrap();
    let cfg_err = RustcSession::prepare(&sysroot).unwrap_err();
    assert!(cfg_err.contains("`--print cfg` probe failed"), "unexpected cfg error: {cfg_err}");
    fs::remove_file(state.join("cfg_fail")).unwrap();

    // Empty `--print cfg` stdout must hit the `[]` missing-width error.
    fs::write(state.join("cfg_out"), b"").unwrap();
    let missing_err = RustcSession::prepare(&sysroot).unwrap_err();
    assert!(
        missing_err.contains("missing `target_pointer_width`"),
        "unexpected missing width error: {missing_err}"
    );
    fs::remove_file(state.join("cfg_out")).unwrap();

    // Conflicting `target_pointer_width` entries must fail closed.
    fs::write(state.join("cfg_out"), b"target_pointer_width=\"64\"\ntarget_pointer_width=\"32\"\n")
        .unwrap();
    let conflict_err = RustcSession::prepare(&sysroot).unwrap_err();
    assert!(conflict_err.contains("conflicting"), "unexpected conflict error: {conflict_err}");
    fs::remove_file(state.join("cfg_out")).unwrap();

    // Rejecting `--sysroot` with empty fallback stdout must fail closed.
    fs::write(state.join("reject_sysroot_flag"), b"1").unwrap();
    fs::write(state.join("no_flag_sysroot_out"), b"").unwrap();
    let empty_sys_err = RustcSession::prepare(&sysroot).unwrap_err();
    assert!(
        empty_sys_err.contains("rejected `--sysroot`"),
        "unexpected empty fallback sysroot error: {empty_sys_err}"
    );

    // Wrapper-reported sysroot lacking `lib/` vs unreadable `lib/` (`EACCES`).
    let wrapper_sr = root.join("wrapper_sr");
    fs::create_dir_all(&wrapper_sr).unwrap();
    fs::write(state.join("no_flag_sysroot_out"), format!("{}\n", wrapper_sr.display())).unwrap();
    let no_lib_err = RustcSession::prepare(&sysroot).unwrap_err();
    assert!(
        no_lib_err.contains("missing `lib` directory"),
        "unexpected missing wrapper lib error: {no_lib_err}"
    );

    // Mode 0o644 keeps `wrapper_sr` openable while `symlink_metadata` on
    // `wrapper_sr/lib` fails with `PermissionDenied` for non-root UIDs.
    let mut guard = ModeRestoreGuard::new();
    guard.set_mode(&wrapper_sr, 0o644, 0o755);
    if matches!(
        fs::symlink_metadata(wrapper_sr.join("lib")),
        Err(ref e) if e.kind() == io::ErrorKind::PermissionDenied
    ) {
        let perm_err = RustcSession::prepare(&sysroot).unwrap_err();
        assert!(
            perm_err.contains("stat Leg 0 wrapper-reported sysroot lib"),
            "unexpected permission error: {perm_err}"
        );
    }
    drop(guard);
    fs::remove_file(state.join("reject_sysroot_flag")).unwrap();
    fs::remove_file(state.join("no_flag_sysroot_out")).unwrap();

    // Valid relative lib symlinks (2-hop chain and 256/320B targets).
    fs::write(sysroot.join("lib/reg_single.so"), b"so").unwrap();
    symlink("reg_single.so", sysroot.join("lib/hop2.so")).unwrap();
    symlink("hop2.so", sysroot.join("lib/hop1.so")).unwrap();
    let deep_dir_256 = "a".repeat(245);
    let deep_rel_256 = format!("{deep_dir_256}/lib_256.so");
    assert_eq!(deep_rel_256.len(), 256);
    fs::create_dir_all(sysroot.join("lib").join(&deep_dir_256)).unwrap();
    fs::write(sysroot.join("lib").join(&deep_rel_256), b"so").unwrap();
    symlink(&deep_rel_256, sysroot.join("lib/link_256.so")).unwrap();

    let deep_dir_320 = format!("{}/{}", "b".repeat(150), "c".repeat(158));
    let deep_rel_320 = format!("{deep_dir_320}/lib_320.so");
    assert_eq!(deep_rel_320.len(), 320);
    fs::create_dir_all(sysroot.join("lib").join(&deep_dir_320)).unwrap();
    fs::write(sysroot.join("lib").join(&deep_rel_320), b"so").unwrap();
    symlink(&deep_rel_320, sysroot.join("lib/link_320.so")).unwrap();
    assert!(RustcSession::prepare(&sysroot).is_ok(), "long/2-hop lib symlinks must prepare");

    // Put hardlinked targets inside `sub/` so the top-level symlink hits
    // `resolve_and_open_confined_lib_symlink_from_fd` before `sub/` is walked.
    fs::create_dir_all(sysroot.join("lib/sub")).unwrap();
    fs::write(sysroot.join("lib/sub/reg_orig.so"), b"so").unwrap();
    fs::hard_link(sysroot.join("lib/sub/reg_orig.so"), sysroot.join("lib/sub/reg_hard.so"))
        .unwrap();
    symlink("sub/reg_hard.so", sysroot.join("lib/sym_to_hard_reg.so")).unwrap();
    let hard_reg_err = RustcSession::prepare(&sysroot).unwrap_err();
    assert!(
        hard_reg_err.contains("symlink target must not be a hardlink"),
        "unexpected hardlinked regular target error: {hard_reg_err}"
    );
    fs::remove_file(sysroot.join("lib/sym_to_hard_reg.so")).unwrap();

    // Symlink pointing to a hardlinked symlink (`nlink == 2`) whose target is
    // single-link (`reg_single.so`, `nlink == 1`) must still fail.
    symlink("../reg_single.so", sysroot.join("lib/sub/sym_orig.so")).unwrap();
    fs::hard_link(sysroot.join("lib/sub/sym_orig.so"), sysroot.join("lib/sub/sym_hard.so"))
        .unwrap();
    symlink("sub/sym_hard.so", sysroot.join("lib/sym_to_hard_sym.so")).unwrap();
    let hard_sym_err = RustcSession::prepare(&sysroot).unwrap_err();
    assert!(
        hard_sym_err.contains("symlink target must not be a hardlink"),
        "unexpected hardlinked symlink target error: {hard_sym_err}"
    );
}

#[test]
fn rustc_session_batch_isolated_and_global_diagnostic_edges() {
    let tmp = TempDir::new().expect("tempdir");
    let root = fs::canonicalize(tmp.path()).expect("canon");
    let sysroot = build_stub_sysroot(&root);
    let state = root.join("stub_state");
    let session = RustcSession::prepare(&sysroot).expect("prepare stub RustcSession");

    let progs = generate_campaign(&GenConfig::default(), 2);
    let prog_refs: Vec<&GenProgram> = progs.iter().collect();
    let batch_src = render_batch_crate(&prog_refs);
    let clean_cases = make_exec_cases(&progs, true);
    let deadline = Some(Instant::now() + Duration::from_secs(30));

    // Global errors (`E0463` and `could not execute process`) must fail the
    // entire crate without bisecting; ordinary errors must bisect.
    for global_err in [
        "error[E0463]: missing dependency\n",
        "error: could not execute process `ld` (exit status: 1)\n",
    ] {
        let _ = fs::remove_file(state.join("rustc_calls"));
        fs::write(state.join("compile_err"), global_err).unwrap();
        let res = session
            .run_batch_crate_with_evidence_until(&batch_src, &prog_refs, &clean_cases, deadline)
            .expect("global compile failure returns ToolError map");
        assert_eq!(res.len(), 2, "both cases must receive ToolError");
        for c in &clean_cases {
            let (ObservedOutcome::ToolError { detail }, _) = &res[&c.case_id] else {
                panic!("expected global ToolError for `{global_err}`, got {:?}", res[&c.case_id]);
            };
            assert!(detail.contains(global_err.trim()), "unexpected detail: {detail}");
        }
        let compile_calls = fs::read_to_string(state.join("rustc_calls")).unwrap().lines().count();
        assert_eq!(compile_calls, 1, "global stderr must not bisect");
    }
    let _ = fs::remove_file(state.join("rustc_calls"));
    fs::write(state.join("compile_err"), "error[E0308]: mismatched types\n").unwrap();
    let bisect_res = session
        .run_batch_crate_with_evidence_until(&batch_src, &prog_refs, &clean_cases, deadline)
        .expect("local compile failure bisects cleanly");
    assert_eq!(bisect_res.len(), 2, "bisected result must cover both cases");
    for c in &clean_cases {
        let (ObservedOutcome::ToolError { detail }, _) = &bisect_res[&c.case_id] else {
            panic!("expected bisected ToolError for `E0308`, got {:?}", bisect_res[&c.case_id]);
        };
        assert!(detail.contains("E0308"), "unexpected bisected detail: {detail}");
    }
    let bisect_calls = fs::read_to_string(state.join("rustc_calls")).unwrap().lines().count();
    assert_eq!(bisect_calls, 3, "2-program ordinary diagnostic must bisect in 3 compiles");
    fs::remove_file(state.join("compile_err")).unwrap();

    // `run_batch` on clean cases uses `__BATCH__` (returning 42).
    let batch_ok = session.run_batch(&batch_src, &clean_cases).expect("run_batch succeeds");
    for c in &clean_cases {
        assert_eq!(
            batch_ok[&c.case_id],
            ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 42 } },
            "batch invocation should return 42"
        );
    }

    // Non-zero exit from `__BATCH__` even with valid stdout must reject batch
    // output and fall back to per-case single execution (returning 99).
    fs::write(state.join("fail_batch_with_valid_stdout"), b"1").unwrap();
    let fallback_ok = session.run_batch(&batch_src, &clean_cases).expect("batch fallback succeeds");
    for c in &clean_cases {
        assert_eq!(
            fallback_ok[&c.case_id],
            ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 99 } },
            "failed batch must fall back to single-case execution (99)"
        );
    }
    fs::remove_file(state.join("fail_batch_with_valid_stdout")).unwrap();

    // `run_isolated_programs_with_evidence_until` must override
    // `expected_clean_batch: true` to `false` (invoking single-case 99).
    let iso_prog_res = session
        .run_isolated_programs_with_evidence_until(&prog_refs, &clean_cases, deadline)
        .expect("run_isolated_programs succeeds");
    for c in &clean_cases {
        assert_eq!(
            iso_prog_res[&c.case_id].0,
            ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 99 } },
            "isolated programs must execute single-case (99), not __BATCH__"
        );
    }

    // Exercise `run_isolated_subset`, `run_isolated_subset_until`, and
    // `run_isolated_subset_with_evidence_until` (non-empty and empty).
    let iso_ids = vec![clean_cases[0].case_id.clone()];
    let sub1 = session.run_isolated_subset(&batch_src, &clean_cases, &iso_ids).unwrap();
    let sub2 =
        session.run_isolated_subset_until(&batch_src, &clean_cases, &iso_ids, deadline).unwrap();
    let sub3 = session
        .run_isolated_subset_with_evidence_until(&batch_src, &clean_cases, &iso_ids, deadline)
        .unwrap();
    let empty_sub = session
        .run_isolated_subset_with_evidence_until(&batch_src, &clean_cases, &[], deadline)
        .unwrap();
    let expected_single =
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 99 } };
    assert_eq!(sub1.len(), 1, "run_isolated_subset returns requested id");
    assert_eq!(sub1[&iso_ids[0]], expected_single, "run_isolated_subset returns single 99");
    assert_eq!(sub2.len(), 1, "run_isolated_subset_until returns requested id");
    assert_eq!(sub2[&iso_ids[0]], expected_single, "run_isolated_subset_until returns single 99");
    assert_eq!(sub3.len(), 1, "run_isolated_subset_with_evidence_until returns requested id");
    assert_eq!(
        sub3[&iso_ids[0]].0, expected_single,
        "run_isolated_subset_with_evidence_until returns single 99"
    );
    assert!(empty_sub.is_empty(), "empty isolate_ids returns empty map");
}

#[test]
fn proc_fd_executable_staging_and_standalone_lean_staging_edges() {
    let tmp = TempDir::new().expect("tempdir");
    let root = fs::canonicalize(tmp.path()).expect("canon");

    if cfg!(target_os = "linux") {
        let mut guard = ModeRestoreGuard::new();
        let fd_root = root.join("fd_root");
        fs::create_dir_all(&fd_root).unwrap();
        let clean_bin = fd_root.join("clean_bin");
        let hard_a = fd_root.join("hard_a");
        let hard_b = fd_root.join("hard_b");
        write_exec(&clean_bin, "#!/bin/sh\nexit 0\n");
        write_exec(&hard_a, "#!/bin/sh\nexit 0\n");
        fs::hard_link(&hard_a, &hard_b).unwrap();

        guard.set_mode(&clean_bin, 0o555, 0o755);
        guard.set_mode(&hard_a, 0o555, 0o755);
        guard.set_mode(&fd_root, 0o555, 0o755);

        let dir_file = File::open(&fd_root).expect("open frozen fd_root");
        let raw_fd = dir_file.as_raw_fd();

        // Clean pinned `/proc/self/fd/<fd>/<bin>` path must stage cleanly.
        let clean_fd_path = PathBuf::from(format!("/proc/self/fd/{raw_fd}/clean_bin"));
        assert!(
            stage_mir_eval_bin_no_links(&clean_fd_path).is_ok(),
            "pinned /proc/self/fd clean path must stage"
        );

        // Non-numeric fd segment must fail with numeric diagnostic.
        let non_digit =
            stage_mir_eval_bin_no_links(Path::new("/proc/self/fd/12a/clean_bin")).unwrap_err();
        assert!(
            non_digit.contains("pinned fd segment must be numeric"),
            "unexpected non-numeric fd error: {non_digit}"
        );

        // Closed descriptor (`EBADF`, `fcntl < 0`) must report unavailable fd.
        let closed_err =
            stage_mir_eval_bin_no_links(Path::new("/proc/self/fd/99999/clean_bin")).unwrap_err();
        assert!(
            closed_err.contains("pinned descriptor fd 99999 is unavailable"),
            "unexpected closed fd error: {closed_err}"
        );

        // Hardlinked executable (`nlink == 2`) through `/proc/self/fd` fails.
        let hard_path = PathBuf::from(format!("/proc/self/fd/{raw_fd}/hard_b"));
        let hard_err = stage_mir_eval_bin_no_links(&hard_path).unwrap_err();
        assert!(
            hard_err.contains("file must not be a hardlink"),
            "unexpected proc fd hardlink error: {hard_err}"
        );
    }

    // Standalone `lean` binary with NO `lib/` or `lib/lean/` sibling must still
    // be staged into `anneal-lean-libs-*` rather than executed in place.
    let solo_bin_dir = root.join("solo_lean/bin");
    let solo_lean = solo_bin_dir.join("lean");
    let solo_cap = solo_bin_dir.join("capture");
    let sysroot = build_stub_sysroot(&root);
    let cache = root.join("lean_cache");
    fs::create_dir_all(&cache).unwrap();
    write_exec(&solo_lean, "#!/bin/sh\necho \"LEANCWD=$PWD\" >&2\nexit 1\n");
    write_exec(&solo_cap, "#!/bin/sh\nexit 0\n");

    let tools = ToolchainEnv {
        cli: None,
        capture: Some(solo_cap),
        auditor: None,
        lean: solo_lean,
        lean_bin_dir: solo_bin_dir,
        sysroot,
        prebuilt_dir: None,
        has_ndjson_quorum_tools: false,
    };
    let lean_err = LeanSession::prepare(&root, &tools, &cache).unwrap_err();
    assert!(lean_err.contains("LEANCWD="), "lean stub did not emit cwd: {lean_err}");
    assert!(
        lean_err.contains("anneal-lean-libs-"),
        "standalone lean binary must run from staged anneal-lean-libs dir: {lean_err}"
    );
}
