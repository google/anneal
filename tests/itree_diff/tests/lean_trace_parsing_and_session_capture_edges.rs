// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case integration tests for Lean trace parsing, string literal
//! escaping, invocation env setup, and `LeanTraceSession` capture/probe logic.

#![forbid(unsafe_code)]

use std::{
    env,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
};

use anneal_itree_diff::{
    lean_trace_runner::{
        LeanTraceMode, LeanTraceSession, build_lean_invocation_with_env, lean_str_lit,
        parse_lean_trace_output_with_expected_args,
    },
    outcome::{TerminalOutcome, TraceVal, compute_boundary_mem_digest},
    rustc_runner::DYLIB_PATH_ENV_VAR,
};

fn dummy_session(cache_root: PathBuf) -> LeanTraceSession {
    LeanTraceSession {
        anneal_root: cache_root.clone(),
        cache_root,
        capture_bin: PathBuf::from("/nonexistent/capture"),
        capture_bin_sha256: "0".repeat(64),
        rust_sysroot: PathBuf::from("/nonexistent/sysroot"),
        host_target: "x86_64-unknown-linux-gnu".to_string(),
        rustc_version_digest: "0".repeat(64),
        lean_bin: PathBuf::from("/nonexistent/lean"),
        lean_driver_digest: "0".repeat(32),
        olean_paths: vec![PathBuf::from("/tmp/base"), PathBuf::from("/tmp/std")],
        dylib_search_path: OsString::new(),
        child_path: OsString::new(),
    }
}

#[test]
fn mode_names_lean_str_lit_and_lean_path_with_edges() {
    assert_eq!(LeanTraceMode::StrictVerbatim.authority_name(), "lean-strict-verbatim");
    assert_eq!(LeanTraceMode::CompositionalITree.authority_name(), "lean-compositional-itree");
    assert_eq!(lean_str_lit("\x00\x1f !\"\\\n\r\t"), "\"\\x00\\x1f !\\\"\\\\\\n\\r\\t\"");

    let tmp = tempfile::tempdir().unwrap();
    let sess = dummy_session(tmp.path().to_path_buf());
    let base_only: Vec<PathBuf> = env::split_paths(&sess.lean_path_with(None).unwrap()).collect();
    assert_eq!(base_only, vec![PathBuf::from("/tmp/base"), PathBuf::from("/tmp/std")]);

    let extra = Path::new("/tmp/extra");
    let with_extra: Vec<PathBuf> =
        env::split_paths(&sess.lean_path_with(Some(extra)).unwrap()).collect();
    assert_eq!(
        with_extra,
        vec![extra.to_path_buf(), PathBuf::from("/tmp/base"), PathBuf::from("/tmp/std")]
    );
}

#[test]
fn parse_lean_trace_output_entry_digest_boundary_edges() {
    let mk = |kind: &str, ret: &str, detail: &str, slots: &str| {
        format!(
            "ANNEAL_LEAN_ITREE_JSON:{{\"outcome_kind\":\"{kind}\",{ret}\"detail\":\"{detail}\",\
             \"fuel\":10,\"boundary_slots\":{slots},\"caller_locals_preserved\":true,\
             \"untouched_alloc_bytes_preserved\":true,\"padding_mask_respected\":true,\
             \"violations\":[],\"events\":[]}}"
        )
    };
    let parse = |s: &str, exp| parse_lean_trace_output_with_expected_args("lean", s, "", 5, exp);
    let u_entry = mk("unwound", "", "", "[[1],[32]]");
    let res = parse(&u_entry, None);
    assert!(res.tool_error.is_none(), "{:?}", res.tool_error);
    assert_eq!(res.entry_mem_digest, Some(compute_boundary_mem_digest(&[vec![Some(1)]])));

    let u_none = mk("unwound", "", "", "[[32]]");
    assert_eq!(parse(&u_none, None).entry_mem_digest, None);
    assert_eq!(parse(&u_none, Some(0)).entry_mem_digest, Some(compute_boundary_mem_digest(&[])));

    let ret = mk("returned", "\"ret\":{\"kind\":\"unit\"},", "", "[[2],[16]]");
    let r_ret = parse(&ret, None);
    assert!(matches!(r_ret.outcome, TerminalOutcome::Returned { ret: TraceVal::Unit, .. }));
    assert_eq!(r_ret.entry_mem_digest, Some(compute_boundary_mem_digest(&[vec![Some(2)]])));

    let ub_slot = mk("fault_undefined", "", "oob", "[[3]]");
    let r_ub = parse(&ub_slot, None);
    assert_eq!(r_ub.entry_mem_digest, Some(compute_boundary_mem_digest(&[vec![Some(3)]])));

    let ub_empty = mk("fault_undefined", "", "oob", "[]");
    assert_eq!(parse(&ub_empty, None).entry_mem_digest, None);

    let r_arg = parse(&mk("fault_undefined", "", "entry argument bit-validity", "[]"), Some(1));
    assert!(matches!(r_arg.outcome, TerminalOutcome::FaultUb { .. }), "{r_arg:?}");
    assert_eq!((r_arg.tool_error.is_none(), r_arg.entry_mem_digest), (true, None));
}

#[test]
fn lean_invocation_env_builder_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let lean_prefix = tmp.path().join("lean-tc");
    let lean_bin = lean_prefix.join("bin/lean");
    let lean_lib = lean_prefix.join("lib/lean");
    fs::create_dir_all(lean_bin.parent().unwrap()).unwrap();
    fs::create_dir_all(&lean_lib).unwrap();
    fs::write(&lean_bin, "").unwrap();

    let empty_lp = build_lean_invocation_with_env(&lean_bin, "", &[], None, |_| None);
    assert!(!empty_lp.environment.contains_key(&OsString::from("LEAN_PATH")));

    let fallback = build_lean_invocation_with_env(
        &lean_bin,
        "/tmp/p1:/tmp/p2",
        &[OsString::from("--flag")],
        None,
        |k| if k == DYLIB_PATH_ENV_VAR { Some(OsString::new()) } else { None },
    );
    assert_eq!(
        fallback.environment.get(&OsString::from("LEAN_PATH")),
        Some(&OsString::from("/tmp/p1:/tmp/p2"))
    );
    assert_eq!(
        fallback.environment.get(&OsString::from(DYLIB_PATH_ENV_VAR)),
        Some(&lean_lib.into_os_string())
    );

    let get_custom = |k: &str| (k == DYLIB_PATH_ENV_VAR).then(|| OsString::from("/custom/dylib"));
    let custom_dylib = build_lean_invocation_with_env(&lean_bin, "", &[], None, get_custom);
    assert_eq!(
        custom_dylib.environment.get(&OsString::from(DYLIB_PATH_ENV_VAR)),
        Some(&OsString::from("/custom/dylib"))
    );
}

#[cfg(unix)]
mod unix_session_stubs {
    use std::{
        ffi::OsString,
        fs,
        path::{Path, PathBuf},
        process::Command,
    };

    use anneal_itree_diff::{
        lean_trace_runner::{CaptureAttempt, LeanTraceMode, LeanTraceSession},
        outcome::{OrderingVal, SpineCompareMode, TerminalOutcome, TraceVal},
        spec::{CaseCategory, ExpectedCaseClass, LeanProgramSpec, ReturnShape, TraceTestCase},
        trace_observer::{EnvAction, EnvSchedule},
    };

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

    fn stage_stubs(root: &Path) -> (LeanTraceSession, PathBuf) {
        let bin_dir = root.join("bin");
        let capture_bin = bin_dir.join("capture-stub");
        let lean_bin = bin_dir.join("lean-stub");
        let probe_dump = bin_dir.join("probe.last");

        let capture_script = "\
#!/bin/sh
PATH=/bin:/usr/bin
set -eu
out_dir=\"\"; src_file=\"\"
while [ \"$#\" -gt 0 ]; do case \"$1\" in
  --out-dir) out_dir=\"$2\"; shift 2 ;;
  --source-file) src_file=\"$2\"; shift 2 ;;
  *) shift ;;
esac; done
src_txt=\"$(cat \"$src_file\")\"
case \"$src_txt\" in
  *CAP_BAD_ST*) printf '{\"status\":\"err\",\"reason\":\"r0\"}\\n'; exit 1 ;;
  *CAP_EX2*) printf '{\"status\":\"unsupported\",\"reason\":\"r2\"}\\n'; exit 2 ;;
  *CAP_EMPTY*) printf '{\"status\":\"unsupported\",\"reason\":\"\",\
\"message\":\"\",\"diagnostics\":[],\"unsupported\":[]}\\n'; exit 1 ;;
  *CAP_FULL*) printf '{\"status\":\"unsupported\",\"reason\":\"rr\",\
\"message\":\"mm\",\"diagnostics\":[\"d1\",\"d2\"],\
\"unsupported\":[{\"op\":\"asm\"}]}\\n'; exit 1 ;;
esac
mkdir -p \"$out_dir\"
case \"$src_txt\" in
  *CAP_MULTI*) printf '{\"program\":{\"bodies\":[{\"identity\":\"helper\"},\
{\"identity\":\"target_fn\"},{\"identity\":\"rust-path-v1::prefixed_fn\"}]}}\\n' ;;
  *CAP_SELECT*) printf '{\"program\":{\"bodies\":[{\"identity\":\"a::f2\"},\
{\"identity\":\"rust-path-v1::f2\"},{\"identity\":\"m::solo\"},\
{\"identity\":\"a::dup\"},{\"identity\":\"b::dup\"}]}}\\n' ;;
  *) printf '{\"program\":{\"bodies\":[{\"identity\":\"helper\"},\
{\"identity\":\"other\"}]}}\\n' ;;
esac > \"$out_dir/capture.json\"
case \"$src_txt\" in
  *CAP_FAIL_CMP*) printf '%s\\n' '-- FAIL_COMPILE' ;;
  *) printf '%s\\n' '-- ok captured' ;;
esac > \"$out_dir/Captured.lean\"
printf '{\"status\":\"captured\",\"capture\":\"%s/capture.json\",\
\"lean\":\"%s/Captured.lean\"}\\n' \"$out_dir\" \"$out_dir\"
exit 0
";
        let lean_script = "\
#!/bin/sh
PATH=/bin:/usr/bin
set -eu
out=\"\"; prev=\"\"; last=\"\"
for a in \"$@\"; do [ \"$prev\" = \"-o\" ] && out=\"$a\"; prev=\"$a\"; last=\"$a\"; done
if [ -n \"$out\" ]; then
  grep -q 'FAIL_COMPILE' \"$last\" 2>/dev/null && { echo boom >&2; exit 1; }
  printf 'olean-bytes' > \"$out\"; exit 0
fi
cp \"$last\" \"$(dirname \"$0\")/probe.last\"
slots=\"[[16]]\"
grep -q 'Except.ok' \"$last\" 2>/dev/null && slots=\"[[1],[2],[16]]\"
printf 'ANNEAL_LEAN_ITREE_JSON:{\"outcome_kind\":\"returned\",\
\"ret\":{\"kind\":\"unit\"},\"detail\":\"\",\"fuel\":10,\"boundary_slots\":%s,\
\"caller_locals_preserved\":true,\"untouched_alloc_bytes_preserved\":true,\
\"padding_mask_respected\":true,\"violations\":[],\"events\":[]}\\n' \"$slots\"
grep -q 'FAIL_EVAL' \"$last\" 2>/dev/null && exit 1
exit 0
";
        write_stub(&capture_bin, capture_script);
        write_stub(&lean_bin, lean_script);
        let session = LeanTraceSession {
            anneal_root: root.to_path_buf(),
            cache_root: root.join("cache"),
            capture_bin,
            capture_bin_sha256: "a".repeat(64),
            rust_sysroot: root.join("sysroot"),
            host_target: "x86_64-unknown-linux-gnu".to_string(),
            rustc_version_digest: "b".repeat(64),
            lean_bin,
            lean_driver_digest: "c".repeat(32),
            olean_paths: vec![root.join("oleans")],
            dylib_search_path: OsString::new(),
            child_path: OsString::from("/bin:/usr/bin"),
        };
        (session, probe_dump)
    }

    fn base_case(source: &str, spec: LeanProgramSpec) -> TraceTestCase {
        TraceTestCase {
            id: "probe_case".to_string(),
            category: CaseCategory::BranchLoopCfg,
            pure_rust_source: source.to_string(),
            traced_rust_source: None,
            entry_fn: "entry".to_string(),
            rust_arg_exprs: Vec::new(),
            lean_args: Vec::new(),
            ret_shape: ReturnShape::Unit,
            lean_program_spec: spec,
            metamorphic_inlined_twin: None,
            env_schedule: EnvSchedule::default(),
            fuel: 16,
            spine_mode: SpineCompareMode::OutcomeOnly,
            expected_class: ExpectedCaseClass::Agree,
            expected_ub: None,
            expected_conservative: None,
            disclosed_gap: None,
        }
    }

    #[test]
    fn capture_rust_source_selection_compile_and_failure_detail_edges() {
        let tmp = tempfile::tempdir().unwrap();
        let (sess, _) = stage_stubs(tmp.path());

        let cap = |k: &str, src: &str, fns: &[&str]| {
            let v: Vec<String> = fns.iter().map(|s| (*s).to_string()).collect();
            sess.capture_rust_source(tmp.path(), k, src, &v)
        };

        // Select index 1 ("target_fn") and index 2 ("prefixed_fn"), plus 0.
        let CaptureAttempt::Captured(arts) =
            cap("k1", "// CAP_MULTI", &["target_fn", "prefixed_fn"])
        else {
            panic!("expected Captured");
        };
        assert_eq!(arts.body_ids_by_fn.get("target_fn"), Some(&1));
        assert_eq!(arts.body_ids_by_fn.get("prefixed_fn"), Some(&2));

        let CaptureAttempt::Captured(arts0) = cap("k2", "// plain", &["helper"]) else {
            panic!("expected Captured idx 0");
        };
        assert_eq!(arts0.body_ids_by_fn.get("helper"), Some(&0));
        assert!(matches!(cap("k2b", "// plain", &["absent"]), CaptureAttempt::ToolError { .. }));

        // Prefixed exact match beats ambiguous suffix; unique suffix resolves;
        // multiple suffix matches fail with an ambiguous ToolError.
        let CaptureAttempt::Captured(sel) = cap("k8", "// CAP_SELECT", &["f2", "solo"]) else {
            panic!("expected Captured for CAP_SELECT");
        };
        assert_eq!(sel.body_ids_by_fn.get("f2"), Some(&1));
        assert_eq!(sel.body_ids_by_fn.get("solo"), Some(&2));
        let CaptureAttempt::ToolError { detail: amb } = cap("k9", "// CAP_SELECT", &["dup"]) else {
            panic!("expected ambiguous ToolError");
        };
        assert!(amb.contains("ambiguous"), "{amb}");

        let CaptureAttempt::ToolError { detail } = cap("k3", "// CAP_FAIL_CMP", &["helper"]) else {
            panic!("expected compile ToolError");
        };
        assert!(detail.contains("compile Captured.lean failed"), "{detail}");

        // Unsupported requires BOTH status=="unsupported" and exit code 1.
        assert!(matches!(
            cap("k4", "// CAP_BAD_ST", &["helper"]),
            CaptureAttempt::ToolError { .. }
        ));
        assert!(matches!(cap("k5", "// CAP_EX2", &["helper"]), CaptureAttempt::ToolError { .. }));

        let CaptureAttempt::Refused { reason: r_empty } = cap("k6", "// CAP_EMPTY", &["helper"])
        else {
            panic!("expected Refused");
        };
        assert!(r_empty.starts_with("status=unsupported:"), "{r_empty}");
        assert!(!r_empty.contains(" | "), "{r_empty}");

        let CaptureAttempt::Refused { reason: r_full } = cap("k7", "// CAP_FULL", &["helper"])
        else {
            panic!("expected Refused");
        };
        assert_eq!(r_full, "rr | mm | d1; d2 | unsupported=[{\"op\":\"asm\"}]");
    }

    #[test]
    fn run_case_probe_rendering_and_raw_eval_exit_edges() {
        let tmp = tempfile::tempdir().unwrap();
        let (sess, dump) = stage_stubs(tmp.path());

        let raw_ok = sess.run_raw_driver_probe("-- ok probe", "lean");
        assert!(matches!(raw_ok.outcome, TerminalOutcome::Returned { .. }), "{raw_ok:?}");

        // Non-zero exit fails even when stdout prints valid trace JSON.
        let raw_fail = sess.run_raw_driver_probe("-- FAIL_EVAL", "lean");
        assert!(raw_fail.tool_error.is_some(), "{raw_fail:?}");

        let mut sched = EnvSchedule::default();
        sched.push_callee("ext_fn", EnvAction::ReturnBytes(vec![7, 0]));
        sched.push_global(EnvAction::Unwind { message: "boom".to_string() });

        let mut cap = base_case(
            "// CAP_MULTI",
            LeanProgramSpec::CapturedRust { crate_name: "c".into(), select_fn: "target_fn".into() },
        );
        cap.lean_args = vec![TraceVal::u32(42), TraceVal::Ordering { value: OrderingVal::Less }];
        cap.env_schedule = sched;

        let (res_strict, _) = sess.run_case(&cap, LeanTraceMode::StrictVerbatim);
        assert!(res_strict.tool_error.is_none(), "{res_strict:?}");
        let s_probe = fs::read_to_string(&dump).unwrap();
        assert!(s_probe.contains("import Captured"), "{s_probe}");
        assert!(s_probe.contains("entryDefId := 1"), "{s_probe}");
        assert!(s_probe.contains("TraceMode.strictVerbatim"), "{s_probe}");
        assert!(s_probe.contains("ITreeDriver.runTraceChecked"), "{s_probe}");
        assert!(s_probe.contains("DriverEnvAction.returnBytes [7, 0]"), "{s_probe}");
        assert!(s_probe.contains("DriverEnvAction.unwind \"boom\""), "{s_probe}");
        assert!(s_probe.contains("(Except.ok (.scalar"), "{s_probe}");

        let (res_comp, _) = sess.run_case(&cap, LeanTraceMode::CompositionalITree);
        assert!(res_comp.tool_error.is_none(), "{res_comp:?}");
        assert!(fs::read_to_string(&dump).unwrap().contains("TraceMode.compositionalITree"));

        let mc = base_case(
            "// CAP_MULTI",
            LeanProgramSpec::MultiCallWithCapturedCallees {
                crate_name: "m".into(),
                captured_callees: vec!["target_fn".into()],
                caller_lean_body: "default".into(),
                caller_identity: "caller".into(),
                external_callees: vec!["ext_a".into()],
            },
        );
        let (mc_res, _) = sess.run_case(&mc, LeanTraceMode::CompositionalITree);
        assert!(mc_res.tool_error.is_none(), "{mc_res:?}");
        let mc_probe = fs::read_to_string(&dump).unwrap();
        assert!(mc_probe.contains("def targetProg : Program"), "{mc_probe}");
        assert!(mc_probe.contains("ITreeDriver.getBodyOrEmpty"), "{mc_probe}");

        let syn = base_case(
            "// unused",
            LeanProgramSpec::SyntheticMirAst {
                program_lean_expr: "{ bodies := [], entryDefId := 0 }".into(),
                external_callees: vec!["ext_b".into()],
            },
        );
        let (syn_res, _) = sess.run_case(&syn, LeanTraceMode::CompositionalITree);
        assert!(syn_res.tool_error.is_none(), "{syn_res:?}");
        assert!(fs::read_to_string(&dump).unwrap().contains("def targetProg : Program := {"));
    }
}
