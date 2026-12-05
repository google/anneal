// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Stub-backed integration tests for `LeanSession` group capture, evaluation,
//! WP kernel-slice bisection, fuzz batch dispatch, and capture-refusal edges.

#![forbid(unsafe_code)]
#![cfg(unix)]

use std::{
    collections::BTreeSet,
    fs,
    os::unix::fs::PermissionsExt as _,
    path::{Path, PathBuf},
};

use anneal_differential_tests::{
    corpus::LitmusCase,
    r#gen::{GenCategory, GenExpr, GenProgram, GenType},
    lean_runner::LeanSession,
    verdict::{Expectation, MirValue, ObservedOutcome},
};
use anneal_testkit::ToolchainEnv;
use tempfile::TempDir;

fn mirror_lean_stubs(src_dir: &Path, dst_dir: &Path) {
    for entry in fs::read_dir(src_dir).expect("read lean source dir") {
        let entry = entry.expect("read dir entry");
        let ft = entry.file_type().expect("entry file_type");
        let src_path = entry.path();
        let dst_path = dst_dir.join(entry.file_name());
        if ft.is_dir() {
            if entry.file_name() != ".lake" {
                mirror_lean_stubs(&src_path, &dst_path);
            }
        } else if src_path.extension().and_then(|s| s.to_str()) == Some("lean") {
            fs::create_dir_all(dst_dir).expect("mkdir stub dir");
            fs::write(&dst_path, "-- stub\n").expect("write lean stub");
        }
    }
}

fn write_executable(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent directory for stub");
    }
    fs::write(path, body).expect("write stub script");
    fs::set_permissions(path, fs::Permissions::from_mode(0o755))
        .expect("chmod stub script executable");
}

struct StubHarness {
    _root: TempDir,
    base: PathBuf,
    session: LeanSession,
}

impl StubHarness {
    fn group_dir(&self, name: &str) -> PathBuf {
        let dir = self.base.join(name);
        fs::create_dir_all(&dir).expect("mkdir group_dir");
        dir
    }

    fn new() -> Self {
        let root = TempDir::new().expect("create stub tempdir");
        let base = fs::canonicalize(root.path()).expect("canonicalize stub tempdir");
        let anneal_root = base.join("anneal_root");
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        for tree in ["trusted/lean", "theory"] {
            mirror_lean_stubs(&repo_root.join(tree), &anneal_root.join(tree));
        }
        let sysroot = base.join("rust_sysroot");
        fs::create_dir_all(sysroot.join("lib")).expect("mkdir sysroot lib");
        write_executable(
            &sysroot.join("bin/rustc"),
            r#"#!/bin/sh
echo "rustc 1.98.0-nightly (stub)"
exit 0
"#,
        );

        let lean_home = base.join("lean_home");
        fs::create_dir_all(lean_home.join("lib/lean")).expect("mkdir lean stdlib");
        let lean_bin = lean_home.join("bin/lean");
        let lean_script = r#"#!/bin/sh
if [ "${1:-}" = "--print-prefix" ]; then echo "__LEAN_HOME__"; exit 0; fi
if [ "${1:-}" = "--version" ]; then echo "Lean (version 4.34.1, stub)"; exit 0; fi
out_path=""
last_arg=""
prev=""
for a in "$@"; do
  [ "$prev" = "-o" ] && out_path="$a"
  prev="$a"
  last_arg="$a"
done
if [ -n "$out_path" ]; then
  case "$last_arg" in *fail_lean_compile*) echo "compile err" >&2; exit 1 ;; esac
  mkdir -p "$(dirname "$out_path")" && printf 'olean\n' > "$out_path" && exit 0
fi
base="$(basename "$last_arg")"
dir="$(dirname "$last_arg")"
echo "$base" >> "$dir/seen_lean.log"
case "$base" in
  Probe.lean)
    grep -q '"fail_probe"' "$last_arg" && echo "probe stderr err" >&2 && exit 1
    for k in case_pass_9a case_pass_10; do
      if grep -q "\"$k\"" "$last_arg"; then
        printf 'ANNEAL_LEAN_CASE:%s:RETURNED:BOOL:true\n' "$k"
        printf 'ANNEAL_LEAN_TRACE:%s:1|0@s0\n' "$k"
      fi
    done
    for k in case_ub_ok case_ub_bad10 case_ub_bad_tgt; do
      if grep -q "\"$k\"" "$last_arg"; then
        printf 'ANNEAL_LEAN_CASE:%s:FAULT:undefined\n' "$k"
        printf 'ANNEAL_LEAN_TRACE:%s:1|0@s0\n' "$k"
      fi
    done
    for k in wp_0 wp_1 wp_2 wp_3; do
      grep -q "\"$k\"" "$last_arg" && echo "ANNEAL_LEAN_CASE:$k:RETURNED:BOOL:true"
    done
    exit 0 ;;
  WpProbe_*.lean)
    # `evaluate_captured_group` renders `(body_id, fuel)`; fuel 13 fails.
    # Missing `empty_stderr` emits stderr to check stderr-over-stdout priority.
    if grep -q ") 13$" "$last_arg"; then
      echo "OUT_FALLBACK_ONLY"
      [ ! -f "$dir/empty_stderr" ] && echo "ERR_PRIORITY_DIAG" >&2
      exit 1
    fi
    exit 0 ;;
  FuzzProbe_*.lean)
    # Root/left probes (`_0`/`_1`) emit case-local line-999 diag to bisect.
    if grep -q '"fz_fail"' "$last_arg" &&
       { [ "$base" = "FuzzProbe_0.lean" ] || [ "$base" = "FuzzProbe_1.lean" ]; }; then
      printf "   \n%s:999:0: error: case local\n" "$base" >&2
      exit 1
    fi
    for k in fz_ok1 fz_ok2 fz_ok3; do
      if grep -q "\"$k\"" "$last_arg"; then
        echo "ANNEAL_LEAN_CASE:$k:BODY|0|fuzz_crate::fn_ok|MR0:RETURNED:BOOL:true"
      fi
    done
    # Leaf retry (`probe_tag*2+1/+2` -> `FuzzProbe_4`) fails with 1-line diag.
    if grep -q '"fz_fail"' "$last_arg"; then
      printf "   \n%s:999:0: error: single fail\n" "$base" >&2
      exit 1
    fi
    mr_pfx="fuzz_crate::fn_mr0|MR1|1|5"
    for spec in \
      "mr_init_eq:1,0,0|1,0,1|3,0,2|4,0,3" "mr_move_eq:1,0,0|2,0,1|2,0,2|4,0,3" \
      "mr_reinit_eq:1,0,0|2,0,1|3,0,2|3,0,3" "mr_read_eq:1,0,0|2,0,1|3,0,2|5,0,3" \
      "mr_strict_inc:1,0,0|2,0,1|3,0,2|4,0,3"; do
      cid="${spec%%:*}"
      coords="${spec#*:}"
      if grep -q "\"$cid\"" "$last_arg"; then
        echo "ANNEAL_LEAN_CASE:$cid:BODY|1|$mr_pfx|$coords:RETURNED:UNIT"
      fi
    done
    exit 0 ;;
esac
exit 0
"#
        .replace("__LEAN_HOME__", &lean_home.to_string_lossy());
        write_executable(&lean_bin, &lean_script);

        let capture_bin = base.join("bin/anneal-rustc-capture");
        write_executable(
            &capture_bin,
            r#"#!/bin/sh
out_dir=""
crate_name=""
selects=""
prev=""
for a in "$@"; do
  case "$prev" in
    --out-dir) out_dir="$a" ;; --crate-name) crate_name="$a" ;; --select) selects="$selects $a" ;;
  esac
  prev="$a"
done
mkdir -p "$out_dir"
echo "$crate_name|$selects" >> "$(dirname "$out_dir")/seen_capture.log"
[ -z "${LD_LIBRARY_PATH:-}" ] && echo "missing LD_LIBRARY_PATH" >&2 && exit 2
emit_ref() {
  u="{\"path\":\"$2\",\"reason\":$3}"
  printf '{"status":"unsupported","diagnostics":[%s],"unsupported":[%s]}\n' "$1" "$u"
  exit 1
}
case "$crate_name" in
  cap_fail_nonzero) echo "capture failed stderr" >&2; exit 1 ;;
  cap_bad_status)
    echo "{\"status\":\"failed\",\"capture\":\"$out_dir/c.json\",\"lean\":\"$out_dir/C.lean\"}"
    exit 0 ;;
  refusal_prefixed) emit_ref '"bad"' 'rust-path-v1::fn_prefixed' '"u"' ;;
  refusal_exact) emit_ref '"bad"' 'fn_exact' '"u"' ;;
  refusal_ws_reason) emit_ref '"bad"' 'fn_ws' '"  "' ;;
  refusal_ws_diag) emit_ref '"   "' 'fn_ws' '"u"' ;;
  bisect_cap*) case "$selects" in *fn_wrong*) emit_ref '"bad"' 'other' '"u"' ;; esac ;;
  fuzz_stdout_only) echo "STDOUT_DIAG_ONLY"; exit 1 ;;
esac
echo "def program : Nat := 0" > "$out_dir/Captured.lean"
s9="[{},{},{},{},{},{},{},{},{}]"
s10="[{},{},{},{},{},{},{},{},{},{}]"
ret='{"kind":"ret"}'
sc1='{"kind":"sysroot_call","target":1}'
sc2='{"kind":"sysroot_call","target":2}'
b() { printf '{"identity":"%s","arg_count":0,"local_tys":[],"blocks":[%s]}' "$1" "$2"; }
s="statements"
t="terminator"
{
  printf '{"program":{"bodies":['
  b "fuzz_crate::fn_ok" "{\"$s\":[],\"$t\":$ret}"; printf ','
  b "fuzz_crate::fn_mr0" "{\"$s\":[],\"$t\":$ret}"; printf ','
  b "fuzz_crate::fn_fail" "{\"$s\":[],\"$t\":$ret}"; printf ','
  b "fn_pass_9" "{\"$s\":$s9,\"$t\":$ret}"; printf ','
  b "fn_pass_10" "{\"$s\":$s10,\"$t\":$ret}"; printf ','
  b "fn_ub_sys" "{\"$s\":$s9,\"$t\":$sc1},{\"$s\":$s9,\"$t\":$ret}"; printf ','
  b "fn_ub_bad10" "{\"$s\":$s10,\"$t\":$sc1},{\"$s\":[],\"$t\":$ret}"; printf ','
  b "fn_ub_tgt2" "{\"$s\":[],\"$t\":$sc2},{\"$s\":[],\"$t\":$ret}"
  printf ']}}\n'
} > "$out_dir/capture.json"
c_json="$out_dir/capture.json"
l_path="$out_dir/Captured.lean"
echo "{\"status\":\"captured\",\"capture\":\"$c_json\",\"lean\":\"$l_path\"}"
"#,
        );

        let tools = ToolchainEnv {
            cli: None,
            capture: Some(capture_bin),
            auditor: None,
            lean: lean_bin,
            lean_bin_dir: lean_home.join("bin"),
            sysroot,
            prebuilt_dir: None,
            has_ndjson_quorum_tools: false,
        };
        let cache = base.join("lean_cache");
        let session = LeanSession::prepare(&anneal_root, &tools, &cache)
            .expect("prepare stubbed LeanSession");
        Self { _root: root, base, session }
    }
}

fn litmus_case(id: &str, func: &str, src: &Path, expected: Expectation, fuel: usize) -> LitmusCase {
    LitmusCase {
        id: id.to_owned(),
        source_rel: PathBuf::from("fixture.rs"),
        source_abs: src.to_path_buf(),
        function: func.to_owned(),
        category: "stub".to_owned(),
        expected,
        miri_ub_contains: None,
        expected_miri: None,
        args: Vec::new(),
        expected_return: (expected == Expectation::Pass).then_some(MirValue::Bool { value: true }),
        fuel,
    }
}

fn gen_prog(case_id: &str, fn_name: &str, category: GenCategory) -> GenProgram {
    GenProgram {
        case_id: case_id.to_owned(),
        fn_name: fn_name.to_owned(),
        master_seed: 1,
        case_index: 0,
        category,
        is_unsafe: false,
        params: Vec::new(),
        locals: Vec::new(),
        body: Vec::new(),
        ret_ty: GenType::Unit,
        ret_expr: GenExpr::Lit(MirValue::Unit),
        fuel: 50,
    }
}

#[test]
fn group_capture_whnf_thresholds_and_wp_bisection_edges() {
    let h = StubHarness::new();
    let src = h.base.join("fixture.rs");
    fs::write(&src, "pub fn placeholder() {}\n").expect("write source");

    let g1 = h.group_dir("g_whnf");
    let c1 = litmus_case("case_pass_9a", "fn_pass_9", &src, Expectation::Pass, 50);
    let c2 = litmus_case("case_pass_9b", "fn_pass_9", &src, Expectation::Pass, 50);
    let c3 = litmus_case("case_pass_10", "fn_pass_10", &src, Expectation::Pass, 50);
    let c4 = litmus_case("case_ub_ok", "fn_ub_sys", &src, Expectation::Ub, 50);
    let c5 = litmus_case("case_ub_bad10", "fn_ub_bad10", &src, Expectation::Ub, 50);
    let c6 = litmus_case("case_ub_bad_tgt", "fn_ub_tgt2", &src, Expectation::Ub, 50);
    let (captured, res) = h
        .session
        .capture_and_evaluate_group(&g1, "cap_ok", &src, &[&c1, &c2, &c3, &c4, &c5, &c6])
        .expect("capture_and_evaluate_group ok");
    assert!(captured.kernel_whnf_eligible_by_fn["fn_pass_9"]);
    assert!(!captured.kernel_whnf_eligible_by_fn["fn_pass_10"]);
    assert!(captured.kernel_whnf_ub_sysroot_by_fn["fn_ub_sys"]);
    assert!(!captured.kernel_whnf_ub_sysroot_by_fn["fn_ub_bad10"]);
    assert!(!captured.kernel_whnf_ub_sysroot_by_fn["fn_ub_tgt2"]);
    assert!(res["case_pass_9a"].kernel_checked && !res["case_pass_10"].kernel_checked);
    assert!(res["case_ub_ok"].kernel_checked && !res["case_ub_bad10"].kernel_checked);

    let cap_log = fs::read_to_string(g1.join("seen_capture.log")).expect("read seen_capture.log");
    let selects: Vec<&str> = cap_log.split_whitespace().filter(|s| *s == "fn_pass_9").collect();
    assert_eq!(selects.len(), 1, "expected deduplicated --select in {cap_log:?}");
    let g_fail_lean = h.group_dir("fail_lean_compile");
    let err = h
        .session
        .capture_and_evaluate_group(&g_fail_lean, "cap_ok", &src, &[&c1])
        .expect_err("lean compile failure must error");
    assert!(err.contains("compiling") && err.contains("compile err"), "unexpected err: {err}");
    let g_cap_err = h.group_dir("g_cap_err");
    let err = h
        .session
        .capture_and_evaluate_group(&g_cap_err, "cap_fail_nonzero", &src, &[&c1])
        .expect_err("nonzero capture must error");
    assert!(err.contains("capture failed stderr"), "{err}");
    let err = h
        .session
        .capture_and_evaluate_group(&g_cap_err, "cap_bad_status", &src, &[&c1])
        .expect_err("bad status must error");
    assert!(err.contains("unexpected capture status"), "{err}");
    let g_probe_fail = h.group_dir("g_probe_fail");
    let lp = h.session.lean_path_with(Some(&captured.olean_dir)).expect("lean_path_with");
    let c_pf = litmus_case("fail_probe", "fn_pass_9", &src, Expectation::Pass, 50);
    let err = h
        .session
        .evaluate_captured_group(&g_probe_fail, "pf", &lp, &captured, &[&c_pf])
        .expect_err("Probe.lean exit 1 must error");
    assert!(err.contains("Lean probe failed"), "{err}");
    let g_wp = h.group_dir("g_wp");
    let w0 = litmus_case("wp_0", "fn_pass_9", &src, Expectation::Pass, 11);
    let w1 = litmus_case("wp_1", "fn_pass_9", &src, Expectation::Pass, 11);
    let w2 = litmus_case("wp_2", "fn_pass_9", &src, Expectation::Pass, 13);
    let w3 = litmus_case("wp_3", "fn_pass_9", &src, Expectation::Pass, 11);
    let wp_res = h
        .session
        .evaluate_captured_group(&g_wp, "wp_4", &lp, &captured, &[&w0, &w1, &w2, &w3])
        .expect("wp bisection on 4 cases");
    assert!(wp_res["wp_0"].kernel_checked && wp_res["wp_1"].kernel_checked);
    assert!(wp_res["wp_3"].kernel_checked && !wp_res["wp_2"].kernel_checked);
    let ObservedOutcome::ToolError { detail } = &wp_res["wp_2"].outcome else {
        panic!("expected ToolError for wp_2, got {:?}", wp_res["wp_2"].outcome);
    };
    assert!(detail.contains("ERR_PRIORITY_DIAG"), "{detail}");
    assert!(!detail.contains("OUT_FALLBACK_ONLY"), "{detail}");
    let seen = fs::read_to_string(g_wp.join("seen_lean.log")).expect("seen_lean.log");
    for name in ["WpProbe_0.lean", "WpProbe_1.lean", "WpProbe_2.lean", "WpProbe_3.lean"] {
        assert!(seen.contains(name), "missing {name} in {seen:?}");
    }

    let g_wp_out = h.group_dir("g_wp_out");
    fs::write(g_wp_out.join("empty_stderr"), "").expect("marker");
    let wp_out_res = h
        .session
        .evaluate_captured_group(&g_wp_out, "wp_out", &lp, &captured, &[&w0, &w1, &w2])
        .expect("wp fallback stdout");
    let ObservedOutcome::ToolError { detail } = &wp_out_res["wp_2"].outcome else {
        panic!("expected ToolError stdout fallback, got {:?}", wp_out_res["wp_2"].outcome);
    };
    assert!(detail.contains("OUT_FALLBACK_ONLY"), "{detail}");
}

#[test]
fn fuzz_batch_dispatch_bisection_refusal_and_mr_tag_edges() {
    let h = StubHarness::new();

    let g_mix = h.group_dir("g_mix");
    let p_adm = gen_prog("fz_ok1", "fn_ok", GenCategory::SafeAdmitted);
    let p_sc = gen_prog("fz_sc", "fn_mr0", GenCategory::ScopeControl);
    let mix_res = h
        .session
        .capture_and_evaluate_fuzz_batch_until(&g_mix, "mix", &[&p_adm, &p_sc], None)
        .expect("mixed batch succeeds");
    assert_eq!(mix_res.len(), 2);
    let adm_cap = fs::read_to_string(g_mix.join("admitted/seen_capture.log")).expect("adm log");
    let sc_cap = fs::read_to_string(g_mix.join("scope_0/seen_capture.log")).expect("sc log");
    assert!(adm_cap.contains("mix_adm|") && adm_cap.contains("fn_ok"), "{adm_cap:?}");
    assert!(!adm_cap.contains("fn_mr0"), "{adm_cap:?}");
    assert!(sc_cap.contains("mix_sc_0|") && sc_cap.contains("fn_mr0"), "{sc_cap:?}");

    let g_sc_only = h.group_dir("g_sc_only");
    let sc_res = h
        .session
        .capture_and_evaluate_fuzz_batch(&g_sc_only, "only_sc", &[&p_sc])
        .expect("single scope_control");
    assert_eq!(sc_res.len(), 1);
    let sc_only_cap =
        fs::read_to_string(g_sc_only.join("seen_capture.log")).expect("sc_only seen_capture.log");
    assert!(sc_only_cap.contains("only_sc|") && sc_only_cap.contains("fn_mr0"), "{sc_only_cap:?}");
    assert!(!g_sc_only.join("scope_0").exists(), "pure ScopeControl skips scope_0 subdir");
    let g_bisect = h.group_dir("g_bisect");
    let p_fail = gen_prog("fz_fail", "fn_fail", GenCategory::SafeAdmitted);
    let p_ok2 = gen_prog("fz_ok2", "fn_ok", GenCategory::SafeAdmitted);
    let p_ok3 = gen_prog("fz_ok3", "fn_ok", GenCategory::SafeAdmitted);
    let bisect_res = h
        .session
        .capture_and_evaluate_fuzz_batch_until(
            &g_bisect,
            "bisect",
            &[&p_adm, &p_fail, &p_ok2, &p_ok3],
            None,
        )
        .expect("fuzz probe bisection");
    assert!(matches!(bisect_res["fz_ok1"].outcome, ObservedOutcome::Returned { .. }));
    assert!(matches!(bisect_res["fz_ok2"].outcome, ObservedOutcome::Returned { .. }));
    assert!(matches!(bisect_res["fz_ok3"].outcome, ObservedOutcome::Returned { .. }));
    let ObservedOutcome::ToolError { detail } = &bisect_res["fz_fail"].outcome else {
        panic!("expected ToolError for fz_fail, got {:?}", bisect_res["fz_fail"].outcome);
    };
    assert!(
        detail.contains("FuzzProbe_4.lean:999:0: error: single fail") && !detail.contains(" | "),
        "{detail}"
    );
    let seen = fs::read_to_string(g_bisect.join("seen_lean.log")).expect("bisect seen_lean.log");
    let lines: BTreeSet<&str> = seen.lines().collect();
    for idx in 0..=4 {
        let tag = format!("FuzzProbe_{idx}.lean");
        assert!(lines.contains(tag.as_str()), "missing {tag} in {seen:?}");
    }

    let g_bcap = h.group_dir("g_bcap");
    let p_wrong = gen_prog("c_wrong", "fn_wrong", GenCategory::SafeAdmitted);
    let bcap = h
        .session
        .capture_and_evaluate_fuzz_batch_until(&g_bcap, "bisect_cap", &[&p_adm, &p_wrong], None)
        .expect("capture bisection");
    assert!(matches!(bcap["fz_ok1"].outcome, ObservedOutcome::Returned { .. }));
    assert!(bcap["c_wrong"].capture_rejected.is_none());
    let ObservedOutcome::ToolError { detail } = &bcap["c_wrong"].outcome else {
        panic!("expected ToolError for c_wrong, got {:?}", bcap["c_wrong"].outcome);
    };
    assert!(detail.contains("capture unsupported (") && detail.contains("\"other\""), "{detail}");

    for (name, fn_name, expect_rej) in [
        ("refusal_prefixed", "fn_prefixed", true),
        ("refusal_exact", "fn_exact", true),
        ("refusal_ws_diag", "fn_ws", false),
        ("refusal_ws_reason", "fn_ws", false),
    ] {
        let dir = h.group_dir(&format!("g_{name}"));
        let prog = gen_prog("c_ref", fn_name, GenCategory::SafeAdmitted);
        let out = h
            .session
            .capture_and_evaluate_fuzz_batch_until(&dir, name, &[&prog], None)
            .expect(name);
        let entry = &out["c_ref"];
        assert_eq!(entry.capture_rejected.is_some(), expect_rej, "{name}: {out:?}");
        if expect_rej {
            assert!(
                matches!(entry.outcome, ObservedOutcome::Unsupported { .. }),
                "{name}: expected Unsupported, got {:?}",
                entry.outcome
            );
        } else {
            let ObservedOutcome::ToolError { detail } = &entry.outcome else {
                panic!("{name}: expected ToolError, got {:?}", entry.outcome);
            };
            assert!(
                detail.contains("capture unsupported (") && detail.contains("fn_ws"),
                "{name}: {detail}"
            );
        }
    }

    let g_out = h.group_dir("g_stdout_only");
    let p_ws = gen_prog("c_ref_ws", "fn_ws", GenCategory::SafeAdmitted);
    let r_out = h
        .session
        .capture_and_evaluate_fuzz_batch_until(&g_out, "fuzz_stdout_only", &[&p_ws], None)
        .expect("fuzz stdout fallback");
    let ObservedOutcome::ToolError { detail } = &r_out["c_ref_ws"].outcome else {
        panic!("expected ToolError stdout fallback, got {:?}", r_out["c_ref_ws"].outcome);
    };
    assert!(detail.contains("STDOUT_DIAG_ONLY"), "{detail}");

    let g_mr = h.group_dir("g_mr");
    let mr_ids = ["mr_init_eq", "mr_move_eq", "mr_reinit_eq", "mr_read_eq", "mr_strict_inc"];
    let mr_progs: Vec<GenProgram> =
        mr_ids.iter().map(|id| gen_prog(id, "fn_mr0", GenCategory::SafeAdmitted)).collect();
    let mr_refs: Vec<&GenProgram> = mr_progs.iter().collect();
    let mr_res = h
        .session
        .capture_and_evaluate_fuzz_batch_until(&g_mr, "mr_tags", &mr_refs, None)
        .expect("mr tag boundary parse");
    for cid in ["mr_init_eq", "mr_move_eq", "mr_reinit_eq", "mr_read_eq"] {
        let ObservedOutcome::ToolError { detail } = &mr_res[cid].outcome else {
            panic!("{cid}: expected ToolError for equal MR1 step, got {:?}", mr_res[cid].outcome);
        };
        assert!(detail.contains("non-monotonic MR1"), "{cid}: {detail}");
    }
    let ObservedOutcome::ToolError { detail } = &mr_res["mr_strict_inc"].outcome else {
        panic!("expected witness verify err, got {:?}", mr_res["mr_strict_inc"].outcome);
    };
    assert!(detail.contains("invalid move/reinit witness"), "{detail}");
}
