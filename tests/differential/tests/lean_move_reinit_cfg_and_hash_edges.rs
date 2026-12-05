// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `lean_runner` canonical body hashing, MIR move/reinit
//! CFG reachability, operand/rvalue/terminator read matching, and body checks.

#![forbid(unsafe_code)]
#![cfg(unix)]

use std::{
    collections::BTreeMap,
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
};

use anneal_differential_tests::{
    corpus::LitmusCase,
    r#gen::{GenCategory, GenExpr, GenProgram, GenType},
    lean_runner::{FuzzLeanCaseResult, LeanSession},
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};
use anneal_testkit::ToolchainEnv;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use tempfile::TempDir;

struct StubHarness {
    _tmp: TempDir,
    root: PathBuf,
    control_dir: PathBuf,
    session: LeanSession,
}

impl StubHarness {
    fn new() -> Self {
        let tmp = tempfile::tempdir().expect("create stub tempdir");
        let root = fs::canonicalize(tmp.path()).expect("canonicalize stub tempdir");
        let (sysroot, lean_root) = (root.join("sysroot"), root.join("lean"));
        let (cache_dir, control_dir) = (root.join("cache"), root.join("control"));
        for rel in ["sysroot/bin", "sysroot/lib", "lean/bin", "lean/lib/lean", "cache", "control"] {
            fs::create_dir_all(root.join(rel)).expect("create stub dir");
        }
        fs::write(lean_root.join("lib/lean/Init.olean"), b"").expect("write Init.olean");
        write_exec_script(&sysroot.join("bin/rustc"), "#!/bin/sh\nexit 0\n");

        let lean_bin = lean_root.join("bin/lean");
        let lean_script = format!(
            r#"#!/bin/sh
set -eu
out_file="" last_arg="" prev=""
for arg in "$@"; do
  last_arg="$arg"; [ "$prev" = "-o" ] && out_file="$arg"; prev="$arg"
done
case "$*" in
  *"--print-prefix"*) printf '%s\n' '{}'; exit 0 ;;
  *"--version"*) printf 'Lean (version 4.34.1)\n'; exit 0 ;;
esac
if [ -n "$out_file" ]; then mkdir -p "$(dirname "$out_file")"; : > "$out_file"; exit 0; fi
case "$(basename "$last_arg")" in
  WpProbe_*) exit 0 ;;
  Probe.lean)
    while IFS= read -r line; do
      case "$line" in
        '#eval runCase "'*) r=${{line#'#eval runCase "'}}
          printf 'ANNEAL_LEAN_CASE:%s:RETURNED:BOOL:true\n' "${{r%%'"'*}}" ;;
        '#eval dumpWpTrace "'*) r=${{line#'#eval dumpWpTrace "'}}
          printf 'ANNEAL_LEAN_TRACE:%s:SKIP\n' "${{r%%'"'*}}" ;;
      esac
    done < "$last_arg"; exit 0 ;;
  FuzzProbe_*)
    while IFS= read -r line; do
      case "$line" in
        '#eval runCase "'*) r=${{line#'#eval runCase "'}}; cat "{}/${{r%%'"'*}}.probe" ;;
      esac
    done < "$last_arg"; exit 0 ;;
esac
exit 1
"#,
            lean_root.display(),
            control_dir.display(),
        );
        write_exec_script(&lean_bin, &lean_script);

        let capture_bin = root.join("anneal-rustc-capture");
        let capture_script = format!(
            r#"#!/bin/sh
set -eu
out_dir="" crate_name=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --out-dir) out_dir="$2"; shift 2 ;;
    --crate-name) crate_name="$2"; shift 2 ;;
    *) shift ;;
  esac
done
mkdir -p "$out_dir"
cp "{}/$crate_name.capture.json" "$out_dir/capture.json"
: > "$out_dir/Captured.lean"
printf '{{"status":"captured","capture":"%s","lean":"%s"}}\n' \
  "$out_dir/capture.json" "$out_dir/Captured.lean"
"#,
            control_dir.display(),
        );
        write_exec_script(&capture_bin, &capture_script);

        let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let anneal_root = manifest_dir.parent().expect("tests").parent().expect("root");
        let tools = ToolchainEnv {
            cli: None,
            capture: Some(capture_bin),
            auditor: None,
            lean: lean_bin,
            lean_bin_dir: lean_root.join("bin"),
            sysroot,
            prebuilt_dir: None,
            has_ndjson_quorum_tools: false,
        };
        let session =
            LeanSession::prepare(anneal_root, &tools, &cache_dir).expect("prepare LeanSession");
        Self { _tmp: tmp, root, control_dir, session }
    }

    fn write_manifest(&self, crate_name: &str, bodies: &[Value]) {
        let manifest = json!({ "program": { "bodies": bodies } });
        fs::write(
            self.control_dir.join(format!("{crate_name}.capture.json")),
            serde_json::to_vec(&manifest).expect("serialize capture manifest"),
        )
        .expect("write capture manifest");
    }

    fn run_fuzz_cases(
        &self,
        crate_name: &str,
        cases: Vec<(&str, &str, Value)>,
    ) -> BTreeMap<String, FuzzLeanCaseResult> {
        let bodies: Vec<Value> = cases.iter().map(|(_, _, body)| body.clone()).collect();
        self.write_manifest(crate_name, &bodies);
        let programs: Vec<GenProgram> = cases
            .iter()
            .enumerate()
            .map(|(idx, (case_id, mr_tag, body))| {
                let identity = body["identity"].as_str().expect("body identity");
                let fn_name = identity.rsplit("::").next().unwrap_or(identity);
                let line = format!(
                    "ANNEAL_LEAN_CASE:{case_id}:BODY|{idx}|{identity}|{mr_tag}:RETURNED:BOOL:true\n"
                );
                fs::write(self.control_dir.join(format!("{case_id}.probe")), line)
                    .expect("write probe line");
                GenProgram {
                    case_id: (*case_id).to_owned(),
                    fn_name: fn_name.to_owned(),
                    master_seed: 1,
                    case_index: idx,
                    category: GenCategory::SafeAdmitted,
                    is_unsafe: false,
                    params: Vec::new(),
                    locals: Vec::new(),
                    body: Vec::new(),
                    ret_ty: GenType::Bool,
                    ret_expr: GenExpr::Lit(MirValue::Bool { value: true }),
                    fuel: 64,
                }
            })
            .collect();
        let refs: Vec<&GenProgram> = programs.iter().collect();
        let group_dir = self.root.join(format!("group_{crate_name}"));
        self.session
            .capture_and_evaluate_fuzz_batch_until(&group_dir, crate_name, &refs, None)
            .expect("evaluate fuzz batch")
    }

    fn run_group_capture(&self, crate_name: &str, bodies: Vec<Value>, fns: &[&str]) -> Vec<String> {
        self.write_manifest(crate_name, &bodies);
        let src_abs = self.root.join(format!("{crate_name}.rs"));
        let src: String =
            fns.iter().map(|f| format!("pub fn {f}(x: u32) -> u32 {{ x }}\n")).collect();
        fs::write(&src_abs, src).expect("write group source");
        let group_dir = self.root.join(format!("group_{crate_name}"));
        fs::create_dir_all(&group_dir).expect("create group dir");
        let u32_arg = vec![MirValue::Int { int_kind: IntKind::U32, bits: 1 }];
        let cases: Vec<LitmusCase> = fns
            .iter()
            .enumerate()
            .map(|(i, f)| LitmusCase {
                id: format!("g_{i}"),
                source_rel: PathBuf::from(format!("{crate_name}.rs")),
                source_abs: src_abs.clone(),
                function: (*f).to_owned(),
                category: "cf".to_owned(),
                expected: Expectation::Pass,
                miri_ub_contains: None,
                expected_miri: None,
                args: u32_arg.clone(),
                expected_return: None,
                fuel: 16,
            })
            .collect();
        let refs: Vec<&LitmusCase> = cases.iter().collect();
        let (captured, _) = self
            .session
            .capture_and_evaluate_group(&group_dir, crate_name, &src_abs, &refs)
            .expect("capture group");
        captured.move_reinit_fns.into_iter().collect()
    }
}

fn write_exec_script(path: &Path, body: &str) {
    fs::write(path, body).expect("write script");
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod script");
}

fn u32_ty() -> Value {
    json!({ "kind": "int", "width": "u32", "signed": false })
}
fn three_u32() -> Vec<Value> {
    vec![u32_ty(), u32_ty(), u32_ty()]
}
fn kind(k: &str) -> Value {
    json!({ "kind": k })
}
fn assign(local: u64, value: Value) -> Value {
    json!({ "kind": "assign", "local": local, "value": value })
}
fn op(k: &str, local: u64) -> Value {
    json!({ "kind": k, "local": local })
}
fn place_op(k: &str, local: u64, proj: &[&str]) -> Value {
    json!({ "kind": k, "place": { "local": local, "projection": proj } })
}
fn use_op(operand: Value) -> Value {
    json!({ "kind": "use", "operand": operand })
}
fn block(stmts: Vec<Value>, term: Value) -> Value {
    json!({ "statements": stmts, "terminator": term })
}
fn make_body(identity: &str, arg_count: usize, local_tys: Vec<Value>, blocks: Vec<Value>) -> Value {
    json!({
        "identity": identity,
        "arg_count": arg_count,
        "local_tys": local_tys,
        "blocks": blocks,
    })
}
fn body0(identity: &str, blocks: Vec<Value>) -> Value {
    make_body(identity, 0, three_u32(), blocks)
}
fn mr_prefix(slot: u64, sink: u64) -> Vec<Value> {
    vec![
        assign(slot, kind("const")),
        assign(sink, use_op(op("move", slot))),
        assign(slot, kind("const")),
    ]
}
fn read_body(identity: &str, read_stmt: Value) -> Value {
    let mut stmts = mr_prefix(1, 2);
    stmts.push(read_stmt);
    body0(identity, vec![block(stmts, kind("ret"))])
}
fn read_term_body(identity: &str, term: Value) -> Value {
    body0(identity, vec![block(mr_prefix(1, 2), term), block(vec![], kind("ret"))])
}
fn move_term_body(identity: &str, term: Value) -> Value {
    let bb0 = block(vec![assign(1, kind("const"))], term);
    let bb1 = block(vec![assign(1, kind("const")), assign(0, use_op(op("copy", 1)))], kind("ret"));
    make_body(identity, 0, vec![u32_ty(), u32_ty()], vec![bb0, bb1])
}

fn assert_witness_ok(res: &FuzzLeanCaseResult, label: &str) {
    assert!(res.exercised_move_reinit, "{label}: expected ok, got {:?}", res.outcome);
    assert!(res.move_reinit_evidence.is_some(), "{label}: missing evidence");
}

fn assert_witness_err(res: &FuzzLeanCaseResult, needle: &str, label: &str) {
    assert!(!res.exercised_move_reinit, "{label}: expected rejection");
    match &res.outcome {
        ObservedOutcome::ToolError { detail } => {
            assert!(detail.contains(needle), "{label}: expected {needle:?} in {detail:?}");
        }
        other => panic!("{label}: expected ToolError, got {other:?}"),
    }
}

#[test]
fn canonical_hash_actions_operands_and_rvalue_reads() {
    let harness = StubHarness::new();
    let canonical_body_str = [
        r#"{"arg_count":0,"blocks":[{"statements":["#,
        r#"{"kind":"assign_place","place":{"local":1,"projection":[]},"value":{"kind":"const"}},"#,
        r#"{"kind":"assign_place","place":{"local":2,"projection":[]},"value":{"kind":"use","#,
        r#""operand":{"kind":"move_place","place":{"local":1,"projection":[]}}}},"#,
        r#"{"kind":"assign","local":1,"value":{"kind":"const"}}],"#,
        r#""terminator":{"kind":"switch_int","operand":{"kind":"copy_place","#,
        r#""place":{"local":1,"projection":[]}},"otherwise":1,"targets":[[0,1]]}},"#,
        r#"{"statements":[],"terminator":{"kind":"ret"}}],"#,
        r#""identity":"fn_canon","local_tys":[{"kind":"unit"},"#,
        r#"{"kind":"int","signed":false,"width":"u32"},"#,
        r#"{"kind":"int","signed":false,"width":"u32"}]}"#,
    ]
    .concat();
    let expected_sha = format!("{:x}", Sha256::digest(canonical_body_str.as_bytes()));
    let canon_body: Value = serde_json::from_str(&canonical_body_str).expect("parse canonical");

    let agg_tup = assign(0, json!({ "kind": "aggregate_tuple", "fields": [op("copy", 1)] }));
    let agg_to = assign(0, json!({ "kind": "aggregate_range_to", "end": op("copy", 1) }));
    let agg_from = assign(0, json!({ "kind": "aggregate_range_from", "start": op("copy", 1) }));
    let mv_proj = vec![
        assign(1, kind("const")),
        assign(2, use_op(place_op("move_place", 1, &["deref"]))),
        assign(1, kind("const")),
        assign(0, use_op(op("copy", 1))),
    ];
    let wrong_cp = assign(0, use_op(place_op("copy_place", 2, &[])));
    let zst_tys = vec![u32_ty(), kind("unit"), u32_ty()];
    let assert_rd = json!({ "kind": "assert", "cond": op("copy", 1), "target": 1 });
    let call_rd = json!({ "kind": "core_call", "args": [op("copy", 1)], "target": 1 });

    let mr = "MR1|1|5|1,0,0|2,0,1|3,0,2|4,0,3";
    let res = harness.run_fuzz_cases(
        "actions_crate",
        vec![
            ("c_canon", mr, canon_body),
            ("c_agg_tuple", mr, read_body("rust-path-v1::fn_agg_tuple", agg_tup)),
            ("c_agg_to", mr, read_body("my_mod::fn_agg_to", agg_to)),
            ("c_agg_from", mr, read_body("fn_agg_from", agg_from)),
            ("c_term_assert", mr, read_term_body("fn_term_assert", assert_rd)),
            ("c_term_call", mr, read_term_body("fn_term_call", call_rd)),
            ("c_neg_move_proj", mr, body0("fn_neg_move_proj", vec![block(mv_proj, kind("ret"))])),
            ("c_neg_const_read", mr, read_body("fn_neg_const_read", assign(0, kind("const")))),
            ("c_neg_wrong_cp", mr, read_body("fn_neg_wrong_cp", wrong_cp)),
            (
                "c_neg_zst",
                mr,
                make_body(
                    "fn_neg_zst",
                    0,
                    zst_tys,
                    vec![block(vec![assign(1, kind("const"))], kind("ret"))],
                ),
            ),
            (
                "c_neg_slot0",
                "MR1|0|5|1,0,0|2,0,1|3,0,2|4,0,3",
                read_body("fn_neg_slot0", assign(0, use_op(op("copy", 1)))),
            ),
        ],
    );

    assert_witness_ok(&res["c_canon"], "c_canon");
    let sha = &res["c_canon"].move_reinit_evidence.as_ref().expect("evidence").capture_body_sha256;
    assert_eq!(sha, &expected_sha);
    for id in ["c_agg_tuple", "c_agg_to", "c_agg_from", "c_term_assert", "c_term_call"] {
        assert_witness_ok(&res[id], id);
    }
    assert_witness_err(&res["c_neg_move_proj"], "move step is not an Operand::Move", "move_proj");
    assert_witness_err(&res["c_neg_const_read"], "does not read reinitialized", "const_read");
    assert_witness_err(&res["c_neg_wrong_cp"], "does not read reinitialized", "wrong_cp");
    assert_witness_err(&res["c_neg_zst"], "zero-sized/unsupported type", "zst");
    assert_witness_err(&res["c_neg_slot0"], "local_slot 0 invalid", "slot0");
}

#[test]
fn cfg_reachability_step_ordering_and_terminator_moves() {
    let harness = StubHarness::new();
    let sw_term = json!({
        "kind": "switch_int",
        "operand": kind("const"),
        "targets": [[0, 2]],
        "otherwise": 3,
    });
    let body_4blk = body0(
        "fn_cfg_4blk",
        vec![
            block(
                vec![assign(0, kind("const")), assign(1, kind("const"))],
                json!({ "kind": "goto", "block": 1 }),
            ),
            block(vec![assign(2, use_op(op("move", 1)))], sw_term),
            block(
                vec![assign(1, kind("const"))],
                json!({ "kind": "call", "args": [], "target": 3 }),
            ),
            block(vec![assign(0, use_op(op("copy", 1)))], kind("ret")),
        ],
    );
    let unreach_stmts = [mr_prefix(1, 2), vec![assign(0, use_op(op("copy", 1)))]].concat();
    let body_unreach = body0(
        "fn_neg_unreach",
        vec![block(vec![], kind("ret")), block(unreach_stmts, kind("ret"))],
    );
    let body_back = body0(
        "fn_neg_back",
        vec![block(
            vec![
                assign(2, use_op(op("move", 1))),
                assign(1, kind("const")),
                assign(0, use_op(op("copy", 1))),
            ],
            kind("ret"),
        )],
    );
    let body_same = body0(
        "fn_neg_same_stmt",
        vec![block(
            vec![
                assign(1, kind("const")),
                assign(2, use_op(op("move", 1))),
                assign(1, use_op(op("copy", 1))),
            ],
            kind("ret"),
        )],
    );
    let rev_b0 = block(
        vec![assign(0, kind("const")), assign(2, use_op(op("move", 1)))],
        json!({ "kind": "goto", "block": 1 }),
    );
    let rev_b1 = block(
        vec![assign(1, kind("const")), assign(1, kind("const")), assign(0, use_op(op("copy", 1)))],
        kind("ret"),
    );
    let mv_mr = "MR1|1|5|1,0,0|2,0,1|3,1,0|4,1,1";
    let mv_sw = move_term_body(
        "fn_move_switch",
        json!({ "kind": "switch_int", "operand": op("move", 1), "targets": [], "otherwise": 1 }),
    );
    let mv_as = move_term_body(
        "fn_move_assert",
        json!({ "kind": "assert", "cond": op("move", 1), "target": 1 }),
    );
    let mv_ca = move_term_body(
        "fn_move_call",
        json!({ "kind": "call", "args": [op("move", 1)], "target": 1 }),
    );
    let cross_rev = body0("fn_neg_cross_rev", vec![rev_b0, rev_b1]);
    let res = harness.run_fuzz_cases(
        "cfg_crate",
        vec![
            ("c_4blk", "MR1|1|5|1,0,1|2,1,0|3,2,0|4,3,0", body_4blk),
            ("c_mv_sw", mv_mr, mv_sw),
            ("c_mv_as", mv_mr, mv_as),
            ("c_mv_ca", mv_mr, mv_ca),
            ("c_unreach", "MR1|1|5|1,1,0|2,1,1|3,1,2|4,1,3", body_unreach),
            ("c_back", "MR1|1|5|1,0,1|2,0,0|3,0,1|4,0,2", body_back),
            ("c_same_stmt", "MR1|1|5|1,0,0|2,0,1|3,0,2|4,0,2", body_same),
            ("c_cross_rev", "MR1|1|5|1,1,0|2,0,1|3,1,1|4,1,2", cross_rev),
        ],
    );

    for ok_id in ["c_4blk", "c_mv_sw", "c_mv_as", "c_mv_ca"] {
        assert_witness_ok(&res[ok_id], ok_id);
    }
    for bad_id in ["c_unreach", "c_back", "c_same_stmt", "c_cross_rev"] {
        assert_witness_err(&res[bad_id], "CFG blocks do not connect", bad_id);
    }
}

#[test]
fn body_exercises_move_then_reinit_ignores_arg_locals() {
    let harness = StubHarness::new();
    let arg_stmts = [mr_prefix(1, 0), vec![assign(0, use_op(op("copy", 1)))]].concat();
    let non_arg_stmts = [mr_prefix(2, 0), vec![assign(0, use_op(op("copy", 2)))]].concat();
    let arg_body =
        make_body("arg_only_fn", 1, vec![u32_ty(), u32_ty()], vec![block(arg_stmts, kind("ret"))]);
    let non_arg_body =
        make_body("non_arg_fn", 1, three_u32(), vec![block(non_arg_stmts, kind("ret"))]);
    let mr_fns = harness.run_group_capture(
        "group_mr",
        vec![arg_body, non_arg_body],
        &["arg_only_fn", "non_arg_fn"],
    );
    assert!(!mr_fns.iter().any(|f| f == "arg_only_fn"), "argument slot _1 must not count");
    assert!(mr_fns.iter().any(|f| f == "non_arg_fn"), "non-argument slot _2 must count");
}
