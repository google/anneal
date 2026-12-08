// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for:
//!
//! 1. `Operand::RuntimeChecks` (`UbChecks`, `OverflowChecks`) lowered to
//!    session-configured constant `bool` values under `--stdlib-crate=core`
//!    (`-Cdebug-assertions=no -Coverflow-checks=no`), verified against live
//!    Miri (`#![feature(core_intrinsics)]`) and Lean `decide +kernel`.
//! 2. Match guards, type annotations, and `const fn` loops in Profile v2,
//!    plus direct kernel-checked Lean theorems confirming `StatementKind.nop`
//!    and `TerminatorKind.goto` semantics in both Profile v1 and Profile v2.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    mir_eval_runner::parse_mir_eval_output,
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::{Value, json};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, DEFAULT_FUEL, LiveV2Env, canonical_mir_value, mk_miri_case,
    observed_to_leg, render_lean_query_literal, scalar_val, width_str,
};

const RUNTIME_CHECKS_CORE_SRC: &str = r#"
#![feature(no_core, lang_items, intrinsics)]
#![allow(internal_features)]
#![no_core]

#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}

impl Copy for bool {}
impl Copy for u8 {}

#[rustc_intrinsic]
pub const fn ub_checks() -> bool;
#[rustc_intrinsic]
pub const fn overflow_checks() -> bool;

pub fn check_ub() -> u8 {
    if ub_checks() { 1 } else { 0 }
}

pub fn check_overflow() -> u8 {
    if overflow_checks() { 1 } else { 0 }
}

pub fn combine_checks() -> u8 {
    if ub_checks() {
        1
    } else if overflow_checks() {
        2
    } else {
        0
    }
}
"#;

const RUNTIME_CHECKS_MIRI_SRC: &str = r#"
#![feature(core_intrinsics)]
#![allow(internal_features)]

pub fn miri_check_ub() -> u8 {
    if core::intrinsics::ub_checks() { 1 } else { 0 }
}

pub fn miri_check_overflow() -> u8 {
    if core::intrinsics::overflow_checks() { 1 } else { 0 }
}

pub fn miri_combine_checks() -> u8 {
    if core::intrinsics::ub_checks() {
        1
    } else if core::intrinsics::overflow_checks() {
        2
    } else {
        0
    }
}
"#;

const V2_CONTROL_FLOW_SRC: &str = r#"
pub const fn sum_loop(n: u32) -> u32 {
    let mut i: u32 = 0;
    let mut acc: u32 = 0;
    while i < n {
        acc = acc.wrapping_add(i);
        i = i.wrapping_add(1);
    }
    acc
}

pub fn match_guard_and_loop(x: u8, n: u32) -> u32 {
    let r: &u8 = &x;
    let base: u32 = match *r {
        v if v > 10 => (v - 10) as u32,
        v => (v as u32).wrapping_add(1),
    };
    base.wrapping_add(sum_loop(n))
}
"#;

const V1_LEAN_HELPERS: &str = "\
private noncomputable def execProgV1 :
    Nat → Program → State → Option (StepResult State TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStep p 0 s with
    | .step s' => execProgV1 n p s'
    | other => some other

private noncomputable def runCaseV1 (p : Program) (q : Query) :
    Option (StepResult State TerminalOut) :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => some (.fault .unsupported)
  | some body =>
    if !BodyStaticAdmitted p body then some (.fault .unsupported)
    else match initState p { args := q.args } with
    | .error k => some (.fault k)
    | .ok s0 => execProgV1 256 p s0
";

struct CompiledCoreCapture {
    capture_json: PathBuf,
    lean_path: String,
    body_ids_by_fn: BTreeMap<String, usize>,
}

fn capture_and_compile_stdlib_core(
    env: &LiveV2Env,
    work_dir: &Path,
    tag: &str,
    source_abs: &Path,
    selected_fns: &[&str],
) -> CompiledCoreCapture {
    let out_dir = work_dir.join(format!("cap_{tag}"));
    let mut cmd = Command::new(&env.lean_session.capture_bin);
    cmd.arg("capture")
        .arg("--crate-root")
        .arg(source_abs)
        .arg("--crate-name")
        .arg("core")
        .arg("--stdlib-crate=core")
        .arg("--target")
        .arg("x86_64-unknown-linux-gnu")
        .arg("--panic")
        .arg("abort")
        .arg("--out-dir")
        .arg(&out_dir)
        .arg("--sysroot")
        .arg(&env.lean_session.rust_sysroot)
        .arg("--source-file")
        .arg(source_abs)
        .env("PATH", &env.lean_session.child_path);
    if !env.lean_session.ld_library_path.is_empty() {
        cmd.env("LD_LIBRARY_PATH", &env.lean_session.ld_library_path);
    }
    for func in selected_fns {
        cmd.arg("--select").arg(func);
    }
    let out = cmd.current_dir(work_dir).output().expect("spawn anneal-rustc-capture");
    assert!(
        out.status.success(),
        "stdlib-core capture {tag} failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let status_json: Value = serde_json::from_slice(&out.stdout).expect("parse capture JSON");
    assert_eq!(status_json["status"], "captured", "{status_json}");

    let capture_json = PathBuf::from(status_json["capture"].as_str().expect("capture JSON path"));
    let captured_lean = PathBuf::from(status_json["lean"].as_str().expect("captured Lean path"));
    let cap_out_dir = captured_lean.parent().expect("captured Lean parent").to_path_buf();

    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    assert_eq!(cap_doc["program"]["mir_profile_version"], 1, "expected Profile v1 core capture");

    let mut body_ids_by_fn = BTreeMap::new();
    for (idx, body) in
        cap_doc["program"]["bodies"].as_array().expect("bodies array").iter().enumerate()
    {
        let ident = body["identity"].as_str().expect("body identity");
        if let Some(short) = ident.rsplit("::").next() {
            body_ids_by_fn.insert(short.to_owned(), idx);
        }
    }
    for func in selected_fns {
        assert!(body_ids_by_fn.contains_key(*func), "missing {func}: {body_ids_by_fn:?}");
    }

    let olean_dir = work_dir.join(format!("olean_{tag}"));
    fs::create_dir_all(&olean_dir).expect("create olean dir");
    let lean_path = env.lean_session.lean_path_with(Some(&olean_dir)).expect("build LEAN_PATH");

    let shard_dir = cap_out_dir.join("Captured");
    if shard_dir.is_dir() {
        let mut shards: Vec<PathBuf> = fs::read_dir(&shard_dir)
            .expect("read Captured shard dir")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("lean"))
            .collect();
        shards.sort();
        for shard in shards {
            let stem = shard.file_stem().expect("shard stem").to_string_lossy();
            let shard_olean = olean_dir.join("Captured").join(format!("{stem}.olean"));
            env.compile_lean_to_olean(work_dir, &cap_out_dir, &lean_path, &shard, &shard_olean);
        }
    }
    env.compile_lean_to_olean(
        work_dir,
        &cap_out_dir,
        &lean_path,
        &captured_lean,
        &olean_dir.join("Captured.olean"),
    );

    let entries_lean = cap_out_dir.join("Entries.lean");
    let mut entries_src = String::from("import Captured\n\n");
    for (name, body_id) in &body_ids_by_fn {
        entries_src.push_str(&format!(
            "def prog_{name} : Trusted.MirAst.Program :=\n\
             \x20 {{ Captured.program with entryDefId := {body_id} }}\n\n"
        ));
    }
    fs::write(&entries_lean, entries_src).expect("write Entries.lean");
    env.compile_lean_to_olean(
        work_dir,
        &cap_out_dir,
        &lean_path,
        &entries_lean,
        &olean_dir.join("Entries.olean"),
    );

    CompiledCoreCapture { capture_json, lean_path, body_ids_by_fn }
}

fn run_mir_eval_query_v1(
    env: &LiveV2Env,
    work_dir: &Path,
    capture_json: &Path,
    body_id: usize,
    query: &LeanQuery,
) -> Option<LegOutcome> {
    let eval_bin = env.mir_eval.as_ref()?;
    let args: Vec<Value> = query
        .args
        .iter()
        .map(|v| match v {
            LeanVal::Scalar(s) => json!({
                "kind": "scalar",
                "value": {
                    "width": width_str(s.width).1,
                    "signed": s.signed,
                    "bits": s.bits.to_string(),
                }
            }),
            other => panic!("unexpected non-scalar arg for Profile v1 query: {other:?}"),
        })
        .collect();
    let query_file = work_dir.join(format!("query_v1_b{body_id}.json"));
    fs::write(
        &query_file,
        serde_json::to_vec_pretty(&json!({ "args": args, "caller_mem": { "allocations": [] } }))
            .expect("serialize v1 mir-eval query"),
    )
    .expect("write v1 mir-eval query JSON");

    let out = Command::new(&eval_bin.path)
        .args(["eval"])
        .arg(capture_json)
        .args(["--body", &body_id.to_string(), "--query"])
        .arg(&query_file)
        .args(["--fuel", &DEFAULT_FUEL.to_string(), "--panic", "abort", "--json"])
        .output()
        .expect("run anneal-mir-eval (Profile v1)");
    let obs = parse_mir_eval_output(
        out.status.code(),
        &String::from_utf8_lossy(&out.stdout),
        &String::from_utf8_lossy(&out.stderr),
    );
    Some(observed_to_leg(&obs))
}

#[test]
fn runtime_checks_and_noop_stmts_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-rt-checks-noop-")
        .tempdir()
        .expect("create runtime-checks differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    // Part 1: `Operand::RuntimeChecks` (`UbChecks` and `OverflowChecks`) via
    // `--stdlib-crate=core` vs. live Miri (`core::intrinsics`) and Lean.
    let core_dir = work_dir.join("rt_checks_core");
    fs::create_dir_all(&core_dir).expect("create core subdir");
    let core_src_path = core_dir.join("rt_checks_core.rs");
    fs::write(&core_src_path, RUNTIME_CHECKS_CORE_SRC).expect("write rt_checks_core.rs");
    let core_fns = ["check_ub", "check_overflow", "combine_checks"];
    let compiled_core = capture_and_compile_stdlib_core(
        &env,
        &core_dir,
        "rt_checks",
        &core_src_path,
        &core_fns,
    );

    let empty_q = LeanQuery { args: vec![], caller_mem: vec![] };
    let empty_q_lit = render_lean_query_literal(&empty_q);
    let mut core_lean = format!("{BATCH_LEAN_PREAMBLE}\n{V1_LEAN_HELPERS}\n");
    for func in core_fns {
        core_lean.push_str(&format!(
            "theorem case_{func} : isScalar .i8 0 (runCaseV1 prog_{func} {empty_q_lit}) = true \
             := by decide +kernel\n"
        ));
    }
    // Direct kernel-checked V1 & V2 sanity checks for `StatementKind.nop` and
    // `TerminatorKind.goto` (the lowering targets of the 5 no-op statements and
    // `FalseEdge`/`FalseUnwind`).
    core_lean.push_str(
        "private def nopGotoProg (ver : Nat) : Program :=\n\
         \x20 { scope := .unit, pointerWidthBits := 64, mirProfileVersion := ver,\n\
         \x20   bodies := [{\n\
         \x20     argumentCount := 0, locals := [.int .i8 false], isUnsafe := false,\n\
         \x20     identity := \"probe::nop_goto\",\n\
         \x20     basicBlocks := [\n\
         \x20       { statements := [.nop, .nop], terminator := .goto 1 },\n\
         \x20       { statements := [.assign ⟨0, []⟩ (.use (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 7)⟩)), .nop],\n\
         \x20         terminator := .return_ }\n\
         \x20     ]\n\
         \x20   }] }\n\
         theorem nop_goto_v1 : isScalar .i8 7 (runCaseV1 (nopGotoProg 1) { args := [] }) = true := by decide +kernel\n\
         theorem nop_goto_v2 : isScalar .i8 7 (runCase (nopGotoProg 2) { args := [] }) = true := by decide +kernel\n",
    );
    env.check_lean_file(
        &core_dir,
        &compiled_core.lean_path,
        "RuntimeChecksMatrix.lean",
        &core_lean,
    );

    let core_miri_path = work_dir.join("rt_checks_miri.rs");
    fs::write(&core_miri_path, RUNTIME_CHECKS_MIRI_SRC).expect("write core Miri source");
    let core_miri_cases: Vec<_> = core_fns
        .iter()
        .map(|func| {
            mk_miri_case(
                func,
                &core_miri_path,
                &format!("miri_{func}"),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: IntKind::U8, bits: 0 }),
            )
        })
        .collect();
    let core_miri_outcomes = env
        .miri_session
        .run_cases(&core_miri_cases)
        .expect("execute live Miri batch for RuntimeChecks");
    for func in core_fns {
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: IntKind::U8,
            bits: 0,
        }));
        let miri_leg = observed_to_leg(&core_miri_outcomes[func]);
        let body_id = compiled_core.body_ids_by_fn[func];
        let mirror_leg =
            run_mir_eval_query_v1(&env, &core_dir, &compiled_core.capture_json, body_id, &empty_q)
                .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {func}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert!(
            matches!(v.disposition, ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag),
            "{func}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }

    // Part 2: Profile v2 match-guard + `const fn` loop differential probes.
    let v2_dir = work_dir.join("v2_cf_cap");
    fs::create_dir_all(&v2_dir).expect("create v2 subdir");
    let v2_src_path = v2_dir.join("v2_cf.rs");
    fs::write(&v2_src_path, V2_CONTROL_FLOW_SRC).expect("write v2_cf.rs");
    let compiled_v2 =
        env.capture_and_compile_v2(&v2_dir, "v2_cf", &v2_src_path, &["match_guard_and_loop"]);

    struct V2Probe {
        id: &'static str,
        x: u128,
        n: u128,
        expected: u128,
    }
    let v2_probes = [
        V2Probe { id: "guard_true_loop_4", x: 15, n: 4, expected: 11 },
        V2Probe { id: "guard_false_loop_5", x: 7, n: 5, expected: 18 },
    ];
    let mut v2_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for p in &v2_probes {
        let q = LeanQuery {
            args: vec![scalar_val(LeanIntWidth::I8, p.x), scalar_val(LeanIntWidth::I32, p.n)],
            caller_mem: vec![],
        };
        let q_lit = render_lean_query_literal(&q);
        v2_lean.push_str(&format!(
            "theorem case_{} : isScalar .i32 {} (runCase prog_match_guard_and_loop {q_lit}) = \
             true := by decide +kernel\n",
            p.id, p.expected
        ));
    }
    env.check_lean_file(&v2_dir, &compiled_v2.lean_path, "V2ControlFlowMatrix.lean", &v2_lean);

    let mut v2_miri_src = String::from(V2_CONTROL_FLOW_SRC);
    for p in &v2_probes {
        v2_miri_src.push_str(&format!(
            "\npub fn miri_{}() -> u32 {{ match_guard_and_loop(core::hint::black_box({}_u8), \
             core::hint::black_box({}_u32)) }}\n",
            p.id, p.x, p.n
        ));
    }
    let v2_miri_path = work_dir.join("v2_cf_miri.rs");
    fs::write(&v2_miri_path, v2_miri_src).expect("write v2 Miri source");
    let v2_miri_cases: Vec<_> = v2_probes
        .iter()
        .map(|p| {
            mk_miri_case(
                p.id,
                &v2_miri_path,
                &format!("miri_{}", p.id),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: IntKind::U32, bits: p.expected }),
            )
        })
        .collect();
    let v2_miri_outcomes = env
        .miri_session
        .run_cases(&v2_miri_cases)
        .expect("execute live Miri batch for V2 control flow");

    for p in &v2_probes {
        let q = LeanQuery {
            args: vec![scalar_val(LeanIntWidth::I8, p.x), scalar_val(LeanIntWidth::I32, p.n)],
            caller_mem: vec![],
        };
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: IntKind::U32,
            bits: p.expected,
        }));
        let miri_leg = observed_to_leg(&v2_miri_outcomes[p.id]);
        let body_id = compiled_v2.body_ids_by_fn["match_guard_and_loop"];
        let mirror_leg = env
            .run_mir_eval_query(&v2_dir, &compiled_v2.capture_json, body_id, &q)
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}",
            p.id
        );
        assert!(
            matches!(v.disposition, ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag),
            "{}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
            p.id
        );
    }
}
