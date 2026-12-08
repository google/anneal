// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Profile v2 differential oracle probes covering:
//! 1. Provenance-tagged scalar (`u8`/`u32`/`u64`/`usize`) and safe-slice
//!    (`&[u8]`/`&str`) loads from memory holding `AllocByte.init b (some aid)`
//!    bytes across live Miri, Lean `Trusted.MirSemantics` (`decide +kernel`),
//!    and opt-in `anneal-mir-eval --profile-v2`.
//! 2. Byte-granularity pointer round-trip vs. partial-pointer-splice and
//!    `copy_nonoverlapping` litmus probes verifying fail-closed UB/refusal
//!    handling without synthesizing valid provenance pointers.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::Mutex,
    thread,
};

use anneal_differential_tests::{
    PreparedSuiteToolchain,
    corpus::LitmusCase,
    default_manifest_path, find_anneal_root,
    lean_runner::LeanSession,
    lean_v2_kernel::{
        ExpectedKernelOutcome, HardFailReason, LeanAllocByte, LeanAllocation, LeanIntWidth,
        LeanMutability, LeanPtrVal, LeanQuery, LeanScalarVal, LeanVal, LegOutcome,
        ThreeWayDisposition, classify_three_way, render_v2_kernel_wrapper,
    },
    mir_eval_runner::{
        PreparedMirEval, build_mir_eval_from_manifest, parse_mir_eval_output,
        stage_mir_eval_bin_no_links,
    },
    miri_runner::MiriSession,
    prepare_lean_session, prepare_miri_and_lean_sessions, resolve_cache_root,
    resolve_toolchain_for_suite,
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};
use serde_json::{Value, json};
use tempfile::TempDir;

// Bounded single-threaded Lean flags enforcing synchronous elaboration
// (`-DElab.async=false`) and full kernel type-checking
// (`-Ddebug.skipKernelTC=false`).
const LEAN_COMPILE_FLAGS: &[&str] = &[
    "-j1",
    "-M2048",
    "-t0",
    "-DwarningAsError=false",
    "-DElab.async=false",
    "-Ddebug.skipKernelTC=false",
    "-DmaxRecDepth=8192",
];
pub(super) const DEFAULT_FUEL: usize = 256;

// Serialize in-process cold `LeanSession::prepare` calls under `cargo test` so
// concurrent tests share the populated `.olean` cache without double-building.
static LEAN_PREP_LOCK: Mutex<()> = Mutex::new(());

pub(super) const BATCH_LEAN_PREAMBLE: &str = "\
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execProgV2 :
    Nat → Program → State → Option (StepResult State TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepV2 p s with
    | .step s' => execProgV2 n p s'
    | other => some other

private noncomputable def runCase (p : Program) (q : Query) :
    Option (StepResult State TerminalOut) :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => some (.fault .unsupported)
  | some body =>
    if !BodyStaticAdmittedV2 p body then some (.fault .unsupported)
    else match initStateV2 p q with
    | .error k => some (.fault k)
    | .ok s0 => execProgV2 256 p s0

private noncomputable def isScalar (w : IntWidth) (bits : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isUb : Option (StepResult State TerminalOut) → Bool
  | some (.fault .undefined) => true
  | _ => false
";

fn resolve_base_toolchain() -> (PathBuf, PathBuf, Option<TempDir>, PreparedSuiteToolchain) {
    let manifest = default_manifest_path().expect("resolve default differential manifest");
    let anneal_root = find_anneal_root(&manifest).expect("resolve anneal root");
    let (cap_dir, capture_bin) = super::isolated_capture_bin();
    let prepared_tools = resolve_toolchain_for_suite(Some(&capture_bin), |k| env::var_os(k))
        .expect("resolve differential suite toolchain");
    // `resolve_toolchain_for_suite` already stages its own immutable copy of
    // `anneal-rustc-capture`; drop the intermediate isolated copy immediately
    // to keep `/tmp` tmpfs pressure low under concurrent `nextest` runs.
    drop(cap_dir);
    let (cache_root, cache_guard) =
        resolve_cache_root(&anneal_root, None).expect("resolve differential cache root");
    (anneal_root, cache_root, cache_guard, prepared_tools)
}

fn resolve_miri_sysroot(default_sysroot: &Path) -> PathBuf {
    env::var_os("ANNEAL_MIRI_TOOLCHAIN_SYSROOT")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| default_sysroot.to_path_buf())
}

fn prepare_lean_serialized(
    anneal_root: &Path,
    prepared_tools: &PreparedSuiteToolchain,
    cache_root: &Path,
) -> LeanSession {
    let _guard = LEAN_PREP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    prepare_lean_session(anneal_root, prepared_tools, cache_root).expect("prepare Lean session")
}

fn prepare_miri_and_lean_serialized(
    anneal_root: &Path,
    prepared_tools: &PreparedSuiteToolchain,
    miri_sysroot: &Path,
    cache_root: &Path,
) -> (MiriSession, LeanSession) {
    let _guard = LEAN_PREP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    prepare_miri_and_lean_sessions(anneal_root, prepared_tools, miri_sysroot, cache_root)
        .expect("prepare Miri and Lean sessions")
}

/// Resolve the optional third-leg `anneal-mir-eval` binary strictly on explicit
/// opt-in (`ANNEAL_MIR_EVAL_BIN` or `ANNEAL_MIR_EVAL_MANIFEST`) so offline
/// workspace tests never attempt to build excluded `tools/anneal-mir-eval/`.
fn resolve_opt_in_mir_eval() -> Option<PreparedMirEval> {
    if let Some(explicit_bin) = env::var_os("ANNEAL_MIR_EVAL_BIN").filter(|v| !v.is_empty()) {
        return Some(
            stage_mir_eval_bin_no_links(Path::new(&explicit_bin))
                .expect("stage explicit ANNEAL_MIR_EVAL_BIN"),
        );
    }
    if let Some(explicit_manifest) =
        env::var_os("ANNEAL_MIR_EVAL_MANIFEST").filter(|v| !v.is_empty())
    {
        return Some(
            build_mir_eval_from_manifest(Path::new(&explicit_manifest))
                .expect("build explicit ANNEAL_MIR_EVAL_MANIFEST"),
        );
    }
    None
}

fn lean_command_for(lean_bin: &Path, lean_path: &str) -> Command {
    let mut cmd = Command::new(lean_bin);
    cmd.args(LEAN_COMPILE_FLAGS).env("LEAN_PATH", lean_path);
    // Construct a sanitized `LD_LIBRARY_PATH` containing `<prefix>/lib/lean`
    // ahead of `<prefix>/lib` without leaking ambient rustc library dirs.
    let lib_dirs: Vec<PathBuf> = lean_bin
        .parent()
        .and_then(Path::parent)
        .map(|prefix| {
            [prefix.join("lib/lean"), prefix.join("lib")]
                .into_iter()
                .filter(|p| p.is_dir())
                .collect()
        })
        .unwrap_or_default();
    if lib_dirs.is_empty() {
        cmd.env_remove("LD_LIBRARY_PATH");
    } else if let Ok(joined) = env::join_paths(&lib_dirs) {
        cmd.env("LD_LIBRARY_PATH", joined);
    }
    cmd
}

pub(super) fn check_lean_file_with(
    lean_bin: &Path,
    work_dir: &Path,
    lean_path: &str,
    name: &str,
    src: &str,
) {
    let file = work_dir.join(name);
    fs::write(&file, src).expect("write Lean check file");
    let res = lean_command_for(lean_bin, lean_path)
        .arg(&file)
        .current_dir(work_dir)
        .output()
        .expect("run Lean kernel check");
    assert!(
        res.status.success(),
        "Lean kernel check {} failed:\nstdout:\n{}\nstderr:\n{}",
        file.display(),
        String::from_utf8_lossy(&res.stdout),
        String::from_utf8_lossy(&res.stderr),
    );
}

#[allow(clippy::too_many_arguments)]
fn run_capture_with(
    capture_bin: &Path,
    rust_sysroot: &Path,
    ld_library_path: &str,
    child_path: &std::ffi::OsStr,
    work_dir: &Path,
    crate_name: &str,
    source_abs: &Path,
    selected_fns: &[&str],
) -> Output {
    let out_dir = work_dir.join(format!("cap_{crate_name}"));
    let mut cmd = Command::new(capture_bin);
    cmd.arg("capture")
        .arg("--crate-root")
        .arg(source_abs)
        .arg("--crate-name")
        .arg(crate_name)
        .arg("--target")
        .arg("x86_64-unknown-linux-gnu")
        .arg("--panic")
        .arg("abort")
        .arg("--out-dir")
        .arg(&out_dir)
        .arg("--sysroot")
        .arg(rust_sysroot)
        .arg("--source-file")
        .arg(source_abs)
        .env("PATH", child_path);
    if !ld_library_path.is_empty() {
        cmd.env("LD_LIBRARY_PATH", ld_library_path);
    }
    for func in selected_fns {
        cmd.arg("--select").arg(func);
    }
    cmd.current_dir(work_dir).output().expect("spawn anneal-rustc-capture")
}

pub(super) struct LiveV2Env {
    _cache_guard: Option<TempDir>,
    pub(super) lean_session: LeanSession,
    pub(super) miri_session: MiriSession,
    pub(super) mir_eval: Option<PreparedMirEval>,
}

pub(super) struct CompiledV2Capture {
    pub(super) capture_json: PathBuf,
    pub(super) lean_path: String,
    pub(super) body_ids_by_fn: BTreeMap<String, usize>,
}

impl LiveV2Env {
    pub(super) fn prepare() -> Self {
        let (anneal_root, cache_root, cache_guard, prepared_tools) = resolve_base_toolchain();
        let miri_sysroot = resolve_miri_sysroot(&prepared_tools.tools.sysroot);

        // Prepare Miri and Lean (sharing one staged Rust sysroot and the
        // pre-staged capture binary) concurrently with opt-in
        // `anneal-mir-eval`.
        let ((miri_session, lean_session), mir_eval) = thread::scope(|scope| {
            let ml = scope.spawn(|| {
                prepare_miri_and_lean_serialized(
                    &anneal_root,
                    &prepared_tools,
                    &miri_sysroot,
                    &cache_root,
                )
            });
            let e = scope.spawn(resolve_opt_in_mir_eval);
            (
                ml.join().expect("Miri/Lean prepare thread panicked"),
                e.join().expect("mir-eval prepare thread panicked"),
            )
        });
        drop(prepared_tools);

        Self { _cache_guard: cache_guard, lean_session, miri_session, mir_eval }
    }

    pub(super) fn compile_lean_to_olean(
        &self,
        work_dir: &Path,
        root_dir: &Path,
        lean_path: &str,
        lean_src: &Path,
        olean_out: &Path,
    ) {
        if let Some(parent) = olean_out.parent() {
            fs::create_dir_all(parent).expect("create olean parent dir");
        }
        let res = lean_command_for(&self.lean_session.lean_bin, lean_path)
            .arg("-R")
            .arg(root_dir)
            .arg("-o")
            .arg(olean_out)
            .arg(lean_src)
            .current_dir(work_dir)
            .output()
            .expect("compile Lean module");
        assert!(
            res.status.success(),
            "compiling {} failed:\nstdout:\n{}\nstderr:\n{}",
            lean_src.display(),
            String::from_utf8_lossy(&res.stdout),
            String::from_utf8_lossy(&res.stderr),
        );
    }

    pub(super) fn run_capture(
        &self,
        work_dir: &Path,
        crate_name: &str,
        source_abs: &Path,
        selected_fns: &[&str],
    ) -> Output {
        run_capture_with(
            &self.lean_session.capture_bin,
            &self.lean_session.rust_sysroot,
            &self.lean_session.ld_library_path,
            &self.lean_session.child_path,
            work_dir,
            crate_name,
            source_abs,
            selected_fns,
        )
    }

    pub(super) fn capture_and_compile_v2(
        &self,
        work_dir: &Path,
        crate_name: &str,
        source_abs: &Path,
        selected_fns: &[&str],
    ) -> CompiledV2Capture {
        let out = self.run_capture(work_dir, crate_name, source_abs, selected_fns);
        assert!(
            out.status.success(),
            "capture {crate_name} failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        let status_json: Value =
            serde_json::from_slice(&out.stdout).expect("parse capture stdout JSON");
        assert_eq!(status_json["status"], "captured", "{status_json}");

        let capture_json =
            PathBuf::from(status_json["capture"].as_str().expect("capture JSON path"));
        let captured_lean =
            PathBuf::from(status_json["lean"].as_str().expect("captured Lean path"));
        let out_dir = captured_lean.parent().expect("captured Lean parent").to_path_buf();

        let cap_doc: Value =
            serde_json::from_slice(&fs::read(&capture_json).expect("read capture.json"))
                .expect("parse capture.json");
        assert_eq!(cap_doc["program"]["mir_profile_version"], 2, "expected Profile v2 capture");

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
            assert!(
                body_ids_by_fn.contains_key(*func),
                "captured bodies missing {func}: {body_ids_by_fn:?}"
            );
        }

        let olean_dir = work_dir.join(format!("olean_{crate_name}"));
        fs::create_dir_all(&olean_dir).expect("create olean dir");
        let lean_path =
            self.lean_session.lean_path_with(Some(&olean_dir)).expect("build LEAN_PATH");

        let shard_dir = out_dir.join("Captured");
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
                self.compile_lean_to_olean(work_dir, &out_dir, &lean_path, &shard, &shard_olean);
            }
        }

        self.compile_lean_to_olean(
            work_dir,
            &out_dir,
            &lean_path,
            &captured_lean,
            &olean_dir.join("Captured.olean"),
        );

        let entries_lean = out_dir.join("Entries.lean");
        let mut entries_src = String::from("import Captured\n\n");
        for (name, body_id) in &body_ids_by_fn {
            if !selected_fns.contains(&name.as_str()) {
                continue;
            }
            entries_src.push_str(&format!(
                "def prog_{name} : Trusted.MirAst.Program :=\n\
                 \x20 {{ Captured.program with entryDefId := {body_id} }}\n\n"
            ));
        }
        fs::write(&entries_lean, entries_src).expect("write Entries.lean");
        self.compile_lean_to_olean(
            work_dir,
            &out_dir,
            &lean_path,
            &entries_lean,
            &olean_dir.join("Entries.olean"),
        );

        CompiledV2Capture { capture_json, lean_path, body_ids_by_fn }
    }

    pub(super) fn check_lean_file(&self, work_dir: &Path, lean_path: &str, name: &str, src: &str) {
        check_lean_file_with(&self.lean_session.lean_bin, work_dir, lean_path, name, src);
    }

    pub(super) fn run_mir_eval_query(
        &self,
        work_dir: &Path,
        capture_json: &Path,
        body_id: usize,
        query: &LeanQuery,
    ) -> Option<LegOutcome> {
        let eval_bin = self.mir_eval.as_ref()?;
        let query_file = work_dir.join(format!("query_b{body_id}.json"));
        fs::write(
            &query_file,
            serde_json::to_vec_pretty(&lean_query_to_mir_eval_json(query))
                .expect("serialize mir-eval query"),
        )
        .expect("write mir-eval query JSON");

        let out = Command::new(&eval_bin.path)
            .args(["eval"])
            .arg(capture_json)
            .args(["--body", &body_id.to_string(), "--query"])
            .arg(&query_file)
            .args([
                "--fuel",
                &DEFAULT_FUEL.to_string(),
                "--profile-v2",
                "--panic",
                "abort",
                "--json",
            ])
            .output()
            .expect("run anneal-mir-eval");
        let obs = parse_mir_eval_output(
            out.status.code(),
            &String::from_utf8_lossy(&out.stdout),
            &String::from_utf8_lossy(&out.stderr),
        );
        Some(observed_to_leg(&obs))
    }
}

pub(super) fn width_str(w: LeanIntWidth) -> (&'static str, &'static str) {
    match w {
        LeanIntWidth::I8 => (".i8", "i8"),
        LeanIntWidth::I16 => (".i16", "i16"),
        LeanIntWidth::I32 => (".i32", "i32"),
        LeanIntWidth::I64 => (".i64", "i64"),
        LeanIntWidth::I128 => (".i128", "i128"),
        LeanIntWidth::Isize => (".isize", "isize"),
    }
}

fn lean_query_to_mir_eval_json(q: &LeanQuery) -> Value {
    let ptr_json = |p: LeanPtrVal| {
        json!({
            "alloc_id": p.alloc_id,
            "offset_bytes": p.offset_bytes,
            "width": width_str(p.width).1,
        })
    };
    let args: Vec<Value> = q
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
            LeanVal::Ptr(p) => json!({ "kind": "ptr", "value": ptr_json(*p) }),
            LeanVal::SlicePtr { ptr, len } => {
                json!({ "kind": "slice_ptr", "value": { "ptr": ptr_json(*ptr), "len": len } })
            }
            other => panic!("unsupported LeanVal for mir-eval JSON: {other:?}"),
        })
        .collect();
    let allocs: Vec<Value> = q
        .caller_mem
        .iter()
        .map(|a| {
            let bytes: Vec<Value> = a
                .bytes
                .iter()
                .map(|b| match b {
                    LeanAllocByte::Uninit => json!({ "kind": "uninit" }),
                    LeanAllocByte::Init { byte, prov } => {
                        json!({ "kind": "init", "byte": byte, "prov": prov })
                    }
                })
                .collect();
            json!({
                "alloc_id": a.alloc_id,
                "align_log2": a.align_log2,
                "mutability": if a.mutability == LeanMutability::Mut { "mut" } else { "shared" },
                "bytes": bytes,
                "live": a.live,
            })
        })
        .collect();
    json!({ "args": args, "caller_mem": { "allocations": allocs } })
}

pub(super) fn canonical_mir_value(v: &MirValue) -> String {
    match v {
        MirValue::Int { int_kind, bits } => format!("{int_kind:?}:{bits}"),
        MirValue::Bool { value } => format!("bool:{value}"),
        MirValue::Char { scalar } => format!("char:{scalar}"),
        MirValue::Unit => "unit".to_owned(),
        other => format!("{other:?}"),
    }
}

pub(super) fn observed_to_leg(obs: &ObservedOutcome) -> LegOutcome {
    match obs {
        ObservedOutcome::Returned { value } => LegOutcome::Ok(canonical_mir_value(value)),
        ObservedOutcome::UndefinedBehavior { detail } => LegOutcome::Ub(detail.clone()),
        ObservedOutcome::Unsupported { detail } => LegOutcome::Unsupported(detail.clone()),
        ObservedOutcome::OutOfFuel { detail } => LegOutcome::BudgetExhausted(detail.clone()),
        other => LegOutcome::ToolError(format!("{other:?}")),
    }
}

pub(super) fn le_bytes_with_prov(bytes: &[u8], prov: Option<u64>) -> Vec<LeanAllocByte> {
    bytes.iter().map(|&byte| LeanAllocByte::Init { byte, prov }).collect()
}

pub(super) fn scalar_val(width: LeanIntWidth, bits: u128) -> LeanVal {
    LeanVal::Scalar(LeanScalarVal { width, signed: false, bits })
}

pub(super) fn ptr_arg(alloc_id: Option<u64>, offset_bytes: u64) -> LeanVal {
    LeanVal::Ptr(LeanPtrVal { alloc_id, offset_bytes, width: LeanIntWidth::Isize })
}

fn slice_arg(alloc_id: Option<u64>, offset_bytes: u64, len: u64) -> LeanVal {
    LeanVal::SlicePtr {
        ptr: LeanPtrVal { alloc_id, offset_bytes, width: LeanIntWidth::Isize },
        len,
    }
}

pub(super) fn u32_alloc(alloc_id: u64, val: u32) -> LeanAllocation {
    LeanAllocation {
        alloc_id,
        align_log2: 2,
        mutability: LeanMutability::Shared,
        bytes: le_bytes_with_prov(&val.to_le_bytes(), None),
        live: true,
    }
}

pub(super) fn render_lean_query_literal(q: &LeanQuery) -> String {
    let render_ptr = |p: LeanPtrVal| -> String {
        let aid = p.alloc_id.map_or_else(|| "none".to_owned(), |id| format!("(some {id})"));
        format!(
            "({{ allocId := {aid}, offsetBytes := UInt64.ofNat {}, width := {} }} : PtrVal)",
            p.offset_bytes,
            width_str(p.width).0,
        )
    };
    let args = q
        .args
        .iter()
        .map(|v| match v {
            LeanVal::Bool(b) => format!("(Val.bool {b})"),
            LeanVal::Scalar(s) => format!(
                "(Val.scalar ({{ width := {}, signed := {}, bits := BitVec.ofNat 128 {} }} : ScalarVal))",
                width_str(s.width).0,
                s.signed,
                s.bits
            ),
            LeanVal::Ptr(p) => format!("(Val.ptr {})", render_ptr(*p)),
            LeanVal::SlicePtr { ptr, len } => {
                format!("(Val.slicePtr {} (UInt64.ofNat {len}))", render_ptr(*ptr))
            }
            other => panic!("unexpected LeanVal in batch renderer: {other:?}"),
        })
        .collect::<Vec<_>>()
        .join(", ");
    let allocs = q
        .caller_mem
        .iter()
        .map(|a| {
            let bytes = a
                .bytes
                .iter()
                .map(|b| match b {
                    LeanAllocByte::Uninit => "AllocByte.uninit".to_owned(),
                    LeanAllocByte::Init { byte, prov } => {
                        let p = prov.map_or_else(|| "none".to_owned(), |id| format!("(some {id})"));
                        format!("(AllocByte.init (UInt8.ofNat {byte}) {p})")
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            let muts = if a.mutability == LeanMutability::Mut { ".mut" } else { ".shared" };
            format!(
                "({{ allocId := {}, alignLog2 := {}, mutability := {muts}, bytes := [{bytes}], live := {} }} : Allocation)",
                a.alloc_id, a.align_log2, a.live
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("({{ args := [{args}], callerMem := ⟨[{allocs}]⟩ }} : Query)")
}

pub(super) fn mk_miri_case(
    id: &str,
    src_abs: &Path,
    func: &str,
    expected: Expectation,
    ret: Option<MirValue>,
) -> LitmusCase {
    LitmusCase {
        id: id.to_owned(),
        source_rel: PathBuf::from(src_abs.file_name().expect("fixture file name")),
        source_abs: src_abs.to_path_buf(),
        function: func.to_owned(),
        category: "prov_v2".to_owned(),
        expected,
        miri_ub_contains: None,
        expected_miri: None,
        args: vec![],
        expected_return: ret,
        fuel: DEFAULT_FUEL,
    }
}

#[test]
fn three_way_classifier_rejects_unsound_splice_accept_and_validates_wrapper() {
    let miri_ub = LegOutcome::Ub("pointer without provenance".to_owned());
    let fake_ok = LegOutcome::Ok("U32:305419896".to_owned());
    let unsup = LegOutcome::Unsupported("unmodeled".to_owned());

    let lean_unsound = classify_three_way(&miri_ub, &fake_ok, &unsup, false, false);
    assert_eq!(
        lean_unsound.disposition,
        ThreeWayDisposition::HardFail(HardFailReason::UnsoundAcceptLean)
    );
    assert!(lean_unsound.blocks_merge);

    let mirror_unsound = classify_three_way(&miri_ub, &miri_ub, &fake_ok, true, false);
    assert_eq!(
        mirror_unsound.disposition,
        ThreeWayDisposition::HardFail(HardFailReason::UnsoundAcceptMirror)
    );
    assert!(mirror_unsound.blocks_merge);

    let q = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![LeanAllocation {
            alloc_id: 2,
            align_log2: 3,
            mutability: LeanMutability::Shared,
            bytes: le_bytes_with_prov(&0x1122_3344_5566_7788u64.to_le_bytes(), Some(3)),
            live: true,
        }],
    };
    let rendered = render_v2_kernel_wrapper(
        "Entries",
        "prog_read_u64_ref",
        &q,
        DEFAULT_FUEL,
        &ExpectedKernelOutcome::ReturnedVal(scalar_val(LeanIntWidth::I64, 0x1122_3344_5566_7788)),
    )
    .expect("render provenance-tagged wrapper");
    assert!(rendered.contains("AllocByte.init (UInt8.ofNat 136) (some 3)"), "{rendered}");
    assert!(rendered.contains("decide +kernel"), "{rendered}");
}

#[test]
fn provenance_tagged_scalar_and_slice_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-prov-scalar-")
        .tempdir()
        .expect("create live scalar probe tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let p1_dir = work_dir.join("phase1_scalar");
    let str_ops_dir = p1_dir.join("str_ops");
    for d in [&p1_dir, &str_ops_dir] {
        fs::create_dir_all(d).expect("create phase tempdir");
    }

    // --- Phase 1: Provenance-tagged scalar & safe-slice captures ---
    // Capture the three-way subset (`Miri` + Lean `decide +kernel` + opt-in
    // `anneal-mir-eval`) separately from `str::as_bytes` / `mem::size_of_val`
    // ops whose `CoreCallOp` variants `anneal-mir-eval` does not yet parse.
    let v2_src_path = p1_dir.join("prov_scalar_v2.rs");
    fs::write(
        &v2_src_path,
        r#"
pub fn read_u8_ref(x: &u8) -> u8 { *x }
pub fn read_u32_ref(x: &u32) -> u32 { *x }
pub fn read_u64_ref(x: &u64) -> u64 { *x }
pub fn read_usize_ref(x: &usize) -> usize { *x }

pub unsafe fn read_u8_raw(p: *const u8) -> u8 { unsafe { *p } }
pub unsafe fn read_u32_raw(p: *const u32) -> u32 { unsafe { *p } }
pub unsafe fn read_u64_raw(p: *const u64) -> u64 { unsafe { *p } }
pub unsafe fn read_usize_raw(p: *const usize) -> usize { unsafe { *p } }

pub fn read_slice_u8_le_u64(s: &[u8]) -> u64 {
    (s[0] as u64)
        | ((s[1] as u64) << 8)
        | ((s[2] as u64) << 16)
        | ((s[3] as u64) << 24)
        | ((s[4] as u64) << 32)
        | ((s[5] as u64) << 40)
        | ((s[6] as u64) << 48)
        | ((s[7] as u64) << 56)
}

pub unsafe fn read_raw_u64_via_u8_cast(p: *const u64) -> u64 {
    let b = p as *const u8;
    unsafe {
        (*b as u64)
            | ((*b.add(1) as u64) << 8)
            | ((*b.add(2) as u64) << 16)
            | ((*b.add(3) as u64) << 24)
            | ((*b.add(4) as u64) << 32)
            | ((*b.add(5) as u64) << 40)
            | ((*b.add(6) as u64) << 48)
            | ((*b.add(7) as u64) << 56)
    }
}

pub unsafe fn overwrite_byte0_and_read_u64(p: *mut u64, b0: u8) -> u64 {
    let b = p as *mut u8;
    unsafe {
        *b = b0;
        *p
    }
}

pub fn validate_str_ref(s: &str) -> u32 {
    let _ = s;
    7
}
"#,
    )
    .expect("write prov_scalar_v2.rs");

    let scalar_fns = [
        "read_u8_ref",
        "read_u32_ref",
        "read_u64_ref",
        "read_usize_ref",
        "read_u8_raw",
        "read_u32_raw",
        "read_u64_raw",
        "read_usize_raw",
        "read_slice_u8_le_u64",
        "read_raw_u64_via_u8_cast",
        "overwrite_byte0_and_read_u64",
        "validate_str_ref",
    ];
    let compiled_scalar =
        env.capture_and_compile_v2(&p1_dir, "prov_scalar_v2", &v2_src_path, &scalar_fns);

    let str_ops_src = str_ops_dir.join("prov_str_ops_v2.rs");
    fs::write(
        &str_ops_src,
        r#"
pub fn read_str_size_of_val(s: &str) -> usize { core::mem::size_of_val(s) }

pub fn read_str_len_and_first_byte(s: &str) -> u32 {
    let bytes = s.as_bytes();
    ((bytes.len() as u32) << 8) | (bytes[0] as u32)
}

pub fn read_str_last_byte(s: &str) -> u8 {
    s.as_bytes()[7]
}
"#,
    )
    .expect("write prov_str_ops_v2.rs");
    let compiled_str_ops = env.capture_and_compile_v2(
        &str_ops_dir,
        "prov_str_ops_v2",
        &str_ops_src,
        &["read_str_size_of_val", "read_str_len_and_first_byte", "read_str_last_byte"],
    );

    const UNIFORM_VAL: u64 = 0x1122_3344_5566_7788;
    const MIXED_VAL: u64 = 0xAABB_CCDD_1122_3344;
    const PARTIAL_VAL: u64 = 0x0102_0304_0506_0708;
    const ASCII_STR_VAL: u64 = u64::from_le_bytes(*b"ABCDEFGH");

    let mk_alloc = |mutability, bytes| LeanAllocation {
        alloc_id: 2,
        align_log2: 3,
        mutability,
        bytes,
        live: true,
    };
    let uniform_bytes = le_bytes_with_prov(&UNIFORM_VAL.to_le_bytes(), Some(3));
    let mut mixed_bytes = le_bytes_with_prov(&(MIXED_VAL as u32).to_le_bytes(), Some(3));
    mixed_bytes.extend(le_bytes_with_prov(&((MIXED_VAL >> 32) as u32).to_le_bytes(), Some(4)));
    let mut partial_bytes = le_bytes_with_prov(&(PARTIAL_VAL as u32).to_le_bytes(), Some(3));
    partial_bytes.extend(le_bytes_with_prov(&((PARTIAL_VAL >> 32) as u32).to_le_bytes(), None));
    let str_bytes = le_bytes_with_prov(&ASCII_STR_VAL.to_le_bytes(), Some(3));
    let mut uninit_tail_bytes = uniform_bytes.clone();
    uninit_tail_bytes[7] = LeanAllocByte::Uninit;
    let mut uninit_str_bytes = str_bytes.clone();
    uninit_str_bytes[7] = LeanAllocByte::Uninit;

    let t3 = u32_alloc(3, 0xCAFE_BABE);
    let t4 = u32_alloc(4, 0xDEAD_BEEF);

    let q_uniform_ref = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![mk_alloc(LeanMutability::Shared, uniform_bytes.clone()), t3.clone()],
    };
    let q_uniform_slice = LeanQuery {
        args: vec![slice_arg(Some(2), 0, 8)],
        caller_mem: vec![mk_alloc(LeanMutability::Shared, uniform_bytes.clone()), t3.clone()],
    };
    let q_overwrite_b0 = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), scalar_val(LeanIntWidth::I8, 0xAA)],
        caller_mem: vec![mk_alloc(LeanMutability::Mut, uniform_bytes), t3.clone()],
    };
    let q_mixed_ref = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![
            mk_alloc(LeanMutability::Shared, mixed_bytes.clone()),
            t3.clone(),
            t4.clone(),
        ],
    };
    let q_mixed_slice = LeanQuery {
        args: vec![slice_arg(Some(2), 0, 8)],
        caller_mem: vec![mk_alloc(LeanMutability::Shared, mixed_bytes), t3.clone(), t4],
    };
    let q_partial_ref = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![mk_alloc(LeanMutability::Shared, partial_bytes.clone()), t3.clone()],
    };
    let q_partial_slice = LeanQuery {
        args: vec![slice_arg(Some(2), 0, 8)],
        caller_mem: vec![mk_alloc(LeanMutability::Shared, partial_bytes), t3.clone()],
    };
    let q_str = LeanQuery {
        args: vec![slice_arg(Some(2), 0, 8)],
        caller_mem: vec![mk_alloc(LeanMutability::Shared, str_bytes), t3.clone()],
    };
    let q_uninit_ref = LeanQuery {
        args: vec![ptr_arg(Some(2), 0)],
        caller_mem: vec![mk_alloc(LeanMutability::Shared, uninit_tail_bytes.clone()), t3.clone()],
    };
    let q_uninit_slice = LeanQuery {
        args: vec![slice_arg(Some(2), 0, 8)],
        caller_mem: vec![mk_alloc(LeanMutability::Shared, uninit_tail_bytes), t3.clone()],
    };
    let q_uninit_str = LeanQuery {
        args: vec![slice_arg(Some(2), 0, 8)],
        caller_mem: vec![mk_alloc(LeanMutability::Shared, uninit_str_bytes), t3],
    };

    // Exercise `render_v2_kernel_wrapper` live with a concrete
    // `ExpectedKernelOutcome::ReturnedVal` theorem.
    let wrap_src = render_v2_kernel_wrapper(
        "Entries",
        "prog_read_u64_ref",
        &q_uniform_ref,
        DEFAULT_FUEL,
        &ExpectedKernelOutcome::ReturnedVal(scalar_val(LeanIntWidth::I64, u128::from(UNIFORM_VAL))),
    )
    .expect("render Profile v2 kernel wrapper");
    env.check_lean_file(&p1_dir, &compiled_scalar.lean_path, "WrapReadU64Ref.lean", &wrap_src);

    enum Exp {
        Scalar(LeanIntWidth, IntKind, u128),
        Ub,
    }
    struct ScalarProbe<'a> {
        id: &'a str,
        func: &'a str,
        query: &'a LeanQuery,
        lean_exp: Exp,
        // True when Lean's `.undefined` is the documented conservative eager
        // reference-pointee validation (`Boundary.lean`) while Miri returns Ok.
        intentional_conservative_ub: bool,
    }
    let scalar_probes: Vec<ScalarProbe<'_>> = vec![
        ScalarProbe {
            id: "uniform_u8_ref",
            func: "read_u8_ref",
            query: &q_uniform_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::I8, IntKind::U8, 0x88),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uniform_u32_ref",
            func: "read_u32_ref",
            query: &q_uniform_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::I32, IntKind::U32, 0x5566_7788),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uniform_u64_ref",
            func: "read_u64_ref",
            query: &q_uniform_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::I64, IntKind::U64, u128::from(UNIFORM_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uniform_usize_ref",
            func: "read_usize_ref",
            query: &q_uniform_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::Isize, IntKind::Usize, u128::from(UNIFORM_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uniform_u8_raw",
            func: "read_u8_raw",
            query: &q_uniform_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::I8, IntKind::U8, 0x88),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uniform_u32_raw",
            func: "read_u32_raw",
            query: &q_uniform_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::I32, IntKind::U32, 0x5566_7788),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uniform_u64_raw",
            func: "read_u64_raw",
            query: &q_uniform_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::I64, IntKind::U64, u128::from(UNIFORM_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uniform_usize_raw",
            func: "read_usize_raw",
            query: &q_uniform_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::Isize, IntKind::Usize, u128::from(UNIFORM_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uniform_slice_u8_le_u64",
            func: "read_slice_u8_le_u64",
            query: &q_uniform_slice,
            lean_exp: Exp::Scalar(LeanIntWidth::I64, IntKind::U64, u128::from(UNIFORM_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uniform_raw_u64_via_u8_cast",
            func: "read_raw_u64_via_u8_cast",
            query: &q_uniform_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::I64, IntKind::U64, u128::from(UNIFORM_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "overwrite_byte0_u64",
            func: "overwrite_byte0_and_read_u64",
            query: &q_overwrite_b0,
            lean_exp: Exp::Scalar(
                LeanIntWidth::I64,
                IntKind::U64,
                u128::from((UNIFORM_VAL & !0xFF) | 0xAA),
            ),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "mixed_u64_ref",
            func: "read_u64_ref",
            query: &q_mixed_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::I64, IntKind::U64, u128::from(MIXED_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "mixed_u64_raw",
            func: "read_u64_raw",
            query: &q_mixed_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::I64, IntKind::U64, u128::from(MIXED_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "mixed_slice_u8_le_u64",
            func: "read_slice_u8_le_u64",
            query: &q_mixed_slice,
            lean_exp: Exp::Scalar(LeanIntWidth::I64, IntKind::U64, u128::from(MIXED_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "partial_u64_ref",
            func: "read_u64_ref",
            query: &q_partial_ref,
            lean_exp: Exp::Scalar(LeanIntWidth::I64, IntKind::U64, u128::from(PARTIAL_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "partial_slice_u8_le_u64",
            func: "read_slice_u8_le_u64",
            query: &q_partial_slice,
            lean_exp: Exp::Scalar(LeanIntWidth::I64, IntKind::U64, u128::from(PARTIAL_VAL)),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "prov_str_ref_valid",
            func: "validate_str_ref",
            query: &q_str,
            lean_exp: Exp::Scalar(LeanIntWidth::I32, IntKind::U32, 7),
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uninit_tail_u64_ref_ub",
            func: "read_u64_ref",
            query: &q_uninit_ref,
            lean_exp: Exp::Ub,
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uninit_tail_u64_raw_ub",
            func: "read_u64_raw",
            query: &q_uninit_ref,
            lean_exp: Exp::Ub,
            intentional_conservative_ub: false,
        },
        ScalarProbe {
            id: "uninit_tail_slice_ub",
            func: "read_slice_u8_le_u64",
            query: &q_uninit_slice,
            lean_exp: Exp::Ub,
            intentional_conservative_ub: false,
        },
        // `validate_str_ref` ignores `s`, so Miri does not read the trailing
        // uninit byte while Lean eagerly validates pointee initialization at
        // entry (`Boundary.lean`), classified as `ConservativeUb`.
        ScalarProbe {
            id: "uninit_tail_str_eager_conservative_ub",
            func: "validate_str_ref",
            query: &q_uninit_str,
            lean_exp: Exp::Ub,
            intentional_conservative_ub: true,
        },
    ];

    let mut batch_lean = String::from(BATCH_LEAN_PREAMBLE);
    batch_lean.push_str(
        "\nprivate noncomputable def validEntryCheck (p : Program) (q : Query) : Bool :=\n\
         \x20 match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with\n\
         \x20 | none => false\n\
         \x20 | some body =>\n\
         \x20   let paramTys := (body.locals.drop 1).take body.argumentCount\n\
         \x20   let entryMem := entryMemoryWithCaller q.callerMem\n\
         \x20   validCallerMemory q.callerMem &&\n\
         \x20   checkArgsMatchV2 q.args paramTys &&\n\
         \x20   refsValidInMemList entryMem paramTys q.args &&\n\
         \x20   spansPairwiseDisjoint (valueAccessSpansList entryMem paramTys q.args) &&\n\
         \x20   ownedTreeOkV2 entryMem paramTys q.args\n\n",
    );
    for probe in &scalar_probes {
        let q_lit = render_lean_query_literal(probe.query);
        let check = match probe.lean_exp {
            Exp::Scalar(w, _, bits) => {
                format!("isScalar {} {bits} (runCase prog_{} {q_lit})", width_str(w).0, probe.func)
            }
            Exp::Ub => format!("isUb (runCase prog_{} {q_lit})", probe.func),
        };
        batch_lean.push_str(&format!(
            "theorem case_{} : {check} = true := by decide +kernel\n",
            probe.id
        ));
    }
    batch_lean.push_str(&format!(
        "\ntheorem valid_entry_uniform_ref : validEntryCheck prog_read_u64_ref {} = true := by decide +kernel\n\
         theorem valid_entry_mixed_slice : validEntryCheck prog_read_slice_u8_le_u64 {} = true := by decide +kernel\n\
         theorem valid_entry_prov_str : validEntryCheck prog_validate_str_ref {} = true := by decide +kernel\n\
         theorem entry_mem_past_high_byte_prov : Nat.blt 99 (entryMemoryWithCaller ⟨[{{ allocId := 2, alignLog2 := 3, \
         mutability := .shared, bytes := [AllocByte.init (UInt8.ofNat 1) (some 99)], live := true }}]⟩).nextAllocId = true := by decide +kernel\n",
        render_lean_query_literal(&q_uniform_ref),
        render_lean_query_literal(&q_mixed_slice),
        render_lean_query_literal(&q_str),
    ));
    env.check_lean_file(&p1_dir, &compiled_scalar.lean_path, "ScalarMatrix.lean", &batch_lean);

    // Kernel-check `str::as_bytes` and `mem::size_of_val` on provenance-tagged
    // `&str`, plus a genuine read of the trailing uninit byte (`Ub` in both
    // Miri and Lean).
    let str_ops_lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         theorem prov_str_size_of_val : isScalar .isize 8 (runCase prog_read_str_size_of_val {}) = true := by decide +kernel\n\
         theorem prov_str_len_and_first_byte : isScalar .i32 {} (runCase prog_read_str_len_and_first_byte {}) = true := by decide +kernel\n\
         theorem uninit_tail_str_read_ub : isUb (runCase prog_read_str_last_byte {}) = true := by decide +kernel\n",
        render_lean_query_literal(&q_str),
        (8u128 << 8) | u128::from(b'A'),
        render_lean_query_literal(&q_str),
        render_lean_query_literal(&q_uninit_str),
    );
    env.check_lean_file(
        &str_ops_dir,
        &compiled_str_ops.lean_path,
        "StrOpsMatrix.lean",
        &str_ops_lean,
    );

    // --- Unified live Miri batch for all Phase 1 scalar/slice probes ---
    // Every probe has its own genuine Miri function (zero aliases or hardcoded
    // legs), and target allocations stay live on the stack for the duration of
    // every pointer load (matching Lean's `live: true` caller allocations).
    let miri_src_path = work_dir.join("prov_scalar_miri.rs");
    fs::write(
        &miri_src_path,
        r#"
use core::mem::MaybeUninit;

fn read_u8_ref_inner(x: &u8) -> u8 { *x }
fn read_u32_ref_inner(x: &u32) -> u32 { *x }
fn read_u64_ref_inner(x: &u64) -> u64 { *x }
fn read_usize_ref_inner(x: &usize) -> usize { *x }
fn validate_str_ref_inner(s: &str) -> u32 { let _ = s; 7 }

pub fn miri_uniform_u8_ref() -> u8 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    let r: &u8 = unsafe { &*(&raw const p as *const u8) };
    read_u8_ref_inner(r)
}

pub fn miri_uniform_u32_ref() -> u32 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    let r: &u32 = unsafe { &*(&raw const p as *const u32) };
    read_u32_ref_inner(r)
}

pub fn miri_uniform_u64_ref() -> u64 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    let r: &u64 = unsafe { &*(&raw const p as *const u64) };
    read_u64_ref_inner(r)
}

pub fn miri_uniform_usize_ref() -> usize {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    let r: &usize = unsafe { &*(&raw const p as *const usize) };
    read_usize_ref_inner(r)
}

pub fn miri_uniform_u8_raw() -> u8 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    unsafe { *(&raw const p as *const u8) }
}

pub fn miri_uniform_u32_raw() -> u32 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    unsafe { *(&raw const p as *const u32) }
}

pub fn miri_uniform_u64_raw() -> u64 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    unsafe { *(&raw const p as *const u64) }
}

pub fn miri_uniform_usize_raw() -> usize {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    unsafe { *(&raw const p as *const usize) }
}

pub fn miri_uniform_slice_u8_le_u64() -> u64 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    let s: &[u8] = unsafe { core::slice::from_raw_parts(&raw const p as *const u8, 8) };
    u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]])
}

pub fn miri_uniform_raw_u64_via_u8_cast() -> u64 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    let raw_u64 = &raw const p as *const u64;
    let b = raw_u64 as *const u8;
    unsafe {
        (*b as u64)
            | ((*b.add(1) as u64) << 8)
            | ((*b.add(2) as u64) << 16)
            | ((*b.add(3) as u64) << 24)
            | ((*b.add(4) as u64) << 32)
            | ((*b.add(5) as u64) << 40)
            | ((*b.add(6) as u64) << 48)
            | ((*b.add(7) as u64) << 56)
    }
}

pub fn miri_overwrite_byte0_u64() -> u64 {
    let target: u64 = 0xCAFE_BABE;
    let mut p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    unsafe {
        *(&raw mut p as *mut u8) = 0xAA;
        *(&raw const p as *const u64)
    }
}

pub fn miri_mixed_u64_ref() -> u64 {
    let (a, b): (u32, u32) = (1, 2);
    let pa: *const u32 = (&raw const a).with_addr(0x0000_0000_1122_3344);
    let pb: *const u32 = (&raw const b).with_addr(0xAABB_CCDD_0000_0000);
    let mut buf = MaybeUninit::<u64>::uninit();
    unsafe {
        let dst = buf.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(&raw const pa as *const u8, dst, 4);
        core::ptr::copy_nonoverlapping((&raw const pb as *const u8).add(4), dst.add(4), 4);
        let r: &u64 = &*buf.as_ptr();
        read_u64_ref_inner(r)
    }
}

pub fn miri_mixed_u64_raw() -> u64 {
    let (a, b): (u32, u32) = (1, 2);
    let pa: *const u32 = (&raw const a).with_addr(0x0000_0000_1122_3344);
    let pb: *const u32 = (&raw const b).with_addr(0xAABB_CCDD_0000_0000);
    let mut buf = MaybeUninit::<u64>::uninit();
    unsafe {
        let dst = buf.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(&raw const pa as *const u8, dst, 4);
        core::ptr::copy_nonoverlapping((&raw const pb as *const u8).add(4), dst.add(4), 4);
        *buf.as_ptr()
    }
}

pub fn miri_mixed_slice_u8_le_u64() -> u64 {
    let (a, b): (u32, u32) = (1, 2);
    let pa: *const u32 = (&raw const a).with_addr(0x0000_0000_1122_3344);
    let pb: *const u32 = (&raw const b).with_addr(0xAABB_CCDD_0000_0000);
    let mut buf = MaybeUninit::<[u8; 8]>::uninit();
    unsafe {
        let dst = buf.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(&raw const pa as *const u8, dst, 4);
        core::ptr::copy_nonoverlapping((&raw const pb as *const u8).add(4), dst.add(4), 4);
        let s: &[u8] = core::slice::from_raw_parts(dst, 8);
        u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]])
    }
}

pub fn miri_partial_u64_ref() -> u64 {
    let a: u32 = 1;
    let pa: *const u32 = (&raw const a).with_addr(0x0000_0000_0506_0708);
    let hi: [u8; 4] = 0x0102_0304u32.to_le_bytes();
    let mut buf = MaybeUninit::<u64>::uninit();
    unsafe {
        let dst = buf.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(&raw const pa as *const u8, dst, 4);
        core::ptr::copy_nonoverlapping(hi.as_ptr(), dst.add(4), 4);
        let r: &u64 = &*buf.as_ptr();
        read_u64_ref_inner(r)
    }
}

pub fn miri_partial_slice_u8_le_u64() -> u64 {
    let a: u32 = 1;
    let pa: *const u32 = (&raw const a).with_addr(0x0000_0000_0506_0708);
    let hi: [u8; 4] = 0x0102_0304u32.to_le_bytes();
    let mut buf = MaybeUninit::<[u8; 8]>::uninit();
    unsafe {
        let dst = buf.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(&raw const pa as *const u8, dst, 4);
        core::ptr::copy_nonoverlapping(hi.as_ptr(), dst.add(4), 4);
        let s: &[u8] = core::slice::from_raw_parts(dst, 8);
        u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]])
    }
}

pub fn miri_prov_str_ref_valid() -> u32 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(usize::from_le_bytes(*b"ABCDEFGH"));
    let s: &str = unsafe {
        core::str::from_utf8_unchecked(core::slice::from_raw_parts(&raw const p as *const u8, 8))
    };
    validate_str_ref_inner(s)
}

pub fn miri_prov_str_size_of_val() -> usize {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(usize::from_le_bytes(*b"ABCDEFGH"));
    let s: &str = unsafe {
        core::str::from_utf8_unchecked(core::slice::from_raw_parts(&raw const p as *const u8, 8))
    };
    core::mem::size_of_val(s)
}

pub fn miri_prov_str_len_and_first_byte() -> u32 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(usize::from_le_bytes(*b"ABCDEFGH"));
    let s: &str = unsafe {
        core::str::from_utf8_unchecked(core::slice::from_raw_parts(&raw const p as *const u8, 8))
    };
    let bs = s.as_bytes();
    ((bs.len() as u32) << 8) | (bs[0] as u32)
}

pub fn miri_uninit_tail_u64_ref_ub() -> u64 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    let mut buf = MaybeUninit::<u64>::uninit();
    unsafe {
        core::ptr::copy_nonoverlapping(&raw const p as *const u8, buf.as_mut_ptr() as *mut u8, 7);
        let r: &u64 = &*buf.as_ptr();
        read_u64_ref_inner(r)
    }
}

pub fn miri_uninit_tail_u64_raw_ub() -> u64 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    let mut buf = MaybeUninit::<u64>::uninit();
    unsafe {
        core::ptr::copy_nonoverlapping(&raw const p as *const u8, buf.as_mut_ptr() as *mut u8, 7);
        *buf.as_ptr()
    }
}

pub fn miri_uninit_tail_slice_ub() -> u64 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(0x1122_3344_5566_7788);
    let mut buf = MaybeUninit::<[u8; 8]>::uninit();
    unsafe {
        let dst = buf.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(&raw const p as *const u8, dst, 7);
        let s: &[u8] = core::slice::from_raw_parts(dst, 8);
        u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]])
    }
}

pub fn miri_uninit_tail_str_eager_conservative_ub() -> u32 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(usize::from_le_bytes(*b"ABCDEFGH"));
    let mut buf = MaybeUninit::<[u8; 8]>::uninit();
    unsafe {
        let dst = buf.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(&raw const p as *const u8, dst, 7);
        let s: &str = core::str::from_utf8_unchecked(core::slice::from_raw_parts(dst, 8));
        validate_str_ref_inner(s)
    }
}

pub fn miri_uninit_tail_str_read_ub() -> u8 {
    let target: u64 = 0xCAFE_BABE;
    let p: *const u64 = (&raw const target).with_addr(usize::from_le_bytes(*b"ABCDEFGH"));
    let mut buf = MaybeUninit::<[u8; 8]>::uninit();
    unsafe {
        let dst = buf.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(&raw const p as *const u8, dst, 7);
        let s: &str = core::str::from_utf8_unchecked(core::slice::from_raw_parts(dst, 8));
        s.as_bytes()[7]
    }
}
"#,
    )
    .expect("write prov_scalar_miri.rs");

    let miri_cases = vec![
        mk_miri_case(
            "uniform_u8_ref",
            &miri_src_path,
            "miri_uniform_u8_ref",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U8, bits: 0x88 }),
        ),
        mk_miri_case(
            "uniform_u32_ref",
            &miri_src_path,
            "miri_uniform_u32_ref",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 0x5566_7788 }),
        ),
        mk_miri_case(
            "uniform_u64_ref",
            &miri_src_path,
            "miri_uniform_u64_ref",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U64, bits: u128::from(UNIFORM_VAL) }),
        ),
        mk_miri_case(
            "uniform_usize_ref",
            &miri_src_path,
            "miri_uniform_usize_ref",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::Usize, bits: u128::from(UNIFORM_VAL) }),
        ),
        mk_miri_case(
            "uniform_u8_raw",
            &miri_src_path,
            "miri_uniform_u8_raw",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U8, bits: 0x88 }),
        ),
        mk_miri_case(
            "uniform_u32_raw",
            &miri_src_path,
            "miri_uniform_u32_raw",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 0x5566_7788 }),
        ),
        mk_miri_case(
            "uniform_u64_raw",
            &miri_src_path,
            "miri_uniform_u64_raw",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U64, bits: u128::from(UNIFORM_VAL) }),
        ),
        mk_miri_case(
            "uniform_usize_raw",
            &miri_src_path,
            "miri_uniform_usize_raw",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::Usize, bits: u128::from(UNIFORM_VAL) }),
        ),
        mk_miri_case(
            "uniform_slice_u8_le_u64",
            &miri_src_path,
            "miri_uniform_slice_u8_le_u64",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U64, bits: u128::from(UNIFORM_VAL) }),
        ),
        mk_miri_case(
            "uniform_raw_u64_via_u8_cast",
            &miri_src_path,
            "miri_uniform_raw_u64_via_u8_cast",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U64, bits: u128::from(UNIFORM_VAL) }),
        ),
        mk_miri_case(
            "overwrite_byte0_u64",
            &miri_src_path,
            "miri_overwrite_byte0_u64",
            Expectation::Pass,
            Some(MirValue::Int {
                int_kind: IntKind::U64,
                bits: u128::from((UNIFORM_VAL & !0xFF) | 0xAA),
            }),
        ),
        mk_miri_case(
            "mixed_u64_ref",
            &miri_src_path,
            "miri_mixed_u64_ref",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U64, bits: u128::from(MIXED_VAL) }),
        ),
        mk_miri_case(
            "mixed_u64_raw",
            &miri_src_path,
            "miri_mixed_u64_raw",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U64, bits: u128::from(MIXED_VAL) }),
        ),
        mk_miri_case(
            "mixed_slice_u8_le_u64",
            &miri_src_path,
            "miri_mixed_slice_u8_le_u64",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U64, bits: u128::from(MIXED_VAL) }),
        ),
        mk_miri_case(
            "partial_u64_ref",
            &miri_src_path,
            "miri_partial_u64_ref",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U64, bits: u128::from(PARTIAL_VAL) }),
        ),
        mk_miri_case(
            "partial_slice_u8_le_u64",
            &miri_src_path,
            "miri_partial_slice_u8_le_u64",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U64, bits: u128::from(PARTIAL_VAL) }),
        ),
        mk_miri_case(
            "prov_str_ref_valid",
            &miri_src_path,
            "miri_prov_str_ref_valid",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 7 }),
        ),
        mk_miri_case(
            "prov_str_size_of_val",
            &miri_src_path,
            "miri_prov_str_size_of_val",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::Usize, bits: 8 }),
        ),
        mk_miri_case(
            "prov_str_len_and_first_byte",
            &miri_src_path,
            "miri_prov_str_len_and_first_byte",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: (8u128 << 8) | u128::from(b'A') }),
        ),
        mk_miri_case(
            "uninit_tail_u64_ref_ub",
            &miri_src_path,
            "miri_uninit_tail_u64_ref_ub",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "uninit_tail_u64_raw_ub",
            &miri_src_path,
            "miri_uninit_tail_u64_raw_ub",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "uninit_tail_slice_ub",
            &miri_src_path,
            "miri_uninit_tail_slice_ub",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "uninit_tail_str_eager_conservative_ub",
            &miri_src_path,
            "miri_uninit_tail_str_eager_conservative_ub",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 7 }),
        ),
        mk_miri_case(
            "uninit_tail_str_read_ub",
            &miri_src_path,
            "miri_uninit_tail_str_read_ub",
            Expectation::Ub,
            None,
        ),
    ];
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for Phase 1 scalar/slice probes");

    // Cross-check `StrOpsMatrix.lean` directly against live Miri outcomes.
    assert_eq!(
        miri_outcomes["prov_str_size_of_val"],
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::Usize, bits: 8 } }
    );
    assert_eq!(
        miri_outcomes["prov_str_len_and_first_byte"],
        ObservedOutcome::Returned {
            value: MirValue::Int { int_kind: IntKind::U32, bits: (8u128 << 8) | u128::from(b'A') }
        }
    );
    assert!(
        matches!(
            miri_outcomes["uninit_tail_str_read_ub"],
            ObservedOutcome::UndefinedBehavior { .. }
        ),
        "expected live Miri UB when reading trailing uninit byte of &str, got {:?}",
        miri_outcomes["uninit_tail_str_read_ub"]
    );

    // Cross-check every Phase 1 probe through `classify_three_way`.
    for probe in &scalar_probes {
        let lean_leg = match probe.lean_exp {
            Exp::Scalar(_, int_kind, bits) => {
                LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind, bits }))
            }
            Exp::Ub => LegOutcome::Ub("lean_kernel_ub".to_owned()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[probe.id]);
        let body_id = compiled_scalar.body_ids_by_fn[probe.func];
        let mirror_leg = env
            .run_mir_eval_query(&p1_dir, &compiled_scalar.capture_json, body_id, probe.query)
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".to_owned()));
        let v = classify_three_way(
            &miri_leg,
            &lean_leg,
            &mirror_leg,
            true,
            probe.intentional_conservative_ub,
        );
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?} verdict={v:?}",
            probe.id
        );
        if probe.intentional_conservative_ub {
            assert_eq!(
                v.disposition,
                ThreeWayDisposition::ConservativeUb,
                "expected ConservativeUb on {}, got miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
                probe.id
            );
        } else if env.mir_eval.is_some() {
            assert_eq!(
                v.disposition,
                ThreeWayDisposition::Pass3Way,
                "expected Pass3Way on {}, got miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
                probe.id
            );
        } else {
            assert_eq!(
                v.disposition,
                ThreeWayDisposition::MirrorLag,
                "expected two-way Miri==Lean MirrorLag (no mir-eval opt-in) on {}, got {v:?}",
                probe.id
            );
        }
    }
}

#[test]
fn captured_ptr_handle_and_raw_ptr_splice_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-ptr-handle-")
        .tempdir()
        .expect("create live pointer-handle probe tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let p2_dir = work_dir.join("phase2_handle");
    let raw_dir = p2_dir.join("raw_ptr");
    for d in [&p2_dir, &raw_dir] {
        fs::create_dir_all(d).expect("create phase2 tempdir");
    }

    // --- Phase 2: Captured pointer-handle round-trip & partial-splice ---
    let box_src_path = p2_dir.join("ptr_box_handle_v2.rs");
    fs::write(
        &box_src_path,
        r#"
use core::ops::Deref;
pub fn read_boxed_u32(b: &Box<u32>) -> u32 { **b }
pub fn read_boxed_slice_first(b: &Box<[u8]>) -> u8 { b.deref()[0] }
"#,
    )
    .expect("write ptr_box_handle_v2.rs");
    let compiled_box = env.capture_and_compile_v2(
        &p2_dir,
        "ptr_box_handle_v2",
        &box_src_path,
        &["read_boxed_u32", "read_boxed_slice_first"],
    );

    let raw_src_path = raw_dir.join("ptr_raw_v2.rs");
    fs::write(
        &raw_src_path,
        r#"
pub unsafe fn deref_raw_u32(p: *const u32) -> u32 { unsafe { *p } }
"#,
    )
    .expect("write ptr_raw_v2.rs");
    let compiled_raw =
        env.capture_and_compile_v2(&raw_dir, "ptr_raw_v2", &raw_src_path, &["deref_raw_u32"]);

    const TARGET_U32: u32 = 0x1234_5678;
    let t3_u32 = u32_alloc(3, TARGET_U32);
    let t4_u32 = u32_alloc(4, TARGET_U32);
    let mk_slice_target = |alloc_id| LeanAllocation {
        alloc_id,
        align_log2: 0,
        mutability: LeanMutability::Shared,
        bytes: le_bytes_with_prov(&[0x5A, 0x6B, 0x7C, 0x8D], None),
        live: true,
    };
    let t3_slice = mk_slice_target(3);
    let t4_slice = mk_slice_target(4);

    let box_q = |handle_bytes: Vec<LeanAllocByte>, targets: Vec<LeanAllocation>| {
        let mut mem = vec![LeanAllocation {
            alloc_id: 2,
            align_log2: 3,
            mutability: LeanMutability::Shared,
            bytes: handle_bytes,
            live: true,
        }];
        mem.extend(targets);
        LeanQuery { args: vec![ptr_arg(Some(2), 0)], caller_mem: mem }
    };

    let uniform_thin = le_bytes_with_prov(&0u64.to_le_bytes(), Some(3));
    let mut strip_b0 = uniform_thin.clone();
    strip_b0[0] = LeanAllocByte::Init { byte: 0, prov: None };
    let mut strip_b7 = uniform_thin.clone();
    strip_b7[7] = LeanAllocByte::Init { byte: 0, prov: None };
    let mut two_ptr = le_bytes_with_prov(&0u32.to_le_bytes(), Some(3));
    two_ptr.extend(le_bytes_with_prov(&0u32.to_le_bytes(), Some(4)));
    let mut half_uninit = le_bytes_with_prov(&0u32.to_le_bytes(), Some(3));
    half_uninit.extend([LeanAllocByte::Uninit; 4]);

    let mut wide_uniform = uniform_thin.clone();
    wide_uniform.extend(le_bytes_with_prov(&4u64.to_le_bytes(), Some(9)));
    let mut wide_strip = wide_uniform.clone();
    wide_strip[2] = LeanAllocByte::Init { byte: 0, prov: None };
    let mut wide_two_ptr = two_ptr.clone();
    wide_two_ptr.extend(le_bytes_with_prov(&4u64.to_le_bytes(), None));

    let q_box_uniform = box_q(uniform_thin, vec![t3_u32.clone()]);
    let q_box_strip_b0 = box_q(strip_b0, vec![t3_u32.clone()]);
    let q_box_strip_b7 = box_q(strip_b7, vec![t3_u32.clone()]);
    let q_box_two_ptr = box_q(two_ptr, vec![t3_u32.clone(), t4_u32]);
    let q_box_half_uninit = box_q(half_uninit, vec![t3_u32.clone()]);
    let q_box_no_prov = box_q(le_bytes_with_prov(&0u64.to_le_bytes(), None), vec![t3_u32.clone()]);
    let q_wide_uniform = box_q(wide_uniform, vec![t3_slice.clone()]);
    let q_wide_strip = box_q(wide_strip, vec![t3_slice.clone()]);
    let q_wide_two_ptr = box_q(wide_two_ptr, vec![t3_slice, t4_slice]);
    let q_raw_ok = LeanQuery { args: vec![ptr_arg(Some(3), 0)], caller_mem: vec![t3_u32.clone()] };
    let q_raw_no_prov = LeanQuery { args: vec![ptr_arg(None, 0x1000)], caller_mem: vec![t3_u32] };

    // Exercise `render_v2_kernel_wrapper` live (`ExpectedKernelOutcome::Ub`).
    let wrap_ub = render_v2_kernel_wrapper(
        "Entries",
        "prog_read_boxed_u32",
        &q_box_strip_b0,
        DEFAULT_FUEL,
        &ExpectedKernelOutcome::Ub,
    )
    .expect("render handle wrapper");
    env.check_lean_file(&p2_dir, &compiled_box.lean_path, "WrapBoxStripUb.lean", &wrap_ub);

    let box_batch_lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         theorem box_uniform_ok : isScalar .i32 {TARGET_U32} (runCase prog_read_boxed_u32 {}) = true := by decide +kernel\n\
         theorem box_strip_b0_ub : isUb (runCase prog_read_boxed_u32 {}) = true := by decide +kernel\n\
         theorem box_strip_b7_ub : isUb (runCase prog_read_boxed_u32 {}) = true := by decide +kernel\n\
         theorem box_two_ptr_splice_ub : isUb (runCase prog_read_boxed_u32 {}) = true := by decide +kernel\n\
         theorem box_half_uninit_ub : isUb (runCase prog_read_boxed_u32 {}) = true := by decide +kernel\n\
         theorem box_all_no_prov_ub : isUb (runCase prog_read_boxed_u32 {}) = true := by decide +kernel\n\
         theorem wide_uniform_prov_len_ok : isScalar .i8 90 (runCase prog_read_boxed_slice_first {}) = true := by decide +kernel\n\
         theorem wide_strip_ptr_half_ub : isUb (runCase prog_read_boxed_slice_first {}) = true := by decide +kernel\n\
         theorem wide_two_ptr_splice_ub : isUb (runCase prog_read_boxed_slice_first {}) = true := by decide +kernel\n",
        render_lean_query_literal(&q_box_uniform),
        render_lean_query_literal(&q_box_strip_b0),
        render_lean_query_literal(&q_box_strip_b7),
        render_lean_query_literal(&q_box_two_ptr),
        render_lean_query_literal(&q_box_half_uninit),
        render_lean_query_literal(&q_box_no_prov),
        render_lean_query_literal(&q_wide_uniform),
        render_lean_query_literal(&q_wide_strip),
        render_lean_query_literal(&q_wide_two_ptr),
    );
    env.check_lean_file(
        &p2_dir,
        &compiled_box.lean_path,
        "PtrBoxHandleMatrix.lean",
        &box_batch_lean,
    );

    let raw_batch_lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
         theorem raw_uniform_ok : isScalar .i32 {TARGET_U32} (runCase prog_deref_raw_u32 {}) = true := by decide +kernel\n\
         theorem raw_no_prov_ub : isUb (runCase prog_deref_raw_u32 {}) = true := by decide +kernel\n",
        render_lean_query_literal(&q_raw_ok),
        render_lean_query_literal(&q_raw_no_prov),
    );
    env.check_lean_file(&raw_dir, &compiled_raw.lean_path, "PtrRawMatrix.lean", &raw_batch_lean);

    let miri_src_path = work_dir.join("ptr_raw_miri.rs");
    fs::write(
        &miri_src_path,
        r#"
pub fn miri_deref_raw_u32_ok() -> u32 {
    let target: u32 = 0x1234_5678;
    let p: *const u32 = &raw const target;
    unsafe { *p }
}

pub fn miri_deref_raw_u32_no_prov_ub() -> u32 {
    let p: *const u32 = core::ptr::without_provenance(0x1000);
    unsafe { *p }
}
"#,
    )
    .expect("write ptr_raw_miri.rs");
    let miri_cases = vec![
        mk_miri_case(
            "raw_uniform_ok",
            &miri_src_path,
            "miri_deref_raw_u32_ok",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(TARGET_U32) }),
        ),
        mk_miri_case(
            "raw_no_prov_ub",
            &miri_src_path,
            "miri_deref_raw_u32_no_prov_ub",
            Expectation::Ub,
            None,
        ),
    ];
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for Phase 2 raw-pointer probes");

    // Cross-check Phase 2 `deref_raw_u32` (valid and no-prov UB) against live
    // Miri outcomes (`raw_uniform_ok`, `raw_no_prov_ub`) and opt-in mir-eval.
    let raw_id = compiled_raw.body_ids_by_fn["deref_raw_u32"];
    for (id, query, lean_leg) in [
        (
            "raw_uniform_ok",
            &q_raw_ok,
            LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U32,
                bits: u128::from(TARGET_U32),
            })),
        ),
        ("raw_no_prov_ub", &q_raw_no_prov, LegOutcome::Ub("lean_kernel_ub".to_owned())),
    ] {
        let miri_leg = observed_to_leg(&miri_outcomes[id]);
        let mirror_leg = env
            .run_mir_eval_query(&raw_dir, &compiled_raw.capture_json, raw_id, query)
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".to_owned()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(!v.blocks_merge, "raw pointer probe {id} blocked: {v:?}");
        let expected_disp = if env.mir_eval.is_some() {
            ThreeWayDisposition::Pass3Way
        } else {
            ThreeWayDisposition::MirrorLag
        };
        assert_eq!(
            v.disposition, expected_disp,
            "raw pointer probe {id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}

#[test]
fn lean_bytes_codec_raw_ptr_splice_and_copy_litmus_kernel_checked() {
    // Lean-only byte-codec kernel suite: skips Miri and `anneal-mir-eval`
    // setup entirely so each `cargo nextest` test stays well under budget.
    let (anneal_root, cache_root, _cache_guard, prepared_tools) = resolve_base_toolchain();
    let lean_session = prepare_lean_serialized(&anneal_root, &prepared_tools, &cache_root);
    drop(prepared_tools);
    let lean_path = lean_session.lean_path_with(None).expect("resolve LEAN_PATH");

    let work = tempfile::Builder::new()
        .prefix("anneal-diff-lean-bytes-codec-")
        .tempdir()
        .expect("create Lean bytes codec tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    // Exercise `Trusted.MirSemantics.{Bytes,Memory}` directly with non-zero
    // pointer offsets into 16-byte allocations plus non-zero spliced byte
    // patterns (`0xAABB_CCDD_1122_3344u64`) to catch byte-ordering regressions.
    let lean_src = r#"
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Memory
import Trusted.MirSemantics.Bytes

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def u8Ty : MirTy := .int .i8 false
private noncomputable def u32Ty : MirTy := .int .i32 false
private noncomputable def u64Ty : MirTy := .int .i64 false
private noncomputable def ptrU32Ty : MirTy := .rawPtr .shared u32Ty
private noncomputable def ptrSliceU8Ty : MirTy := .rawPtr .shared (.slice u8Ty)

private noncomputable def baseMem : MemoryState :=
  let pad4 := List.replicate 4 (AllocByte.init (UInt8.ofNat 0xEE) none)
  let val3 := (encodeUInt .little 4 0x12345678).map (fun b => .init b none)
  let val4 := (encodeUInt .little 4 0x12345678).map (fun b => .init b none)
  let m0 : MemoryState := {
    nextAllocId := 11
    allocations := [
      -- Target alloc 3 holds `0x12345678u32` at non-zero offset `4` (16 B).
      { allocId := 3, alignLog2 := 2, mutability := .mut,
        bytes := pad4 ++ val3 ++ pad4 ++ pad4, live := true },
      -- Target alloc 4 holds `0x12345678u32` at non-zero offset `8` (16 B).
      { allocId := 4, alignLog2 := 2, mutability := .mut,
        bytes := pad4 ++ pad4 ++ val4 ++ pad4, live := true },
      { allocId := 5, alignLog2 := 3, mutability := .mut, bytes := List.replicate 8 .uninit, live := true },
      { allocId := 6, alignLog2 := 3, mutability := .mut, bytes := List.replicate 8 .uninit, live := true },
      { allocId := 7, alignLog2 := 3, mutability := .mut, bytes := List.replicate 8 .uninit, live := true },
      { allocId := 8, alignLog2 := 3, mutability := .mut, bytes := List.replicate 16 .uninit, live := true },
      { allocId := 9, alignLog2 := 3, mutability := .mut, bytes := List.replicate 16 .uninit, live := true },
      -- Non-zero mixed-provenance splice buffer (`0xAABB_CCDD_1122_3344u64`).
      { allocId := 10, alignLog2 := 3, mutability := .mut,
        bytes :=
          (encodeUInt .little 4 0x11223344).map (fun b => .init b (some 3)) ++
          (encodeUInt .little 4 0xAABBCCDD).map (fun b => .init b (some 4)),
        live := true }
    ]
  }
  match storeIndirectV2 m0 ptrU32Ty ⟨5, 0⟩ (.ptr ⟨some 3, UInt64.ofNat 4, .isize⟩) with
  | .error _ => m0
  | .ok m1 =>
    match storeIndirectV2 m1 ptrU32Ty ⟨6, 0⟩ (.ptr ⟨some 4, UInt64.ofNat 8, .isize⟩) with
    | .error _ => m1
    | .ok m2 =>
      match storeIndirectV2 m2 ptrSliceU8Ty ⟨8, 0⟩
          (.slicePtr ⟨some 3, UInt64.ofNat 4, .isize⟩ (UInt64.ofNat 4)) with
      | .error _ => m2
      | .ok m3 => m3

private noncomputable def derefPtrSlotU32 (m : MemoryState) (slotId : AllocId) :
    Except FaultKind Val :=
  match loadIndirectV2 m ptrU32Ty ⟨slotId, 0⟩ with
  | .error k => .error k
  | .ok none => .error .undefined
  | .ok (some (.ptr p)) =>
    match p.allocId with
    | none => .error .undefined
    | some aid =>
      match loadIndirectV2 m u32Ty ⟨aid, p.offsetBytes.toNat⟩ with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some v) => .ok v
  | .ok (some _) => .error .unsupported

private noncomputable def isExpectedU32 : Except FaultKind Val → Bool
  | .ok (.scalar sv) =>
    IntWidth.beq sv.width .i32 && !sv.signed && (sv.bits == BitVec.ofNat 128 0x12345678)
  | _ => false

private noncomputable def isFaultUb : Except FaultKind Val → Bool
  | .error .undefined => true
  | _ => false

private noncomputable def fullCopyOutcome : Except FaultKind Val :=
  match readBytes baseMem ⟨5, 0⟩ 8 0 with
  | .error k => .error k
  | .ok bs =>
    match writeBytes baseMem ⟨7, 0⟩ 0 bs with
    | .error k => .error k
    | .ok m' => derefPtrSlotU32 m' 7

private noncomputable def overwriteOneByteOutcome (off : Nat) : Except FaultKind Val :=
  match readBytes baseMem ⟨5, 0⟩ 8 0 with
  | .error k => .error k
  | .ok bs =>
    match writeBytes baseMem ⟨7, 0⟩ 0 bs with
    | .error k => .error k
    | .ok m1 =>
      match loadIndirectV2 m1 u8Ty ⟨7, off⟩ with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some bVal) =>
        match storeIndirectV2 m1 u8Ty ⟨7, off⟩ bVal with
        | .error k => .error k
        | .ok m2 => derefPtrSlotU32 m2 7

private noncomputable def copyByteByByteU8 : Nat → MemoryState → Except FaultKind MemoryState
  | 0, m => .ok m
  | n + 1, m =>
    match copyByteByByteU8 n m with
    | .error k => .error k
    | .ok m1 =>
      match loadIndirectV2 m1 u8Ty ⟨5, n⟩ with
      | .error k => .error k
      | .ok none => .error .undefined
      | .ok (some bv) => storeIndirectV2 m1 u8Ty ⟨7, n⟩ bv

private noncomputable def splicedMem : Except FaultKind MemoryState :=
  match readBytes baseMem ⟨5, 0⟩ 4 0, readBytes baseMem ⟨6, 4⟩ 4 0 with
  | .ok lo, .ok hi => writeBytes baseMem ⟨7, 0⟩ 0 (lo ++ hi)
  | .error k, _ => .error k
  | _, .error k => .error k

private noncomputable def halfCopyUninitOutcome : Except FaultKind Val :=
  match readBytes baseMem ⟨5, 0⟩ 4 0 with
  | .error k => .error k
  | .ok lo =>
    match writeBytes baseMem ⟨7, 0⟩ 0 lo with
    | .error k => .error k
    | .ok m' => derefPtrSlotU32 m' 7

theorem raw_ptr_full_8byte_copy_roundtrips :
    isExpectedU32 fullCopyOutcome = true := by decide +kernel

theorem raw_ptr_overwrite_byte0_same_u8_fails_closed_ub :
    isFaultUb (overwriteOneByteOutcome 0) = true := by decide +kernel

theorem raw_ptr_overwrite_byte7_same_u8_fails_closed_ub :
    isFaultUb (overwriteOneByteOutcome 7) = true := by decide +kernel

theorem raw_ptr_byte_by_byte_u8_copy_fails_closed_ub :
    isFaultUb (match copyByteByByteU8 8 baseMem with | .ok m => derefPtrSlotU32 m 7 | .error k => .error k) = true := by decide +kernel

theorem raw_ptr_two_ptr_half_splice_fails_closed_ub :
    isFaultUb (match splicedMem with | .ok m => derefPtrSlotU32 m 7 | .error k => .error k) = true := by decide +kernel

theorem raw_ptr_two_ptr_half_splice_scalar_u64_load_succeeds :
    (match splicedMem with
     | .ok m =>
       match loadIndirectV2 m u64Ty ⟨7, 0⟩ with
       | .ok (some (.scalar sv)) => IntWidth.beq sv.width .i64 && !sv.signed && (sv.bits == BitVec.ofNat 128 4)
       | _ => false
     | .error _ => false) = true := by decide +kernel

theorem raw_ptr_nonzero_mixed_prov_slot_deref_ub_and_u64_ok :
    isFaultUb (derefPtrSlotU32 baseMem 10) &&
    (match loadIndirectV2 baseMem u64Ty ⟨10, 0⟩ with
     | .ok (some (.scalar sv)) =>
       IntWidth.beq sv.width .i64 && !sv.signed && (sv.bits == BitVec.ofNat 128 0xAABBCCDD11223344)
     | _ => false) = true := by decide +kernel

theorem raw_ptr_half_copy_uninit_fails_closed_ub :
    isFaultUb halfCopyUninitOutcome = true := by decide +kernel

theorem wide_ptr_full_16byte_copy_roundtrips :
    (match readBytes baseMem ⟨8, 0⟩ 16 0 with
     | .ok bs =>
       match writeBytes baseMem ⟨9, 0⟩ 0 bs with
       | .ok m' =>
         match loadIndirectV2 m' ptrSliceU8Ty ⟨9, 0⟩ with
         | .ok (some (.slicePtr p len)) =>
           match p.allocId with
           | some 3 =>
             Nat.beq p.offsetBytes.toNat 4 && Nat.beq len.toNat 4 &&
             (match refValidInMem m' .shared (.slice u8Ty) (.slicePtr p len) with | .ok () => true | .error _ => false)
           | _ => false
         | _ => false
       | .error _ => false
     | .error _ => false) = true := by decide +kernel

theorem wide_ptr_1byte_overwrite_in_ptr_half_fails_closed_ub :
    (match readBytes baseMem ⟨8, 0⟩ 16 0 with
     | .ok bs =>
       match writeBytes baseMem ⟨9, 0⟩ 0 bs with
       | .ok m1 =>
         match storeIndirectV2 m1 u8Ty ⟨9, 3⟩ (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩) with
         | .ok m2 =>
           match loadIndirectV2 m2 ptrSliceU8Ty ⟨9, 0⟩ with
           | .ok (some (.slicePtr p len)) =>
             p.allocId.isNone && (match refValidInMem m2 .shared (.slice u8Ty) (.slicePtr p len) with | .error .undefined => true | _ => false)
           | _ => false
         | .error _ => false
       | .error _ => false
     | .error _ => false) = true := by decide +kernel

theorem wide_ptr_prov_tagged_len_byte_still_decodes :
    (match readBytes baseMem ⟨8, 0⟩ 16 0 with
     | .ok bs =>
       match writeBytes baseMem ⟨9, 0⟩ 0 bs with
       | .ok m1 =>
         match writeBytes m1 ⟨9, 8⟩ 0 [.init (UInt8.ofNat 4) (some 4)] with
         | .ok m2 =>
           match loadIndirectV2 m2 ptrSliceU8Ty ⟨9, 0⟩ with
           | .ok (some (.slicePtr p len)) =>
             match p.allocId with
             | some 3 => Nat.beq p.offsetBytes.toNat 4 && Nat.beq len.toNat 4
             | _ => false
           | _ => false
         | .error _ => false
       | .error _ => false
     | .error _ => false) = true := by decide +kernel
"#;
    check_lean_file_with(
        &lean_session.lean_bin,
        &work_dir,
        &lean_path,
        "RawPtrBytesCodecLitmus.lean",
        lean_src,
    );
}

#[test]
fn miri_copy_nonoverlapping_and_partial_ptr_splice_litmus_and_capture_fail_closed() {
    // Miri + capture-only suite: skips Lean `.olean` preparation completely.
    let (_anneal_root, cache_root, _cache_guard, prepared_tools) = resolve_base_toolchain();
    let miri_sysroot = resolve_miri_sysroot(&prepared_tools.tools.sysroot);
    let miri_session =
        MiriSession::prepare(&miri_sysroot, &cache_root).expect("prepare Miri session");
    let capture_bin = prepared_tools.tools.capture.as_deref().expect("staged capture binary");

    let work = tempfile::Builder::new()
        .prefix("anneal-diff-miri-ptr-splice-")
        .tempdir()
        .expect("create Miri pointer splice tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    let miri_src_path = work_dir.join("ptr_splice_miri.rs");
    fs::write(
        &miri_src_path,
        r#"
use core::mem::MaybeUninit;

pub fn ptr_roundtrip_copy_nonoverlapping_ok() -> u32 {
    let target: u32 = 0x1234_5678;
    let src_ptr: *const u32 = &raw const target;
    let mut dst_slot = MaybeUninit::<*const u32>::uninit();
    unsafe {
        core::ptr::copy_nonoverlapping(
            &raw const src_ptr as *const u8,
            dst_slot.as_mut_ptr() as *mut u8,
            core::mem::size_of::<*const u32>(),
        );
        *dst_slot.assume_init()
    }
}

pub fn ptr_roundtrip_maybe_uninit_byte_copy_ok() -> u32 {
    let target: u32 = 0x1234_5678;
    let src_ptr: *const u32 = &raw const target;
    let mut dst_slot = MaybeUninit::<*const u32>::uninit();
    unsafe {
        let src = &raw const src_ptr as *const MaybeUninit<u8>;
        let dst = dst_slot.as_mut_ptr() as *mut MaybeUninit<u8>;
        let mut i = 0;
        while i < core::mem::size_of::<*const u32>() {
            *dst.add(i) = *src.add(i);
            i += 1;
        }
        *dst_slot.assume_init()
    }
}

pub fn ptr_overwrite_byte0_same_val_u8_ub() -> u32 {
    let target: u32 = 0x1234_5678;
    let src_ptr: *const u32 = &raw const target;
    let mut dst_slot = MaybeUninit::<*const u32>::uninit();
    unsafe {
        let dst_bytes = dst_slot.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(
            &raw const src_ptr as *const u8,
            dst_bytes,
            core::mem::size_of::<*const u32>(),
        );
        let b0: u8 = *dst_bytes;
        *dst_bytes = b0;
        *dst_slot.assume_init()
    }
}

pub fn ptr_overwrite_byte7_same_val_u8_ub() -> u32 {
    let target: u32 = 0x1234_5678;
    let src_ptr: *const u32 = &raw const target;
    let mut dst_slot = MaybeUninit::<*const u32>::uninit();
    unsafe {
        let dst_bytes = dst_slot.as_mut_ptr() as *mut u8;
        let sz = core::mem::size_of::<*const u32>();
        core::ptr::copy_nonoverlapping(&raw const src_ptr as *const u8, dst_bytes, sz);
        let b_hi: u8 = *dst_bytes.add(sz - 1);
        *dst_bytes.add(sz - 1) = b_hi;
        *dst_slot.assume_init()
    }
}

pub fn ptr_copy_byte_by_byte_u8_ub() -> u32 {
    let target: u32 = 0x1234_5678;
    let src_ptr: *const u32 = &raw const target;
    let mut dst_slot = MaybeUninit::<*const u32>::uninit();
    unsafe {
        let src = &raw const src_ptr as *const u8;
        let dst = dst_slot.as_mut_ptr() as *mut u8;
        let mut i = 0;
        while i < core::mem::size_of::<*const u32>() {
            *dst.add(i) = *src.add(i);
            i += 1;
        }
        *dst_slot.assume_init()
    }
}

pub fn ptr_splice_two_distinct_allocs_same_addr_ub() -> u32 {
    let (a, b): (u32, u32) = (0x1234_5678, 0x9999_9999);
    let ptr_a: *const u32 = &raw const a;
    // Match `ptr_a`'s exact address while carrying `b`'s distinct provenance.
    let ptr_b: *const u32 = (&raw const b).with_addr(ptr_a.addr());
    let mut dst_slot = MaybeUninit::<*const u32>::uninit();
    unsafe {
        let half = core::mem::size_of::<*const u32>() / 2;
        let dst = dst_slot.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(&raw const ptr_a as *const u8, dst, half);
        core::ptr::copy_nonoverlapping(
            (&raw const ptr_b as *const u8).add(half),
            dst.add(half),
            half,
        );
        *dst_slot.assume_init()
    }
}

pub fn ptr_splice_4bytes_prov_4bytes_int_same_addr_ub() -> u32 {
    let a: u32 = 0x1234_5678;
    let ptr_a: *const u32 = &raw const a;
    let addr_bytes = ptr_a.addr().to_ne_bytes();
    let mut dst_slot = MaybeUninit::<*const u32>::uninit();
    unsafe {
        let half = core::mem::size_of::<*const u32>() / 2;
        let dst = dst_slot.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(&raw const ptr_a as *const u8, dst, half);
        core::ptr::copy_nonoverlapping(addr_bytes.as_ptr().add(half), dst.add(half), half);
        *dst_slot.assume_init()
    }
}

pub fn ptr_half_copy_4bytes_uninit_ub() -> u32 {
    let a: u32 = 0x1234_5678;
    let ptr_a: *const u32 = &raw const a;
    let mut dst_slot = MaybeUninit::<*const u32>::uninit();
    unsafe {
        let half = core::mem::size_of::<*const u32>() / 2;
        core::ptr::copy_nonoverlapping(
            &raw const ptr_a as *const u8,
            dst_slot.as_mut_ptr() as *mut u8,
            half,
        );
        *dst_slot.assume_init()
    }
}

pub fn wide_slice_roundtrip_copy_nonoverlapping_ok() -> u8 {
    let arr: [u8; 4] = [0x5A, 0x6B, 0x7C, 0x8D];
    let s: &[u8] = &arr;
    let mut dst_slot = MaybeUninit::<&[u8]>::uninit();
    unsafe {
        core::ptr::copy_nonoverlapping(
            &raw const s as *const u8,
            dst_slot.as_mut_ptr() as *mut u8,
            core::mem::size_of::<&[u8]>(),
        );
        dst_slot.assume_init()[0]
    }
}

pub fn wide_slice_splice_ptr_half_ub() -> u8 {
    let arr: [u8; 4] = [0x5A, 0x6B, 0x7C, 0x8D];
    let s: &[u8] = &arr;
    let mut dst_slot = MaybeUninit::<&[u8]>::uninit();
    unsafe {
        let dst_bytes = dst_slot.as_mut_ptr() as *mut u8;
        core::ptr::copy_nonoverlapping(
            &raw const s as *const u8,
            dst_bytes,
            core::mem::size_of::<&[u8]>(),
        );
        let word0 = *(dst_bytes as *const usize);
        let ptr_off = if word0 == s.as_ptr().addr() { 0 } else { core::mem::size_of::<usize>() };
        let b: u8 = *dst_bytes.add(ptr_off);
        *dst_bytes.add(ptr_off) = b;
        dst_slot.assume_init()[0]
    }
}

pub unsafe fn copy_nonoverlapping_raw_u8(src: *const u8, dst: *mut u8, count: usize) {
    unsafe { core::ptr::copy_nonoverlapping(src, dst, count) }
}
"#,
    )
    .expect("write ptr_splice_miri.rs");

    let miri_cases = vec![
        mk_miri_case(
            "ptr_roundtrip_copy_nonoverlapping_ok",
            &miri_src_path,
            "ptr_roundtrip_copy_nonoverlapping_ok",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 0x1234_5678 }),
        ),
        mk_miri_case(
            "ptr_roundtrip_maybe_uninit_byte_copy_ok",
            &miri_src_path,
            "ptr_roundtrip_maybe_uninit_byte_copy_ok",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 0x1234_5678 }),
        ),
        mk_miri_case(
            "ptr_overwrite_byte0_same_val_u8_ub",
            &miri_src_path,
            "ptr_overwrite_byte0_same_val_u8_ub",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "ptr_overwrite_byte7_same_val_u8_ub",
            &miri_src_path,
            "ptr_overwrite_byte7_same_val_u8_ub",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "ptr_copy_byte_by_byte_u8_ub",
            &miri_src_path,
            "ptr_copy_byte_by_byte_u8_ub",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "ptr_splice_two_distinct_allocs_same_addr_ub",
            &miri_src_path,
            "ptr_splice_two_distinct_allocs_same_addr_ub",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "ptr_splice_4bytes_prov_4bytes_int_same_addr_ub",
            &miri_src_path,
            "ptr_splice_4bytes_prov_4bytes_int_same_addr_ub",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "ptr_half_copy_4bytes_uninit_ub",
            &miri_src_path,
            "ptr_half_copy_4bytes_uninit_ub",
            Expectation::Ub,
            None,
        ),
        mk_miri_case(
            "wide_slice_roundtrip_copy_nonoverlapping_ok",
            &miri_src_path,
            "wide_slice_roundtrip_copy_nonoverlapping_ok",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U8, bits: 0x5A }),
        ),
        mk_miri_case(
            "wide_slice_splice_ptr_half_ub",
            &miri_src_path,
            "wide_slice_splice_ptr_half_ub",
            Expectation::Ub,
            None,
        ),
    ];

    let miri_outcomes = miri_session
        .run_cases(&miri_cases)
        .expect("execute Miri copy_nonoverlapping & pointer-splice litmus suite");

    for (id, expected) in [
        (
            "ptr_roundtrip_copy_nonoverlapping_ok",
            ObservedOutcome::Returned {
                value: MirValue::Int { int_kind: IntKind::U32, bits: 0x1234_5678 },
            },
        ),
        (
            "ptr_roundtrip_maybe_uninit_byte_copy_ok",
            ObservedOutcome::Returned {
                value: MirValue::Int { int_kind: IntKind::U32, bits: 0x1234_5678 },
            },
        ),
        (
            "wide_slice_roundtrip_copy_nonoverlapping_ok",
            ObservedOutcome::Returned {
                value: MirValue::Int { int_kind: IntKind::U8, bits: 0x5A },
            },
        ),
    ] {
        assert_eq!(miri_outcomes[id], expected, "unexpected Miri pass outcome on {id}");
    }

    for id in [
        "ptr_overwrite_byte0_same_val_u8_ub",
        "ptr_overwrite_byte7_same_val_u8_ub",
        "ptr_copy_byte_by_byte_u8_ub",
        "ptr_splice_two_distinct_allocs_same_addr_ub",
        "ptr_splice_4bytes_prov_4bytes_int_same_addr_ub",
        "ptr_half_copy_4bytes_uninit_ub",
        "wide_slice_splice_ptr_half_ub",
    ] {
        assert!(
            matches!(miri_outcomes[id], ObservedOutcome::UndefinedBehavior { .. }),
            "expected live Miri UndefinedBehavior on {id}, got {:?}",
            miri_outcomes[id]
        );
    }

    // Verify `anneal-rustc-capture` now captures the `MaybeUninit`-free,
    // Profile-v2-typed `copy_nonoverlapping_raw_u8` probe as a supported
    // `ptr_copy_nonoverlapping` core call, while still failing closed on the
    // three `MaybeUninit<*const u32>` pointer-splice probes.
    let splice_fail_closed_fns = [
        "ptr_splice_two_distinct_allocs_same_addr_ub",
        "ptr_overwrite_byte0_same_val_u8_ub",
        "ptr_half_copy_4bytes_uninit_ub",
    ];
    let ld_library_path = prepared_tools.tools.sysroot.join("lib").to_string_lossy().into_owned();
    let child_path =
        env::join_paths(std::iter::once(prepared_tools.tools.sysroot.join("bin")).chain(
            env::var_os("PATH").into_iter().flat_map(|p| env::split_paths(&p).collect::<Vec<_>>()),
        ))
        .expect("build capture PATH");
    let copy_cap_out = run_capture_with(
        capture_bin,
        &prepared_tools.tools.sysroot,
        &ld_library_path,
        &child_path,
        &work_dir,
        "ptr_copy_nonoverlapping_supported",
        &miri_src_path,
        &["copy_nonoverlapping_raw_u8"],
    );
    assert!(
        copy_cap_out.status.success(),
        "expected capture to accept modeled copy_nonoverlapping_raw_u8 probe:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&copy_cap_out.stdout),
        String::from_utf8_lossy(&copy_cap_out.stderr),
    );
    let copy_cap_json: Value = serde_json::from_slice(&copy_cap_out.stdout)
        .expect("parse copy_nonoverlapping capture JSON");
    assert_eq!(copy_cap_json["status"], "captured", "{copy_cap_json}");
    let copy_capture_path = PathBuf::from(
        copy_cap_json["capture"].as_str().expect("copy_nonoverlapping capture JSON path"),
    );
    let copy_cap_text =
        fs::read_to_string(&copy_capture_path).expect("read copy_nonoverlapping capture.json");
    assert!(
        copy_cap_text.contains("ptr_copy_nonoverlapping")
            || copy_cap_text.contains("PtrCopyNonoverlapping"),
        "expected captured body to lower to ptr_copy_nonoverlapping core call: {copy_cap_text}"
    );
    let cap_out = run_capture_with(
        capture_bin,
        &prepared_tools.tools.sysroot,
        &ld_library_path,
        &child_path,
        &work_dir,
        "ptr_splice_fail_closed",
        &miri_src_path,
        &splice_fail_closed_fns,
    );
    assert!(
        !cap_out.status.success(),
        "expected capture to fail closed on unmodeled pointer-splice probes:\n{}",
        String::from_utf8_lossy(&cap_out.stdout)
    );
    let refusal_json: Value =
        serde_json::from_slice(&cap_out.stdout).expect("parse capture refusal JSON");
    assert_eq!(refusal_json["status"], "unsupported", "{refusal_json}");
    let refused_entries = refusal_json["unsupported"].as_array().expect("unsupported array");
    let reason_for = |func: &str| -> &str {
        refused_entries
            .iter()
            .find(|e| e["path"].as_str().is_some_and(|p| p.ends_with(func)))
            .unwrap_or_else(|| {
                panic!("expected {func} in capture unsupported list, got {refused_entries:?}")
            })["reason"]
            .as_str()
            .unwrap_or_else(|| panic!("expected string refusal reason for {func}"))
    };
    for func in splice_fail_closed_fns {
        let reason = reason_for(func);
        assert!(!reason.is_empty(), "expected non-empty capture refusal reason for {func}");
        let miri_leg = observed_to_leg(&miri_outcomes[func]);
        let lean_refusal = LegOutcome::Unsupported("capture_refused".to_owned());
        let mirror_refusal = LegOutcome::Unsupported("capture_refused".to_owned());
        let v = classify_three_way(&miri_leg, &lean_refusal, &mirror_refusal, false, false);
        assert_eq!(v.disposition, ThreeWayDisposition::UnbridgedLeanRefusal);
        assert!(!v.blocks_merge);
    }
}
