// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lean 4 (`Trusted.CppSemantics`) execution leg.
//!
//! Runs `anneal-clang-dump` -> `anneal-lower-cpp` -> Lean `v4.35.0` driving
//! `Trusted.CppSemantics.initCppState` and `Trusted.CppSemantics.evalStep`
//! directly via `Kernel.whnf` (falling back to `Meta.whnf` on kernel error,
//! transparently reducing the `noncomputable` Ring-0 definitions with zero
//! reimplementation). All temporary files live exclusively under
//! `std::env::temp_dir()` or a caller-supplied cache dir.

use std::{
    collections::BTreeMap,
    env,
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_lower_common::{
    chunk::{join_balanced, LEAF_LEN},
    digest::sha256_hex,
};
use anneal_lower_cpp::{lower_bundle_json_to_lean, EmitOptions, LowerError, Options};

use crate::{
    corpus::CorpusCase,
    verdict::{CppScalarValue, LegOutcome, UnsupportedStage},
};

/// Prefix emitted by the generated Lean driver for each evaluated case.
pub const LEAN_RESULT_PREFIX: &str = "ANNEAL_CPP_DIFF_CASE:";

/// Ordered `Trusted.Cpp*` modules compiled once into `.olean` files for the
/// Lean differential driver.
pub const TRUSTED_CPP_MODULES: &[&str] = &[
    "Trusted.Framework",
    "Trusted.MirAst.TargetProfile",
    "Trusted.CppAst",
    "Trusted.CppSemantics.State",
    "Trusted.CppSemantics.Memory",
    "Trusted.CppSemantics.Eval",
    "Trusted.CppSemantics.Step",
    "Trusted.CppSemantics",
];

/// Configuration for the Lean execution leg.
#[derive(Clone, Debug)]
pub struct LeanLegConfig {
    pub repo_root: PathBuf,
    pub clang_dump: PathBuf,
    pub lean_bin: PathBuf,
    pub lean_cache_dir: Option<PathBuf>,
    pub fuel: usize,
    pub batch_size: usize,
}

/// One lowered case ready to be compiled and stepped by Lean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreparedLeanCase {
    pub case_id: String,
    pub module_name: String,
    pub args: Vec<CppScalarValue>,
}

/// Classify a [`LowerError`] from `anneal-lower-cpp` into a [`LegOutcome`].
///
/// Policy, SSENF, and unsupported-construct refusals map to
/// `LegOutcome::Unsupported { stage: Lowering, .. }`; malformed/schema/JSON
/// errors fail closed as `LegOutcome::ToolError`.
pub fn classify_lower_error(err: &LowerError) -> LegOutcome {
    match err {
        LowerError::UnsupportedLangPolicy { .. }
        | LowerError::UnsequencedSideEffects { .. }
        | LowerError::UnsupportedConstruct { .. } => {
            LegOutcome::Unsupported { stage: UnsupportedStage::Lowering, detail: err.to_string() }
        }
        LowerError::Json { .. }
        | LowerError::Schema { .. }
        | LowerError::AbiMismatch { .. }
        | LowerError::Malformed { .. } => {
            LegOutcome::ToolError { detail: format!("lower-cpp failed: {err}") }
        }
    }
}

/// Base virtual address for caller-supplied buffer allocations in Lean's
/// `CppMemory` (matches `CppMemory.nextAddr`'s default `4096`).
const CALLER_MEM_BASE_ADDR: usize = 4096;

const fn align_up(addr: usize, align: usize) -> usize {
    let rem = addr % align;
    if rem == 0 {
        addr
    } else {
        addr + (align - rem)
    }
}

fn encode_lean_cpp_bytes(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[]".to_owned();
    }
    let leaves: Vec<String> = bytes
        .chunks(LEAF_LEN)
        .map(|chunk| {
            let elems: Vec<String> = chunk.iter().map(|b| format!(".data 0x{b:02x}")).collect();
            format!("[{}]", elems.join(", "))
        })
        .collect();
    join_balanced(&leaves, "[]", "_root_.List.append")
}

/// Render a Lean `Trusted.CppSemantics.CppQuery` literal for `args`,
/// materializing disjoint aligned `CppAlloc` entries in `mem` whenever any
/// argument is [`CppScalarValue::Buffer`].
pub fn render_lean_query(args: &[CppScalarValue]) -> Result<String, String> {
    let mut arg_exprs = Vec::with_capacity(args.len());
    let mut alloc_exprs = Vec::new();
    let mut next_alloc_id = 1usize;
    let mut next_addr = CALLER_MEM_BASE_ADDR;

    for arg in args {
        match arg {
            CppScalarValue::Buffer(buf) => {
                buf.validate()?;
                let aid = next_alloc_id;
                next_alloc_id += 1;
                let align = buf.effective_align();
                let base = align_up(next_addr, align);
                let size = buf.bytes.len();
                let ptr_addr = base
                    .checked_add(buf.offset)
                    .ok_or_else(|| "buffer pointer address overflow".to_owned())?;
                let span = size.max(1);
                next_addr = base
                    .checked_add(span)
                    .ok_or_else(|| "caller CppMemory address overflow".to_owned())?;
                let bytes_lean = encode_lean_cpp_bytes(&buf.bytes);
                alloc_exprs.push(format!(
                    "{{ allocId := {aid}, sizeBytes := {size}, alignBytes := {align}, live := true, \
                     isConst := {}, bytes := {bytes_lean}, baseAddr := {base} }}",
                    buf.is_const
                ));
                arg_exprs.push(format!(".ptr (some {aid}) {ptr_addr} none"));
            }
            _ => arg_exprs.push(arg.try_to_lean_val()?),
        }
    }

    if alloc_exprs.is_empty() {
        Ok(format!("{{ args := [{}] }}", arg_exprs.join(", ")))
    } else {
        Ok(format!(
            "{{ args := [{}], mem := {{ allocs := [{}], nextAllocId := {next_alloc_id}, nextAddr := {next_addr} }} }}",
            arg_exprs.join(", "),
            alloc_exprs.join(", ")
        ))
    }
}

/// Fallibly render a deterministic Lean 4 batch driver that steps every
/// prepared case directly through `Trusted.CppSemantics.initCppState` and
/// `Trusted.CppSemantics.evalStep` via `Kernel.whnf`.
pub fn try_render_batch_driver(cases: &[PreparedLeanCase], fuel: usize) -> Result<String, String> {
    let mut out = String::new();
    out.push_str("import Lean\n");
    out.push_str("import Trusted.CppSemantics\n");
    for c in cases {
        let _ = writeln!(out, "import {}", c.module_name);
    }
    out.push_str("\nopen Lean Meta Elab Command\n");
    out.push_str("open Trusted.CppAst Trusted.CppSemantics\n\n");
    out.push_str(LEAN_DRIVER_PRELUDE);
    out.push('\n');

    for (idx, c) in cases.iter().enumerate() {
        let query = render_lean_query(&c.args)?;
        let _ = writeln!(out, "private def query_{idx} : CppQuery := {query}");
    }

    out.push_str("\n#eval show CommandElabM Unit from do\n");
    for (idx, c) in cases.iter().enumerate() {
        let _ = writeln!(
            out,
            "  let r_{idx} ← liftTermElabM <| runCppProgram ``{}.program (mkConst ``query_{idx}) {fuel}",
            c.module_name
        );
        let _ = writeln!(out, "  IO.println s!\"{LEAN_RESULT_PREFIX}{}:{{r_{idx}}}\"", c.case_id);
    }
    Ok(out)
}

/// Render a deterministic Lean 4 batch driver that steps every prepared case
/// directly through `Trusted.CppSemantics.initCppState` and
/// `Trusted.CppSemantics.evalStep` via `Kernel.whnf`.
///
/// # Panics
///
/// Panics if any prepared case contains an invalid argument (prefer
/// [`try_render_batch_driver`] when handling unvalidated inputs).
pub fn render_batch_driver(cases: &[PreparedLeanCase], fuel: usize) -> String {
    try_render_batch_driver(cases, fuel).unwrap_or_else(|e| panic!("{e}"))
}

/// Parse stdout emitted by the generated Lean batch driver into per-case
/// [`LegOutcome`]s.
pub fn parse_driver_output(stdout: &str) -> BTreeMap<String, LegOutcome> {
    let mut out = BTreeMap::new();
    for line in stdout.lines() {
        let Some(rest) = line.strip_prefix(LEAN_RESULT_PREFIX) else {
            continue;
        };
        let Some((case_id, payload)) = rest.split_once(':') else {
            continue;
        };
        out.insert(case_id.to_owned(), parse_single_payload(payload));
    }
    out
}

/// Parse a single driver payload after `<prefix><case_id>:`.
pub fn parse_single_payload(payload: &str) -> LegOutcome {
    let p = payload.trim();
    if p == "INIT_UB" {
        return LegOutcome::UndefinedBehavior { detail: "initCppState returned .undefined".into() };
    }
    if p == "INIT_UNSUPPORTED" {
        return LegOutcome::Unsupported {
            stage: UnsupportedStage::Init,
            detail: "initCppState returned .unsupported".into(),
        };
    }
    if let Some(rest) = p.strip_prefix("DONE:") {
        let (val_part, _steps) = rest.split_once(":steps=").unwrap_or((rest, ""));
        return match CppScalarValue::parse_tagged(val_part) {
            Ok(value) => LegOutcome::Returned { value },
            Err(e) => LegOutcome::ToolError {
                detail: format!("failed to parse Lean return value {val_part:?}: {e}"),
            },
        };
    }
    if let Some(rest) = p.strip_prefix("FAULT:") {
        let kind = rest.split(':').next().unwrap_or(rest);
        return match kind {
            "undefined" => {
                LegOutcome::UndefinedBehavior { detail: format!("evalStep faulted ({rest})") }
            }
            "unsupported" => LegOutcome::Unsupported {
                stage: UnsupportedStage::Step,
                detail: format!("evalStep faulted ({rest})"),
            },
            _ => LegOutcome::ToolError { detail: format!("unknown Lean fault payload: {p}") },
        };
    }
    if let Some(rest) = p.strip_prefix("OUT_OF_FUEL:") {
        let fuel = rest.trim().parse::<usize>().unwrap_or(0);
        return LegOutcome::OutOfFuel { fuel };
    }
    LegOutcome::ToolError { detail: format!("unexpected Lean driver payload: {p}") }
}

/// Resolve a path against `cwd` when relative so child processes launched with
/// a different `.current_dir(...)` still find the same directory or file.
pub fn absolutize_path(path: &Path, cwd: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        cwd.join(path)
    }
}

/// Resolve an executable path against `cwd` only when it contains a directory
/// separator (e.g. `./bin/lean`), keeping bare `PATH` names (`lean`).
pub fn absolutize_executable(bin: &Path, cwd: &Path) -> PathBuf {
    if bin.is_absolute() || bin.components().count() <= 1 {
        bin.to_path_buf()
    } else {
        cwd.join(bin)
    }
}

/// Execute the Lean leg across all requested cases, returning a map from
/// `case.id` to [`LegOutcome`].
pub fn run_lean_leg(
    cfg: &LeanLegConfig,
    cases: &[CorpusCase],
    work_dir: &Path,
) -> Result<BTreeMap<String, LegOutcome>, String> {
    let cwd = env::current_dir().map_err(|e| format!("cannot determine current directory: {e}"))?;
    let repo_root = absolutize_path(&cfg.repo_root, &cwd);
    let lean_bin = absolutize_executable(&cfg.lean_bin, &cwd);
    let clang_dump = absolutize_executable(&cfg.clang_dump, &cwd);
    let work_dir = absolutize_path(work_dir, &cwd);

    let lean_prefix = query_lean_prefix(&lean_bin)?;
    let trusted_lib = match &cfg.lean_cache_dir {
        Some(dir) => absolutize_path(dir, &cwd),
        None => work_dir.join("trusted_olean"),
    };
    ensure_trusted_oleans(&repo_root, &lean_bin, &lean_prefix, &trusted_lib)?;

    let cases_dir = work_dir.join("lean_cases");
    fs::create_dir_all(&cases_dir)
        .map_err(|e| format!("cannot create {}: {e}", cases_dir.display()))?;

    let mut results = BTreeMap::new();
    let mut prepared = Vec::new();
    let lean_path = env::join_paths([
        cases_dir.as_path(),
        trusted_lib.as_path(),
        lean_prefix.join("lib/lean").as_path(),
    ])
    .map_err(|e| format!("failed to construct LEAN_PATH: {e}"))?;

    for (idx, case) in cases.iter().enumerate() {
        let mod_name = format!("CppDiffCase{idx}");
        let src_path = cases_dir.join(format!("{}.{}", case.id, case.language.extension()));
        fs::write(&src_path, &case.source)
            .map_err(|e| format!("cannot write {}: {e}", src_path.display()))?;
        let json_path = cases_dir.join(format!("{}.json", case.id));

        let mut dump_cmd = Command::new(&clang_dump);
        dump_cmd
            .arg(format!("--entry={}", case.entry))
            .arg(format!("--output={}", json_path.display()))
            .arg(&src_path)
            .arg("--");
        for flag in case.all_flags() {
            dump_cmd.arg(flag);
        }
        let dump_out = dump_cmd
            .output()
            .map_err(|e| format!("failed to spawn {}: {e}", clang_dump.display()))?;
        if !dump_out.status.success() {
            let stderr = String::from_utf8_lossy(&dump_out.stderr);
            results.insert(
                case.id.clone(),
                LegOutcome::ToolError {
                    detail: format!(
                        "anneal-clang-dump exited {}: {}",
                        dump_out.status,
                        first_lines(&stderr, 6)
                    ),
                },
            );
            continue;
        }

        let json_text = match fs::read_to_string(&json_path) {
            Ok(t) => t,
            Err(e) => {
                results.insert(
                    case.id.clone(),
                    LegOutcome::ToolError {
                        detail: format!("cannot read {}: {e}", json_path.display()),
                    },
                );
                continue;
            }
        };

        let emit_opts = EmitOptions {
            lower: Options { entry: Some(case.entry.clone()) },
            namespace: mod_name.clone(),
        };
        let lean_src = match lower_bundle_json_to_lean(&json_text, &emit_opts) {
            Ok(s) => s,
            Err(err) => {
                results.insert(case.id.clone(), classify_lower_error(&err));
                continue;
            }
        };

        let lean_path_file = cases_dir.join(format!("{mod_name}.lean"));
        let olean_file = cases_dir.join(format!("{mod_name}.olean"));
        fs::write(&lean_path_file, &lean_src)
            .map_err(|e| format!("cannot write {}: {e}", lean_path_file.display()))?;

        let elab_out = Command::new(&lean_bin)
            .env("LEAN_PATH", &lean_path)
            .env("LEAN_SYSROOT", &lean_prefix)
            .args(["-j1", "-DElab.async=false", "-Ddebug.skipKernelTC=false", "-R"])
            .arg(&cases_dir)
            .arg("-o")
            .arg(&olean_file)
            .arg(&lean_path_file)
            .output()
            .map_err(|e| format!("failed to spawn {}: {e}", lean_bin.display()))?;
        if !elab_out.status.success() {
            let diag = format!(
                "{}{}",
                String::from_utf8_lossy(&elab_out.stdout),
                String::from_utf8_lossy(&elab_out.stderr)
            );
            results.insert(
                case.id.clone(),
                LegOutcome::CompileError { detail: first_lines(&diag, 8) },
            );
            continue;
        }

        prepared.push(PreparedLeanCase {
            case_id: case.id.clone(),
            module_name: mod_name,
            args: case.args.clone(),
        });
    }

    let batch_size = cfg.batch_size.max(1);
    for (batch_idx, chunk) in prepared.chunks(batch_size).enumerate() {
        let driver_path = cases_dir.join(format!("BatchDriver_{batch_idx}.lean"));
        let driver_src = try_render_batch_driver(chunk, cfg.fuel)?;
        fs::write(&driver_path, &driver_src)
            .map_err(|e| format!("cannot write {}: {e}", driver_path.display()))?;

        let run_out = Command::new(&lean_bin)
            .current_dir(&cases_dir)
            .env("LEAN_PATH", &lean_path)
            .env("LEAN_SYSROOT", &lean_prefix)
            .args(["-j1"])
            .arg(&driver_path)
            .output()
            .map_err(|e| format!("failed to spawn {}: {e}", lean_bin.display()))?;

        let stdout = String::from_utf8_lossy(&run_out.stdout);
        let stderr = String::from_utf8_lossy(&run_out.stderr);
        let parsed = parse_driver_output(&stdout);
        if !run_out.status.success() && parsed.is_empty() {
            let detail = format!(
                "Lean batch driver failed ({}): {}",
                run_out.status,
                first_lines(&format!("{stdout}{stderr}"), 8)
            );
            for c in chunk {
                results
                    .entry(c.case_id.clone())
                    .or_insert_with(|| LegOutcome::ToolError { detail: detail.clone() });
            }
            continue;
        }
        for c in chunk {
            let outcome =
                parsed.get(&c.case_id).cloned().unwrap_or_else(|| LegOutcome::ToolError {
                    detail: if !run_out.status.success() {
                        format!(
                            "Lean driver exited {} before printing {}: {}",
                            run_out.status,
                            c.case_id,
                            first_lines(&stderr, 6)
                        )
                    } else {
                        format!("Lean driver produced no output line for {}", c.case_id)
                    },
                });
            results.insert(c.case_id.clone(), outcome);
        }
    }

    Ok(results)
}

/// Filename storing the SHA-256 fingerprint of cached `Trusted.Cpp*` `.olean`s.
pub const TRUSTED_CACHE_STAMP_FILE: &str = "trusted-cpp-cache.sha256";

/// Compute a deterministic SHA-256 fingerprint over the Lean toolchain version,
/// `trusted/lean/lean-toolchain` (when present), and the raw source bytes of
/// every module in [`TRUSTED_CPP_MODULES`].
pub fn compute_trusted_cache_key(repo_root: &Path, lean_version: &str) -> Result<String, String> {
    let lean_root = repo_root.join("trusted/lean");
    let mut buf = Vec::new();
    buf.extend_from_slice(b"anneal-cpp-diff-trusted-cache-v1\n");
    buf.extend_from_slice(lean_version.trim().as_bytes());
    buf.push(b'\n');
    if let Ok(tc) = fs::read(lean_root.join("lean-toolchain")) {
        buf.extend_from_slice(b"lean-toolchain:");
        buf.extend_from_slice(&tc);
        buf.push(b'\n');
    }
    for module in TRUSTED_CPP_MODULES {
        let rel = module.replace('.', "/");
        let src = lean_root.join(format!("{rel}.lean"));
        let bytes = fs::read(&src)
            .map_err(|e| format!("cannot read trusted module {}: {e}", src.display()))?;
        buf.extend_from_slice(module.as_bytes());
        buf.push(b':');
        buf.extend_from_slice(bytes.len().to_string().as_bytes());
        buf.push(b':');
        buf.extend_from_slice(&bytes);
        buf.push(b'\n');
    }
    Ok(sha256_hex(&buf))
}

/// Returns `true` iff `trusted_lib` has a matching cache stamp for
/// `expected_key` and every module in [`TRUSTED_CPP_MODULES`] has an `.olean`.
pub fn trusted_cache_is_fresh(trusted_lib: &Path, expected_key: &str) -> bool {
    let stamp = match fs::read_to_string(trusted_lib.join(TRUSTED_CACHE_STAMP_FILE)) {
        Ok(s) => s,
        Err(_) => return false,
    };
    if stamp.trim() != expected_key {
        return false;
    }
    TRUSTED_CPP_MODULES.iter().all(|module| {
        let rel = module.replace('.', "/");
        trusted_lib.join(format!("{rel}.olean")).is_file()
    })
}

fn query_lean_prefix(lean_bin: &Path) -> Result<PathBuf, String> {
    let out = Command::new(lean_bin)
        .arg("--print-prefix")
        .output()
        .map_err(|e| format!("failed to run {} --print-prefix: {e}", lean_bin.display()))?;
    if !out.status.success() {
        return Err(format!("{} --print-prefix failed ({})", lean_bin.display(), out.status));
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    if s.is_empty() {
        return Err("lean --print-prefix returned empty output".to_owned());
    }
    Ok(PathBuf::from(s))
}

fn query_lean_version(lean_bin: &Path) -> Result<String, String> {
    let out = Command::new(lean_bin)
        .arg("--version")
        .output()
        .map_err(|e| format!("failed to run {} --version: {e}", lean_bin.display()))?;
    if !out.status.success() {
        return Err(format!("{} --version failed ({})", lean_bin.display(), out.status));
    }
    let s = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    if s.is_empty() {
        return Err("lean --version returned empty output".to_owned());
    }
    Ok(s)
}

fn ensure_trusted_oleans(
    repo_root: &Path,
    lean_bin: &Path,
    lean_prefix: &Path,
    trusted_lib: &Path,
) -> Result<(), String> {
    let lean_version = query_lean_version(lean_bin)?;
    let cache_key = compute_trusted_cache_key(repo_root, &lean_version)?;
    if trusted_cache_is_fresh(trusted_lib, &cache_key) {
        return Ok(());
    }

    // Invalidate stale artifacts before rebuilding so no stale `.olean` can
    // survive if compilation fails partway through.
    let stamp_path = trusted_lib.join(TRUSTED_CACHE_STAMP_FILE);
    let _ = fs::remove_file(&stamp_path);
    let stale_trusted = trusted_lib.join("Trusted");
    if stale_trusted.exists() {
        let _ = fs::remove_dir_all(&stale_trusted);
    }
    fs::create_dir_all(trusted_lib)
        .map_err(|e| format!("cannot create {}: {e}", trusted_lib.display()))?;

    let lean_root = repo_root.join("trusted/lean");
    let lean_path = env::join_paths([trusted_lib, lean_prefix.join("lib/lean").as_path()])
        .map_err(|e| format!("failed to construct LEAN_PATH: {e}"))?;

    for module in TRUSTED_CPP_MODULES {
        let rel = module.replace('.', "/");
        let src = lean_root.join(format!("{rel}.lean"));
        let olean = trusted_lib.join(format!("{rel}.olean"));
        if let Some(parent) = olean.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
        }
        let out = Command::new(lean_bin)
            .env("LEAN_PATH", &lean_path)
            .env("LEAN_SYSROOT", lean_prefix)
            .args(["-j1", "-DElab.async=false", "-Ddebug.skipKernelTC=false", "-R"])
            .arg(&lean_root)
            .arg("-o")
            .arg(&olean)
            .arg(&src)
            .output()
            .map_err(|e| format!("failed to compile {module}: {e}"))?;
        if !out.status.success() {
            let diag = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            return Err(format!(
                "compiling trusted module {module} failed:\n{}",
                first_lines(&diag, 12)
            ));
        }
    }
    fs::write(&stamp_path, format!("{cache_key}\n"))
        .map_err(|e| format!("cannot write {}: {e}", stamp_path.display()))?;
    Ok(())
}

fn first_lines(s: &str, max_lines: usize) -> String {
    s.lines().take(max_lines).collect::<Vec<_>>().join(" | ")
}

const LEAN_DRIVER_PRELUDE: &str = r#"private def kernelWhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok e' => return e'
  | .error _ => whnf e

private partial def extractNat (e : Expr) : MetaM (Option Nat) := do
  let e ← kernelWhnf e
  if let some n := e.rawNatLit? then
    return some n
  if let some n := e.nat? then
    return some n
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.constName? == some ``Nat.zero then
    return some 0
  if fn.constName? == some ``Nat.succ && args.size == 1 then
    match ← extractNat args[0]! with
    | some k => return some (k + 1)
    | none => return none
  return none

private def runCppProgram (progName : Name) (queryExpr : Expr) (fuel : Nat) : MetaM String := do
  withTransparency .all do
    let progExpr := mkConst progName
    let initRes ← kernelWhnf (mkApp2 (mkConst ``initCppState) progExpr queryExpr)
    let initFn := initRes.getAppFn
    let initArgs := initRes.getAppArgs
    if initFn.constName? == some ``Except.error then
      let k ← kernelWhnf initArgs.back!
      match k.constName? with
      | some ``CppFaultKind.undefined => return "INIT_UB"
      | some ``CppFaultKind.unsupported => return "INIT_UNSUPPORTED"
      | other => return s!"INIT_ERR:{other}"
    else if initFn.constName? != some ``Except.ok then
      return s!"INIT_STUCK:{← ppExpr initRes}"
    let mut state := initArgs.back!
    for step in [:fuel] do
      let res ← kernelWhnf (mkApp2 (mkConst ``evalStep) progExpr state)
      let fn := res.getAppFn
      let args := res.getAppArgs
      match fn.constName? with
      | some ``CppStepResult.step =>
        state := args.back!
      | some ``CppStepResult.done =>
        let termOut ← kernelWhnf args.back!
        let out ← kernelWhnf termOut.getAppArgs.back!
        let retVal ← kernelWhnf (mkApp (mkConst ``CppOut.ret) out)
        let rfn := retVal.getAppFn
        let rargs := retVal.getAppArgs
        match rfn.constName? with
        | some ``CppVal.void => return s!"DONE:void:steps={step + 1}"
        | some ``CppVal.bool =>
          let b ← kernelWhnf rargs[0]!
          match b.constName? with
          | some ``Bool.true => return s!"DONE:bool:true:steps={step + 1}"
          | some ``Bool.false => return s!"DONE:bool:false:steps={step + 1}"
          | _ => return s!"STUCK_BOOL:{← ppExpr b}"
        | some ``CppVal.int =>
          let w ← kernelWhnf rargs[0]!
          let s ← kernelWhnf rargs[1]!
          match ← extractNat rargs[2]! with
          | some n =>
            let wn := w.constName?.getD .anonymous
            let sn := s.constName?.getD .anonymous
            return s!"DONE:int:{wn}:{sn}:{n}:steps={step + 1}"
          | none =>
            return s!"STUCK_NAT:{← ppExpr rargs[2]!}"
        | other => return s!"DONE:other:{other}:steps={step + 1}"
      | some ``CppStepResult.fault =>
        let k ← kernelWhnf args.back!
        match k.constName? with
        | some ``CppFaultKind.undefined => return s!"FAULT:undefined:steps={step + 1}"
        | some ``CppFaultKind.unsupported => return s!"FAULT:unsupported:steps={step + 1}"
        | other => return s!"FAULT:other:{other}:steps={step + 1}"
      | other =>
        return s!"STUCK:{other}:{← ppExpr res}"
    return s!"OUT_OF_FUEL:{fuel}"
"#;
