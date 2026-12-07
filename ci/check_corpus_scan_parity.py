#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Check semantic parity across corpus scanner, rustc-capture, and Lean."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import check_taxonomy_lockstep as lockstep  # noqa: E402

REPO_ROOT = _CI_DIR.parent
TAXONOMY_REL = Path("tools/anneal-corpus-scan/canonical_taxonomy_v1.json")
CORE_SEMANTICS_MODULES: tuple[str, ...] = tuple((
    "Trusted Trusted/MirAst/Types Trusted/MirAst/Places Trusted/MirAst/Rvalues "
    "Trusted/MirAst/Statements Trusted/MirAst/Terminators Trusted/MirAst/Body "
    "Trusted/MirAst Trusted/MirModel Trusted/MirSemantics/Ops Trusted/MirSemantics/Enum "
    "Trusted/MirSemantics/Layout Trusted/MirSemantics/Memory Trusted/MirSemantics/Bytes "
    "Trusted/MirSemantics/CoreContracts Trusted/MirSemantics/AllocContracts "
    "Trusted/MirSemantics/State Trusted/MirSemantics/Step/V1Core "
    "Trusted/MirSemantics/Step/PlacesV2 Trusted/MirSemantics/Step/CoreDispatchV2 "
    "Trusted/MirSemantics/Step/RvaluesV2 Trusted/MirSemantics/Step/AssignV2 "
    "Trusted/MirSemantics/Step/CallsTermV2 Trusted/MirSemantics/Step/EvalStep "
    "Trusted/MirSemantics/Step Trusted/MirSemantics/Boundary"
).split())
EXPECTED_ANCHORS = {
    **dict.fromkeys((
        "binop_arith_bitwise_cmp_unchecked_overflow binop_offset binop_shl_shr_unchecked "
        "term_call_panic_abort term_call_intra_safe_direct_and_local_trait "
        "term_call_core_slice_ops term_call_sysroot_core_num "
        "term_call_core_scalar_cmp_mem_option term_call_alloc_vec_box "
        "term_drop_v2_admitted cast_box_as_ref ty_option_v2 ty_struct_v2_and_recursive "
        "ty_ref_shared_mut_single_level ty_raw_ptr_single_level"
    ).split(), "SUPPORTED_END_TO_END"),
    "term_call_intra_unsafe_fn_callee": "CAPTURED_ONLY_NO_SEMANTICS",
    "term_call_diverging_other_unsupported": "CAPTURED_ONLY_NO_SEMANTICS",
    **dict.fromkeys((
        "term_unwind_and_cleanup_blocks cast_transmute_and_box_as_raw_ptr "
        "ty_nested_refs_ptrs_mixed_body ty_enum_with_payload_or_uninhabited_or_overaligned"
    ).split(), "FAIL_CLOSED_REFUSED"),
}

PARITY_PROBE_LEAN = """prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Boundary
set_option autoImplicit false
namespace CorpusParity
open Trusted.MirAst Trusted.MirSemantics
def u8T : MirTy := .int .i8 false
def u32T : MirTy := .int .i32 false
def uSzT : MirTy := .int .isize false
def scV (w : IntWidth) (n : Nat) : Val := .scalar ⟨w, false, BitVec.ofNat 128 n⟩
def isU : StepResult State TerminalOut → Prop
  | .fault .unsupported => True | _ => False
def mkBB (t : TerminatorKind) (s : List StatementKind := []) (cl : Bool := false) :
    BasicBlock := { statements := s, terminator := t, cleanup := cl }
def mkB (id : String) (ls : List MirTy) (bbs : List BasicBlock) (ac : Nat := 0)
    (u : Bool := false) : Body := {
  argumentCount := ac, locals := ls, isUnsafe := u, identity := id, basicBlocks := bbs
}
def mkP (v : Nat) (bs : List Body) : Program :=
  { scope := .unit, pointerWidthBits := 64, mirProfileVersion := v, bodies := bs }
def sMem : MemoryState := {
  nextAllocId := 2,
  allocations := [{ allocId := 1, alignLog2 := 0, mutability := .shared, bytes := [.init 65 none], live := true }]
}
def f0 : FrameState :=
  { defId := 0, blockIdx := 0, stmtIdx := 0, locals := [.immediate (some Val.unit)] }
def fP : FrameState := {
  defId := 0, blockIdx := 0, stmtIdx := 0,
  locals := [.immediate (some Val.unit), .immediate none, .immediate (some (.slicePtr ⟨some 1, 0, .isize⟩ 1))]
}
def bbP : BasicBlock := mkBB (.coreCall .panicAbort [.copy ⟨2, []⟩] ⟨1, []⟩ none .continue_)
def bP : Body := mkB "p::panic" [.unit, .never, .ref .shared .str] [bbP]
def mkP1 (stmts : List StatementKind) (id : String) (ac : Nat := 0)
    (locs : List MirTy := [u32T]) : Program := mkP 1 [mkB id locs [mkBB .return_ stmts] ac]
def xorP : Program := mkP1 [.assign ⟨0, []⟩ (.binaryOp .bitXor (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))]
  "p::xor" 2 [u32T, u32T, u32T]
def mkCallP (ver : Nat) (unsf : Bool) : Program := mkP ver [
  mkB "p::cr" [.unit] [mkBB (.call 1 [] ⟨0, []⟩ (some 0) .continue_)],
  mkB "p::ce" [.unit] [mkBB .return_] 0 unsf]
noncomputable def chkV1 (u d : Bool) : Bool :=
  match (mkCallP 1 u).bodies with | c :: _ => BodyStaticAdmitted (mkCallP 1 u) c | [] => d
noncomputable def chkV2 (u d : Bool) : Bool :=
  match (mkCallP 2 u).bodies with | _ :: ce :: _ => bodyCallAdmittedV2 ce | _ => d
def mkB2 (ls : List MirTy) : Body := mkB "p::v2" ls [mkBB .return_]
noncomputable def v2Admit (ls : List MirTy) : Bool :=
  let b := mkB2 ls; BodyStaticAdmittedV2 (mkP 2 [b]) b
def b2Admit : Body := mkB2 [.ref .shared u8T, .ref .mut (.slice u8T), .option u8T, .box u8T,
  .vec u8T, .struct_ { id := 2, size := 8, alignLog2 := 2, fieldOffsets := [0, 4] } [u32T, u32T],
  .recAdt 1 (.struct_ { id := 1, size := 8, alignLog2 := 3, fieldOffsets := [0] }
    [.option (.box (.recSelf 1))])]
noncomputable def step1 (p : Program) : StepResult State TerminalOut :=
  match initState p { args := [] } with | .ok s => evalStep p 0 s | .error k => .fault k
theorem p_binop : evalBinOp .bitXor (scV .i32 10) (scV .i32 12) = .ok (scV .i32 6) ∧
    evalBinOp .shlUnchecked (scV .i32 1) (scV .i32 3) = .ok (scV .i32 8) ∧
    evalBinOp .shlUnchecked (scV .i32 1) (scV .i32 32) = .error .undefined ∧
    (match xorP.bodies with | b :: _ => BodyStaticAdmitted xorP b | [] => false) = true ∧
    (match initState xorP { args := [scV .i32 5, scV .i32 3] } with
     | .error _ => False | .ok s0 => (match evalStep xorP 0 s0 with
       | .step s1 => (match evalStep xorP 0 s1 with
         | .done (.returned ⟨v, ⟨[]⟩⟩) => v = scV .i32 6 | _ => False) | _ => False)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem p_unsafe_callee :
    chkV1 true true = false ∧ isU (step1 (mkCallP 1 true)) ∧
    chkV1 false false = true ∧ chkV2 true true = false ∧
    (match (mkCallP 2 true).bodies with
     | cr :: _ => isU (evalCallV2 (mkCallP 2 true) cr f0 []
         MemoryState.empty ⟨[]⟩ 1 [] ⟨0, []⟩ (some 0) .continue_)
     | _ => False) ∧ chkV2 false false = true :=
  ⟨rfl, trivial, rfl, rfl, trivial, rfl⟩
theorem p_terms_panic :
    let u := mkBB .unsupported; let w := mkBB .unwindResume
    let c := mkBB .return_ [] true; let b := mkB2 [.unit]
    isU (evalTerminator b u f0 MemoryState.empty ⟨[]⟩) ∧
    isU (evalTerminatorV2 b u f0 MemoryState.empty ⟨[]⟩) ∧
    isU (evalTerminatorV2 b w f0 MemoryState.empty ⟨[]⟩) ∧
    isU (evalTerminatorV2 b c f0 MemoryState.empty ⟨[]⟩) ∧
    evalCorePanicAbort .abort .continue_ ⟨[]⟩ false = .done (.aborted ⟨[]⟩) ∧
    evalCorePanicAbort .unwind .continue_ ⟨[]⟩ false = .fault .unsupported ∧
    evalCorePanicAbort .abort .continue_ ⟨[]⟩ true = .fault .unsupported ∧
    (match evalTerminatorV2 bP bbP fP sMem ⟨[]⟩ .abort false false with
     | .done (.aborted _) => True | _ => False) :=
  ⟨trivial, trivial, trivial, trivial, rfl, rfl, rfl, trivial⟩
theorem p_v2_guards :
    BodyStaticAdmittedV2 (mkP 2 [b2Admit]) b2Admit = true ∧
    v2Admit [.rawPtr .shared u8T] = true ∧
    v2Admit [.ref .shared u8T, .rawPtr .shared u8T] = false ∧
    v2Admit [.unsupported] = false ∧
    let sub := execCoreCallOp MemoryState.empty .usizeUncheckedSub
    sub [(uSzT, scV .isize 10), (uSzT, scV .isize 3)]
      uSzT = .ok (scV .isize 7) ∧
    sub [(uSzT, scV .isize 0), (uSzT, scV .isize 1)]
      uSzT = .error .undefined ∧
    isU (step1 (mkP1 [.assign ⟨0, []⟩ (.cast .unsupported
      (.constant ⟨u32T, .scalar (BitVec.ofNat 128 0)⟩) u32T)] "c")) ∧
    isU (step1 (mkP1 [.assign ⟨0, []⟩ .unsupported] "r")) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩
end CorpusParity
"""

LITMUS_CRATE_SRC = """#![no_std]
pub fn litmus_xor(a: u32, b: u32) -> u32 { a ^ b }
pub fn litmus_slice_len(s: &[u32]) -> usize { s.len() }
pub fn helper_safe(x: u32) -> u32 { x ^ 1 }
pub fn litmus_calls_safe(x: u32) -> u32 { helper_safe(x) }
pub unsafe fn helper_unsafe(x: u32) -> u32 { x ^ 1 }
pub fn litmus_calls_unsafe(x: u32) -> u32 { unsafe { helper_unsafe(x) } }
pub fn litmus_float_refused(x: f32) -> f32 { x * 2.0 }
"""


class ParityUsageError(RuntimeError):
    """Missing toolchain, binary, or invalid invocation arguments."""


class ParityCheckError(RuntimeError):
    """Semantic parity or fail-closed invariant violation."""


def _load_json(raw: str | None = None, path: Path | None = None) -> dict[str, Any]:
    def bad(tok: str) -> Any:
        raise ParityCheckError(f"non-standard JSON constant: {tok}")
    try:
        txt = lockstep._read_regular_utf8(path) if path else (raw or "")
        obj = json.loads(txt, parse_constant=bad, object_pairs_hook=lockstep._reject_duplicate_keys)
    except (OSError, ValueError) as exc:
        raise ParityCheckError(str(exc)) from exc
    if not isinstance(obj, dict):
        raise ParityCheckError("expected JSON object")
    return obj


def _exec_file(p: Path) -> bool:
    return p.is_file() and os.access(p, os.X_OK)


def resolve_lean_bin(repo_root: Path, explicit: str | None = None) -> Path:
    """Resolve the pinned Lean binary without requiring `elan` wrappers."""
    if cand := (explicit or os.environ.get("ANNEAL_LEAN")):
        if _exec_file(p := Path(cand).resolve()):
            return p
        raise ParityUsageError(f"Lean binary not executable: {p}")
    if _exec_file(nix := Path("/opt/anneal-nix/lean-toolchain/bin/lean")):
        return nix.resolve()
    if (tc := repo_root / "trusted/lean/lean-toolchain").is_file():
        tc_dir = tc.read_text("utf-8").strip().translate(
            str.maketrans({"/": "--", ":": "---"})
        )
        try:
            elan = os.environ.get("ELAN_HOME") or str(Path.home() / ".elan")
            if _exec_file(p := Path(elan) / "toolchains" / tc_dir / "bin/lean"):
                return p.resolve()
        except RuntimeError:
            pass
    if found := shutil.which("lean"):
        return Path(found).resolve()
    raise ParityUsageError("cannot find pinned Lean 4 executable")


def _lean_env(lean_bin: Path, paths: tuple[Path, ...]) -> dict[str, str]:
    extra = ("TMPDIR", "TEMP", "TMP") + (
        ("HOME", "ELAN_HOME") if ".elan" in lean_bin.parts else ()
    )
    return {"PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "LEAN_PATH": os.pathsep.join(str(p) for p in paths),
            **{k: os.environ[k] for k in extra if k in os.environ}}


def _run_checked(
    cmd: list[str], *, cwd: Path, env: dict[str, str], label: str
) -> subprocess.CompletedProcess[str]:
    p = subprocess.run(
        cmd, cwd=str(cwd), env=env, capture_output=True, text=True, check=False
    )
    if p.returncode != 0:
        err = (p.stderr or p.stdout or "").strip()
        raise ParityCheckError(f"{label} (rc={p.returncode}): {err}")
    return p


def compile_lean_modules(
    lean_bin: Path, lean_root: Path, modules: tuple[str, ...], out_dir: Path,
    extra_lean_paths: tuple[Path, ...] = (),
) -> None:
    """Compile Lean modules sequentially into `out_dir`."""
    env = _lean_env(lean_bin, (out_dir, *extra_lean_paths))
    for mod in modules:
        if not (src := lean_root / f"{mod}.lean").is_file():
            raise ParityCheckError(f"missing Lean module: {src}")
        ol = out_dir / f"{mod}.olean"
        ol.parent.mkdir(parents=True, exist_ok=True)
        _run_checked([str(lean_bin), "-R", str(lean_root), "-o", str(ol),
                      str(src)], cwd=lean_root, env=env, label=f"lean {mod}")


def check_taxonomy_and_capture_parity(
    repo_root: Path, taxonomy_path: Path
) -> dict[str, Any]:
    """Validate taxonomy invariants and Rust extractor/Lean alignment."""
    abs_repo = Path(os.path.abspath(repo_root))
    abs_tax = Path(os.path.abspath(taxonomy_path))
    if taxonomy_path.is_symlink() or abs_tax.is_symlink():
        raise ParityCheckError(f"expected regular file, got symlink {taxonomy_path}")
    try:
        rel_tax = abs_tax.relative_to(abs_repo)
    except ValueError:
        rel_tax = None
    if rel_tax is not None and lockstep._has_symlink_component(
        abs_repo, str(rel_tax)
    ):
        raise ParityCheckError(
            f"symlink component in taxonomy path: {taxonomy_path}"
        )
    data = _load_json(path=abs_tax)
    cs = data.get("constructs")
    if (data.get("schema") != "anneal-taxonomy/v1" or not isinstance(cs, list)
            or data.get("total_constructs") != len(cs)):
        raise ParityCheckError("taxonomy header or construct count invalid")
    by_id: dict[str, dict[str, Any]] = {}
    for item in cs:
        if (not isinstance(item, dict)
                or not isinstance(cid := item.get("id"), str)
                or cid in by_id
                or not isinstance(st := item.get("status"), str)):
            raise ParityCheckError(f"invalid construct entry: {item}")
        if item.get("admissible_for_coverage") is not (
            st == "SUPPORTED_END_TO_END"
        ):
            raise ParityCheckError(f"{cid}: admissible mismatch ({st})")
        by_id[cid] = item
    lockstep._check_pins(abs_repo, data, pin_errs := [])
    if pin_errs:
        raise ParityCheckError("; ".join(pin_errs))
    for cid, want in EXPECTED_ANCHORS.items():
        e = by_id.get(cid)
        if not e or e["status"] != want or (
            want == "CAPTURED_ONLY_NO_SEMANTICS"
            and e.get("capture_lean_mismatch") is not True
        ):
            raise ParityCheckError(f"{cid} must stay {want}")
    try:
        cap_dir = abs_repo / "trusted/rustc-capture/src"
        ir_dir, ext_dir = cap_dir / "ir", cap_dir / "extract"
        if (lockstep._has_symlink_component(abs_repo, "trusted/rustc-capture/src/ir")
                or lockstep._has_symlink_component(
                    abs_repo, "trusted/rustc-capture/src/extract")
                or not ir_dir.is_dir() or not ext_dir.is_dir()):
            raise ParityCheckError(
                "missing or symlinked ir/extract module directory")
        ir_texts = [(p, lockstep._read_regular_utf8(p))
                    for p in sorted(ir_dir.glob("*.rs")) if p.name != "tests.rs"]
        ext_texts = [(p, lockstep._read_regular_utf8(p))
                     for p in sorted(ext_dir.glob("*.rs")) if p.name != "tests.rs"]
    except (OSError, ValueError) as exc:
        raise ParityCheckError(str(exc)) from exc
    binop_matches = [(p, vs) for p, txt in ir_texts
                     if (vs := lockstep.rust_enum_variants(txt, "BinOp")) is not None]
    if len(binop_matches) != 1:
        raise ParityCheckError("cannot uniquely locate `pub enum BinOp` in ir/")
    if missing := sorted({"ShlUnchecked", "ShrUnchecked"} - set(binop_matches[0][1])):
        raise ParityCheckError(f"unchecked shift missing from ir::BinOp: {missing}")
    fn_matches = []
    for p, ext_s in ext_texts:
        ext = lockstep._strip_comments_and_strings(
            ext_s, lockstep.RUST_TOK_RE, lockstep.RUST_BLOCK_RE, "/*"
        )
        m = re.search(
            r"fn\s+bin_op\s*\(\s*op\s*:\s*mir::BinOp\s*\)\s*->\s*"
            r"Result<ir::BinOp>\s*\{(.*?)\n\}", ext, re.DOTALL,
        )
        if m is not None:
            fn_matches.append((p, m.group(1)))
    if len(fn_matches) != 1:
        raise ParityCheckError("cannot uniquely locate `fn bin_op` in extract/")
    body = fn_matches[0][1]
    if not all(
        tok in body
        for tok in (
            "mir::BinOp::ShlUnchecked",
            "ir::BinOp::ShlUnchecked",
            "mir::BinOp::ShrUnchecked",
            "ir::BinOp::ShrUnchecked",
        )
    ):
        raise ParityCheckError("extract/ bin_op unchecked shift wiring mismatch")
    return {"construct_count": len(cs),
            "lean_toolchain": data.get("lean_toolchain")}


def check_lean_semantic_parity(
    repo_root: Path, *, lean_bin: Path, lean_root: Path,
    olean_dir: Path | None = None,
) -> dict[str, Any]:
    """Run Lean kernel semantic checks across Profile v1 and Profile v2."""
    with tempfile.TemporaryDirectory(prefix="anneal-parity-") as tmp:
        built = (tp := Path(tmp)) / "oleans"
        if olean_dir is None:
            compile_lean_modules(
                lean_bin, lean_root, CORE_SEMANTICS_MODULES, built
            )
        (probe := tp / "ParityProbe.lean").write_text(
            PARITY_PROBE_LEAN, encoding="utf-8"
        )
        _run_checked(
            [str(lean_bin), "-R", str(lean_root), str(probe)],
            cwd=lean_root, env=_lean_env(lean_bin, (olean_dir or built,)),
            label="lean ParityProbe",
        )
    return {"modules_checked": len(CORE_SEMANTICS_MODULES), "probe": "ok"}


def evaluate_litmus_results(
    scan_report: dict[str, Any], cases: list[dict[str, Any]]
) -> None:
    """Enforce exact three-way outcomes on litmus cases."""
    rules = {
        "SUPPORTED": lambda s, c, l: s and c and l,
        "CAPTURED_ONLY": lambda s, c, l: (not s) and c and (not l),
        "REFUSED": lambda s, c, l: (not s) and (not c) and (not l),
    }
    fns = scan_report.get("functions")
    if not cases or not isinstance(fns, list):
        raise ParityCheckError("missing litmus cases or scanner functions")
    by_name = {
        fn["def_path"].split("::")[-1]: fn for fn in fns
        if isinstance(fn, dict) and isinstance(fn.get("def_path"), str)
    }
    seen: set[str] = set()
    for case in cases:
        name, exp = case["name"], case["expected"]
        if name in seen or (fn := by_name.get(name)) is None:
            raise ParityCheckError(f"invalid or missing case: {name}")
        seen.add(name)
        if (check := rules.get(exp)) is None:
            raise ParityCheckError(f"unknown expectation: {exp}")
        adm = fn.get("transitive_admissible")
        if not isinstance(adm, bool) or not check(
            adm, bool(case["captured"]), bool(case["lean_admitted"])
        ):
            raise ParityCheckError(f"3-way mismatch on {name}: {case}")


def _resolve_full_env(
    driver: str | None, capture: str | None, sysroot: str | None,
    *, repo_root: Path = REPO_ROOT,
) -> tuple[Path, Path, Path]:
    bins = []
    for cand, key, lbl in (
        (driver, "ANNEAL_CORPUS_SCAN_DRIVER", "driver"),
        (capture, "ANNEAL_RUSTC_CAPTURE", "capture"),
    ):
        if not (val := cand or os.environ.get(key)):
            raise ParityUsageError(f"--{lbl} / {key} required in full mode")
        if not _exec_file(p := Path(val).resolve()):
            raise ParityUsageError(f"{lbl} binary not executable: {p}")
        bins.append(p)
    if sr_cand := (sysroot or os.environ.get("ANNEAL_RUST_SYSROOT")):
        sr = Path(sr_cand).resolve()
    else:
        pin = _load_json(path=repo_root / "ci/miri_oracle_pin.json")
        ch = pin.get("rustc_toolchain_channel")
        if not isinstance(ch, str) or not ch.strip():
            raise ParityCheckError("invalid rustc_toolchain_channel in pin")
        ch = ch.strip()
        try:
            proc = subprocess.run(
                ["rustc", f"+{ch}", "--print", "sysroot"],
                capture_output=True, text=True, check=False,
            )
        except OSError as exc:
            raise ParityUsageError(f"cannot invoke rustc +{ch}: {exc}") from exc
        if proc.returncode != 0:
            raise ParityUsageError(f"cannot resolve {ch} sysroot")
        sr = Path(proc.stdout.strip()).resolve()
    if not (sr / "lib").is_dir():
        raise ParityUsageError(f"invalid nightly sysroot: {sr}")
    return bins[0], bins[1], sr


def _verify_captured(
    lean_bin: Path, lean_root: Path, base_ol: Path, cap_dir: Path,
    expr: str, tactic: str,
) -> None:
    if not (cap_src := cap_dir / "Captured.lean").is_file():
        raise ParityCheckError(f"missing Captured.lean in {cap_dir}")
    (cap_ol := cap_dir / "oleans").mkdir(parents=True, exist_ok=True)
    env = _lean_env(lean_bin, (cap_ol, base_ol))
    _run_checked([
        str(lean_bin), "-R", str(cap_dir), "-o",
        str(cap_ol / "Captured.olean"), str(cap_src),
    ], cwd=lean_root, env=env, label=f"lean build {cap_dir.name}")
    (chk := cap_dir / "CheckLitmus.lean").write_text(
        "prelude\nimport Init.NotationExtra\nimport Init.Data.BitVec.BasicAux\n"
        "import Captured\nimport Trusted.MirSemantics.Boundary\n"
        "set_option autoImplicit false\nopen Trusted.MirAst "
        f"Trusted.MirSemantics\ntheorem check_litmus : {expr} := {tactic}\n",
        encoding="utf-8",
    )
    _run_checked([str(lean_bin), "-R", str(cap_dir), str(chk)],
                 cwd=lean_root, env=env, label=f"lean verify {cap_dir.name}")


def check_full_parity(
    repo_root: Path, *, lean_bin: Path, lean_root: Path, driver_bin: Path,
    capture_bin: Path, sysroot: Path, olean_dir: Path | None = None,
) -> dict[str, Any]:
    """Run live scanner, rustc-capture, and Lean checks on litmus cases."""
    ld = os.environ.get("LD_LIBRARY_PATH")
    rustc_bin, lib = sysroot / "bin" / "rustc", str(sysroot / "lib")
    tool_env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"),
                "LD_LIBRARY_PATH": f"{lib}:{ld}" if ld else lib}
    target = "x86_64-unknown-linux-gnu"
    if rustc_bin.is_file():
        try:
            vv = subprocess.run([str(rustc_bin), "-vV"],
                                capture_output=True, text=True)
        except OSError as exc:
            raise ParityUsageError(f"rustc -vV failed: {exc}") from exc
        if vv.returncode != 0:
            raise ParityUsageError(f"rustc -vV failed: {vv.stderr.strip()}")
        target = next((ln[6:].strip() for ln in vv.stdout.splitlines()
                       if ln.startswith("host: ")), target)
    specs = (
        ("litmus_xor", "SUPPORTED", "(match Captured.program.bodies with"
         " | [b] => BodyStaticAdmitted Captured.program b | _ => false)"
         " = true", "rfl", True),
        ("litmus_slice_len", "SUPPORTED", "(match Captured.program.bodies with"
         " | [b] => BodyStaticAdmittedV2 Captured.program b | _ => false)"
         " = true", "rfl", True),
        ("litmus_calls_safe", "SUPPORTED",
         "Captured.program.mirProfileVersion = 1 ∧ (match Captured.program"
         ".bodies with | [b, c] => BodyStaticAdmitted Captured.program b"
         " = true ∧ bodyCallAdmittedV2 c = true | _ => False)",
         "⟨rfl, ⟨rfl, rfl⟩⟩", True),
        ("litmus_calls_unsafe", "CAPTURED_ONLY",
         "Captured.program.mirProfileVersion = 1 ∧ (match Captured.program"
         ".bodies with | [b, ce] => BodyStaticAdmitted Captured.program b"
         " = false ∧ bodyCallAdmittedV2 ce = false | _ => False) ∧ (match"
         " initState Captured.program { args := [.scalar ⟨.i32, false,"
         " BitVec.ofNat 128 0⟩] } with | .error .unsupported => True"
         " | _ => False)", "⟨rfl, ⟨rfl, rfl⟩, trivial⟩", False),
        ("litmus_float_refused", "REFUSED", "", "", False),
    )
    with tempfile.TemporaryDirectory(prefix="anneal-full-parity-") as tmp:
        (src := (root := Path(tmp)) / "lib.rs").write_text(LITMUS_CRATE_SRC)
        _run_checked([
            str(driver_bin), str(src), "--crate-name=litmus",
            "--crate-type=lib", "--edition=2024", f"--sysroot={sysroot}",
            f"--target={target}", "--out-dir", str(root),
        ], cwd=root, label="anneal-corpus-scan-driver", env={
            **tool_env, "CARGO_MANIFEST_DIR": str(root),
            "ANNEAL_CORPUS_SCAN_RUSTC": str(rustc_bin),
            "ANNEAL_CORPUS_SCAN_OUT": str(scan_out := root / "scan.json"),
            "ANNEAL_CORPUS_SCAN_STOP": "1",
        })
        scan_report = _load_json(path=scan_out)
        base_ol = olean_dir or (root / "base_oleans")
        if olean_dir is None:
            compile_lean_modules(lean_bin, lean_root,
                                 CORE_SEMANTICS_MODULES, base_ol)
        outcomes: list[dict[str, Any]] = []
        cap_base = [
            str(capture_bin), "capture", "--crate-root", str(src),
            "--crate-name", "litmus", "--crate-type", "lib", "--edition",
            "2024", "--target", target, "--sysroot", str(sysroot),
            "--source-file", str(src),
        ]
        for name, expected, prop, tactic, admit in specs:
            cap = subprocess.run([
                *cap_base, "--select", name,
                "--out-dir", str(cap_dir := root / f"cap_{name}"),
            ], cwd=root, env=tool_env, capture_output=True, text=True)
            captured, lean_ok = cap.returncode == 0, False
            if captured and prop:
                _verify_captured(lean_bin, lean_root, base_ol,
                                 cap_dir, prop, tactic)
                lean_ok = admit
            elif not captured:
                err = (cap.stderr or cap.stdout).strip()[:200]
                if expected != "REFUSED" or cap.returncode != 1 or _load_json(
                    raw=cap.stdout or "{}"
                ).get("status") != "unsupported":
                    raise ParityCheckError(f"{name}: rc={cap.returncode} {err}")
            outcomes.append({"name": name, "expected": expected,
                             "captured": captured, "lean_admitted": lean_ok})
        evaluate_litmus_results(scan_report, outcomes)
    return {"litmus_cases": outcomes}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mode", choices=("lean-semantic", "full"),
                    default="lean-semantic")
    for fl in ("--repo-root", "--taxonomy", "--lean-root", "--olean-dir"):
        ap.add_argument(fl, type=Path, default=REPO_ROOT if fl == "--repo-root" else None)
    for fl in ("--lean", "--driver", "--capture", "--rust-sysroot"):
        ap.add_argument(fl, default=None)
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    try:
        if a.repo_root.is_symlink():
            raise ParityCheckError(
                f"expected regular directory, got symlink {a.repo_root}"
            )
        rr = Path(os.path.abspath(a.repo_root))
        lr = (a.lean_root or (rr / "trusted/lean")).resolve()
        ol = a.olean_dir.resolve() if a.olean_dir is not None else None
        raw_tx = a.taxonomy if a.taxonomy is not None else (rr / TAXONOMY_REL)
        if not raw_tx.is_absolute() and lockstep._has_symlink_component(
            Path(os.path.abspath(".")), str(raw_tx)
        ):
            raise ParityCheckError(
                f"symlink component in taxonomy path: {raw_tx}"
            )
        tx = Path(os.path.abspath(raw_tx))
        lb = resolve_lean_bin(rr, a.lean)
        fe = (_resolve_full_env(a.driver, a.capture, a.rust_sysroot, repo_root=rr)
              if a.mode == "full" else None)
        kw: dict[str, Any] = {"lean_bin": lb, "lean_root": lr, "olean_dir": ol}
        res = {"ok": True, "mode": a.mode, **check_taxonomy_and_capture_parity(rr, tx),
               **check_lean_semantic_parity(rr, **kw)}
        if fe is not None:
            res.update(check_full_parity(
                rr, driver_bin=fe[0], capture_bin=fe[1], sysroot=fe[2], **kw))
    except (ParityUsageError, ParityCheckError) as exc:
        out = json.dumps({"ok": False, "error": str(exc)}, sort_keys=True)
        print(out if a.json else f"corpus-scan parity: {exc}",
              file=sys.stdout if a.json else sys.stderr)
        return 2 if isinstance(exc, ParityUsageError) else 1
    msg = f"corpus-scan parity ({a.mode}): OK ({res['construct_count']})"
    print(json.dumps(res, sort_keys=True) if a.json else msg)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
