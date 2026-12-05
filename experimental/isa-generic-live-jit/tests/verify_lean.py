#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Local Lean 4 kernel verifier for experimental/isa-generic-live-jit.

Compiles the minimal dependency closure from `trusted/lean/` and `theory/`
(or reuses a prebuilt `--olean-cache` directory), builds every Milestone 0
Lean module under `experimental/isa-generic-live-jit/lean/`, enforces
`.olean` size ceilings (`< 1.0 MiB`), runs `Audit.lean` (zero `_sparseCasesOn`,
zero `._unsafe_rec`, zero `sorryAx`, exact axiom bounds), and verifies that
every negative control under `Neg/` fails Lean typechecking.
"""

from __future__ import annotations

import argparse
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

SLUG_ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_REPO_ROOT = SLUG_ROOT.parent.parent
LEAN_SRC_ROOT = SLUG_ROOT / "lean"
MAX_OLEAN_BYTES = 1024 * 1024  # 1.0 MiB budget per module

CLOSURE_MODULES: tuple[tuple[str, str], ...] = (
    ("trusted/lean", "Trusted/Framework.lean"),
    ("trusted/lean", "Trusted/MirAst/Types.lean"),
    ("trusted/lean", "Trusted/MirAst/Places.lean"),
    ("trusted/lean", "Trusted/MirAst/Rvalues.lean"),
    ("trusted/lean", "Trusted/MirAst/Statements.lean"),
    ("trusted/lean", "Trusted/MirAst/Terminators.lean"),
    ("trusted/lean", "Trusted/MirAst/Body.lean"),
    ("trusted/lean", "Trusted/MirAst.lean"),
    ("trusted/lean", "Trusted/MirModel.lean"),
    ("theory", "Anneal/Framework/StepWp.lean"),
    ("trusted/lean", "Trusted.lean"),
    ("trusted/lean", "Trusted/MirSemantics/Ops.lean"),
    ("trusted/lean", "Trusted/MirSemantics/Enum.lean"),
    ("trusted/lean", "Trusted/MirSemantics/Layout.lean"),
    ("trusted/lean", "Trusted/MirSemantics/Memory.lean"),
    ("trusted/lean", "Trusted/MirSemantics/Bytes.lean"),
    ("trusted/lean", "Trusted/MirSemantics/CoreContracts.lean"),
    ("trusted/lean", "Trusted/MirSemantics/AllocContracts.lean"),
    ("trusted/lean", "Trusted/MirSemantics/State.lean"),
    ("trusted/lean", "Trusted/MirSemantics/Step.lean"),
    ("trusted/lean", "Trusted/MirSemantics/Boundary.lean"),
    ("trusted/lean", "Trusted/MirSemantics/CanaryFixtures.lean"),
    ("trusted/lean", "Trusted/MirSemantics/Contract.lean"),
    ("trusted/lean", "Trusted/MirSemantics.lean"),
    ("theory", "Anneal/ClassicalEm.lean"),
    ("theory", "Anneal/MirTotal/Ops.lean"),
    ("theory", "Anneal/Core/SpecRealizability.lean"),
    ("theory", "Anneal/LinearArith.lean"),
    ("theory", "Anneal/BitTrieLrat.lean"),
    ("theory", "Anneal/Hybrid.lean"),
    ("theory", "Anneal/InitLemmas.lean"),
    ("theory", "Anneal/NatBitwise.lean"),
    ("theory", "Anneal/Backend/Rules.lean"),
    ("theory", "Anneal/Backend/CtxFact.lean"),
)

MOD_PREFIX_PARTS = ("Experimental", "IsaGenericLiveJit")

EXP_MODULES: tuple[str, ...] = (
    "IsaCore/Outcome.lean",
    "IsaCore/OpDesc.lean",
    "IsaCore/EffectTree.lean",
    "IsaCore/Spec.lean",
    "IsaCore.lean",
    "Generic.lean",
    "Riscv.lean",
    "RiscvStencil.lean",
    "X86_64.lean",
    "X86_64Stencil.lean",
    "AArch64.lean",
    "AArch64Stencil.lean",
    "Arm32.lean",
    "Arm32Stencil.lean",
)

AUDIT_MODULE = "Audit.lean"

EXPECTED_NEGATIVES: tuple[tuple[str, str, str], ...] = (
    ("NegCfiClobber.lean", "antiVacuity", "Application type mismatch"),
    ("NegMisaligned.lean", "slotsValid", "Tactic `decide` proved that the proposition"),
    ("NegNoAntiVac.lean", "antiVacuity", "Fields missing: `antiVacuity`"),
    ("NegNoDiv.lean", "noDiv", "Missing cases:"),
    ("NegOutOfBounds.lean", "slotsValid", "Tactic `decide` proved that the proposition"),
    ("NegOverlap.lean", "slotsValid", "Tactic `decide` proved that the proposition"),
    ("NegPartialOverlap.lean", "slotsValid", "Tactic `decide` proved that the proposition"),
    ("NegUnsorted.lean", "slotsValid", "Tactic `decide` proved that the proposition"),
    ("NegVacuousEntry.lean", "antiVacuity", "Application type mismatch"),
    ("NegVacuousSide.lean", "antiVacuity", "Application type mismatch"),
    ("NegWrongDir.lean", "refines", "Application type mismatch"),
    ("NegWrongDirStmt.lean", "refines", "Application type mismatch"),
)


def _find_lean(repo_root: pathlib.Path, explicit: str | None) -> str:
    if explicit:
        return explicit
    tc_file = repo_root / "trusted" / "lean" / "lean-toolchain"
    if tc_file.is_file():
        tc = tc_file.read_text(encoding="utf-8").strip()
        mangled = tc.replace("/", "--").replace(":", "---")
        cand = pathlib.Path.home() / ".elan" / "toolchains" / mangled / "bin" / "lean"
        if cand.is_file():
            return str(cand)
    found = shutil.which("lean")
    if found:
        return found
    raise FileNotFoundError("could not locate Lean executable; pass --lean PATH")


def _wrap_lean_cmd(lean_bin: str, args: list[str], use_wrapper: bool) -> list[str]:
    if use_wrapper:
        wrapper = shutil.which("anneal-lean-run")
        if wrapper:
            return [wrapper, "--mode", "file", "--", lean_bin, *args]
    return [lean_bin, *args]


def _run_lean(
    lean_bin: str,
    root: pathlib.Path,
    rel: str,
    lean_path: str,
    *,
    out_olean: pathlib.Path | None = None,
    use_wrapper: bool = True,
) -> tuple[int, str, float]:
    args = ["-R", "."]
    if out_olean is not None:
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        args.extend(["-o", str(out_olean)])
    args.append(rel)
    cmd = _wrap_lean_cmd(lean_bin, args, use_wrapper)
    env = dict(os.environ, LEAN_PATH=lean_path)
    t0 = time.monotonic()
    proc = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True)
    dt = time.monotonic() - t0
    return proc.returncode, (proc.stdout + proc.stderr), dt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--repo-root",
        type=pathlib.Path,
        default=DEFAULT_REPO_ROOT,
        help="Anneal repository root (default: inferred from script location)",
    )
    parser.add_argument(
        "--olean-cache",
        type=pathlib.Path,
        default=None,
        help="Optional read-only directory containing prebuilt Trusted/Anneal oleans",
    )
    parser.add_argument(
        "--lean",
        default=None,
        help="Explicit path to the Lean binary",
    )
    parser.add_argument(
        "--no-wrapper",
        action="store_true",
        help="Invoke lean directly without anneal-lean-run",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    lean_bin = _find_lean(repo_root, args.lean)
    use_wrapper = not args.no_wrapper

    with tempfile.TemporaryDirectory(prefix="isa-jit-lean-") as tmpdir:
        tmp_path = pathlib.Path(tmpdir)
        tmp_oleans = tmp_path / "oleans"
        tmp_oleans.mkdir(parents=True, exist_ok=True)
        stage_src_root = tmp_path / "src"
        stage_mod_dir = stage_src_root.joinpath(*MOD_PREFIX_PARTS)
        shutil.copytree(LEAN_SRC_ROOT, stage_mod_dir)
        mod_rel_prefix = pathlib.PurePosixPath(*MOD_PREFIX_PARTS)

        path_parts = [str(tmp_oleans)]
        if args.olean_cache is not None:
            path_parts.append(str(args.olean_cache.resolve()))
        lean_path = os.pathsep.join(path_parts)

        # Build any missing closure modules.
        for base_rel, mod_rel in CLOSURE_MODULES:
            olean_rel = pathlib.Path(mod_rel).with_suffix(".olean")
            if args.olean_cache is not None and (args.olean_cache / olean_rel).is_file():
                continue
            out_olean = tmp_oleans / olean_rel
            rc, out, dt = _run_lean(
                lean_bin,
                repo_root / base_rel,
                mod_rel,
                lean_path,
                out_olean=out_olean,
                use_wrapper=use_wrapper,
            )
            print(f"[closure] rc={rc} {dt:5.1f}s {mod_rel}", flush=True)
            if rc != 0:
                print(out, file=sys.stderr)
                return 1

        # Build all positive Milestone 0 modules and enforce < 1.0 MiB ceiling.
        for short_rel in EXP_MODULES:
            mod_rel = str(mod_rel_prefix / short_rel)
            out_olean = tmp_oleans / pathlib.Path(mod_rel).with_suffix(".olean")
            rc, out, dt = _run_lean(
                lean_bin,
                stage_src_root,
                mod_rel,
                lean_path,
                out_olean=out_olean,
                use_wrapper=use_wrapper,
            )
            size_b = out_olean.stat().st_size if out_olean.is_file() else 0
            size_mib = size_b / (1024 * 1024)
            print(
                f"[build]   rc={rc} {dt:5.1f}s {size_mib:6.3f} MiB {short_rel}",
                flush=True,
            )
            if rc != 0:
                print(out, file=sys.stderr)
                return 1
            if size_b >= MAX_OLEAN_BYTES:
                print(
                    f"FAIL: {short_rel} olean size {size_b} B >= {MAX_OLEAN_BYTES} B",
                    file=sys.stderr,
                )
                return 1

        # Run kernel audit (axioms, _sparseCasesOn, _unsafe_rec, sorryAx).
        audit_rel = str(mod_rel_prefix / AUDIT_MODULE)
        rc, out, dt = _run_lean(
            lean_bin,
            stage_src_root,
            audit_rel,
            lean_path,
            out_olean=None,
            use_wrapper=use_wrapper,
        )
        print(f"[audit]   rc={rc} {dt:5.1f}s {AUDIT_MODULE}", flush=True)
        if out.strip():
            print(out.strip())
        if rc != 0:
            return 1

        # Verify every negative control fails for the expected reason.
        for fname, expected_tag, expected_err in EXPECTED_NEGATIVES:
            mod_rel = str(mod_rel_prefix / "Neg" / fname)
            rc, out, dt = _run_lean(
                lean_bin,
                stage_src_root,
                mod_rel,
                lean_path,
                out_olean=None,
                use_wrapper=use_wrapper,
            )
            if rc == 0:
                print(
                    f"FAIL: negative control {fname} unexpectedly passed!",
                    file=sys.stderr,
                )
                return 1
            if expected_err not in out:
                print(
                    f"FAIL: negative control {fname} failed without expected error "
                    f"{expected_err!r}:\n{out}",
                    file=sys.stderr,
                )
                return 1
            first_err = next(
                (ln for ln in out.splitlines() if "error:" in ln),
                out.splitlines()[0] if out.splitlines() else "(no output)",
            )
            print(
                f"[neg]     rc={rc} {dt:5.1f}s EXPECTED_FAIL ({expected_tag}) {fname}: {first_err}",
                flush=True,
            )

    print("LEAN_MILESTONE0_VERIFY=OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
