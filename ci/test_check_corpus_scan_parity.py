#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_corpus_scan_parity.py`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import check_corpus_scan_parity as parity  # noqa: E402

REPO_ROOT = _CI_DIR.parent
SCRIPT = _CI_DIR / "check_corpus_scan_parity.py"
SUBSET_FILES = (
    "trusted/lean/Trusted.lean", "trusted/lean/lean-toolchain",
    "trusted/rustc-capture/src/ir/rvalues.rs",
    "trusted/rustc-capture/src/extract/rvalues.rs",
    "tools/anneal-corpus-scan/canonical_taxonomy_v1.json",
    "ci/miri_oracle_pin.json",
)
MOCK_DRV = (
    "import json, os, pathlib\n"
    "fns = [{'def_path': n, 'transitive_admissible': n in ('litmus_xor',"
    " 'litmus_slice_len', 'litmus_calls_safe')} for n in ('litmus_xor',"
    " 'litmus_slice_len', 'litmus_calls_safe', 'litmus_calls_unsafe',"
    " 'litmus_float_refused')]\n"
    "pathlib.Path(os.environ['ANNEAL_CORPUS_SCAN_OUT']).write_text("
    "json.dumps({'functions': fns}))"
)
MOCK_CAP = """import json, pathlib, sys
a = sys.argv[1:]
s, o = a[a.index('--select') + 1], pathlib.Path(a[a.index('--out-dir') + 1])
o.mkdir(parents=True, exist_ok=True)
if s == 'litmus_float_refused':
    print(json.dumps({'status': 'unsupported'})); sys.exit(1)
call = s in ('litmus_calls_safe', 'litmus_calls_unsafe')
v, ty = ((2, '.ref .shared (.slice (.int .i32 false))')
         if s == 'litmus_slice_len' else (1, '.int .i32 false'))
tr = ('.call 1 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 0) .continue_'
      if call else '.return_')
c = (', { argumentCount := 1, isUnsafe := '
     + ('true' if s == 'litmus_calls_unsafe' else 'false')
     + f', locals := [{ty}, {ty}], basicBlocks := [{{ statements := [], '
       'terminator := .return_, cleanup := false }], identity := "c" }'
     if call else '')
(o / 'Captured.lean').write_text(
    'module\\nprelude\\npublic import Trusted.MirAst\\n@[expose] public section'
    '\\nnamespace Captured\\ndef b0 : Trusted.MirAst.Body := {{ argumentCount'
    ' := 1, isUnsafe := false, locals := [{0}, {0}], basicBlocks := [{{ '
    'statements := [], terminator := {1}, cleanup := false }}], identity := "x"'
    ' }}\\ndef program : Trusted.MirAst.Program := {{ pointerWidthBits := 64,'
    ' mirProfileVersion := {2}, scope := .unit, entryDefId := 0, bodies :='
    ' [b0{3}] }}\\nend Captured\\nend'.format(ty, tr, v, c))"""


def _copy_subset(dst: Path) -> None:
    shutil.copytree(REPO_ROOT / "trusted/lean/Trusted",
                    dst / "trusted/lean/Trusted")
    for rel in SUBSET_FILES:
        (dst / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(REPO_ROOT / rel, dst / rel)


def _write_exec(path: Path, body: str) -> None:
    path.write_text(f"#!{sys.executable}\n{body}\n", encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)


class CheckCorpusScanParityTests(unittest.TestCase):
    """Verify semantic parity checks catch drift across all three stages."""

    lean_bin: Path
    base_oleans: Path

    @classmethod
    def setUpClass(cls) -> None:
        cls.lean_bin = parity.resolve_lean_bin(REPO_ROOT)
        cls._tmp = tempfile.TemporaryDirectory(prefix="anneal-parity-base-")
        cls.addClassCleanup(cls._tmp.cleanup)
        cls.base_oleans = Path(cls._tmp.name)
        parity.compile_lean_modules(
            cls.lean_bin, REPO_ROOT / "trusted/lean",
            parity.CORE_SEMANTICS_MODULES, cls.base_oleans,
        )

    def _run_cli(self, args: list[str], *, env: dict[str, str] | None = None,
                 cwd: Path = REPO_ROOT):
        return subprocess.run(
            [sys.executable, "-I", "-B", str(SCRIPT), *args],
            cwd=str(cwd), env=env, capture_output=True, text=True,
        )

    def test_live_and_scrubbed_env_lean_semantic_mode(self) -> None:
        lr = str(REPO_ROOT / "trusted/lean")
        expected_count = json.loads(
            (REPO_ROOT / parity.TAXONOMY_REL).read_text(encoding="utf-8")
        )["total_constructs"]
        self.assertGreaterEqual(expected_count, 100)
        for extra, env in (
            ([], None), (["--lean-root", lr], None),
            (["--lean", str(self.lean_bin)], {"PATH": "/usr/bin:/bin"}),
        ):
            p = self._run_cli(
                ["--mode", "lean-semantic", "--olean-dir",
                 str(self.base_oleans), "--json", *extra], env=env)
            self.assertEqual(p.returncode, 0, p.stderr or p.stdout)
            d = json.loads(p.stdout)
            self.assertEqual(
                (d["ok"], d["construct_count"]), (True, expected_count)
            )

    def test_lean_semantic_mutations_rejected(self) -> None:
        def after(mod: str) -> tuple[str, ...]:
            return parity.CORE_SEMANTICS_MODULES[
                parity.CORE_SEMANTICS_MODULES.index(mod) :
            ]

        mutants = (
            ("bitxor", "trusted/lean/Trusted/MirSemantics/Ops.lean",
             "      | .bitXor =>\n        let lb := truncateBits w l.bits\n"
             "        let rb := truncateBits r.width r.bits\n"
             "        .ok (.scalar ⟨w, s, truncateBits w (bvXor lb rb)⟩)",
             "      | .bitXor => .error .unsupported",
             after("Trusted/MirSemantics/Ops")),
            ("v1_unsafe", "trusted/lean/Trusted/MirSemantics/State.lean",
             "      | some calleeBody =>\n        !calleeBody.isExternal &&\n"
             "          !calleeBody.isUnsafe &&",
             "      | some calleeBody =>\n        !calleeBody.isExternal &&\n"
             "          true &&", after("Trusted/MirSemantics/State")),
            ("v2_unsafe",
             "trusted/lean/Trusted/MirSemantics/Step/CallsTermV2.lean",
             "noncomputable def bodyCallAdmittedV2 (callee : Body) : Bool :=\n"
             "  !callee.isExternal &&\n    !callee.isUnsafe &&",
             "noncomputable def bodyCallAdmittedV2 (callee : Body) : Bool :=\n"
             "  !callee.isExternal &&\n    true &&",
             after("Trusted/MirSemantics/Step/CallsTermV2")),
            ("unwind",
             "trusted/lean/Trusted/MirSemantics/Step/CallsTermV2.lean",
             "  | .unwindResume | .call _ _ _ _ _ | .callNe _ _ _ _ _\n"
             "  | .callVia _ _ _ _ _ _ | .unsupported =>\n"
             "    .fault .unsupported",
             "  | .unwindResume | .call _ _ _ _ _ | .callNe _ _ _ _ _\n"
             "  | .callVia _ _ _ _ _ _ | .unsupported =>\n"
             "    .done (.aborted callerMem)",
             after("Trusted/MirSemantics/Step/CallsTermV2")),
            ("v2_mix", "trusted/lean/Trusted/MirSemantics/Boundary.lean",
             "    !bodyMixesRefsAndRawPtrsV2 body &&", "    true &&",
             after("Trusted/MirSemantics/Boundary")),
        )
        for name, rel, target, repl, mods in mutants:
            with self.subTest(mutant=name), tempfile.TemporaryDirectory() as t:
                _copy_subset(root := Path(t) / "repo")
                self.assertIn(target, src := (mf := root / rel).read_text())
                mf.write_text(src.replace(target, repl, 1), "utf-8")
                shutil.copytree(self.base_oleans, ol := Path(t) / "oleans")
                parity.compile_lean_modules(
                    self.lean_bin, lr := root / "trusted/lean", mods, ol)
                with self.assertRaises(parity.ParityCheckError):
                    parity.check_lean_semantic_parity(
                        root, lean_bin=self.lean_bin, lean_root=lr,
                        olean_dir=ol)

    def test_taxonomy_and_ir_extractor_drift_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as t:
            _copy_subset(r1 := Path(t) / "r1")
            d = json.loads((tax := r1 / parity.TAXONOMY_REL).read_text())
            for item in d["constructs"]:
                if item["id"] == "binop_shl_shr_unchecked":
                    item["status"] = "FAIL_CLOSED_REFUSED"
                    item["admissible_for_coverage"] = False
            tax.write_text(json.dumps(d), "utf-8")
            with self.assertRaises(parity.ParityCheckError):
                parity.check_taxonomy_and_capture_parity(r1, tax)
            _copy_subset(r2 := Path(t) / "r2")
            (ir := r2 / "trusted/rustc-capture/src/ir/rvalues.rs").write_text(
                ir.read_text().replace("    ShlUnchecked,\n", "", 1))
            with self.assertRaises(parity.ParityCheckError):
                parity.check_taxonomy_and_capture_parity(
                    r2, r2 / parity.TAXONOMY_REL)
            _copy_subset(r2b := Path(t) / "r2b")
            (ext := r2b / "trusted/rustc-capture/src/extract/rvalues.rs").write_text(
                ext.read_text().replace(
                    "        mir::BinOp::ShlUnchecked => ir::BinOp::ShlUnchecked,\n",
                    "", 1))
            with self.assertRaises(parity.ParityCheckError):
                parity.check_taxonomy_and_capture_parity(
                    r2b, r2b / parity.TAXONOMY_REL)
            _copy_subset(r3 := Path(t) / "r3")
            tax3 = r3 / parity.TAXONOMY_REL
            real_tax = r3 / "real_taxonomy.json"
            tax3.replace(real_tax)
            tax3.symlink_to("../../real_taxonomy.json")
            self.assertTrue(tax3.is_symlink() and tax3.is_file())
            rel_tax_str = f"r3/{parity.TAXONOMY_REL}"
            for args in (
                ["--mode", "lean-semantic", "--repo-root", "r3",
                 "--lean", str(self.lean_bin),
                 "--olean-dir", str(self.base_oleans), "--json"],
                ["--mode", "lean-semantic", "--repo-root", str(r3),
                 "--taxonomy", str(tax3), "--lean", str(self.lean_bin),
                 "--olean-dir", str(self.base_oleans), "--json"],
                ["--mode", "lean-semantic", "--repo-root", str(r3),
                 "--taxonomy", rel_tax_str, "--lean", str(self.lean_bin),
                 "--olean-dir", str(self.base_oleans), "--json"],
            ):
                p = self._run_cli(args, cwd=Path(t))
                self.assertEqual(p.returncode, 1, p.stdout or p.stderr)
                self.assertFalse(json.loads(p.stdout)["ok"])
            ok_rel = self._run_cli(
                ["--mode", "lean-semantic", "--repo-root", str(r3),
                 "--taxonomy", "r3/real_taxonomy.json",
                 "--lean", str(self.lean_bin),
                 "--olean-dir", str(self.base_oleans), "--json"],
                cwd=Path(t),
            )
            self.assertEqual(ok_rel.returncode, 0, ok_rel.stdout or ok_rel.stderr)
            self.assertTrue(json.loads(ok_rel.stdout)["ok"])
            tax3.unlink()
            real_tax.replace(tax3)
            scan_dir = r3 / "tools/anneal-corpus-scan"
            moved_dir = r3 / "tools/anneal-corpus-scan-real"
            scan_dir.rename(moved_dir)
            scan_dir.symlink_to("anneal-corpus-scan-real")
            p_dir = self._run_cli(
                ["--mode", "lean-semantic", "--repo-root", str(r3),
                 "--lean", str(self.lean_bin),
                 "--olean-dir", str(self.base_oleans), "--json"],
            )
            self.assertEqual(p_dir.returncode, 1, p_dir.stdout or p_dir.stderr)
            self.assertFalse(json.loads(p_dir.stdout)["ok"])

    def test_full_mode_validation_and_mocked_pipeline(self) -> None:
        missing = self._run_cli(["--mode", "full", "--lean", str(self.lean_bin),
                                 "--olean-dir", str(self.base_oleans)],
                                env={"PATH": "/usr/bin:/bin"})
        self.assertEqual(missing.returncode, 2, missing.stderr)
        ns = ("litmus_xor", "litmus_calls_unsafe", "litmus_float_refused")
        rep = {"functions": [
            {"def_path": n, "transitive_admissible": n == ns[0]} for n in ns]}
        good = [{"name": n, "expected": e, "captured": c, "lean_admitted": la}
                for n, e, c, la in ((ns[0], "SUPPORTED", True, True),
                                    (ns[1], "CAPTURED_ONLY", True, False),
                                    (ns[2], "REFUSED", False, False))]
        parity.evaluate_litmus_results(rep, good)
        for br, bc in (
            (rep, []),
            ({"functions": [{"def_path": ns[0],
                             "transitive_admissible": "false"}]}, [good[0]]),
            (rep, [*good[:2], {**good[2], "captured": True}]),
        ):
            with self.assertRaises(parity.ParityCheckError):
                parity.evaluate_litmus_results(br, bc)
        with tempfile.TemporaryDirectory() as t:
            ((sr := (root := Path(t)) / "sysroot") / "lib").mkdir(parents=True)
            (sr / "bin").mkdir(parents=True)
            _write_exec(drv := root / "driver", MOCK_DRV)
            _write_exec(cap := root / "capture", MOCK_CAP)
            no_rc = self._run_cli([
                "--mode", "full", "--lean", str(self.lean_bin), "--olean-dir",
                str(self.base_oleans), "--driver", str(drv), "--capture",
                str(cap), "--json",
            ], env={"PATH": str(sr / "bin")})
            self.assertEqual(no_rc.returncode, 2, no_rc.stderr or no_rc.stdout)
            self.assertFalse(json.loads(no_rc.stdout)["ok"])
            _copy_subset(cp := root / "repo")
            pin = cp / "ci/miri_oracle_pin.json"
            pd = json.loads(pin.read_text())
            pd["rustc_toolchain_channel"] = "nightly-9999-01-01"
            pin.write_text(json.dumps(pd))
            _write_exec(sr / "bin/rustc",
                        "import sys\nif sys.argv[1:] == ['-vV']:\n"
                        "  print('host: x86_64-unknown-linux-gnu')\n"
                        f"else: assert sys.argv[1] == '+nightly-9999-01-01'; print({str(sr)!r})")
            def rel(p: Path) -> str:
                return os.path.relpath(p, root)
            full_args = [
                "--mode", "full", "--repo-root", rel(cp), "--lean-root", rel(cp / "trusted/lean"),
                "--lean", rel(self.lean_bin), "--olean-dir", rel(self.base_oleans),
                "--driver", rel(drv), "--capture", rel(cap), "--json",
            ]
            proc = self._run_cli(full_args, env={"PATH": f"{sr / 'bin'}:/usr/bin:/bin"}, cwd=root)
            self.assertEqual(proc.returncode, 0, proc.stderr or proc.stdout)
            self.assertTrue(json.loads(proc.stdout)["ok"])
            r_sr = self._run_cli([*full_args, "--rust-sysroot", rel(sr)], cwd=root)
            self.assertEqual(r_sr.returncode, 0, r_sr.stderr or r_sr.stdout)


if __name__ == "__main__":
    unittest.main()
