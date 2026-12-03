# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""End-to-end live-Lean tests for `Anneal.Auto.LinCert`,
`Anneal.BitVec.getMsbD`, and `tools/anneal-auto/AnnealAuto.lean`.

Exercises:
1. `#print axioms` audit on `Anneal.Auto.LinCert`, `Anneal.Auto`,
   `Anneal.BitVec` `getMsbD` lemmas, and `Anneal.Auto.Canaries`
   (`{propext}`-only).
2. Definitional equality (`rfl`) between `Anneal.BitVec.getMsbD` and
   `Init.Data.BitVec.Basic`'s `BitVec.getMsbD`.
3. 10/10 residual benchmark VCs and 7/7 hand-restated obligations modeled on
   `zerocopy` proofs (`05_layout_add_scaled_metadata`,
   `08_byte_slice_split_at_unchecked`,
   `29_array_metadata_and_trailing_slice_bounds`) discharged under
   `anneal_auto (ceiling := propext)` with strictly `{propext}` axioms.
4. 12/12 false negative-control checks rejected with expected ceiling errors
   across `propext`, `quotsound`, and `full`.
5. Early axiom-ceiling gating controls (`propext` -> `quotsound` -> `full`,
   `Init.Data.BitVec.Basic` `&&&`/`|||`/`~~~` `Quot.sound` detection, and
   `using [...]` hint ceiling gating).
6. Focused sibling-goal preservation and post-tactic metavariable ceiling
   gating.
7. Core `Lean.addDecl` deferred certificate positive + negative kernel-replay
   controls (`addDeferredEqThm` + `replayDiffCheck`).
"""

from __future__ import annotations

import contextlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

_CI_DIR = Path(__file__).resolve().parent
_ANNEAL_ROOT = _CI_DIR.parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

from anneal_ci_lib import DEFAULT_TOOL_ENV_SPECS, env_tool  # noqa: E402
from audit_spec import LeanSandbox, SandboxUnavailable  # noqa: E402
from prebuild_bundled_oleans import CANONICAL_COMPILE_FLAGS  # noqa: E402

_IMPORT_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$"
)
_SPURIOUS_ERROR_MARKERS = (
    "unknown module prefix",
    "unknown package",
    "unknown identifier",
    "unexpected token",
    "invalid import",
    "file not found",
)

RESIDUAL_BENCHMARK_VCS: list[tuple[str, str]] = [
    (
        "vc_zc05_mk_lt",
        "theorem vc_zc05_mk_lt (b m k : Nat) (hB : b + m * k < 2^64) : m * k < 2^64 := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_zc08_mid_lt",
        "theorem vc_zc08_mid_lt (mid len : Nat) (h1 : mid ≤ len) (h2 : len < Nat.pow 2 64) :\n"
        "    mid < Nat.pow 2 64 := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_zc08_split_bounds",
        "theorem vc_zc08_split_bounds (base mid len total : Nat)\n"
        "    (h1 : mid ≤ len) (h2 : base + len ≤ total) :\n"
        "    base + mid + (len - mid) ≤ total := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_sub_bounds_equiv",
        "theorem vc_sub_bounds_equiv (base len limit : Nat) (hLe : base ≤ limit) :\n"
        "    (len ≤ limit - base) ↔ (base + len ≤ limit) := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_stride_slot_range",
        "theorem vc_stride_slot_range (slot : Nat) (hSlot : slot < 512) :\n"
        "    slot * 8 + 8 ≤ 4096 := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_stride_slot_inbounds",
        "theorem vc_stride_slot_inbounds (base slot total : Nat)\n"
        "    (hSlot : slot < 512) (hBase : base + 4096 ≤ total) :\n"
        "    base + slot * 8 + 8 ≤ total := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_stride_aligned",
        "theorem vc_stride_aligned (base slot : Nat) (hAlign : base % 8 = 0) :\n"
        "    (base + slot * 8) % 8 = 0 := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_bv64_mask_msb_preserved",
        "theorem vc_bv64_mask_msb_preserved (x : BitVec 64) :\n"
        "    Anneal.BitVec.getMsbD\n"
        "      (Anneal.BitVec.and\n"
        "        (Anneal.BitVec.or x (BitVec.ofNat 64 (1 <<< 63)))\n"
        "        (Anneal.BitVec.not (BitVec.ofNat 64 (1 <<< 1)))) 0 = true := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_record_slot_in_buf",
        "theorem vc_record_slot_in_buf (hitIdx count bufLen : Nat)\n"
        "    (hIdx : hitIdx < count) (hCap : count * 36 ≤ bufLen) :\n"
        "    hitIdx * 36 + 36 ≤ bufLen := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_signed_sum_range",
        "theorem vc_signed_sum_range (nbIn nbPend : Int)\n"
        "    (h1 : 0 ≤ nbIn) (h2 : nbIn ≤ 2147483647)\n"
        "    (h3 : 0 ≤ nbPend) (h4 : nbPend ≤ 192) :\n"
        "    nbIn + nbPend ≤ 2147483839 := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
]

ZEROCOPY_EXTRA_VCS: list[tuple[str, str]] = [
    (
        "vc_zc05_pow64_lt",
        "theorem vc_zc05_pow64_lt : Nat.pow 2 64 < Nat.pow 2 128 := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_zc05_int_nonneg",
        "theorem vc_zc05_int_nonneg (n : Nat) : ¬ (Int.ofNat n < 0) := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_zc05_not_ge_pow128",
        "theorem vc_zc05_not_ge_pow128 (n : Nat) (h : n < 2^64) :\n"
        "    ¬ (Int.ofNat n ≥ 2^128) := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_zc05_nat_lt_of_int_le",
        "theorem vc_zc05_nat_lt_of_int_le (x N : Nat)\n"
        "    (h : Int.ofNat x ≤ Int.ofNat N) : x < N.succ := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_zc08_sub_lt",
        "theorem vc_zc08_sub_lt (mid len : Nat) (h : len < 2^64) :\n"
        "    len - mid < 2^64 := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_zc08_add_sub",
        "theorem vc_zc08_add_sub (mid len : Nat) (h : mid ≤ len) :\n"
        "    mid + (len - mid) = len := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
    (
        "vc_zc29_u64_toNat_lt",
        "theorem vc_zc29_u64_toNat_lt (x : BitVec 64) : x.toNat < 2^64 := by\n"
        "  anneal_auto (ceiling := propext)",
    ),
]

NEGATIVE_VCS: list[tuple[str, str]] = [
    (
        "neg_stride_off_by_one",
        "theorem neg_stride_off_by_one (slot : Nat) (hSlot : slot ≤ 512) :\n"
        "    slot * 8 + 8 ≤ 4096 := by\n"
        "  anneal_auto (ceiling := __CEIL__)",
    ),
    (
        "neg_bv64_cleared_bit_true",
        "theorem neg_bv64_cleared_bit_true (x : BitVec 64) :\n"
        "    Anneal.BitVec.getMsbD\n"
        "      (Anneal.BitVec.and\n"
        "        (Anneal.BitVec.or x (BitVec.ofNat 64 (1 <<< 63)))\n"
        "        (Anneal.BitVec.not (BitVec.ofNat 64 (1 <<< 1)))) 62 = true := by\n"
        "  anneal_auto (ceiling := __CEIL__)",
    ),
    (
        "neg_record_off_by_one",
        "theorem neg_record_off_by_one (hitIdx count bufLen : Nat)\n"
        "    (hIdx : hitIdx ≤ count) (hCap : count * 36 ≤ bufLen) :\n"
        "    hitIdx * 36 + 36 ≤ bufLen := by\n"
        "  anneal_auto (ceiling := __CEIL__)",
    ),
    (
        "neg_signed_sum_too_tight",
        "theorem neg_signed_sum_too_tight (nbIn nbPend : Int)\n"
        "    (h1 : 0 ≤ nbIn) (h2 : nbIn ≤ 2147483647)\n"
        "    (h3 : 0 ≤ nbPend) (h4 : nbPend ≤ 192) :\n"
        "    nbIn + nbPend ≤ 2147483838 := by\n"
        "  anneal_auto (ceiling := __CEIL__)",
    ),
]


def _pinned_lean_version() -> str:
    raw = (_ANNEAL_ROOT / "trusted/lean/lean-toolchain").read_text("utf-8").strip()
    return raw.split(":v", 1)[1] if ":v" in raw else raw.rsplit(":", 1)[-1]


def _scrubbed_lean_env(
    lean_bin: Path,
    lean_prefix: Path | None = None,
    olean_dirs: tuple[Path, ...] = (),
) -> dict[str, str]:
    """Return a minimal environment for sandboxed Lean subprocesses.

    Drops all host environment variables (GitHub Actions / OIDC tokens,
    `LD_LIBRARY_PATH`, and ambient `LEAN_*`/`LAKE_*`/`ELAN_*` state) so
    untrusted `tools/anneal-auto/` code cannot observe CI credentials or pick
    up ambient toolchain state.
    """
    env: dict[str, str] = {
        "PATH": f"{lean_bin.parent}:/usr/bin:/bin",
        "TMPDIR": "/tmp",
    }
    if lean_prefix is not None:
        parts = [str(d) for d in olean_dirs]
        parts.append(str(lean_prefix / "lib" / "lean"))
        env["LEAN_PATH"] = os.pathsep.join(parts)
    return env


def _lean_ro_mounts(
    lean_bin: Path, lean_prefix: Path | None = None
) -> list[Path]:
    """Return deduplicated absolute read-only bind mounts for a pinned Lean."""
    roots: list[Path] = []
    seen: set[Path] = set()
    candidates: list[Path] = [lean_bin.resolve().parent.parent]
    if lean_prefix is not None:
        candidates.append(lean_prefix.resolve())
    for cand in candidates:
        try:
            resolved = cand.resolve()
        except OSError:
            continue
        if resolved.is_absolute() and resolved.exists() and resolved not in seen:
            seen.add(resolved)
            roots.append(resolved)
    return roots


def _verify_lean_version(
    sandbox: LeanSandbox, cand: Path, expected_ver: str
) -> bool:
    try:
        ver = sandbox.run(
            [str(cand), "--version"],
            ro=_lean_ro_mounts(cand),
            rw=(),
            cwd=Path("/"),
            env=_scrubbed_lean_env(cand),
            timeout=5,
        )
        pat = rf"\bversion\s+{re.escape(expected_ver)}(?:[^0-9A-Za-z._-]|$)"
        return ver.returncode == 0 and bool(re.search(pat, ver.stdout))
    except (OSError, subprocess.SubprocessError):
        return False


def _find_pinned_lean(sandbox: LeanSandbox) -> Path | None:
    expected_ver = _pinned_lean_version()
    lean_env_names, lean_bundle_suffix = DEFAULT_TOOL_ENV_SPECS["lean"]
    if explicit := env_tool(lean_env_names, lean_bundle_suffix):
        if not (p := explicit.expanduser()).is_file():
            raise FileNotFoundError(f"Configured Lean binary not found: {p}")
        if not _verify_lean_version(sandbox, res := p.resolve(), expected_ver):
            raise RuntimeError(f"Configured Lean binary is not v{expected_ver}: {res}")
        return res
    home = Path.home()
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    cache = (Path(xdg).expanduser() if xdg else home / ".cache") / "anneal/toolchain"
    if cache.is_dir():
        entries = []
        for entry in cache.iterdir():
            cand = entry / "lean/bin/lean"
            with contextlib.suppress(OSError):
                if cand.is_file():
                    entries.append((entry.stat().st_mtime, cand.resolve()))
        for _, cand in sorted(entries, key=lambda item: item[0], reverse=True):
            if _verify_lean_version(sandbox, cand, expected_ver):
                return cand
    elan = home / f".elan/toolchains/leanprover--lean4---v{expected_ver}/bin/lean"
    if elan.is_file() and _verify_lean_version(sandbox, elan.resolve(), expected_ver):
        return elan.resolve()
    if found := shutil.which("lean"):
        if _verify_lean_version(sandbox, cand := Path(found).resolve(), expected_ver):
            return cand
    ci_lean = Path("/opt/anneal-nix/lean-toolchain/bin/lean")
    if ci_lean.is_file() and _verify_lean_version(
        sandbox, ci_lean.resolve(), expected_ver
    ):
        return ci_lean.resolve()
    return None


def _resolve_module_source(
    repo_root: Path, mod: str
) -> tuple[Path, Path] | None:
    rel = Path(*mod.split(".")).with_suffix(".lean")
    if mod == "Trusted" or mod.startswith("Trusted."):
        src_root = repo_root / "trusted/lean"
    elif mod == "Anneal" or mod.startswith("Anneal."):
        src_root = repo_root / "theory"
    elif mod == "AnnealAuto" or mod.startswith("AnnealAuto."):
        src_root = repo_root / "tools/anneal-auto"
    else:
        return None
    p = src_root / rel
    return (src_root, p) if p.is_file() else None


_BUILD_TIMEOUT_SEC = 600
_RUN_TIMEOUT_SEC = 180


def _build_oleans(
    sandbox: LeanSandbox,
    lean_bin: Path,
    lean_prefix: Path,
    repo_root: Path,
    pass1_olean_dir: Path,
    auto_olean_dir: Path,
) -> None:
    """Compile the transitive closure of `Anneal.Auto.Canaries` and
    `AnnealAuto` inside a `bwrap` jail using canonical flags and read-only
    per-tree `-R` source roots.

    Pass-1 `Trusted.*`/`Anneal.*` `.olean`s compile into `pass1_olean_dir`,
    which is then mounted read-only while untrusted `AnnealAuto.*` compiles
    into the separate `auto_olean_dir` so untrusted compile-time code cannot
    mutate or shadow Pass-1 artifacts.
    """
    visited: set[str] = set()
    order: list[tuple[str, Path, Path]] = []

    def dfs(mod: str) -> None:
        if mod in visited:
            return
        resolved = _resolve_module_source(repo_root, mod)
        if resolved is None:
            return
        src_root, src = resolved
        visited.add(mod)
        for line in src.read_text(encoding="utf-8").splitlines():
            m = _IMPORT_RE.match(line)
            if m:
                dfs(m.group(1))
        order.append((mod, src_root, src))

    for root_mod in ("Anneal.Auto.Canaries", "AnnealAuto"):
        dfs(root_mod)

    pass1_dir = pass1_olean_dir.resolve()
    auto_dir = auto_olean_dir.resolve()
    lean_ro = _lean_ro_mounts(lean_bin, lean_prefix)
    pass1_env = _scrubbed_lean_env(lean_bin, lean_prefix, (pass1_dir,))
    auto_env = _scrubbed_lean_env(lean_bin, lean_prefix, (pass1_dir, auto_dir))
    for mod, src_root, src in order:
        src_root_resolved = src_root.resolve()
        src_resolved = src.resolve()
        is_untrusted = mod == "AnnealAuto" or mod.startswith("AnnealAuto.")
        target_dir = auto_dir if is_untrusted else pass1_dir
        ro_binds = (
            [*lean_ro, src_root_resolved, pass1_dir]
            if is_untrusted
            else [*lean_ro, src_root_resolved]
        )
        build_env = auto_env if is_untrusted else pass1_env
        olean = target_dir / Path(*mod.split(".")).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        try:
            proc = sandbox.run(
                [
                    str(lean_bin),
                    *CANONICAL_COMPILE_FLAGS,
                    "-R",
                    str(src_root_resolved),
                    "-o",
                    str(olean),
                    str(src_resolved),
                ],
                ro=ro_binds,
                rw=[target_dir],
                cwd=src_root_resolved,
                env=build_env,
                timeout=_BUILD_TIMEOUT_SEC,
            )
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError(
                f"Timed out after {_BUILD_TIMEOUT_SEC}s compiling {mod} ({src})"
            ) from exc
        combined = f"{proc.stdout}\n{proc.stderr}"
        if (
            proc.returncode != 0
            or "declaration uses 'sorry'" in combined
            or (mod.startswith("AnnealAuto") and "warning:" in combined)
        ):
            raise RuntimeError(
                f"Failed to compile {mod} ({src}):\n{proc.stdout}\n{proc.stderr}"
            )


def _parse_axioms(output: str) -> list[str] | None:
    for line in output.splitlines():
        if "does not depend on any axioms" in line:
            return []
        if "depends on axioms:" in line:
            rhs = line.split("depends on axioms:", 1)[1].strip()
            if rhs.startswith("[") and rhs.endswith("]"):
                inner = rhs[1:-1].strip()
                return [x.strip() for x in inner.split(",") if x.strip()]
    return None


class AnnealAutoTests(unittest.TestCase):
    sandbox: LeanSandbox
    lean_bin: Path
    lean_prefix: Path
    lean_ro: list[Path]
    pass1_olean_dir: Path
    auto_olean_dir: Path
    pass1_env: dict[str, str]
    env: dict[str, str]
    _tmp_dir: tempfile.TemporaryDirectory[str]

    @classmethod
    def setUpClass(cls) -> None:
        try:
            cls.sandbox = LeanSandbox.probe()
        except SandboxUnavailable as exc:
            if os.environ.get("ANNEAL_CI_STRICT") == "1":
                raise RuntimeError(
                    f"bwrap sandbox unavailable under ANNEAL_CI_STRICT=1: {exc}"
                ) from exc
            raise unittest.SkipTest(str(exc)) from exc
        lean = _find_pinned_lean(cls.sandbox)
        if lean is None:
            if os.environ.get("ANNEAL_CI_STRICT") == "1":
                raise RuntimeError(
                    "Pinned Lean binary not found under ANNEAL_CI_STRICT=1"
                )
            raise unittest.SkipTest("Pinned Lean binary not installed locally")
        cls.lean_bin = lean
        prefix_proc = cls.sandbox.run(
            [str(lean), "--print-prefix"],
            ro=_lean_ro_mounts(lean),
            rw=(),
            cwd=Path("/"),
            env=_scrubbed_lean_env(lean),
            timeout=15,
        )
        if prefix_proc.returncode != 0:
            raise RuntimeError(
                f"lean --print-prefix failed:\n{prefix_proc.stdout}\n{prefix_proc.stderr}"
            )
        cls.lean_prefix = Path(prefix_proc.stdout.strip()).resolve()
        cls.lean_ro = _lean_ro_mounts(cls.lean_bin, cls.lean_prefix)
        cls._tmp_dir = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls._tmp_dir.cleanup)
        cls.pass1_olean_dir = (Path(cls._tmp_dir.name) / "pass1_oleans").resolve()
        cls.auto_olean_dir = (Path(cls._tmp_dir.name) / "auto_oleans").resolve()
        cls.pass1_olean_dir.mkdir(parents=True, exist_ok=True)
        cls.auto_olean_dir.mkdir(parents=True, exist_ok=True)
        _build_oleans(
            cls.sandbox,
            cls.lean_bin,
            cls.lean_prefix,
            _ANNEAL_ROOT,
            cls.pass1_olean_dir,
            cls.auto_olean_dir,
        )
        cls.pass1_env = _scrubbed_lean_env(
            cls.lean_bin, cls.lean_prefix, (cls.pass1_olean_dir,)
        )
        cls.env = _scrubbed_lean_env(
            cls.lean_bin,
            cls.lean_prefix,
            (cls.pass1_olean_dir, cls.auto_olean_dir),
        )

    def _run_lean(
        self,
        name: str,
        code: str,
        *,
        run_mode: bool = False,
        include_auto: bool = True,
    ) -> tuple[bool, list[str] | None, str]:
        with tempfile.TemporaryDirectory() as tmp_str:
            tmp = Path(tmp_str).resolve()
            src = tmp / f"{name}.lean"
            src.write_text(code, encoding="utf-8")
            cmd = [str(self.lean_bin), "-j1", "-M2048"]
            if run_mode:
                cmd.append("--run")
            cmd.append(str(src))
            ro_binds = (
                [*self.lean_ro, self.pass1_olean_dir, self.auto_olean_dir]
                if include_auto
                else [*self.lean_ro, self.pass1_olean_dir]
            )
            try:
                proc = self.sandbox.run(
                    cmd,
                    ro=ro_binds,
                    rw=[tmp],
                    cwd=tmp,
                    env=self.env if include_auto else self.pass1_env,
                    timeout=_RUN_TIMEOUT_SEC,
                )
            except subprocess.TimeoutExpired:
                self.fail(
                    f"Lean timed out after {_RUN_TIMEOUT_SEC}s on {name}"
                )
            out = proc.stdout + "\n" + proc.stderr
            ok = (
                proc.returncode == 0
                and "declaration uses 'sorry'" not in out
                and "error:" not in out
                and "error(" not in out
            )
            return ok, _parse_axioms(out), out

    def _assert_ceiling_rejected(self, label: str, ok: bool, out: str) -> None:
        self.assertFalse(
            ok, f"NEGATIVE CONTROL PASSED unexpectedly ({label}):\n{out}"
        )
        lower = out.lower()
        spurious = [m for m in _SPURIOUS_ERROR_MARKERS if m in lower]
        self.assertEqual(
            spurious,
            [],
            f"NEGATIVE CONTROL {label} failed for spurious reason {spurious}:\n{out}",
        )
        self.assertIn(
            "anneal_auto failed under axiom ceiling",
            out,
            f"NEGATIVE CONTROL {label} missing expected ceiling error:\n{out}",
        )

    def _assert_rejected_by_ceiling(
        self, label: str, ok: bool, out: str, expected_axiom: str
    ) -> None:
        self._assert_ceiling_rejected(label, ok, out)
        self.assertIn(
            "rejected by ceiling:",
            out,
            f"CEILING GATE {label} did not report ceiling rejection:\n{out}",
        )
        self.assertIn(
            expected_axiom,
            out,
            f"CEILING GATE {label} missing expected axiom {expected_axiom}:\n{out}",
        )

    def _assert_axiom_lines_within(
        self, out: str, allowed: set[str], expected_count: int
    ) -> None:
        """Fail-closed check that `out` contains `expected_count` `#print axioms`
        lines, every one parses cleanly, and every reported axiom lies in
        `allowed`."""
        seen = 0
        for line in out.splitlines():
            if "depends on axioms:" in line or "does not depend on any axioms" in line:
                parsed = _parse_axioms(line)
                self.assertIsNotNone(
                    parsed, f"Failed to parse `#print axioms` line: {line!r}"
                )
                assert parsed is not None
                self.assertLessEqual(
                    set(parsed), allowed, f"Disallowed axiom in line: {line}"
                )
                seen += 1
        self.assertEqual(
            seen,
            expected_count,
            f"Expected {expected_count} axiom report lines, got {seen}:\n{out}",
        )

    def test_pass1_defeq_and_propext_only(self) -> None:
        defeq_code = (
            "import Init.Data.BitVec.Basic\n"
            "import Anneal.Auto\n"
            "import Anneal.Auto.Canaries\n"
            "example {w : Nat} (x : BitVec w) (i : Nat) :\n"
            "    Anneal.BitVec.getMsbD x i = BitVec.getMsbD x i := rfl\n"
            "#print axioms Anneal.BitVec.getMsbD_and\n"
            "#print axioms Anneal.BitVec.getMsbD_or\n"
            "#print axioms Anneal.BitVec.getMsbD_not\n"
            "#print axioms Anneal.BitVec.getMsbD_ofNat\n"
            "#print axioms Anneal.Auto.LinCert.farkas_contradiction\n"
            "#print axioms Anneal.Auto.LinCert.nat_le_of_not_lt_farkas\n"
            "#print axioms Anneal.Auto.LinCert.int_le_of_not_lt_farkas\n"
            "#print axioms Anneal.Auto.LinCert.int_nonneg_of_int_eq_le\n"
            "#print axioms Anneal.Auto.LinCert.int_nonneg_of_int_eq_ge\n"
            "#print axioms Anneal.Auto.bv_getMsbD_or_and_not_true\n"
            "#print axioms Anneal.Auto.Canaries.zc05_scaled_mul_lt\n"
            "#print axioms Anneal.Auto.Canaries.zc08_split_mid_lt\n"
            "#print axioms Anneal.Auto.Canaries.zc08_split_total_bounds\n"
            "#print axioms Anneal.Auto.Canaries.zc29_u64_toNat_lt\n"
            "#print axioms Anneal.Auto.Canaries.vc_sub_bounds_equiv\n"
            "#print axioms Anneal.Auto.Canaries.vc_stride_slot_range\n"
            "#print axioms Anneal.Auto.Canaries.vc_stride_slot_inbounds\n"
            "#print axioms Anneal.Auto.Canaries.vc_stride_aligned\n"
            "#print axioms Anneal.Auto.Canaries.vc_bv64_mask_msb_preserved\n"
            "#print axioms Anneal.Auto.Canaries.vc_record_slot_in_buf\n"
            "#print axioms Anneal.Auto.Canaries.vc_signed_sum_range\n"
        )
        ok, _, out = self._run_lean(
            "check_pass1_defeq", defeq_code, include_auto=False
        )
        self.assertTrue(ok, f"Pass-1 defeq & axiom check failed:\n{out}")
        self._assert_axiom_lines_within(out, {"propext"}, expected_count=21)

        # Verify `_scrubbed_lean_env` omits all host env vars (CI tokens,
        # `LD_LIBRARY_PATH`, and ambient Lean/Lake/Elan variables).
        scrubbed = _scrubbed_lean_env(
            self.lean_bin,
            self.lean_prefix,
            (self.pass1_olean_dir, self.auto_olean_dir),
        )
        self.assertEqual(set(scrubbed.keys()), {"PATH", "TMPDIR", "LEAN_PATH"})

        # Also verify every `@[anneal_simp]` bridge theorem in `AnnealAuto` is
        # sorry-free and stays within `{propext, Quot.sound}`.
        bridge_code = (
            "import AnnealAuto\n"
            "#print axioms AnnealAuto.bv_getMsbD_and_std\n"
            "#print axioms AnnealAuto.bv_getMsbD_or_std\n"
            "#print axioms AnnealAuto.bv_getMsbD_xor_std\n"
            "#print axioms AnnealAuto.bv_getMsbD_not_std\n"
            "#print axioms AnnealAuto.bv_getMsbD_ofNat_std\n"
            "#print axioms AnnealAuto.bv_getLsbD_and_std\n"
            "#print axioms AnnealAuto.bv_getLsbD_or_std\n"
            "#print axioms AnnealAuto.bv_getLsbD_xor_std\n"
            "#print axioms AnnealAuto.bv_getLsbD_not_std\n"
            "#print axioms AnnealAuto.bv_getLsbD_ofNat_std\n"
            "#print axioms AnnealAuto.nat_add_mul_mod_self_right_std\n"
        )
        ok_br, _, out_br = self._run_lean("check_anneal_auto_bridges", bridge_code)
        self.assertTrue(ok_br, f"AnnealAuto bridge axiom check failed:\n{out_br}")
        self._assert_axiom_lines_within(
            out_br, {"propext", "Quot.sound"}, expected_count=11
        )

    def test_residual_benchmark_vcs_under_propext(self) -> None:
        # Batch all positive VCs into one sandboxed Lean invocation to minimize
        # cold-start overhead while auditing every theorem's `#print axioms`.
        lines = ["import AnnealAuto", "open AnnealAuto"]
        for name, body in RESIDUAL_BENCHMARK_VCS:
            lines.append(body)
            lines.append(f"#print axioms {name}")
        ok, _, out = self._run_lean("residual_benchmark_vcs", "\n".join(lines) + "\n")
        self.assertTrue(ok, f"residual_benchmark_vcs failed:\n{out}")
        self._assert_axiom_lines_within(
            out, {"propext"}, expected_count=len(RESIDUAL_BENCHMARK_VCS)
        )

    def test_zerocopy_extra_vcs_under_propext(self) -> None:
        lines = ["import AnnealAuto", "open AnnealAuto"]
        for name, body in ZEROCOPY_EXTRA_VCS:
            lines.append(body)
            lines.append(f"#print axioms {name}")
        ok, _, out = self._run_lean("zerocopy_extra_vcs", "\n".join(lines) + "\n")
        self.assertTrue(ok, f"zerocopy_extra_vcs failed:\n{out}")
        self._assert_axiom_lines_within(
            out, {"propext"}, expected_count=len(ZEROCOPY_EXTRA_VCS)
        )

    def test_false_negative_controls_rejected_all_ceilings(self) -> None:
        for ceil in ("propext", "quotsound", "full"):
            for name, tmpl in NEGATIVE_VCS:
                with self.subTest(vc=name, ceiling=ceil):
                    code = (
                        "import AnnealAuto\nopen AnnealAuto\n"
                        f"{tmpl.replace('__CEIL__', ceil)}\n"
                    )
                    ok, _, out = self._run_lean(f"{name}_{ceil}", code)
                    self._assert_ceiling_rejected(f"{name} ({ceil})", ok, out)

    def test_ceiling_escalation_gates(self) -> None:
        # 1. Integer parity cut needs `omega` (`Quot.sound`).
        ok_p, _, out_p = self._run_lean(
            "gate_parity_propext",
            "import AnnealAuto\n"
            "theorem parity_propext (x y : Nat) (h : 2 * x = 2 * y + 1) : False := by\n"
            "  anneal_auto (ceiling := propext)\n",
        )
        self._assert_ceiling_rejected("parity_propext", ok_p, out_p)

        ok_q, axs_q, out_q = self._run_lean(
            "gate_parity_qs",
            "import AnnealAuto\n"
            "theorem parity_qs (x y : Nat) (h : 2 * x = 2 * y + 1) : False := by\n"
            "  anneal_auto (ceiling := quotsound)\n"
            "#print axioms parity_qs\n",
        )
        self.assertTrue(ok_q, f"parity_qs failed:\n{out_q}")
        self._assert_axiom_lines_within(
            out_q, {"propext", "Quot.sound"}, expected_count=1
        )

        # 2. Congruence closure needs `grind` (`Classical.choice`).
        ok_cc_q, _, out_cc_q = self._run_lean(
            "gate_cc_qs",
            "import AnnealAuto\n"
            "theorem cc_qs (f : Nat → Nat) (a b : Nat) (h : f (a + 1) = b) :\n"
            "    f (1 + a) = b := by\n"
            "  anneal_auto (ceiling := quotsound)\n",
        )
        self._assert_ceiling_rejected("cc_qs", ok_cc_q, out_cc_q)

        ok_cc_f, axs_cc_f, out_cc_f = self._run_lean(
            "gate_cc_full",
            "import AnnealAuto\n"
            "theorem cc_full (f : Nat → Nat) (a b : Nat) (h : f (a + 1) = b) :\n"
            "    f (1 + a) = b := by\n"
            "  anneal_auto (ceiling := full)\n"
            "#print axioms cc_full\n",
        )
        self.assertTrue(ok_cc_f, f"cc_full failed:\n{out_cc_f}")
        self._assert_axiom_lines_within(
            out_cc_f,
            {"propext", "Quot.sound", "Classical.choice"},
            expected_count=1,
        )

        # 3. `Init.Data.BitVec.Basic` `&&&`/`|||`/`~~~` carries `Quot.sound`
        # in the goal expression itself.
        ok_bvp, _, out_bvp = self._run_lean(
            "gate_bv_std_propext",
            "import AnnealAuto\n"
            "theorem bv_std_propext (x : BitVec 64) :\n"
            "    ((x ||| (BitVec.ofNat 64 (1 <<< 63))) &&& "
            "(~~~(BitVec.ofNat 64 (1 <<< 1)))).getMsbD 0 = true := by\n"
            "  anneal_auto (ceiling := propext)\n",
        )
        self._assert_rejected_by_ceiling(
            "bv_std_propext", ok_bvp, out_bvp, "Quot.sound"
        )

        ok_bvq, axs_bvq, out_bvq = self._run_lean(
            "gate_bv_std_qs",
            "import AnnealAuto\n"
            "theorem bv_std_qs (x : BitVec 64) :\n"
            "    ((x ||| (BitVec.ofNat 64 (1 <<< 63))) &&& "
            "(~~~(BitVec.ofNat 64 (1 <<< 1)))).getMsbD 0 = true := by\n"
            "  anneal_auto (ceiling := quotsound)\n"
            "#print axioms bv_std_qs\n",
        )
        self.assertTrue(ok_bvq, f"bv_std_qs failed:\n{out_bvq}")
        self._assert_axiom_lines_within(
            out_bvq, {"propext", "Quot.sound"}, expected_count=1
        )

    def test_using_hint_ceiling_gating(self) -> None:
        ok_bad, _, out_bad = self._run_lean(
            "gate_using_classical",
            "import AnnealAuto\n"
            "theorem using_classical (p : Prop) : p ∨ ¬p := by\n"
            "  anneal_auto (ceiling := propext) using [Classical.em p]\n",
        )
        self._assert_rejected_by_ceiling(
            "using_classical", ok_bad, out_bad, "Classical.choice"
        )

        ok_good, axs_good, out_good = self._run_lean(
            "gate_using_propext",
            "import AnnealAuto\n"
            "theorem using_propext (a b c : Nat) (h : a ≤ b) : a ≤ b + c := by\n"
            "  anneal_auto (ceiling := propext) using [Nat.le_add_right b c]\n"
            "theorem using_postponed (a b c : Nat) (h : a ≤ b) : a ≤ b + c := by\n"
            "  anneal_auto (ceiling := propext) using "
            "[(by exact Nat.le_add_right b c : b ≤ b + c), Nat.zero_le 1]\n"
            "#print axioms using_propext\n"
            "#print axioms using_postponed\n",
        )
        self.assertTrue(ok_good, f"using_propext/using_postponed failed:\n{out_good}")
        self._assert_axiom_lines_within(out_good, {"propext"}, expected_count=2)

    def test_sibling_goal_focus_and_mvar_gating(self) -> None:
        siblings_code = (
            "import AnnealAuto\n"
            "theorem sibling_goals_auto (a b c d : Nat) (h1 : a + b < 100) (h2 : c ≤ d) :\n"
            "    a < 100 ∧ c ≤ d + 1 := by\n"
            "  constructor\n"
            "  anneal_auto (ceiling := propext)\n"
            "  anneal_auto (ceiling := propext)\n"
            "theorem sibling_goals_lincert (a b c d : Nat)\n"
            "    (h1 : a ≤ b) (h2 : b ≤ a) (h3 : c ≤ d) :\n"
            "    (a = b) ∧ (c ≤ d + 1) := by\n"
            "  constructor\n"
            "  lin_cert\n"
            "  lin_cert\n"
            "#print axioms sibling_goals_auto\n"
            "#print axioms sibling_goals_lincert\n"
        )
        ok_sib, _, out_sib = self._run_lean("sibling_goals", siblings_code)
        self.assertTrue(ok_sib, f"sibling_goals failed:\n{out_sib}")
        self._assert_axiom_lines_within(out_sib, {"propext"}, expected_count=2)

        # Standard `(n : Int)` (`Nat.cast`) coercions, `Int`-typed `Eq`
        # hypotheses, and ground `<<<` shifts under `(ceiling := propext)`.
        coercion_code = (
            "import AnnealAuto\n"
            "theorem vc_nat_cast_int (n : Nat) (h : n < 2^64) :\n"
            "    ¬ ((n : Int) ≥ 2^128) := by\n"
            "  anneal_auto (ceiling := propext)\n"
            "theorem vc_int_eq_hyp (x y : Int) (h1 : x = y + 3) (h2 : y ≥ 10) :\n"
            "    x ≥ 13 := by\n"
            "  anneal_auto (ceiling := propext)\n"
            "theorem vc_ground_shift_left (n : Nat) (h : n < 1 <<< 10) :\n"
            "    n < 1024 := by\n"
            "  anneal_auto (ceiling := propext)\n"
            "#print axioms vc_nat_cast_int\n"
            "#print axioms vc_int_eq_hyp\n"
            "#print axioms vc_ground_shift_left\n"
            "open Lean in\n"
            "run_meta do\n"
            "  let env ← getEnv\n"
            "  let some info := env.find? `vc_int_eq_hyp | throwError \"missing vc_int_eq_hyp\"\n"
            "  let some val := info.value? (allowOpaque := true) | throwError \"missing proof term\"\n"
            "  let used := val.getUsedConstants\n"
            "  for c in used do\n"
            "    if (c.toString.splitOn \"AnnealAuto\").length > 1 then\n"
            "      throwError \"proof term leaked untrusted AnnealAuto constant: {c}\"\n"
            "  if !used.contains `Anneal.Auto.LinCert.int_nonneg_of_int_eq_le && "
            "!used.contains `Anneal.Auto.LinCert.int_nonneg_of_int_eq_ge then\n"
            "    throwError \"expected bundled LinCert int_eq bridge in proof term\"\n"
        )
        ok_coerc, _, out_coerc = self._run_lean("coercions_and_int_eq", coercion_code)
        self.assertTrue(ok_coerc, f"coercions_and_int_eq failed:\n{out_coerc}")
        self._assert_axiom_lines_within(out_coerc, {"propext"}, expected_count=3)

        # Post-tactic metavariable gating: `apply Exists.intro` creates an
        # assignable natural metavariable witness so `assumption` assigns it to
        # `classicalWitness`. Under `(ceiling := propext)` the post-tactic
        # `goalTy` check MUST reject it specifically for `Classical.choice`;
        # under `(ceiling := full)` the exact same proof MUST succeed.
        mvar_escape_propext = (
            "import AnnealAuto\n"
            "noncomputable def classicalWitness : Nat := Classical.choice ⟨0⟩\n"
            "theorem mvar_escape (P : Nat → Prop) (h : P classicalWitness) :\n"
            "    ∃ n : Nat, P n := by\n"
            "  apply Exists.intro\n"
            "  anneal_auto (ceiling := propext)\n"
        )
        ok_mv, _, out_mv = self._run_lean("gate_mvar_escape", mvar_escape_propext)
        self._assert_rejected_by_ceiling(
            "mvar_escape", ok_mv, out_mv, "Classical.choice"
        )

        mvar_escape_full = (
            "import AnnealAuto\n"
            "noncomputable def classicalWitness : Nat := Classical.choice ⟨0⟩\n"
            "theorem mvar_escape_full (P : Nat → Prop) (h : P classicalWitness) :\n"
            "    ∃ n : Nat, P n := by\n"
            "  apply Exists.intro\n"
            "  anneal_auto (ceiling := full)\n"
            "#print axioms mvar_escape_full\n"
        )
        ok_mvf, axs_mvf, out_mvf = self._run_lean(
            "gate_mvar_escape_full", mvar_escape_full
        )
        self.assertTrue(ok_mvf, f"mvar_escape_full failed:\n{out_mvf}")
        self.assertIsNotNone(axs_mvf, f"mvar_escape_full missing axiom line:\n{out_mvf}")
        assert axs_mvf is not None
        self.assertIn("Classical.choice", set(axs_mvf))

        # Hypothesis-only metavariable gating: `?n` appears ONLY in hypothesis
        # `hP : P ?n` (with zero over-ceiling constants in `lctx` or target),
        # while the goal is `True` and the proof is `True.intro`. Unifying
        # `hP`'s type with `P classicalWitness` sets `?n := classicalWitness`,
        # which MUST be rejected under `.propextOnly` for `Classical.choice`
        # and accepted under `.full`.
        hyp_mvar_code = (
            "import AnnealAuto\n"
            "open Lean Elab Tactic Meta AnnealAuto\n"
            "noncomputable def classicalWitness : Nat := Classical.choice ⟨0⟩\n"
            "elab \"test_hyp_mvar_gate\" : tactic => do\n"
            "  let assignAndClose : TacticM Unit := withMainContext do\n"
            "    let lctx ← getLCtx\n"
            "    let some pDecl := lctx.findFromUserName? `P | throwError \"missing P\"\n"
            "    let some hPDecl := lctx.findFromUserName? `hP | throwError \"missing hP\"\n"
            "    let targetTy := mkApp (mkFVar pDecl.fvarId) (mkConst ``classicalWitness)\n"
            "    let ok ← isDefEq hPDecl.type targetTy\n"
            "    if !ok then throwError \"isDefEq failed\"\n"
            "    evalTactic (← `(tactic| exact True.intro))\n"
            "  let rProp ← tryTacticUnderCeiling .propextOnly assignAndClose\n"
            "  match rProp with\n"
            "  | .rejectedByCeiling bad =>\n"
            "    if !bad.contains `Classical.choice then\n"
            "      throwError \"expected Classical.choice rejection, got {bad.toList}\"\n"
            "  | .accepted => throwError \"NEGATIVE CONTROL FAILED: hyp mvar escape accepted\"\n"
            "  | .tacticFailed => throwError \"expected ceiling rejection, got tacticFailed\"\n"
            "  let rFull ← tryTacticUnderCeiling .full assignAndClose\n"
            "  match rFull with\n"
            "  | .accepted => pure ()\n"
            "  | _ => throwError \"expected full ceiling to accept hyp mvar assignment\"\n"
            "theorem hyp_mvar_gate_ok (P : Nat → Prop) :\n"
            "    ∃ n : Nat, P n → True := by\n"
            "  apply Exists.intro\n"
            "  intro hP\n"
            "  test_hyp_mvar_gate\n"
            "#print axioms hyp_mvar_gate_ok\n"
        )
        ok_hm, axs_hm, out_hm = self._run_lean("gate_hyp_mvar_escape", hyp_mvar_code)
        self.assertTrue(ok_hm, f"hyp_mvar_gate_ok failed:\n{out_hm}")
        self.assertIsNotNone(axs_hm, f"hyp_mvar_gate_ok missing axiom line:\n{out_hm}")
        assert axs_hm is not None
        self.assertIn("Classical.choice", set(axs_hm))

        # Hypothesis-only over-ceiling constant gating: `&&&` (`Quot.sound`)
        # appears ONLY in a hypothesis type while the goal `(1 : Nat) = 1` and
        # proof `rfl` are constant-free. Under `(ceiling := propext)` this MUST
        # fail for `Quot.sound`; under `(ceiling := quotsound)` it passes.
        ok_hcp, _, out_hcp = self._run_lean(
            "gate_hyp_const_propext",
            "import AnnealAuto\n"
            "theorem hyp_const_propext (x : BitVec 64) (h : (x &&& x) = x) :\n"
            "    (1 : Nat) = 1 := by\n"
            "  anneal_auto (ceiling := propext)\n",
        )
        self._assert_rejected_by_ceiling(
            "hyp_const_propext", ok_hcp, out_hcp, "Quot.sound"
        )

        ok_hcq, _, out_hcq = self._run_lean(
            "gate_hyp_const_quotsound",
            "import AnnealAuto\n"
            "theorem hyp_const_quotsound (x : BitVec 64) (h : (x &&& x) = x) :\n"
            "    (1 : Nat) = 1 := by\n"
            "  anneal_auto (ceiling := quotsound)\n"
            "#print axioms hyp_const_quotsound\n",
        )
        self.assertTrue(ok_hcq, f"hyp_const_quotsound failed:\n{out_hcq}")
        self._assert_axiom_lines_within(
            out_hcq, {"propext", "Quot.sound"}, expected_count=1
        )

        # Shared heartbeat budget isolation: stage 1 receives half of the
        # declaration's remaining `maxHeartbeats` (`remainingStages := 2`),
        # exhausts its share, and stage 2 (`rfl`) still succeeds while keeping
        # total consumed heartbeats within the declaration's `1x` budget.
        hb_recovery_code = (
            "import AnnealAuto\n"
            "open Lean Elab Tactic AnnealAuto\n"
            "elab \"test_hb_recovery\" : tactic => do\n"
            "  let ctx ← readThe Core.Context\n"
            "  let loopCompleted ← IO.mkRef false\n"
            "  let startHb ← IO.getNumHeartbeats\n"
            "  let remaining0 := ctx.maxHeartbeats - (startHb - ctx.initHeartbeats)\n"
            "  let expectedShare := max 1 (remaining0 / 2)\n"
            "  let r1 ← tryTacticUnderCeiling .propextOnly (do\n"
            "    for i in [:20000] do\n"
            "      let _ ← Meta.whnf (mkApp2 (mkConst ``Nat.add) (mkNatLit i) (mkNatLit 1))\n"
            "      Core.checkMaxHeartbeats \"burn\"\n"
            "    loopCompleted.set true) (remainingStages := 2)\n"
            "  if ← loopCompleted.get then\n"
            "    throwError \"stage 1 loop finished without hitting fractional heartbeat limit\"\n"
            "  let stage1Used := (← IO.getNumHeartbeats) - startHb\n"
            "  if stage1Used < expectedShare then\n"
            "    throwError \"stage 1 did not exhaust fractional share: {stage1Used} < {expectedShare}\"\n"
            "  match r1 with\n"
            "  | .tacticFailed =>\n"
            "    let r2 ← tryTacticUnderCeiling .propextOnly "
            "(evalTactic (← `(tactic| rfl))) (remainingStages := 1)\n"
            "    match r2 with\n"
            "    | .accepted =>\n"
            "      let endHb ← IO.getNumHeartbeats\n"
            "      let totalUsed := endHb - ctx.initHeartbeats\n"
            "      if ctx.maxHeartbeats > 0 && totalUsed > ctx.maxHeartbeats then\n"
            "        throwError \"exceeded declaration 1x maxHeartbeats: {totalUsed} > {ctx.maxHeartbeats}\"\n"
            "    | _ => throwError \"second stage failed after first stage hit fractional budget\"\n"
            "  | _ => throwError \"expected first stage to fail on fractional heartbeat limit\"\n"
            "set_option maxHeartbeats 400 in\n"
            "theorem hb_recovery_ok : (1 : Nat) = 1 := by test_hb_recovery\n"
        )
        ok_hb, _, out_hb = self._run_lean("hb_recovery", hb_recovery_code)
        self.assertTrue(ok_hb, f"hb_recovery failed:\n{out_hb}")

    def test_core_add_decl_deferred_cert_and_negative_replay(self) -> None:
        deferred_driver = (
            "import Lean\n"
            "import AnnealAuto\n"
            "open Lean AnnealAuto\n"
            "def main : IO UInt32 := do\n"
            f"  searchPathRef.set ([⟨{json.dumps(str(self.pass1_olean_dir))}⟩, "
            f"⟨{json.dumps(str(self.auto_olean_dir))}⟩] ++ "
            f"(← getBuiltinSearchPath ⟨{json.dumps(str(self.lean_prefix))}⟩))\n"
            "  let baseEnv ← importModules #[{ module := `Init.Core }] {} "
            "(trustLevel := 0) (loadExts := false) (level := .private)\n"
            "  let opts := Options.empty.setBool `debug.skipKernelTC true\n"
            "  let coreCtx : Core.Context := "
            "{ fileName := \"DeferredTest.lean\", fileMap := default, options := opts }\n"
            "  let natTy := mkConst ``Nat\n"
            "  let lhs := mkApp2 (mkConst ``Nat.add) (mkNatLit 2) (mkNatLit 2)\n"
            "  let goodRhs := mkNatLit 4\n"
            "  let badRhs := mkNatLit 5\n"
            "  let resGood ← EIO.toIO' "
            "((addDeferredEqThm `deferred_good natTy lhs goodRhs).run coreCtx { env := baseEnv })\n"
            "  let .ok ((), stGood) := resGood | IO.eprintln \"good addDecl failed\"; return 1\n"
            "  let chkGood ← replayDiffCheck baseEnv stGood.env\n"
            "  let .ok nGood := chkGood | IO.eprintln \"good replay failed\"; return 1\n"
            "  if nGood < 1 then IO.eprintln \"expected nGood >= 1\"; return 1\n"
            "  let chkEmpty ← replayDiffCheck baseEnv baseEnv\n"
            "  let .error _ := chkEmpty | "
            "IO.eprintln \"NEGATIVE CONTROL FAILED: empty diff accepted!\"; return 1\n"
            "  let resBad ← EIO.toIO' "
            "((addDeferredEqThm `deferred_bad natTy lhs badRhs).run coreCtx { env := baseEnv })\n"
            "  let .ok ((), stBad) := resBad | "
            "IO.eprintln \"bad addDecl unexpectedly failed under skipKernelTC\"; return 1\n"
            "  let chkBad ← replayDiffCheck baseEnv stBad.env\n"
            "  match chkBad with\n"
            "  | .ok _ => "
            "IO.eprintln \"NEGATIVE CONTROL FAILED: bogus deferred cert accepted!\"; return 1\n"
            "  | .error errType =>\n"
            "    let badEqTy := mkApp3 (mkConst ``Eq [Level.one]) natTy lhs badRhs\n"
            "    let sorryPf := mkApp2 (mkConst ``sorryAx [Level.zero]) badEqTy (mkConst ``Bool.false)\n"
            "    let resSorry ← EIO.toIO' "
            "((addDeferredThm `deferred_sorry badEqTy sorryPf).run coreCtx { env := baseEnv })\n"
            "    let .ok ((), stSorry) := resSorry | "
            "IO.eprintln \"sorry addDecl failed\"; return 1\n"
            "    let chkSorry ← replayDiffCheck baseEnv stSorry.env\n"
            "    match chkSorry with\n"
            "    | .ok _ => "
            "IO.eprintln \"NEGATIVE CONTROL FAILED: sorryAx deferred cert accepted!\"; return 1\n"
            "    | .error errSorry =>\n"
            "      IO.println s!\"DEFERRED_OK goodDecls={nGood} typeErr={errType.replace \"\\n\" \" \"} sorryErr={errSorry.replace \"\\n\" \" \"}\"\n"
            "      return 0\n"
        )
        ok_def, _, out_def = self._run_lean(
            "check_deferred", deferred_driver, run_mode=True
        )
        self.assertTrue(
            ok_def
            and "DEFERRED_OK goodDecls=1 " in out_def
            and "sorryAx" in out_def
            and (
                "type mismatch" in out_def.lower()
                or "definitionally equal" in out_def.lower()
            ),
            f"Core addDecl deferred cert control failed:\n{out_def}",
        )


if __name__ == "__main__":
    unittest.main()
