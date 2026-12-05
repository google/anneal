#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Deterministic Callgrind Ir and isolated RSS adapter for `anneal-mir-eval`."""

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
import time
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parent.parent.parent.parent
_CI_DIR = _REPO_ROOT / "ci"
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import perf_tracking  # noqa: E402

_SUMMARY_IR_RE = re.compile(r"^summary:\s*(\d+)\b", re.MULTILINE)
_SKIPPED_UNSAFE_MARKER = "skipped_unsafe=true"
# `anneal-mir-eval probe` exit codes: 0 = all cases returned/unwound cleanly,
# 2 = at least one UB counterexample found (expected for `unsafe fn` bodies
# probed with `--include-unsafe` and unconstrained preconditions).
_UB_FOUND_RC = 2
# (slug, fixture, include_unsafe). `split_at_unchecked` is an `unsafe fn`, so
# without `--include-unsafe` the probe skips every case and measures no work.
_PROBES: tuple[tuple[str, str, bool], ...] = (
    ("zc_01_usize", "zerocopy_01_usize_pointer_metadata_capture.json", False),
    ("zc_06_slice", "zerocopy_06_byte_slice_into_byte_slice_capture.json", False),
    ("zc_08_split_at", "zerocopy_08_byte_slice_split_at_unchecked_capture.json", True),
)
# Safe Profile-v2 fixture (3 safe bodies) used for RSS/wall measurement.
_RSS_FIXTURE = "zerocopy_06_byte_slice_into_byte_slice_capture.json"


def _probe_cmd(bin_path: Path, fixture: Path, cases: str, include_unsafe: bool) -> list[str]:
    cmd = [str(bin_path), "probe", str(fixture), "--all", "--cases", cases]
    if include_unsafe:
        cmd.append("--include-unsafe")
    return cmd


def _check_probe_result(
    label: str, returncode: int, stdout: str, stderr: str, *, include_unsafe: bool
) -> None:
    """Fail closed unless the probe actually evaluated cases."""
    allowed = {0, _UB_FOUND_RC} if include_unsafe else {0}
    if returncode not in allowed:
        raise RuntimeError(
            f"anneal-mir-eval probe {label} failed (rc={returncode}): {stderr.strip()}"
        )
    if _SKIPPED_UNSAFE_MARKER in stdout:
        raise RuntimeError(
            f"anneal-mir-eval probe {label} skipped unsafe bodies "
            f"({_SKIPPED_UNSAFE_MARKER}); measurement would cover zero cases"
        )


def _resolve_mir_eval_bin(
    repo_root: Path, explicit: Path | None, *, build_target_dir: Path | None = None
) -> Path:
    if explicit is not None:
        perf_tracking.ensure_not_symlink(explicit, "anneal-mir-eval binary")
        p = explicit.resolve()
        if not p.is_file():
            raise FileNotFoundError(f"missing --mir-eval-bin: {explicit}")
        return p

    for env_key in ("ANNEAL_MIR_EVAL_BIN",):
        raw = os.environ.get(env_key, "").strip()
        if raw:
            cand = Path(raw)
            perf_tracking.ensure_not_symlink(cand, env_key)
            if not cand.is_file():
                raise FileNotFoundError(f"missing {env_key}: {cand}")
            return cand.resolve()

    install_root = os.environ.get("ANNEAL_TEST_INSTALL_ROOT", "").strip()
    candidates = []
    if install_root:
        candidates.append(Path(install_root) / "bin" / "anneal-mir-eval")
    candidates.extend(
        [
            repo_root / "target" / "release" / "anneal-mir-eval",
            repo_root / "tools" / "anneal-mir-eval" / "target" / "release" / "anneal-mir-eval",
        ]
    )
    for cand in candidates:
        if cand.is_file() and not cand.is_symlink():
            return cand.resolve()

    cargo_bin = "cargo"
    if install_root:
        bundled_cargo = Path(install_root) / "rust" / "bin" / "cargo"
        if bundled_cargo.is_file() and not bundled_cargo.is_symlink():
            cargo_bin = str(bundled_cargo)
    manifest = repo_root / "tools" / "anneal-mir-eval" / "Cargo.toml"
    target_dir = (
        build_target_dir if build_target_dir is not None else repo_root / "target"
    )
    subprocess.run(
        [
            cargo_bin,
            "build",
            "--release",
            "--locked",
            "--manifest-path",
            str(manifest),
            "--target-dir",
            str(target_dir),
        ],
        cwd=repo_root,
        check=True,
        capture_output=True,
        text=True,
    )
    built = target_dir / "release" / "anneal-mir-eval"
    if not built.is_file():
        raise RuntimeError(f"failed to build {built}")
    return built.resolve()


def _measure_callgrind_ir(
    valgrind_bin: str,
    cmd: list[str],
    *,
    cwd: Path,
    timeout: float,
    label: str = "probe",
    include_unsafe: bool = False,
) -> int:
    with tempfile.TemporaryDirectory(prefix="anneal-cg-") as tmp_dir:
        cg_out = Path(tmp_dir) / "callgrind.out"
        res = subprocess.run(
            [
                valgrind_bin,
                "--tool=callgrind",
                f"--callgrind-out-file={cg_out}",
                "--",
                *cmd,
            ],
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        _check_probe_result(
            f"{label} (callgrind)",
            res.returncode,
            res.stdout,
            res.stderr,
            include_unsafe=include_unsafe,
        )
        text = cg_out.read_text(encoding="utf-8")
        m = _SUMMARY_IR_RE.search(text)
        if not m:
            raise RuntimeError("missing summary Ir line in callgrind output")
        return int(m.group(1))


def collect_metrics(
    *,
    repo_root: Path,
    mir_eval_bin: Path | None = None,
    smoke: bool = False,
    timeout: float = 120.0,
) -> dict[str, Any]:
    """Run Callgrind Ir and RSS/wall probes across checked-in MIR fixtures."""
    fixtures_dir = repo_root / "tools" / "anneal-mir-eval" / "tests" / "fixtures"
    valgrind_bin = shutil.which("valgrind")
    time_bin = Path("/usr/bin/time")
    probes = _PROBES[:1] if smoke else _PROBES
    cases = "8" if smoke else "64"

    metrics: dict[str, Any] = {}
    rss_methods: set[str] = set()

    with tempfile.TemporaryDirectory(prefix="anneal-mir-eval-target-") as build_tmp:
        bin_path = _resolve_mir_eval_bin(
            repo_root, mir_eval_bin, build_target_dir=Path(build_tmp)
        )
        for slug, filename, include_unsafe in probes:
            fixture = fixtures_dir / filename
            if not fixture.is_file():
                raise FileNotFoundError(f"missing MIR fixture: {fixture}")
            cmd = _probe_cmd(bin_path, fixture, cases, include_unsafe)
            if valgrind_bin is not None:
                ir_count = _measure_callgrind_ir(
                    valgrind_bin,
                    cmd,
                    cwd=repo_root,
                    timeout=timeout,
                    label=slug,
                    include_unsafe=include_unsafe,
                )
                metrics[f"backends.mir_eval.{slug}_probe_ir"] = ir_count

        rss_fixture = fixtures_dir / _RSS_FIXTURE
        if not rss_fixture.is_file():
            raise FileNotFoundError(f"missing MIR fixture: {rss_fixture}")
        rss_cases = "32" if smoke else "256"
        t0 = time.monotonic()
        meas = perf_tracking.run_measured_subprocess(
            _probe_cmd(bin_path, rss_fixture, rss_cases, False),
            cwd=repo_root,
            timeout=timeout,
            time_bin=time_bin,
        )
        wall_ms = round((time.monotonic() - t0) * 1000.0, 3)
        _check_probe_result(
            "rss",
            meas.returncode,
            meas.stdout,
            meas.stderr,
            include_unsafe=False,
        )
        rss_methods.add(meas.rss_method)
        metrics["backends.mir_eval.suite_probe_rss_kib"] = meas.maxrss_kib
        metrics["backends.mir_eval.suite_probe_wall_ms"] = wall_ms

    return {
        "schema": "anneal-bench-adapter-output/v1",
        "metrics": metrics,
        "receipt_ref": {
            "tool": "anneal-mir-eval",
            "smoke": smoke,
            "callgrind": valgrind_bin is not None,
            "rss_methods": sorted(rss_methods),
        },
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-json", type=Path, required=True)
    ap.add_argument("--anneal-root", type=Path, default=_REPO_ROOT)
    ap.add_argument("--mir-eval-bin", type=Path, default=None)
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--timeout", type=float, default=120.0)
    args = ap.parse_args(argv)

    repo_root = args.anneal_root.resolve()
    payload = collect_metrics(
        repo_root=repo_root,
        mir_eval_bin=args.mir_eval_bin,
        smoke=args.smoke,
        timeout=args.timeout,
    )
    perf_tracking.ensure_not_symlink(args.out_json, "out_json")
    perf_tracking._atomic_write_text(
        args.out_json,
        json.dumps(payload, indent=2, sort_keys=True) + "\n",
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
