#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Runner for standalone fast checks declared in `ci/fast_checks.toml`."""

from __future__ import annotations

import argparse
import json
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
import tomllib

REPO_ROOT = Path(__file__).resolve().parent.parent
ALLOWED_TOP_KEYS = frozenset({"suite", "checks"})
ALLOWED_SUITE_KEYS = frozenset({"total_budget_sec"})
ALLOWED_CHECK_KEYS = frozenset({"id", "description", "command", "budget_sec"})


def _is_positive_number(val: object) -> bool:
    return (
        not isinstance(val, bool)
        and isinstance(val, (int, float))
        and math.isfinite(float(val))
        and float(val) > 0.0
    )


def _validate_config(cfg: dict) -> list[str]:
    errors: list[str] = []
    extra = set(cfg.keys()) - ALLOWED_TOP_KEYS
    if extra:
        errors.append(f"unknown top-level keys in fast_checks.toml: {sorted(extra)}")
    suite = cfg.get("suite")
    if suite is not None:
        if not isinstance(suite, dict):
            errors.append("[suite] must be a table")
        else:
            extra_s = set(suite.keys()) - ALLOWED_SUITE_KEYS
            if extra_s:
                errors.append(f"unknown [suite] keys: {sorted(extra_s)}")
            if "total_budget_sec" in suite and not _is_positive_number(suite["total_budget_sec"]):
                errors.append("suite.total_budget_sec must be a positive number")
    checks = cfg.get("checks")
    if not isinstance(checks, list) or not checks:
        errors.append("fast_checks.toml must define a non-empty [[checks]] array")
        return errors
    seen: set[str] = set()
    for idx, chk in enumerate(checks):
        if not isinstance(chk, dict):
            errors.append(f"checks[{idx}] must be a table")
            continue
        extra_c = set(chk.keys()) - ALLOWED_CHECK_KEYS
        if extra_c:
            errors.append(f"checks[{idx}] has unknown keys: {sorted(extra_c)}")
        cid = chk.get("id")
        if not isinstance(cid, str) or not cid.strip():
            errors.append(f"checks[{idx}] must declare a non-empty string id")
            continue
        if cid in seen:
            errors.append(f"duplicate check id: {cid}")
        seen.add(cid)
        cmd = chk.get("command")
        if not isinstance(cmd, list) or not cmd or not all(isinstance(x, str) and x for x in cmd):
            errors.append(f"check `{cid}` must declare a non-empty list[str] command")
        if "budget_sec" in chk and not _is_positive_number(chk["budget_sec"]):
            errors.append(f"check `{cid}` budget_sec must be a positive number")
    return errors


def _resolve_command(raw_cmd: list[str]) -> list[str]:
    """Propagate the active Python interpreter for `python3`/`python` checks."""
    cmd = list(raw_cmd)
    if cmd and cmd[0] in ("python3", "python") and sys.executable:
        cmd[0] = sys.executable
    return cmd


def _run_bounded(
    cmd: list[str],
    *,
    cwd: Path,
    timeout_sec: float,
) -> tuple[int, bool, str, str]:
    """Run `cmd` in its own session and SIGKILL the whole process group on timeout."""
    try:
        proc = subprocess.Popen(
            cmd,
            cwd=cwd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            errors="replace",
            start_new_session=True,
        )
    except OSError as exc:
        return 127, False, "", f"failed to spawn `{cmd[0]}`: {exc}"

    try:
        out_raw, err_raw = proc.communicate(timeout=timeout_sec)
        return proc.returncode, False, (out_raw or "").strip(), (err_raw or "").strip()
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError, OSError):
            proc.kill()
        try:
            out_raw, err_raw = proc.communicate(timeout=5.0)
        except subprocess.TimeoutExpired:
            out_raw, err_raw = "", ""
            if proc.stdout:
                proc.stdout.close()
            if proc.stderr:
                proc.stderr.close()
        out_s = (out_raw or "").strip()
        partial_err = (err_raw or "").strip()
        err_s = f"timed out after {timeout_sec:.2f}s"
        if partial_err:
            err_s = f"{err_s}\n{partial_err}"
        return 124, True, out_s, err_s


def run_suite(
    repo_root: Path,
    config_path: Path,
    *,
    min_timeout_sec: float = 30.0,
) -> tuple[int, dict]:
    try:
        cfg = tomllib.loads(config_path.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        err = f"failed to read/parse {config_path}: {exc}"
        print(f"ERROR: {err}", file=sys.stderr)
        return 2, {"schema_version": 1, "overall_rc": 2, "config_errors": [err], "checks": []}

    cfg_errs = _validate_config(cfg)
    if cfg_errs:
        for e in cfg_errs:
            print(f"ERROR: {e}", file=sys.stderr)
        return 2, {"schema_version": 1, "overall_rc": 2, "config_errors": cfg_errs, "checks": []}

    total_budget = float((cfg.get("suite") or {}).get("total_budget_sec", 60))
    checks = cfg["checks"]
    results = []
    overall_rc = 0
    t_suite0 = time.monotonic()

    for chk in checks:
        cid = str(chk["id"])
        cmd = _resolve_command([str(x) for x in chk["command"]])
        budget = float(chk.get("budget_sec", 15))
        hard_timeout = max(budget * 3.0, min_timeout_sec)
        t0 = time.monotonic()
        rc, timed_out, out_s, err_s = _run_bounded(cmd, cwd=repo_root, timeout_sec=hard_timeout)
        dt = round(time.monotonic() - t0, 3)
        over_budget = dt > budget
        if rc != 0:
            overall_rc = 1
        results.append({
            "id": cid,
            "rc": rc,
            "wall_s": dt,
            "budget_sec": budget,
            "hard_timeout_sec": hard_timeout,
            "timed_out": timed_out,
            "over_budget": over_budget,
            "stdout": out_s,
            "stderr": err_s,
        })
        status_tok = "PASS" if rc == 0 else ("TIMEOUT" if timed_out else "FAIL")
        budget_note = f" [OVER BUDGET > {budget}s]" if over_budget else ""
        print(f"[{status_tok}] {cid} ({dt:.2f}s / {budget:.0f}s){budget_note}")
        if rc != 0:
            if out_s:
                print(f"--- {cid} stdout ---\n{out_s}", file=sys.stderr)
            if err_s:
                print(f"--- {cid} stderr ---\n{err_s}", file=sys.stderr)

    total_wall = round(time.monotonic() - t_suite0, 3)
    report = {
        "schema_version": 1,
        "overall_rc": overall_rc,
        "total_wall_s": total_wall,
        "total_budget_sec": total_budget,
        "total_over_budget": total_wall > total_budget,
        "checks": results,
    }
    return overall_rc, report


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run fast checks declared in ci/fast_checks.toml")
    ap.add_argument("--repo-root", default=str(REPO_ROOT))
    ap.add_argument("--config", default="")
    ap.add_argument("--json-out", default="")
    args = ap.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    cfg_path = Path(args.config).resolve() if args.config else (repo_root / "ci" / "fast_checks.toml")
    rc, report = run_suite(repo_root, cfg_path)
    if args.json_out:
        out_p = Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
