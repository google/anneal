#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-2 guard-mutation driver (`--lean-only` 1,010 Lean guards and `--suite extract_guards` 183 Rust guards)."""

from __future__ import annotations

import argparse
import os
import pathlib
import shutil
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run Lean or Rust extract_guards mutation suites.")
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--lean-only", action="store_true", help="Run all 1,010 Lean guards.")
    mode.add_argument("--suite", choices=("extract_guards",), help="Run Rust extract_guards suite.")
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--shard", default=None, help="Optional `<i/n>` shard (defaults to `ANNEAL_CI_SHARD`).")
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--lean-bin", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument("--rustc-bin", default=None)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/guard-mutation"))
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def discover_catalog_files(work_dir: pathlib.Path, *, extract_only: bool) -> list[pathlib.Path]:
    catalog_dir = work_dir / "ci/guard_mutation"
    if not catalog_dir.is_dir():
        return []
    files = sorted(catalog_dir.glob("*.toml"))
    if extract_only:
        return [p for p in files if p.name.startswith("extract_")]
    return [p for p in files if not p.name.startswith("extract_")]


def build_steps(args: argparse.Namespace) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    work = args.work_dir
    jobs = str(max(1, min(args.jobs, os.cpu_count() or 1)))
    runner = work / "ci/check_guard_mutation.py"
    rustc_bin = args.rustc_bin or shutil.which("rustc") or "rustc"
    cargo_home = args.scratch_dir / "inert-cargo-home"
    offline_env = _common.cargo_offline_env(args.vendor_dir, cargo_home=cargo_home)
    shard = args.shard or os.environ.get("ANNEAL_CI_SHARD") or ""
    shard_args = ["--shard", shard] if shard else []

    if args.lean_only:
        cmd = [
            "python3", "-I", "-B", str(runner),
            "--lean-only",
            "--lean", str(args.lean_bin),
            "--jobs", jobs,
            *shard_args,
        ]
        return [("guard-mutation-lean", cmd, work, offline_env)]

    # `guard-mutation-extract` runs offline with inert vendored CARGO_HOME (zero
    # ws-bundle).
    offline = _common.cargo_offline_args(args.vendor_dir)
    target_dir = args.scratch_dir / "target-extract-unwind"
    env = {
        **offline_env,
        "CARGO_TARGET_DIR": str(target_dir),
        "RUSTC": rustc_bin,
    }
    baseline_cmd = [
        "cargo", "test", "--no-run", "--locked", "-p", "anneal-rustc-capture",
        "--config", 'profile.dev.panic="unwind"', *offline,
    ]
    suite_cmd = [
        "python3", "-I", "-B", str(runner),
        "--suite", "extract_guards",
        "--lean", str(args.lean_bin),
        "--rustc", rustc_bin,
        "--jobs", jobs,
        *shard_args,
    ]
    return [
        ("build-extract-unwind-baseline", baseline_cmd, work, env),
        ("guard-mutation-extract", suite_cmd, work, env),
    ]


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if not args.dry_run:
        _common.prepare_offline_cargo_home(args.scratch_dir / "inert-cargo-home", args.vendor_dir)
    check_id = "guard-mutation-lean" if args.lean_only else "guard-mutation-extract"
    return _common.run_steps(check_id, build_steps(args), dry_run=args.dry_run, meta_path=args.meta_out)


if __name__ == "__main__":
    raise SystemExit(main())
