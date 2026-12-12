#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-2 `audit-pass1` / `audit-pass2` driver using explicit stable Rust 1.100.0 (zero ws-bundle)."""

from __future__ import annotations

import argparse
import os
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402


PASS1_MAX_WORKERS = 16
PASS2_MAX_WORKERS = 12


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run clean TCB-isolated Pass-1 or Pass-2 audit.")
    ap.add_argument("--pass", dest="audit_pass", required=True, choices=("1", "2"))
    ap.add_argument("--shard", default=None, help="Optional `<i/n>` Pass-1 theory shard (defaults to `ANNEAL_CI_SHARD`).")
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--stable-bin", type=pathlib.Path, default=_common.DEFAULT_STABLE_BIN)
    ap.add_argument("--stable-rustup", type=pathlib.Path, default=_common.DEFAULT_STABLE_RUSTUP)
    ap.add_argument("--lean-bin", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/audit"))
    ap.add_argument("--miri-cache-dir", type=pathlib.Path, default=None)
    ap.add_argument("--mem-mib", type=int, default=None)
    ap.add_argument("--nproc", type=int, default=None)
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def stable_toolchain_env(
    stable_bin: pathlib.Path,
    stable_rustup: pathlib.Path,
    target_dir: pathlib.Path,
    workers: int,
    mem_mib: int,
) -> dict[str, str]:
    """Build explicit stable 1.100.0 env that prevents nightly PATH/RUSTUP shadowing."""
    base_path = os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin")
    return {
        "PATH": f"{stable_bin}:{base_path}",
        "RUSTUP_HOME": str(stable_rustup),
        "CARGO": str(stable_bin / "cargo"),
        "RUSTC": str(stable_bin / "rustc"),
        "CARGO_TARGET_DIR": str(target_dir),
        "ANNEAL_RUST_STABLE_BIN": str(stable_bin),
        "ANNEAL_COMPILE_WORKERS": str(max(1, workers)),
        "LEAN_MEMORY_LIMIT_MIB": str(mem_mib),
    }


def build_steps(args: argparse.Namespace) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    work = args.work_dir
    mem_mib = args.mem_mib if args.mem_mib is not None else _common.detect_effective_mem_mib()
    nproc = args.nproc if args.nproc is not None else (os.cpu_count() or 4)
    workers = _common.compute_lean_workers(mem_mib, nproc)
    offline = _common.cargo_offline_args(args.vendor_dir)
    target_dir = args.scratch_dir / f"target-pass{args.audit_pass}"
    cargo = str(args.stable_bin / "cargo")
    audit_bin = str(target_dir / "release/anneal-audit")

    build_audit = [cargo, "build", "--release", "--locked", "-p", "anneal-audit", *offline]

    if args.audit_pass == "1":
        shard = args.shard or os.environ.get("ANNEAL_CI_SHARD") or ""
        p1_workers = min(PASS1_MAX_WORKERS, workers["pass1_workers"])
        env = stable_toolchain_env(
            args.stable_bin,
            args.stable_rustup,
            target_dir,
            p1_workers,
            workers["pass1_mem_mib"],
        )
        if shard:
            run_pass1 = [
                audit_bin,
                "--lean", str(args.lean_bin),
                "--anneal-root", str(work),
                "--no-olean-cache",
                "--pass1-theory-shard", shard,
            ]
        else:
            run_pass1 = [
                audit_bin,
                "--lean", str(args.lean_bin),
                "--anneal-root", str(work),
                "--no-olean-cache",
                "--pass1-scope", "full",
            ]
        run_cargo_boundary = [
            audit_bin,
            "--anneal-root", str(work),
            "--cargo-boundary-only",
        ]
        steps: list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]] = [
            ("build-anneal-audit-stable", build_audit, work, env),
            ("run-audit-pass1", run_pass1, work, env),
        ]
        if not shard or shard.startswith("1/"):
            steps.append(("run-audit-cargo-boundary", run_cargo_boundary, work, env))
        return steps

    p2_workers = min(PASS2_MAX_WORKERS, workers["pass2_workers"])
    env = stable_toolchain_env(
        args.stable_bin,
        args.stable_rustup,
        target_dir,
        p2_workers,
        workers["pass2_mem_mib"],
    )
    miri_cache = args.miri_cache_dir or (args.scratch_dir / "miri-cache")
    run_pass2 = [
        audit_bin,
        "--lean", str(args.lean_bin),
        "--anneal-root", str(work),
        "--correspondence-only",
        "--require-correspondence",
        "--miri-cache-dir", str(miri_cache),
    ]
    run_canaries = [
        "python3", "-I", "-B", str(work / "ci/check_pass2_canaries.py"),
        "--lean", str(args.lean_bin),
        "--miri-cache-dir", str(miri_cache),
        "--jobs", str(p2_workers),
        "--allow-unsandboxed",
    ]
    return [
        ("build-anneal-audit-stable", build_audit, work, env),
        ("run-audit-pass2", run_pass2, work, env),
        ("run-pass2-canaries", run_canaries, work, env),
    ]


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if not args.dry_run:
        args.scratch_dir.mkdir(parents=True, exist_ok=True)
    shard = (args.shard or os.environ.get("ANNEAL_CI_SHARD") or "") if args.audit_pass == "1" else ""
    return _common.run_steps(
        f"audit-pass{args.audit_pass}",
        build_steps(args),
        dry_run=args.dry_run,
        meta_path=args.meta_out,
        shard=shard or None,
    )


if __name__ == "__main__":
    raise SystemExit(main())
