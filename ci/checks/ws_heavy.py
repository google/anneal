#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-2 heavy verification driver (`diff-and-corresp`, split suites, and legacy `suite`)."""

from __future__ import annotations

import argparse
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _bundle_stage  # noqa: E402
import _common  # noqa: E402

SEL_BOUNDARY_CORRESP = "binary(boundary_audit) & test(/pass2_module_isolation::correspondence/)"
SEL_SHARDED_CYCLIC = "test(/sharded_cyclic_crate_verifies_cross_shard_dag_id_tree_and_incremental_cache/)"
SEL_BATCH_VERIFY = "binary(batch_verify)"
SEL_KERNEL_PHYSICS = "binary(kernel_physics)"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run Stage-2 heavy workspace suites.")
    ap.add_argument(
        "--mode",
        required=True,
        choices=("diff-and-corresp", "suite", "sharded-dag", "batch-verify", "kernel-physics"),
    )
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--bundle-dir", type=pathlib.Path, default=_common.CANONICAL_BUNDLE_DIR)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--archive", type=pathlib.Path, default=None)
    ap.add_argument("--archive-sha256", default=None)
    ap.add_argument("--anneal-diff-bin", type=pathlib.Path, default=None)
    ap.add_argument("--target-dir", type=pathlib.Path, default=_common.CANONICAL_TARGET_DIR)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/ws-heavy"))
    ap.add_argument("--lean-bin", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def resolve_archive(args: argparse.Namespace) -> pathlib.Path:
    return args.archive or (args.bundle_dir / "anneal-ws-nextest-archive-v1/ws-nextest-archive.tar.zst")


def resolve_diff_bin(args: argparse.Namespace) -> pathlib.Path:
    return args.anneal_diff_bin or (args.bundle_dir / "anneal-ws-nextest-archive-v1/anneal-diff")


def _nextest_cmd(args: argparse.Namespace, filter_expr: str) -> list[str]:
    return [
        "cargo", "nextest", "run",
        "--archive-file", str(resolve_archive(args)),
        "--workspace-remap", str(args.work_dir),
        "--extract-to", str(args.target_dir.parent),
        "--extract-overwrite",
        "-E", filter_expr,
        "--no-fail-fast",
    ]


def build_steps(args: argparse.Namespace) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    work = args.work_dir
    diff_bin = resolve_diff_bin(args)
    _, install_root = _bundle_stage.install_paths(args.scratch_dir)
    env = _bundle_stage.staged_bundle_env(args.scratch_dir, args.target_dir)
    env["ANNEAL_DIFF_BIN"] = str(diff_bin)
    if args.mode == "diff-and-corresp":
        capture_bin = install_root / "bin/anneal-rustc-capture"
        return [
            (
                "differential-mir-oracle",
                [
                    "python3", "-I", "-B", str(work / "ci/check_mir_differential.py"),
                    "--anneal-diff-bin", str(diff_bin),
                    "--capture-bin", str(capture_bin),
                    "--cache-root", str(args.scratch_dir / "diff-cache"),
                    "--allow-unknown-git",
                ],
                work,
                env,
            ),
            ("boundary-audit-pass2-correspondence", _nextest_cmd(args, SEL_BOUNDARY_CORRESP), work, env),
        ]
    if args.mode == "sharded-dag":
        return [("heavy-sharded-cyclic", _nextest_cmd(args, SEL_SHARDED_CYCLIC), work, env)]
    if args.mode == "batch-verify":
        return [("heavy-batch-verify", _nextest_cmd(args, SEL_BATCH_VERIFY), work, env)]
    if args.mode == "kernel-physics":
        return [("heavy-kernel-physics", _nextest_cmd(args, SEL_KERNEL_PHYSICS), work, env)]
    return [
        ("heavy-sharded-cyclic", _nextest_cmd(args, SEL_SHARDED_CYCLIC), work, env),
        ("heavy-batch-verify", _nextest_cmd(args, SEL_BATCH_VERIFY), work, env),
        ("heavy-kernel-physics", _nextest_cmd(args, SEL_KERNEL_PHYSICS), work, env),
    ]


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if not args.dry_run:
        for d in (args.scratch_dir, args.scratch_dir / "home", args.scratch_dir / "diff-cache", args.target_dir.parent):
            d.mkdir(parents=True, exist_ok=True)
        _common.prepare_offline_cargo_home(args.scratch_dir / "cargo-home", args.vendor_dir)
        _common.verify_regular_file(resolve_archive(args), expected_sha256=args.archive_sha256)
        _bundle_stage.stage_omnibus_install_root(
            args.work_dir, args.bundle_dir, args.scratch_dir, lean_bin=args.lean_bin, with_miri=True,
        )
    return _common.run_steps(
        f"ws-heavy-{args.mode}",
        build_steps(args),
        dry_run=args.dry_run,
        meta_path=args.meta_out,
    )


if __name__ == "__main__":
    raise SystemExit(main())
