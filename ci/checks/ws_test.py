#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-2 `ws-test` driver: stateless nextest shard runner excluding the exact 5 heavy selectors."""

from __future__ import annotations

import argparse
import os
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _bundle_stage  # noqa: E402
import _common  # noqa: E402

HEAVY_SELECTORS: tuple[str, ...] = (
    "package(anneal-differential-tests)",
    "binary(boundary_audit) & test(/pass2_module_isolation::correspondence/)",
    "test(/sharded_cyclic_crate_verifies_cross_shard_dag_id_tree_and_incremental_cache/)",
    "binary(batch_verify)",
    "binary(kernel_physics)",
)


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run sharded workspace nextest archive tests.")
    ap.add_argument(
        "--shard",
        default=None,
        help="Partition shard `<i/n>` (defaults to `ANNEAL_CI_SHARD` or `1/4`).",
    )
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--bundle-dir", type=pathlib.Path, default=_common.CANONICAL_BUNDLE_DIR)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--archive", type=pathlib.Path, default=None)
    ap.add_argument("--archive-sha256", default=None)
    ap.add_argument("--target-dir", type=pathlib.Path, default=_common.CANONICAL_TARGET_DIR)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/ws-test"))
    ap.add_argument("--lean-bin", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument(
        "--zerocopy-root",
        type=pathlib.Path,
        default=pathlib.Path("/opt/zerocopy-dogfood/zerocopy"),
    )
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def resolve_shard(args: argparse.Namespace) -> str:
    return args.shard or os.environ.get("ANNEAL_CI_SHARD") or "1/4"


def resolve_archive(args: argparse.Namespace) -> pathlib.Path:
    return args.archive or (args.bundle_dir / "anneal-ws-nextest-archive-v1/ws-nextest-archive.tar.zst")


def exclude_heavy_filter_expr() -> str:
    return " & ".join(f"not ({sel})" for sel in HEAVY_SELECTORS)


def build_steps(args: argparse.Namespace) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    shard = resolve_shard(args)
    archive = resolve_archive(args)
    cmd = [
        "cargo", "nextest", "run",
        "--archive-file", str(archive),
        "--workspace-remap", str(args.work_dir),
        "--extract-to", str(args.target_dir.parent),
        "--extract-overwrite",
        "--partition", f"hash:{shard}",
        "-E", exclude_heavy_filter_expr(),
        "--no-fail-fast",
    ]
    env = _bundle_stage.staged_bundle_env(
        args.scratch_dir,
        args.target_dir,
        zerocopy_root=args.zerocopy_root,
    )
    return [(f"nextest-shard-{shard}", cmd, args.work_dir, env)]


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    shard = resolve_shard(args)
    if not args.dry_run:
        for d in (args.scratch_dir, args.scratch_dir / "home", args.target_dir.parent):
            d.mkdir(parents=True, exist_ok=True)
        _common.prepare_offline_cargo_home(args.scratch_dir / "cargo-home", args.vendor_dir)
        _common.verify_regular_file(resolve_archive(args), expected_sha256=args.archive_sha256)
        _bundle_stage.stage_omnibus_install_root(
            args.work_dir, args.bundle_dir, args.scratch_dir, lean_bin=args.lean_bin, with_miri=True,
        )
    return _common.run_steps(
        "ws-test",
        build_steps(args),
        dry_run=args.dry_run,
        meta_path=args.meta_out,
        shard=shard,
    )


if __name__ == "__main__":
    raise SystemExit(main())
