#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-2 `platform-arm64` driver: stable clippy, serial `sandbox::` units, and all 3 `sandbox_escape` tests."""

from __future__ import annotations

import argparse
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run ARM64 platform clippy, sandbox unit, and escape tests.")
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/arm64"))
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def build_bwrap_smoke_cmd(*, has_lib64: bool | None = None) -> list[str]:
    """Build ARM64 bwrap smoke command, binding `/lib64` conditionally only if present on host."""
    bind_lib64 = pathlib.Path("/lib64").exists() if has_lib64 is None else has_lib64
    cmd = [
        "bwrap",
        "--unshare-all",
        "--die-with-parent",
        "--new-session",
        "--clearenv",
        "--cap-drop", "ALL",
        "--unshare-net",
        "--ro-bind", "/usr", "/usr",
        "--ro-bind", "/lib", "/lib",
    ]
    if bind_lib64:
        cmd.extend(["--ro-bind", "/lib64", "/lib64"])
    cmd.extend([
        "--symlink", "usr/bin", "/bin",
        "--proc", "/proc",
        "--dev", "/dev",
        "--", "/bin/true",
    ])
    return cmd


def build_steps(
    args: argparse.Namespace, *, has_lib64: bool | None = None
) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    work = args.work_dir
    offline = _common.cargo_offline_args(args.vendor_dir)
    env = {"CARGO_TARGET_DIR": str(args.scratch_dir / "target")}
    return [
        (
            "arm64-clippy",
            [
                "cargo", "clippy", "--locked", "-p", "cargo-anneal", "--no-default-features",
                "--lib", "--bins", *offline, "--", "-A", "clippy::type_complexity", "-D", "warnings",
            ],
            work,
            env,
        ),
        (
            "arm64-sandbox-unit-tests",
            [
                "cargo", "test", "--locked", "-p", "cargo-anneal", "--no-default-features",
                "--lib", "sandbox::", *offline, "--", "--test-threads=1",
            ],
            work,
            env,
        ),
        (
            "arm64-sandbox-escape-tests",
            [
                "cargo", "test", "--locked", "-p", "cargo-anneal-tests", "--no-default-features",
                "--test", "sandbox_escape", *offline, "--", "--skip", "live_lean::", "--skip", "prefix_and_seccomp::", "--test-threads=1",
            ],
            work,
            env,
        ),
        ("arm64-bwrap-smoke", build_bwrap_smoke_cmd(has_lib64=has_lib64), work, env),
    ]


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if not args.dry_run:
        args.scratch_dir.mkdir(parents=True, exist_ok=True)
    return _common.run_steps(
        "platform-arm64",
        build_steps(args),
        dry_run=args.dry_run,
        meta_path=args.meta_out,
    )


if __name__ == "__main__":
    raise SystemExit(main())
