#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-2 dogfood verification driver (`zerocopy`, `starnix`, and `starnix-and-installed`)."""

from __future__ import annotations

import argparse
import os
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402

CONSTRUCTIVE_AXIOMS = "propext,Quot.sound"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run dogfood verification suites.")
    ap.add_argument("--target", required=True, choices=("zerocopy", "starnix", "starnix-and-installed"))
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--bundle-dir", type=pathlib.Path, default=_common.CANONICAL_BUNDLE_DIR)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--target-dir", type=pathlib.Path, default=_common.CANONICAL_TARGET_DIR)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/dogfood"))
    ap.add_argument("--lean-bin", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument(
        "--zerocopy-root",
        type=pathlib.Path,
        default=pathlib.Path("/opt/zerocopy-dogfood/zerocopy"),
    )
    ap.add_argument(
        "--starnix-root",
        type=pathlib.Path,
        default=pathlib.Path("/opt/starnix-ebpf-src"),
    )
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def build_steps(args: argparse.Namespace) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    work = args.work_dir
    prebuilt_dir = args.scratch_dir / "prebuilt-oleans"
    oleans_archive = args.bundle_dir / "anneal-bundled-oleans-v1/bundled-oleans.tar.zst"
    capture_bin = args.bundle_dir / "anneal-rustc-capture-v1/anneal-rustc-capture"
    runtime_env = _common.test_runtime_env(
        args.bundle_dir,
        args.target_dir,
        args.scratch_dir,
        lean_bin=args.lean_bin,
        zerocopy_root=args.zerocopy_root,
        starnix_root=args.starnix_root,
    )
    offline_env = _common.cargo_offline_env(args.vendor_dir, cargo_home=args.scratch_dir / "cargo-home")
    sysroot = runtime_env["ANNEAL_SYSROOT"]
    cargo_anneal = args.bundle_dir / "anneal-ws-nextest-archive-v1/cargo-anneal"
    base_env = {
        **runtime_env,
        **offline_env,
        "HOME": str(args.scratch_dir / "home"),
        "RUSTC": f"{sysroot}/bin/rustc",
        "RUSTDOC": f"{sysroot}/bin/rustdoc",
        "PATH": f"{sysroot}/bin:{args.lean_bin.parent}:{os.environ.get('PATH', '/usr/local/bin:/usr/bin:/bin')}",
        "ANNEAL_PREBUILT_DIR": str(prebuilt_dir),
        "ANNEAL_BUNDLED_OLEANS": str(oleans_archive),
        "ANNEAL_CAPTURE": str(capture_bin),
        "ANNEAL_AXIOM_CEILING": CONSTRUCTIVE_AXIOMS,
    }

    unpack_oleans = (
        "unpack-bundled-oleans",
        [
            "bash", "-euo", "pipefail", "-c",
            f'mkdir -p "{prebuilt_dir}" && '
            f'if [ -f "{oleans_archive}" ]; then tar --zstd -xf "{oleans_archive}" -C "{prebuilt_dir}"; fi',
        ],
        work,
        base_env,
    )

    if args.target == "zerocopy":
        return [
            unpack_oleans,
            (
                "dogfood-zerocopy-verify",
                [
                    "python3", "-I", "-B", str(work / "ci/verify_zerocopy.py"),
                    "--proofs-dir", str(args.zerocopy_root / "proofs"),
                    "--src-dir", str(args.zerocopy_root / "src"),
                    "--prebuilt-dir", str(prebuilt_dir),
                    "--cli", str(cargo_anneal),
                    "--capture", str(capture_bin),
                    "--sysroot", sysroot,
                    "--lean", str(args.lean_bin),
                ],
                work,
                base_env,
            ),
        ]

    spec_target = args.scratch_dir / "anneal-spec-target"
    spec_script = (
        f'env -u RUSTFLAGS cargo build --locked --offline -p anneal-spec-lower '
        f'--manifest-path "{work}/tools/anneal-spec/Cargo.toml" --target-dir "{spec_target}" && '
        f'python3 -I -B "{work}/ci/verify_anneal_spec_zerocopy.py" '
        f'--zerocopy-proofs-dir "{args.zerocopy_root}/proofs" '
        f'--src-dir "{args.zerocopy_root}/src" '
        f'--prebuilt-dir "{prebuilt_dir}" '
        f'--cli "{cargo_anneal}" '
        f'--capture "{capture_bin}" '
        f'--sysroot "{sysroot}" '
        f'--lean "{args.lean_bin}" '
        f'--lower "{spec_target}/debug/anneal-spec-lower"'
    )
    starnix_steps = [
        unpack_oleans,
        (
            "starnix-ebpf-e2e",
            [
                "python3", "-I", "-B", str(work / "ci/verify_starnix_e2e.py"),
                "--source-dir", str(args.starnix_root),
                "--prebuilt-dir", str(prebuilt_dir),
                "--cli", str(cargo_anneal),
                "--capture", str(capture_bin),
                "--sysroot", sysroot,
                "--lean", str(args.lean_bin),
            ],
            work,
            base_env,
        ),
        (
            "anneal-spec-zerocopy",
            ["bash", "-euo", "pipefail", "-c", spec_script],
            work,
            base_env,
        ),
    ]
    if args.target == "starnix":
        return starnix_steps
    smoke_script = str(pathlib.Path(__file__).resolve().parent / "installed_smoke.py")
    return [
        *starnix_steps,
        (
            "installed-smoke-suite",
            [
                "python3", "-I", "-B", smoke_script,
                "--work-dir", str(work),
                "--bundle-dir", str(args.bundle_dir),
                "--vendor-dir", str(args.vendor_dir),
                "--target-dir", str(args.target_dir),
                "--zerocopy-root", str(args.zerocopy_root),
                "--lean-bin", str(args.lean_bin),
            ],
            work,
            base_env,
        ),
    ]


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if not args.dry_run:
        for d in (args.scratch_dir, args.scratch_dir / "home"):
            d.mkdir(parents=True, exist_ok=True)
        _common.prepare_offline_cargo_home(args.scratch_dir / "cargo-home", args.vendor_dir)
    return _common.run_steps(
        f"dogfood-{args.target}",
        build_steps(args),
        dry_run=args.dry_run,
        meta_path=args.meta_out,
    )


if __name__ == "__main__":
    raise SystemExit(main())
