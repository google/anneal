#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-2 `ws-meta-and-ring0` driver: bundle freshness, --no-default-features, doc tests, and bare-rustc Ring-0 checks."""

from __future__ import annotations

import argparse
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402

MIR_IR_FEATURE_MATRIX: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("none", ()),
    ("raw", ("raw",)),
    ("ast", ("ast",)),
    ("raw-ast", ("raw", "ast")),
)


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run ws-meta-and-ring0 check.")
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/ring0"))
    ap.add_argument("--lean-bin", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def build_steps(args: argparse.Namespace) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    work = args.work_dir
    offline = _common.cargo_offline_args(args.vendor_dir)
    opt = [
        "--config", "profile.dev.package.cpufeatures.opt-level=3", "--config", "profile.dev.package.digest.opt-level=3",
        "--config", "profile.dev.package.sha2.opt-level=3", "--config", "profile.dev.package.zstd-sys.opt-level=3",
    ]
    out_dir = args.scratch_dir / "bare-rustc"
    sysroot = _common.detect_rust_sysroot()
    ld_lib = f"{sysroot}/lib:{_common.DEFAULT_RUNTIME_LIBS}"
    install_root = args.scratch_dir / "xdg-cache/anneal/toolchain/extracted"
    target_env = {
        "CARGO_TARGET_DIR": str(args.scratch_dir / "target"),
        "XDG_CACHE_HOME": str(args.scratch_dir / "xdg-cache"),
        "ANNEAL_TEST_INSTALL_ROOT": str(install_root),
        "ANNEAL_LEAN": str(args.lean_bin),
        "ANNEAL_SYSROOT": sysroot,
        "ANNEAL_TEST_RUST_SYSROOT": sysroot,
        "RUSTDOC": f"{sysroot}/bin/rustdoc",
        "LD_LIBRARY_PATH": ld_lib,
        "RUSTFLAGS": f"-Lnative={sysroot}/lib -Clink-arg=-Wl,-rpath,{sysroot}/lib",
    }
    elab_env = {**target_env, "ANNEAL_REQUIRE_LEAN": "1"}
    core_rlib = str(out_dir / "libanneal_core_verified.rlib")
    tcb_rlib = str(out_dir / "libanneal_tcb_verify.rlib")
    tcb_bin = str(out_dir / "anneal-tcb-verify")
    elab_rlib = str(out_dir / "libanneal_stage_elab.rlib")
    elab_bin = str(out_dir / "anneal-stage-elab")
    steps: list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]] = [
        ("bundle-freshness-check", ["cargo", "run", "--locked", "-p", "cargo-anneal", "--example", "regenerate_bundle", *opt, *offline, "--", "--root", str(work), "--check"], work, target_env),
        ("no-default-features-cargo-anneal", ["cargo", "nextest", "run", "--locked", "-p", "cargo-anneal", "--no-default-features", "--lib", "--bin", "cargo-anneal", "--no-fail-fast", *opt, *offline], work, target_env),
        ("no-default-features-cli-inspect", ["cargo", "nextest", "run", "--locked", "-p", "cargo-anneal-tests", "--no-default-features", "--test", "cli", "--test", "inspect", "--no-fail-fast", *opt, *offline], work, target_env),
        ("workspace-doc-tests", ["cargo", "test", "--workspace", "--locked", "--doc", *opt, *offline], work, target_env),
        (
            "ring0-all-targets",
            [
                "cargo", "test", "--locked", "--all-targets",
                "-p", "anneal-core-verified", "-p", "anneal-mir-ir", "-p", "anneal-tcb-verify",
                *offline,
            ],
            work,
            target_env,
        ),
        (
            "stage-elab-tests",
            ["cargo", "test", "--locked", "--manifest-path", str(work / "tools/anneal-stage-elab/Cargo.toml"), *offline],
            work,
            elab_env,
        ),
        (
            "bare-rustc-core-verified",
            [
                "rustc", "--edition=2024", "--crate-name", "anneal_core_verified", "--crate-type", "rlib",
                "-D", "warnings", "--out-dir", str(out_dir), str(work / "trusted/core-verified/src/lib.rs"),
            ],
            work,
            None,
        ),
    ]

    for label, feats in MIR_IR_FEATURE_MATRIX:
        cmd = [
            "rustc", "--edition=2024", "--crate-name", "anneal_mir_ir", "--crate-type", "rlib",
            "--extern", f"anneal_core_verified={core_rlib}", "-D", "warnings", "--out-dir", str(out_dir),
        ]
        for feat in feats:
            cmd.extend(["--cfg", f'feature="{feat}"'])
        cmd.append(str(work / "trusted/mir-ir/src/lib.rs"))
        steps.append((f"bare-rustc-mir-ir-{label}", cmd, work, None))

    steps.extend([
        (
            "bare-rustc-tcb-verify-lib",
            [
                "rustc", "--edition=2024", "--crate-name", "anneal_tcb_verify", "--crate-type", "rlib",
                "--extern", f"anneal_core_verified={core_rlib}", "-D", "warnings",
                "--out-dir", str(out_dir), str(work / "trusted/anneal-tcb-verify/src/lib.rs"),
            ],
            work,
            None,
        ),
        (
            "bare-rustc-tcb-verify-bin",
            [
                "rustc", "--edition=2024", "--crate-name", "anneal_tcb_verify_bin", "--crate-type", "bin",
                "--extern", f"anneal_tcb_verify={tcb_rlib}", "--extern", f"anneal_core_verified={core_rlib}",
                "-D", "warnings", "-o", tcb_bin, str(work / "trusted/anneal-tcb-verify/src/main.rs"),
            ],
            work,
            None,
        ),
        (
            "bare-rustc-tcb-verify-cli-smoke",
            [
                "bash", "-euo", "pipefail", "-c",
                (
                    f'set +e; '
                    f'out=$("{tcb_bin}" 2>&1); rc=$?; test "$rc" -eq 2 && grep -Fq "usage: anneal-tcb-verify" <<<"$out" && '
                    f'out=$("{tcb_bin}" lock-seal 2>&1); rc=$?; test "$rc" -eq 2 && grep -Fq "missing --cartridges PATH" <<<"$out" && '
                    f'out=$("{tcb_bin}" check-unstable-channel 2>&1); rc=$?; test "$rc" -eq 2 && grep -Fq "missing --receipt PATH" <<<"$out"'
                ),
            ],
            work,
            None,
        ),
        (
            "bare-rustc-stage-elab-lib",
            [
                "rustc", "--edition=2024", "--crate-name", "anneal_stage_elab", "--crate-type", "rlib",
                "--extern", f"anneal_core_verified={core_rlib}", "-D", "warnings",
                "--out-dir", str(out_dir), str(work / "tools/anneal-stage-elab/src/lib.rs"),
            ],
            work,
            None,
        ),
        (
            "bare-rustc-stage-elab-bin",
            [
                "rustc", "--edition=2024", "--crate-name", "anneal_stage_elab_bin", "--crate-type", "bin",
                "--extern", f"anneal_stage_elab={elab_rlib}", "--extern", f"anneal_core_verified={core_rlib}",
                "-D", "warnings", "-o", elab_bin, str(work / "tools/anneal-stage-elab/src/main.rs"),
            ],
            work,
            None,
        ),
    ])
    return steps


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if not args.dry_run:
        (args.scratch_dir / "bare-rustc").mkdir(parents=True, exist_ok=True)
        lean_src = args.lean_bin.parent.parent
        lean_dst = args.scratch_dir / "xdg-cache/anneal/toolchain/extracted/lean"
        if lean_src.is_dir() and not lean_dst.exists():
            lean_dst.parent.mkdir(parents=True, exist_ok=True)
            import shutil
            shutil.copytree(lean_src, lean_dst, symlinks=True)
    return _common.run_steps("ws-meta-and-ring0", build_steps(args), dry_run=args.dry_run, meta_path=args.meta_out)


if __name__ == "__main__":
    raise SystemExit(main())
