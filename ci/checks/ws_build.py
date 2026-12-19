#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-1b `ws_build` driver executing the 3 isolated `bwrap` sub-sandboxes."""

from __future__ import annotations

import argparse
import os
import pathlib
import shutil
import sys
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402

CAP_CAPTURE_BYTES = 512 * 1024 * 1024
CAP_NEXTEST_BYTES = 2 * 1024 * 1024 * 1024
CAP_OLEANS_BYTES = 1024 * 1024 * 1024


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Execute a Stage-1b workspace sub-sandbox build.")
    ap.add_argument(
        "--sub-sandbox",
        required=True,
        choices=("anneal-rustc-capture-v1", "anneal-ws-nextest-archive-v1", "anneal-bundled-oleans-v1"),
    )
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch"))
    ap.add_argument("--output-dir", type=pathlib.Path, default=None)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--lean-bin", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument("--sysroot", default=None)
    ap.add_argument("--base-cache-dir", type=pathlib.Path, default=None)
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def _copy_local_path_deps(work_dir: pathlib.Path, crate_dir: pathlib.Path, stage_dir: pathlib.Path, seen: set[pathlib.Path]) -> None:
    manifest = crate_dir / "Cargo.toml"
    if not manifest.is_file():
        return
    data = tomllib.loads(manifest.read_text(encoding="utf-8"))
    for section in ("dependencies", "build-dependencies"):
        for spec in data.get(section, {}).values():
            if isinstance(spec, dict) and "path" in spec:
                dep_src = (crate_dir / str(spec["path"])).resolve()
                if dep_src in seen or not dep_src.is_dir():
                    continue
                try:
                    rel = dep_src.relative_to(work_dir.resolve())
                except ValueError:
                    continue
                seen.add(dep_src)
                dst = stage_dir / rel
                if dst.exists():
                    shutil.rmtree(dst)
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copytree(dep_src, dst, symlinks=False)
                _copy_local_path_deps(work_dir, dep_src, stage_dir, seen)


def stage_standalone_rustc_capture(work_dir: pathlib.Path, stage_dir: pathlib.Path) -> pathlib.Path:
    """Stage strictly `trusted/rustc-capture/**` (+ path deps) and copy `Cargo.lock` into `trusted/rustc-capture/Cargo.lock`."""
    if (stage_dir / "Cargo.toml").exists():
        (stage_dir / "Cargo.toml").unlink()
    dst_crate = stage_dir / "trusted/rustc-capture"
    if dst_crate.exists():
        shutil.rmtree(dst_crate)
    dst_crate.parent.mkdir(parents=True, exist_ok=True)
    src_crate = work_dir / "trusted/rustc-capture"
    shutil.copytree(src_crate, dst_crate, symlinks=False)
    _copy_local_path_deps(work_dir, src_crate, stage_dir, {src_crate.resolve()})
    lock_src = work_dir / "Cargo.lock"
    if lock_src.is_file():
        # Standalone workspace root when root Cargo.toml is omitted is
        # trusted/rustc-capture/.
        shutil.copy2(lock_src, dst_crate / "Cargo.lock")
    assert not (stage_dir / "Cargo.toml").exists(), "root Cargo.toml must be omitted"
    return dst_crate / "Cargo.toml"


def build_capture_steps(args: argparse.Namespace, out_dir: pathlib.Path) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    stage_dir = args.scratch_dir / "stage-rustc-capture"
    manifest = stage_dir / "trusted/rustc-capture/Cargo.toml"
    target_dir = args.scratch_dir / "target-rustc-capture"
    offline = _common.cargo_offline_args(args.vendor_dir)
    binary = target_dir / "release/anneal-rustc-capture"
    sysroot = args.sysroot or _common.detect_rust_sysroot()
    build_env = {"RUSTFLAGS": f"-Lnative={sysroot}/lib", "CARGO_INCREMENTAL": "0"}
    build_cmd = [
        "cargo", "build", "--release", "-Z", "checksum-freshness",
        "--manifest-path", str(manifest),
        "--target-dir", str(target_dir), *offline,
    ]
    patchelf_cmd = [
        "bash", "-euo", "pipefail", "-c",
        (
            f'mkdir -p "{out_dir}" && cp -f "{binary}" "{out_dir}/anneal-rustc-capture" && '
            'SYSROOT="$(rustc --print sysroot)" && '
            f'patchelf --add-needed libz.so.1 --set-rpath "$SYSROOT/lib:/opt/anneal-nix/runtime-libs:/usr/lib/x86_64-linux-gnu" "{out_dir}/anneal-rustc-capture" && '
            f'chmod 0755 "{out_dir}/anneal-rustc-capture"'
        ),
    ]
    return [
        ("build-rustc-capture-standalone", build_cmd, stage_dir, build_env),
        ("patchelf-and-export-capture", patchelf_cmd, stage_dir, build_env),
    ]


def build_nextest_steps(args: argparse.Namespace, out_dir: pathlib.Path) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    offline = _common.cargo_offline_args(args.vendor_dir)
    opt = [
        "--config", "profile.dev.package.cpufeatures.opt-level=3", "--config", "profile.dev.package.digest.opt-level=3",
        "--config", "profile.dev.package.sha2.opt-level=3", "--config", "profile.dev.package.zstd-sys.opt-level=3",
    ]
    target_dir = _common.CANONICAL_TARGET_DIR
    env = {"CARGO_TARGET_DIR": str(target_dir), "CARGO_INCREMENTAL": "0"}
    archive = out_dir / "ws-nextest-archive.tar.zst"
    verify_mask = (
        "! command -v lean >/dev/null 2>&1 && ! command -v lake >/dev/null 2>&1 && "
        "for d in /opt/anneal-lean/bin /opt/anneal-nix/lean-toolchain/bin /opt/lean/bin; do "
        'test ! -x "$d/lean" && test ! -x "$d/lake"; done'
    )
    export_bins = (
        f'mkdir -p "{out_dir}" && '
        f'cp -f "{target_dir}/debug/anneal-diff" "{out_dir}/anneal-diff" && '
        f'cp -f "{target_dir}/debug/cargo-anneal" "{out_dir}/cargo-anneal" && '
        f'chmod 0755 "{out_dir}/anneal-diff" "{out_dir}/cargo-anneal"'
    )
    return [
        ("verify-lean-disabled", ["bash", "-euo", "pipefail", "-c", verify_mask], args.work_dir, env),
        ("build-nextest-archive", ["cargo", "nextest", "archive", "--workspace", "--locked", "-Z", "checksum-freshness", "--archive-file", str(archive), *opt, *offline], args.work_dir, env),
        ("build-anneal-diff-and-cargo-anneal", ["cargo", "build", "--locked", "-Z", "checksum-freshness", "-p", "anneal-differential-tests", "--bin", "anneal-diff", "-p", "cargo-anneal", "--bin", "cargo-anneal", *opt, *offline], args.work_dir, env),
        ("export-nextest-binaries", ["bash", "-euo", "pipefail", "-c", export_bins], args.work_dir, env),
    ]


def build_oleans_steps(args: argparse.Namespace, out_dir: pathlib.Path) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    workers = _common.compute_lean_workers(_common.detect_effective_mem_mib(), os.cpu_count() or 4)
    builder = str(pathlib.Path(__file__).resolve().parent / "_olean_builder.py")
    cmd = [
        "python3", "-I", "-B", builder,
        "--work-dir", str(args.work_dir),
        "--output-dir", str(out_dir),
        "--scratch-dir", str(args.scratch_dir / "oleans"),
        "--lean", str(args.lean_bin),
        "--workers", str(max(1, workers["pass1_workers"])),
        "--mem-mib", str(workers["pass1_mem_mib"]),
    ]
    env = {"LEAN_MEMORY_LIMIT_MIB": str(workers["pass1_mem_mib"]), "ANNEAL_OLEAN_OUT_DIR": str(out_dir)}
    if args.base_cache_dir is not None:
        cmd.extend(["--base-cache-dir", str(args.base_cache_dir)])
        env["ANNEAL_OLEAN_BASE_CACHE_RO"] = str(args.base_cache_dir)
    return [("build-bundled-oleans-direct-lean", cmd, args.work_dir, env)]


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    out_dir = args.output_dir or (args.scratch_dir / "out" / args.sub_sandbox)
    if args.sub_sandbox == "anneal-rustc-capture-v1":
        if not args.dry_run:
            out_dir.mkdir(parents=True, exist_ok=True)
            stage_standalone_rustc_capture(args.work_dir, args.scratch_dir / "stage-rustc-capture")
        steps = build_capture_steps(args, out_dir)
    elif args.sub_sandbox == "anneal-ws-nextest-archive-v1":
        if not args.dry_run:
            out_dir.mkdir(parents=True, exist_ok=True)
        steps = build_nextest_steps(args, out_dir)
    else:
        if not args.dry_run:
            out_dir.mkdir(parents=True, exist_ok=True)
        steps = build_oleans_steps(args, out_dir)
    return _common.run_steps(f"ws-build:{args.sub_sandbox}", steps, dry_run=args.dry_run, meta_path=args.meta_out)


if __name__ == "__main__":
    raise SystemExit(main())
