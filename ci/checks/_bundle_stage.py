#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Shared Stage-2 helper to materialize the canonical omnibus install tree from Stage-1b outputs."""

from __future__ import annotations

import os
import pathlib
import shutil
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402

FULL_OPT_ARGS: tuple[str, ...] = (
    "--config", "profile.dev.package.cpufeatures.opt-level=3",
    "--config", "profile.dev.package.digest.opt-level=3",
    "--config", "profile.dev.package.sha2.opt-level=3",
    "--config", "profile.dev.package.zstd-sys.opt-level=3",
)


def install_paths(scratch_dir: pathlib.Path) -> tuple[pathlib.Path, pathlib.Path]:
    cache_root = scratch_dir / "ws-toolchain"
    return cache_root, cache_root / "anneal/toolchain/extracted"


def stage_omnibus_install_root(
    work_dir: pathlib.Path,
    bundle_dir: pathlib.Path,
    scratch_dir: pathlib.Path,
    *,
    lean_bin: pathlib.Path = _common.DEFAULT_LEAN_BIN,
    with_miri: bool = True,
) -> tuple[pathlib.Path, pathlib.Path]:
    """Stage `<scratch>/ws-toolchain/anneal/toolchain/extracted` via `pack_omnibus_archive.sh`."""
    cache_root, install_root = install_paths(scratch_dir)
    prebuilt_cache = scratch_dir / "prebuilt-base-cache"
    omnibus_work = scratch_dir / "omnibus-work"
    oleans_archive = bundle_dir / "anneal-bundled-oleans-v1/bundled-oleans.tar.zst"
    capture_bin = bundle_dir / "anneal-rustc-capture-v1/anneal-rustc-capture"
    rust_tc = _common.detect_rust_sysroot()
    lean_tc = lean_bin.parent.parent
    jobs = str(min(16, max(1, os.cpu_count() or 1)))

    for p in (cache_root, prebuilt_cache, omnibus_work):
        shutil.rmtree(p, ignore_errors=True)
    prebuilt_cache.mkdir(parents=True, exist_ok=True)
    install_root.parent.mkdir(parents=True, exist_ok=True)

    subprocess.run(["tar", "--zstd", "-xf", str(oleans_archive), "-C", str(prebuilt_cache)], check=True)
    # `prebuild_bundled_oleans.py` requires `lean-exec.sha256` alongside
    # `manifest.json`
    # to validate `--base-cache-dir` and perform a zero-Lean full cache restore.
    (prebuilt_cache / "lean-exec.sha256").write_text(_common.verify_regular_file(lean_bin) + "\n", encoding="utf-8")
    subprocess.run(
        [
            "bash", str(work_dir / "ci/pack_omnibus_archive.sh"),
            "--platform", "linux",
            "--anneal-root", str(work_dir),
            "--rust-toolchain", rust_tc,
            "--lean-toolchain", str(lean_tc),
            "--lean-exec", str(lean_bin),
            "--rustc-capture-bin", str(capture_bin),
            "--libz", str(_common.DEFAULT_RUNTIME_LIBS / "libz.so.1"),
            "--libgcc-s", str(_common.DEFAULT_RUNTIME_LIBS / "libgcc_s.so.1"),
            "--python", "/usr/bin/python3",
            "--work-dir", str(omnibus_work),
            "--prebuild-jobs", jobs,
            "--zstd-jobs", jobs,
            "--prebuilt-oleans-base-cache", str(prebuilt_cache),
            "--stage-dir", str(install_root),
        ],
        check=True,
    )
    if with_miri:
        overlay_cmd = (
            f'tar --mode="u+w" --hard-dereference --sort=name --mtime=@0 '
            f'--owner=0 --group=0 --numeric-owner -C "{rust_tc}" -cf - '
            f'bin/miri bin/cargo-miri lib/rustlib/src | '
            f'tar --no-same-owner -xf - -C "{install_root}/rust"'
        )
        subprocess.run(["bash", "-euo", "pipefail", "-c", overlay_cmd], check=True)

    check_cmd = [
        "/usr/bin/python3", "-I", "-B", str(work_dir / "ci/check_bundle_tree.py"),
        "--cache-root", str(cache_root),
        "--root", str(install_root),
    ]
    if with_miri:
        check_cmd.append("--require-miri")
    subprocess.run(check_cmd, check=True, stdout=subprocess.DEVNULL)

    shutil.rmtree(prebuilt_cache, ignore_errors=True)
    shutil.rmtree(omnibus_work, ignore_errors=True)
    return cache_root, install_root


def staged_bundle_env(
    scratch_dir: pathlib.Path,
    target_dir: pathlib.Path,
    *,
    zerocopy_root: pathlib.Path | None = None,
    starnix_root: pathlib.Path | None = None,
) -> dict[str, str]:
    """Compute canonical Stage-2 runtime env pointing strictly into the staged omnibus bundle."""
    cache_root, install_root = install_paths(scratch_dir)
    rust_root = install_root / "rust"
    rust_lib = rust_root / "lib"
    base_path = os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin")
    env = {
        "CARGO_TARGET_DIR": str(target_dir),
        "CARGO_HOME": str(scratch_dir / "cargo-home"),
        "CARGO_NET_OFFLINE": "true",
        "HOME": str(scratch_dir / "home"),
        "XDG_CACHE_HOME": str(cache_root),
        "ANNEAL_TEST_INSTALL_ROOT": str(install_root),
        "ANNEAL_TEST_RUST_SYSROOT": str(rust_root),
        "ANNEAL_LEAN": str(install_root / "lean/bin/lean"),
        "ANNEAL_CAPTURE": str(install_root / "bin/anneal-rustc-capture"),
        "ANNEAL_SYSROOT": str(rust_root),
        "RUSTC": str(rust_root / "bin/rustc"),
        "RUSTDOC": str(rust_root / "bin/rustdoc"),
        "LD_LIBRARY_PATH": str(rust_lib),
        "RUSTFLAGS": f"-Lnative={rust_lib} -Clink-arg=-Wl,-rpath,{rust_lib}",
        "PATH": f"{rust_root / 'bin'}:{install_root / 'lean/bin'}:{base_path}",
    }
    if zerocopy_root is not None:
        env["ANNEAL_ZEROCOPY_ROOT"] = str(zerocopy_root)
    if starnix_root is not None:
        env["ANNEAL_STARNIX_SOURCE_DIR"] = str(starnix_root)
    return env
