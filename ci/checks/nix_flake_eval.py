#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-2 `nix-flake-eval` driver: offline `drvPath` evaluation across declared flake systems over RO `/nix`."""

from __future__ import annotations

import argparse
import os
import pathlib
import shutil
import stat
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402

NIX_BIN_DIR = "/nix/var/nix/profiles/default/bin"
DEFAULT_OPT_NIX_CACHE = pathlib.Path("/opt/nix-cache")
NIX_STORE_DIR = pathlib.Path("/nix/store")
NIX_DB_DIR = pathlib.Path("/nix/var/nix/db")
NIX_DB_READABLE_FILES = ("db.sqlite", "db.sqlite-wal", "db.sqlite-shm", "schema")
FORCE_DRVPATH_APPLY = "attrs: builtins.mapAttrs (_: sys: builtins.mapAttrs (_: drv: drv.drvPath) sys) attrs"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run offline Nix flake drvPath evaluation across declared systems.")
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/nix-eval"))
    ap.add_argument("--cache-seed-dir", type=pathlib.Path, default=None)
    ap.add_argument("--force-store-overlay", action="store_true")
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def nix_env(scratch_dir: pathlib.Path) -> dict[str, str]:
    base_path = os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin")
    path_parts = base_path.split(":") if base_path else []
    if NIX_BIN_DIR not in path_parts:
        base_path = f"{NIX_BIN_DIR}:{base_path}" if base_path else NIX_BIN_DIR
    return {
        "PATH": base_path,
        "XDG_CACHE_HOME": str(scratch_dir / "nix-cache"),
        "NIX_CONFIG": (
            "experimental-features = nix-command flakes\n"
            "sandbox = false\n"
            "build-users-group =\n"
            "use-xdg-base-directories = true\n"
        ),
    }


def _make_tree_user_writable(root: pathlib.Path) -> None:
    for dirpath, _dirnames, filenames in os.walk(root):
        dp = pathlib.Path(dirpath)
        try:
            st = dp.lstat()
            if not stat.S_ISLNK(st.st_mode):
                os.chmod(dp, st.st_mode | stat.S_IWUSR | stat.S_IXUSR)
        except OSError:
            pass
        for name in filenames:
            fp = dp / name
            try:
                st = fp.lstat()
                if not stat.S_ISLNK(st.st_mode):
                    os.chmod(fp, st.st_mode | stat.S_IWUSR)
            except OSError:
                pass


def seed_writable_nix_cache(scratch_dir: pathlib.Path, explicit_seed: pathlib.Path | None = None) -> pathlib.Path:
    """Copy pre-warmed read-only Nix fetcher cache into writable scratch `XDG_CACHE_HOME`."""
    dst = scratch_dir / "nix-cache"
    dst.mkdir(parents=True, exist_ok=True)
    candidates: list[tuple[pathlib.Path, bool]] = []
    if explicit_seed is not None:
        candidates.append((explicit_seed, (explicit_seed / "nix").is_dir()))
    if DEFAULT_OPT_NIX_CACHE.is_dir():
        candidates.append((DEFAULT_OPT_NIX_CACHE, (DEFAULT_OPT_NIX_CACHE / "nix").is_dir()))
    env_seed = os.environ.get("ANNEAL_NIX_CACHE_SEED", "").strip()
    if env_seed:
        p = pathlib.Path(env_seed)
        if p.is_dir():
            candidates.append((p, (p / "nix").is_dir()))

    for src, has_nix_subdir in candidates:
        target = dst if has_nix_subdir else (dst / "nix")
        if target.exists():
            shutil.rmtree(target)
        shutil.copytree(src, target, symlinks=True, dirs_exist_ok=False)
        _make_tree_user_writable(dst)
        break
    return dst


def seed_writable_nix_state(scratch_dir: pathlib.Path) -> pathlib.Path:
    """Copy readable Nix SQLite store DB files (excluding root-only `big-lock`) into writable scratch state."""
    db_dst = scratch_dir / "nix-state/db"
    db_dst.mkdir(parents=True, exist_ok=True)
    if NIX_DB_DIR.is_dir():
        for name in NIX_DB_READABLE_FILES:
            src = NIX_DB_DIR / name
            if src.is_file() and os.access(src, os.R_OK):
                dst = db_dst / name
                shutil.copy2(src, dst)
                try:
                    os.chmod(dst, dst.stat().st_mode | stat.S_IWUSR)
                except OSError:
                    pass
    return scratch_dir / "nix-state"


def nix_store_mount_is_ro() -> bool:
    """Return True iff `/nix/store` resides on a read-only (`ST_RDONLY`) mount (e.g. `bwrap --ro-bind`)."""
    if not NIX_STORE_DIR.exists():
        return False
    try:
        return bool(os.statvfs(NIX_STORE_DIR).f_flag & getattr(os, "ST_RDONLY", 1))
    except OSError:
        return False


def build_store_uri(scratch_dir: pathlib.Path) -> str:
    state_dir = scratch_dir / "nix-state"
    log_dir = scratch_dir / "nix-log"
    return f"local?store=/nix/store&state={state_dir}&log={log_dir}"


def wrap_store_overlay(
    nix_cmd: list[str], work: pathlib.Path, scratch_dir: pathlib.Path, *, use_overlay: bool
) -> list[str]:
    if not use_overlay:
        return nix_cmd
    upper = scratch_dir / "nix-store-overlay/upper"
    ovl_work = scratch_dir / "nix-store-overlay/work"
    return [
        "bwrap",
        "--unshare-user",
        "--die-with-parent",
        "--bind", "/", "/",
        "--dev", "/dev",
        "--proc", "/proc",
        "--overlay-src", str(NIX_STORE_DIR),
        "--overlay", str(upper), str(ovl_work), str(NIX_STORE_DIR),
        "--chdir", str(work),
        "--",
        *nix_cmd,
    ]


def build_steps(
    args: argparse.Namespace, *, store_is_ro: bool | None = None
) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    work = args.work_dir
    env = nix_env(args.scratch_dir)
    store_uri = build_store_uri(args.scratch_dir)
    use_overlay = args.force_store_overlay or (nix_store_mount_is_ro() if store_is_ro is None else store_is_ro)
    base_cmd = [
        "nix", "eval", "--offline", "--read-only", "--no-write-lock-file", "--json",
        "--store", store_uri,
    ]
    pkg_cmd = [*base_cmd, "path:.#packages", "--apply", FORCE_DRVPATH_APPLY]
    shell_cmd = [*base_cmd, "path:.#devShells", "--apply", FORCE_DRVPATH_APPLY]
    return [
        ("nix-eval-packages-drvpath", wrap_store_overlay(pkg_cmd, work, args.scratch_dir, use_overlay=use_overlay), work, env),
        ("nix-eval-devshells-drvpath", wrap_store_overlay(shell_cmd, work, args.scratch_dir, use_overlay=use_overlay), work, env),
    ]


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if not args.dry_run:
        seed_writable_nix_state(args.scratch_dir)
        (args.scratch_dir / "nix-log").mkdir(parents=True, exist_ok=True)
        (args.scratch_dir / "nix-store-overlay/upper").mkdir(parents=True, exist_ok=True)
        (args.scratch_dir / "nix-store-overlay/work").mkdir(parents=True, exist_ok=True)
        seed_writable_nix_cache(args.scratch_dir, args.cache_seed_dir)
    return _common.run_steps(
        "nix-flake-eval",
        build_steps(args),
        dry_run=args.dry_run,
        meta_path=args.meta_out,
    )


if __name__ == "__main__":
    raise SystemExit(main())
