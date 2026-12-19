#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Deterministic read-only `/opt/anneal-cargo-vendor` `tar.zst` data blob builder.

Runs under `python3 -I -B` with zero third-party dependencies:
1. Discovers root `Cargo.toml`/`Cargo.lock`, `crates/exocrate/Cargo.toml`, and all
   non-experimental standalone `tools/*/Cargo.toml` manifests with `Cargo.lock`.
2. Executes `cargo vendor --locked --versioned-dirs --sync ...` into one
   deduplicated staging directory so every workspace & standalone tool crate
   builds strictly `--offline --locked` under `--unshare-net`.
3. Strips `.cargo/config*`, `credentials*`, `bin/`, and any symlinks so the
   resulting tree is 100% inert (`require_inert_cargo_home`).
4. Writes `.cargo-vendor-manifest.json` with deterministic sorted SHA-256 hashes
   covering all vendored lockfiles and files, then packs deterministic `tar.zst`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib

MANIFEST_NAME = ".cargo-vendor-manifest.json"
FORBIDDEN_TOP_NAMES = {".cargo", "bin", "credentials", "credentials.toml"}


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    fd = os.open(str(path), os.O_RDONLY | os.O_NOFOLLOW)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"non-regular file rejected: {path}")
        with os.fdopen(fd, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
    except BaseException:
        try:
            os.close(fd)
        except OSError:
            pass
        raise
    return h.hexdigest()


def discover_extra_manifests(repo_root: pathlib.Path) -> list[pathlib.Path]:
    """Discover standalone non-experimental manifests (`crates/exocrate`, `tools/*`) to sync."""
    candidates: set[pathlib.Path] = set()
    root_manifest = repo_root / "Cargo.toml"
    if root_manifest.is_file():
        data = tomllib.loads(root_manifest.read_text(encoding="utf-8"))
        for entry in data.get("workspace", {}).get("exclude", []):
            norm = str(entry).strip().rstrip("/")
            if not norm or norm == "experimental" or norm.startswith("experimental/"):
                continue
            cand = repo_root / norm / "Cargo.toml"
            if cand.is_file():
                candidates.add(cand)

    exocrate = repo_root / "crates/exocrate/Cargo.toml"
    if exocrate.is_file():
        candidates.add(exocrate)

    tools_dir = repo_root / "tools"
    if tools_dir.is_dir():
        for child in sorted(tools_dir.iterdir()):
            cand = child / "Cargo.toml"
            if child.is_dir() and cand.is_file():
                candidates.add(cand)

    return sorted(candidates, key=lambda p: p.relative_to(repo_root).as_posix())


def build_vendor_cmd(
    cargo_bin: str,
    root_manifest: pathlib.Path,
    extra_manifests: list[pathlib.Path],
    stage_dir: pathlib.Path,
) -> list[str]:
    cmd = [
        cargo_bin,
        "vendor",
        "--locked",
        "--versioned-dirs",
        "--manifest-path",
        str(root_manifest),
    ]
    for extra in extra_manifests:
        cmd.extend(["--sync", str(extra)])
    cmd.append(str(stage_dir))
    return cmd


def sanitize_vendor_tree(vendor_dir: pathlib.Path) -> list[str]:
    """Strip forbidden top-level Cargo config/credential/bin entries and all symlinks."""
    removed: list[str] = []
    for root, dirs, files in os.walk(vendor_dir, topdown=True, followlinks=False):
        root_path = pathlib.Path(root)
        is_root_level = root_path == vendor_dir
        keep_dirs: list[str] = []
        for d in list(dirs):
            p = root_path / d
            rel = p.relative_to(vendor_dir).as_posix()
            if p.is_symlink() or (is_root_level and d in {".cargo", "bin"}):
                if p.is_symlink():
                    p.unlink()
                else:
                    shutil.rmtree(p)
                removed.append(rel)
            else:
                keep_dirs.append(d)
        dirs[:] = keep_dirs

        for fn in list(files):
            p = root_path / fn
            rel = p.relative_to(vendor_dir).as_posix()
            if p.is_symlink() or (
                is_root_level and (fn.startswith("credentials") or fn in {"config", "config.toml"})
            ):
                p.unlink()
                removed.append(rel)
    return sorted(removed)


def verify_inert_tree(vendor_dir: pathlib.Path) -> None:
    """Fail closed if any forbidden top-level Cargo config/credentials/bin or symlink remains."""
    for root, dirs, files in os.walk(vendor_dir, topdown=True, followlinks=False):
        root_path = pathlib.Path(root)
        is_root_level = root_path == vendor_dir
        for name in dirs + files:
            p = root_path / name
            if p.is_symlink():
                raise ValueError(f"symlink forbidden in vendor tree: {p}")
            if is_root_level and (
                name in FORBIDDEN_TOP_NAMES
                or name.startswith("credentials")
                or name in {"config", "config.toml"}
            ):
                raise ValueError(f"forbidden top-level entry in vendor tree: {p}")


def write_vendor_manifest(
    vendor_dir: pathlib.Path,
    repo_root: pathlib.Path,
    cargo_lock_path: pathlib.Path,
    extra_manifests: list[pathlib.Path],
) -> dict[str, object]:
    entries: list[dict[str, object]] = []
    for p in sorted(vendor_dir.rglob("*")):
        if p.name == MANIFEST_NAME or p.is_dir():
            continue
        if p.is_symlink():
            raise ValueError(f"unexpected symlink: {p}")
        rel = p.relative_to(vendor_dir).as_posix()
        entries.append(
            {
                "path": rel,
                "size": p.stat().st_size,
                "sha256": sha256_file(p),
            }
        )
    extra_locks: dict[str, str] = {}
    for mf in extra_manifests:
        lock = mf.parent / "Cargo.lock"
        if lock.is_file():
            extra_locks[lock.relative_to(repo_root).as_posix()] = sha256_file(lock)

    manifest: dict[str, object] = {
        "schema_version": 2,
        "mount_path": "/opt/anneal-cargo-vendor",
        "cargo_lock_sha256": sha256_file(cargo_lock_path),
        "extra_cargo_locks": extra_locks,
        "file_count": len(entries),
        "files": entries,
    }
    manifest_path = vendor_dir / MANIFEST_NAME
    manifest_path.write_text(
        json.dumps(manifest, sort_keys=True, separators=(",", ":")) + "\n",
        encoding="utf-8",
    )
    return manifest


def build_tar_zst(vendor_dir: pathlib.Path, out_archive: pathlib.Path) -> str:
    out_archive.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        "tar",
        "--sort=name",
        "--mtime=UTC 1970-01-01",
        "--owner=0",
        "--group=0",
        "--numeric-owner",
        "--use-compress-program=zstd -T0 -3",
        "-cf",
        str(out_archive),
        "-C",
        str(vendor_dir),
        ".",
    ]
    subprocess.run(cmd, check=True)
    digest = sha256_file(out_archive)
    digest_path = out_archive.with_suffix(out_archive.suffix + ".sha256")
    digest_path.write_text(f"{digest}  {out_archive.name}\n", encoding="utf-8")
    return digest


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Build deterministic multi-lockfile vendor-crates tar.zst blob.")
    ap.add_argument("--repo-root", type=pathlib.Path, default=pathlib.Path("/work"))
    ap.add_argument("--manifest-path", type=pathlib.Path, default=None)
    ap.add_argument(
        "--output",
        type=pathlib.Path,
        default=pathlib.Path("/scratch/vendor-crates.tar.zst"),
    )
    ap.add_argument("--cargo-bin", default="cargo")
    ap.add_argument("--skip-vendor-cmd", action="store_true")
    ap.add_argument("--existing-vendor-dir", type=pathlib.Path, default=None)
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    manifest_path = args.manifest_path or (args.repo_root / "Cargo.toml")
    cargo_lock = args.repo_root / "Cargo.lock"
    if not cargo_lock.is_file():
        print(f"error: missing Cargo.lock at {cargo_lock}", file=sys.stderr)
        return 2

    extra_manifests = discover_extra_manifests(args.repo_root)
    with tempfile.TemporaryDirectory(prefix="anneal-vendor-blob-") as tmp:
        stage_dir = pathlib.Path(tmp) / "vendor"
        if args.skip_vendor_cmd:
            if args.existing_vendor_dir is None:
                print("error: --existing-vendor-dir required with --skip-vendor-cmd", file=sys.stderr)
                return 2
            shutil.copytree(args.existing_vendor_dir, stage_dir, symlinks=True)
        else:
            stage_dir.mkdir(parents=True, exist_ok=True)
            cmd = build_vendor_cmd(args.cargo_bin, manifest_path, extra_manifests, stage_dir)
            subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)

        sanitize_vendor_tree(stage_dir)
        verify_inert_tree(stage_dir)
        manifest = write_vendor_manifest(stage_dir, args.repo_root, cargo_lock, extra_manifests)
        digest = build_tar_zst(stage_dir, args.output)
        print(
            json.dumps(
                {
                    "archive": str(args.output),
                    "sha256": digest,
                    "file_count": manifest["file_count"],
                    "cargo_lock_sha256": manifest["cargo_lock_sha256"],
                    "extra_cargo_locks": manifest["extra_cargo_locks"],
                },
                sort_keys=True,
            )
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
