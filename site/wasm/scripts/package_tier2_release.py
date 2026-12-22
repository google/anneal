#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Assemble a complete Tier-2 Wasm + NDJSON release directory and pin JSON.

Combines outputs from:
  1. `build_lean_wasm.sh` + `build_trusted_overlays.mjs` (`--lean-dir`)
  2. `tools/anneal-wasm/scripts/build_rustc_capture_wasm.sh` (`--rustc-dir`)
  3. `gen_ndjson_fixtures.py` (`--ndjson-dir`)

Emits all release assets, a deterministic `ndjson-fixtures-<lean-tag>.tar.gz`,
`lean-release-pin.json`, and `SHA256SUMS` into `--out-dir`, and optionally
updates `--write-pin <path>` (e.g. `site/wasm/lean-release-pin.json`).
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import sys
import tarfile

REPO_ROOT = Path(__file__).resolve().parents[3]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def gzip_deterministic(raw: bytes) -> bytes:
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, compresslevel=9, mtime=0) as gz:
        gz.write(raw)
    return buf.getvalue()


def write_gz_bin(src_raw: Path, dst_gz: Path) -> dict[str, object]:
    if not src_raw.is_file():
        raise FileNotFoundError(f"missing raw input: {src_raw}")
    raw = src_raw.read_bytes()
    gz = gzip_deterministic(raw)
    dst_gz.write_bytes(gz)
    return {
        "asset_name": dst_gz.name,
        "bytes_gz": len(gz),
        "bytes_raw": len(raw),
        "sha256_gz": sha256_bytes(gz),
        "sha256_raw": sha256_bytes(raw),
    }


def build_ndjson_tarball(ndjson_dir: Path, dst_tgz: Path) -> dict[str, object]:
    if not ndjson_dir.is_dir():
        raise FileNotFoundError(f"missing --ndjson-dir: {ndjson_dir}")
    files = sorted(
        p for p in ndjson_dir.rglob("*")
        if p.is_file() and p.name.endswith((".ndjson.gz", ".ndjson", ".json.gz", ".json"))
    )
    if not files:
        raise ValueError(f"no .ndjson/.ndjson.gz fixtures found in {ndjson_dir}")
    tar_buf = io.BytesIO()
    with tarfile.open(fileobj=tar_buf, mode="w", format=tarfile.USTAR_FORMAT) as tf:
        for path in files:
            rel = path.relative_to(ndjson_dir).as_posix()
            data = path.read_bytes()
            info = tarfile.TarInfo(name=rel)
            info.size = len(data)
            info.mode = 0o644
            info.mtime = 0
            info.uid = 0
            info.gid = 0
            info.uname = ""
            info.gname = ""
            tf.addfile(info, io.BytesIO(data))
    tar_raw = tar_buf.getvalue()
    tgz = gzip_deterministic(tar_raw)
    dst_tgz.write_bytes(tgz)
    return {
        "asset_name": dst_tgz.name,
        "files_packed": len(files),
        "bytes_gz": len(tgz),
        "sha256_gz": sha256_bytes(tgz),
    }


def read_toolchain_metadata(repo_root: Path) -> tuple[str, str]:
    lean_tc = (repo_root / "trusted" / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    epoch_path = repo_root / "trusted" / "toolchain-epoch-lock.json"
    rustc_tc = "nightly-2026-05-31 (f8a08b688 2026-05-30)"
    if epoch_path.is_file():
        epoch = json.loads(epoch_path.read_text(encoding="utf-8"))
        ch = epoch.get("capture_rustc_channel")
        commit = epoch.get("capture_rustc_commit")
        if ch and commit:
            rustc_tc = f"{ch} ({commit[:9]})"
    return lean_tc, rustc_tc


def find_rustc_inputs(rustc_dir: Path, target: str) -> tuple[Path, Path, Path]:
    oz = rustc_dir / "anneal-rustc-capture.oz.wasm"
    raw = rustc_dir / "anneal-rustc-capture.wasm"
    capture = oz if oz.is_file() else raw
    if not capture.is_file():
        raise FileNotFoundError(
            f"missing anneal-rustc-capture.oz.wasm (or .wasm) in {rustc_dir}"
        )
    sysroot_lib = rustc_dir / "sysroot" / "lib" / "rustlib" / target / "lib"
    core = sysroot_lib / "libcore.rmeta"
    builtins = sysroot_lib / "libcompiler_builtins.rmeta"
    for p in (core, builtins):
        if not p.is_file():
            raise FileNotFoundError(f"missing sysroot artifact: {p}")
    return capture, core, builtins


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean-dir", required=True, type=Path, help="Output dir from build_trusted_overlays.mjs")
    ap.add_argument("--rustc-dir", required=True, type=Path, help="Output dir from build_rustc_capture_wasm.sh")
    ap.add_argument("--ndjson-dir", required=True, type=Path, help="Output dir from gen_ndjson_fixtures.py")
    ap.add_argument("--out-dir", required=True, type=Path, help="Destination directory for release bundle")
    ap.add_argument("--release-tag", default="wasm-lean-v4.35.0-r1", help="GitHub Release tag")
    ap.add_argument("--repository", default="google/anneal", help="GitHub repository slug")
    ap.add_argument("--rustc-version-slug", default="v1.98.0-nightly", help="Filename version slug for rustc assets")
    ap.add_argument("--rustc-target", default="x86_64-unknown-linux-gnu", help="Target triple for rustc sysroot")
    ap.add_argument("--rustc-toolchain", default="", help="Override rustc_wasm.toolchain string in pin")
    ap.add_argument("--write-pin", type=Path, default=None, help="Also write generated pin JSON to this path")
    args = ap.parse_args(argv)

    lean_dir = args.lean_dir.resolve()
    rustc_dir = args.rustc_dir.resolve()
    ndjson_dir = args.ndjson_dir.resolve()
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    lean_pin_src = lean_dir / "lean-release-pin.json"
    if not lean_pin_src.is_file():
        raise FileNotFoundError(f"missing {lean_pin_src} (run build_trusted_overlays.mjs first)")
    pin = json.loads(lean_pin_src.read_text(encoding="utf-8"))

    lean_tc, default_rustc_tc = read_toolchain_metadata(REPO_ROOT)
    lean_tag = lean_tc.split(":", 1)[-1]
    pin["schema"] = "anneal-lean-release-pin/1"
    pin["release_tag"] = args.release_tag
    pin["repository"] = args.repository
    pin["toolchain"] = lean_tc
    pin["shared_array_buffer"] = False

    release_files: list[Path] = []
    # 1. Copy Lean 4 Wasm + overlay assets from lean_dir
    for section in ("assets", "overlays"):
        for _, entry in pin[section].items():
            name = entry["asset_name"]
            src = lean_dir / name
            if not src.is_file():
                raise FileNotFoundError(f"missing Lean release asset: {src}")
            dst = out_dir / name
            if src != dst:
                shutil.copy2(src, dst)
            release_files.append(dst)

    # 2. Compress & package rustc-capture WASI + sysroot .rmeta assets
    capture_src, core_src, builtins_src = find_rustc_inputs(rustc_dir, args.rustc_target)
    slug = args.rustc_version_slug
    capture_dst = out_dir / f"anneal-rustc-capture-{slug}.wasm.gz.bin"
    core_dst = out_dir / f"libcore-x86_64-{slug}.rmeta.gz.bin"
    builtins_dst = out_dir / f"libcompiler_builtins-x86_64-{slug}.rmeta.gz.bin"
    pin["rustc_wasm"] = {
        "toolchain": args.rustc_toolchain or default_rustc_tc,
        "target": args.rustc_target,
        "shared_array_buffer": False,
        "assets": {
            "capture_wasm": write_gz_bin(capture_src, capture_dst),
            "sysroot_core": write_gz_bin(core_src, core_dst),
            "sysroot_compiler_builtins": write_gz_bin(builtins_src, builtins_dst),
        },
    }
    release_files.extend([capture_dst, core_dst, builtins_dst])

    # 3. Package deterministic NDJSON 2-kernel quorum + Stage-1 fixtures tarball
    ndjson_tgz = out_dir / f"ndjson-fixtures-{lean_tag}.tar.gz"
    pin["ndjson_fixtures"] = build_ndjson_tarball(ndjson_dir, ndjson_tgz)
    release_files.append(ndjson_tgz)

    # 4. Write lean-release-pin.json + SHA256SUMS
    pin_text = json.dumps(pin, indent=2) + "\n"
    out_pin = out_dir / "lean-release-pin.json"
    out_pin.write_text(pin_text, encoding="utf-8")
    if args.write_pin is not None:
        args.write_pin.resolve().write_text(pin_text, encoding="utf-8")

    all_files = sorted(set(release_files + [out_pin]), key=lambda p: p.name)
    sums = [f"{sha256_bytes(p.read_bytes())}  {p.name}" for p in all_files]
    (out_dir / "SHA256SUMS").write_text("\n".join(sums) + "\n", encoding="utf-8")

    print(f"[package] wrote {len(all_files)} release files + SHA256SUMS to {out_dir}")
    for p in all_files:
        print(f"  {p.name:56s} {p.stat().st_size:>10,d} B")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
