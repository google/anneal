#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Generate `.gz.bin` WebAssembly/fixture assets and `manifest.json` (`anneal-wasm-manifest/2`).

Stages:
  - Tier-1 zero-import Wasm binaries (`core`, `conron`, `nanoda`) as `.wasm.gz.bin`
  - Optional Tier-2 Lean 4 v4.35.0 Wasm + 51-module foundation pack + assembled `worker-lean.js`
  - MIR captures directly from canonical repository paths (`tools/anneal-mir-eval/tests/fixtures/`,
    `tests/corpora/miri_ub/mir/`) as `.json.gz.bin`
  - Receipt v3 text fixtures from `site/wasm/fixtures/receipts/` as `.json.gz.bin`
  - Optional NDJSON 2-kernel & Stage-1 5-file audit fixtures (`zc03`, `zc08`, `track_b`) as `.gz.bin`
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.error
import urllib.request


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def gzip_deterministic(raw: bytes, level: int = 9) -> bytes:
    return gzip.compress(raw, compresslevel=level, mtime=0)


def count_wasm_imports(wasm_bytes: bytes) -> int:
    """Count declared host imports in a WebAssembly binary (Section ID 2)."""
    if len(wasm_bytes) < 8 or wasm_bytes[:4] != b"\x00asm":
        raise ValueError("invalid WebAssembly magic header")
    off = 8
    n = len(wasm_bytes)

    def read_u32() -> int:
        nonlocal off
        val = 0
        shift = 0
        while True:
            if off >= n:
                raise ValueError("truncated LEB128 in wasm binary")
            b = wasm_bytes[off]
            off += 1
            val |= (b & 0x7F) << shift
            if (b & 0x80) == 0:
                return val
            shift += 7

    while off < n:
        sec_id = wasm_bytes[off]
        off += 1
        sec_len = read_u32()
        sec_end = off + sec_len
        if sec_id == 2:  # Import section
            return read_u32()
        off = sec_end
    return 0


def write_gz_bin(dest: Path, raw: bytes, already_gz: bytes | None = None) -> dict[str, object]:
    dest.parent.mkdir(parents=True, exist_ok=True)
    gz = already_gz if already_gz is not None else gzip_deterministic(raw)
    dest.write_bytes(gz)
    return {
        "bytes_gz": len(gz),
        "bytes_raw": len(raw),
        "sha256_gz": sha256_bytes(gz),
        "sha256_raw": sha256_bytes(raw),
    }


def read_maybe_gz(path: Path) -> tuple[bytes, bytes | None]:
    data = path.read_bytes()
    if len(data) >= 2 and data[0] == 0x1F and data[1] == 0x8B:
        return gzip.decompress(data), data
    return data, None


def git_head_sha(repo_root: Path) -> str:
    try:
        r = subprocess.run(
            ["git", "-C", str(repo_root), "rev-parse", "HEAD"],
            capture_output=True, text=True, check=True,
        )
        return r.stdout.strip()
    except Exception:
        return "0" * 40


MIR_SOURCES: list[tuple[str, str]] = [
    ("zerocopy_01", "tools/anneal-mir-eval/tests/fixtures/zerocopy_01_usize_pointer_metadata_capture.json"),
    ("zerocopy_06", "tools/anneal-mir-eval/tests/fixtures/zerocopy_06_byte_slice_into_byte_slice_capture.json"),
    ("zerocopy_08", "tools/anneal-mir-eval/tests/fixtures/zerocopy_08_byte_slice_split_at_unchecked_capture.json"),
    ("option_checked_split", "tools/anneal-mir-eval/tests/fixtures/option_checked_split_capture.json"),
    ("ub_unchecked_add_signed_overflow", "tests/corpora/miri_ub/mir/ub_unchecked_add_signed_overflow.json"),
    ("ub_div_zero_u32", "tests/corpora/miri_ub/mir/ub_div_zero_u32.json"),
    ("ub_read_dead_local", "tests/corpora/miri_ub/mir/ub_read_dead_local.json"),
    ("ub_read_uninit_local", "tests/corpora/miri_ub/mir/ub_read_uninit_local.json"),
    ("ub_unchecked_shl_oob", "tests/corpora/miri_ub/mir/ub_unchecked_shl_oob.json"),
    ("ub_unchecked_sub_unsigned_underflow", "tests/corpora/miri_ub/mir/ub_unchecked_sub_unsigned_underflow.json"),
    ("ub_unreachable_terminator", "tests/corpora/miri_ub/mir/ub_unreachable_terminator.json"),
    ("valid_scalar_return", "tests/corpora/miri_ub/mir/valid_scalar_return.json"),
]

RECEIPT_SOURCES: list[tuple[str, str]] = [
    ("receipt_clean", "site/wasm/fixtures/receipts/receipt_clean.json"),
    ("receipt_tainted", "site/wasm/fixtures/receipts/receipt_tainted.json"),
]

LIVE_SPEC_SOURCES: list[tuple[str, str, str]] = [
    ("from_elem_count_capture", "mir_capture", "site/wasm/fixtures/live_spec/from_elem_count_capture.json"),
    ("from_elem_count_captured_lean", "captured_lean", "site/wasm/fixtures/live_spec/from_elem_count_captured.lean"),
    ("mycell_tb_captured_lean", "captured_lean", "site/wasm/fixtures/live_spec/mycell_tb_captured.lean"),
]

TRACK_B_NDJSON: list[tuple[str, str]] = [
    ("bitmask_clean", "track_b/bitmask_clean.ndjson.gz"),
    ("a1_sorryax", "track_b/a1_sorryax.ndjson.gz"),
    ("a2_term_corrupt", "track_b/a2_term_corrupt.ndjson.gz"),
    ("h1m_propext_spoof_min", "track_b/h1m_propext_spoof_min.ndjson.gz"),
    ("h2_duplicate_decl", "track_b/h2_duplicate_decl.ndjson.gz"),
]


def _download_verified(
    url: str,
    dest: Path,
    *,
    expected_sha256: str,
    label: str,
    retries: int = 5,
) -> Path:
    """Download `url` to `dest` with retries and strict SHA-256 verification."""
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.is_file() and sha256_bytes(dest.read_bytes()) == expected_sha256:
        print(f"[fetch-cache] {label}: {dest.name} (verified)")
        return dest

    last_err: Exception | None = None
    for attempt in range(1, retries + 1):
        tmp = dest.with_name(f".{dest.name}.part.{os.getpid()}")
        try:
            req = urllib.request.Request(
                url,
                headers={"User-Agent": "anneal-gen-site-assets/1"},
            )
            with urllib.request.urlopen(req, timeout=180) as resp:
                data = resp.read()
            got = sha256_bytes(data)
            if got != expected_sha256:
                raise ValueError(
                    f"SHA-256 mismatch for {label} ({url}): "
                    f"got {got}, expected {expected_sha256}"
                )
            tmp.write_bytes(data)
            tmp.replace(dest)
            print(f"[fetch] {label}: {dest.name} ({len(data):,} B, sha256 ok)")
            return dest
        except (urllib.error.URLError, TimeoutError, OSError, ValueError) as e:
            last_err = e
            if tmp.exists():
                tmp.unlink(missing_ok=True)
            if isinstance(e, ValueError):
                # Integrity failure is non-transient: fail closed immediately.
                raise SystemExit(str(e)) from e
            if attempt < retries:
                delay = min(16, 2 ** (attempt - 1))
                print(
                    f"[fetch-retry] {label} attempt {attempt}/{retries} failed ({e}); "
                    f"retrying in {delay}s...",
                    file=sys.stderr,
                )
                time.sleep(delay)
    raise SystemExit(f"failed to fetch {label} from {url}: {last_err}")


def fetch_tier2_release(
    pin: dict[str, object],
    cache_dir: Path,
    release_base_url: str | None = None,
) -> tuple[Path, Path | None]:
    """Fetch all SHA-256-pinned Tier-2 assets from the public GitHub Release."""
    repo = str(pin["repository"])
    tag = str(pin["release_tag"])
    base = (
        release_base_url.rstrip("/")
        if release_base_url
        else f"https://github.com/{repo}/releases/download/{tag}"
    )
    target_dir = cache_dir / tag
    target_dir.mkdir(parents=True, exist_ok=True)

    assets = pin.get("assets") or {}
    for key in ("lean_wasm", "foundation_pack", "lean_runtime_js"):
        ent = assets.get(key)
        if not isinstance(ent, dict):
            raise SystemExit(f"lean-release-pin.json missing assets.{key}")
        name = str(ent["asset_name"])
        expected = str(ent.get("sha256_gz") or ent.get("sha256") or "")
        if not expected:
            raise SystemExit(f"lean-release-pin.json missing sha256 for assets.{key}")
        _download_verified(
            f"{base}/{name}",
            target_dir / name,
            expected_sha256=expected,
            label=f"assets.{key}",
        )

    for ov_key, ov_ent in (pin.get("overlays") or {}).items():
        name = str(ov_ent["asset_name"])
        expected = str(ov_ent["sha256_gz"])
        _download_verified(
            f"{base}/{name}",
            target_dir / name,
            expected_sha256=expected,
            label=f"overlays.{ov_key}",
        )

    rustc_pin = pin.get("rustc_wasm") or {}
    rustc_assets = rustc_pin.get("assets") or {}
    if not rustc_assets:
        raise SystemExit("lean-release-pin.json missing rustc_wasm.assets")
    for rkey, rent in rustc_assets.items():
        name = str(rent["asset_name"])
        expected = str(rent["sha256_gz"])
        _download_verified(
            f"{base}/{name}",
            target_dir / name,
            expected_sha256=expected,
            label=f"rustc_wasm.{rkey}",
        )

    ndjson_dir: Path | None = None
    nd_pin = pin.get("ndjson_fixtures")
    if isinstance(nd_pin, dict) and nd_pin.get("asset_name"):
        name = str(nd_pin["asset_name"])
        expected = str(nd_pin["sha256_gz"])
        tar_path = _download_verified(
            f"{base}/{name}",
            target_dir / name,
            expected_sha256=expected,
            label="ndjson_fixtures",
        )
        ndjson_dir = target_dir / "ndjson_extracted"
        if ndjson_dir.exists():
            shutil.rmtree(ndjson_dir)
        ndjson_dir.mkdir(parents=True, exist_ok=True)
        with tarfile.open(tar_path, "r:gz") as tf:
            tf.extractall(ndjson_dir, filter="data")

    return target_dir, ndjson_dir


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n", 1)[0])
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--wasm-target-dir", type=Path, required=True,
                        help="Cargo target dir containing wasm32-unknown-unknown/release/anneal_wasm_*.wasm")
    parser.add_argument("--out-dir", type=Path, required=True,
                        help="Output directory receiving assets/wasm/* and assets/fixtures/*")
    parser.add_argument("--tier2-dir", type=Path, default=None,
                        help="Local dir with pinned Tier-2 Lean + rustc-capture Wasm assets")
    parser.add_argument("--fetch-tier2-release", action="store_true",
                        help="Download and SHA-256-verify pinned Tier-2 assets from the public GitHub Release in site/wasm/lean-release-pin.json")
    parser.add_argument("--tier2-cache-dir", type=Path, default=None,
                        help="Optional cache dir for --fetch-tier2-release downloads")
    parser.add_argument("--release-base-url", default=None,
                        help="Optional override base URL for --fetch-tier2-release (defaults to GitHub Releases)")
    parser.add_argument("--allow-missing-tier2", action="store_true",
                        help="Explicitly allow a Tier-1-only manifest without Tier-2 Lean/rustc assets (local preview only)")
    parser.add_argument("--ndjson-dir", type=Path, default=None,
                        help="Optional dir containing anchors/, track_b/, zc03/, zc08/ NDJSON bundles")
    args = parser.parse_args(argv)

    if args.tier2_dir is not None and args.fetch_tier2_release:
        raise SystemExit("pass either --tier2-dir or --fetch-tier2-release, not both")
    if args.tier2_dir is None and not args.fetch_tier2_release and not args.allow_missing_tier2:
        raise SystemExit(
            "Tier-2 Wasm assets (Lean 4 + rustc-capture) are required for Playground 'Verify Proof'. "
            "Pass --fetch-tier2-release to download pinned assets from GitHub Releases, "
            "--tier2-dir <DIR> to stage from a local directory, "
            "or --allow-missing-tier2 for a Tier-1-only preview."
        )

    repo_root = args.repo_root.resolve()
    out_dir = args.out_dir.resolve()
    wasm_out = out_dir / "assets" / "wasm"
    fix_out = out_dir / "assets" / "fixtures"
    wasm_out.mkdir(parents=True, exist_ok=True)
    fix_out.mkdir(parents=True, exist_ok=True)

    pin_path = repo_root / "site/wasm/lean-release-pin.json"
    pin = json.loads(pin_path.read_text(encoding="utf-8")) if pin_path.is_file() else {}

    manifest: dict[str, object] = {
        "schema": "anneal-wasm-manifest/2",
        "git_sha": git_head_sha(repo_root),
        "release_pin": {
            "repository": pin.get("repository"),
            "release_tag": pin.get("release_tag"),
        } if pin else None,
        "tier1": {},
        "tier2_lean": None,
        "tier2_rustc": None,
        "capture_service": {"enabled": False, "endpoint": None},
        "trusted_anchors": {"init_primitives_cone": None, "challenges": {}},
        "fixtures": {},
    }

    # 1. Tier-1 Wasm modules (enforce 0 host imports)
    rel_dir = args.wasm_target_dir.resolve() / "wasm32-unknown-unknown" / "release"
    tier1_map: dict[str, object] = {}
    for key in ("core", "conron", "nanoda", "spec_lower"):
        src = rel_dir / f"anneal_wasm_{key}.wasm"
        if not src.is_file():
            raise SystemExit(f"missing compiled wasm binary: {src}")
        raw = src.read_bytes()
        imports = count_wasm_imports(raw)
        if imports != 0:
            raise SystemExit(f"{src.name} declares {imports} host imports (expected 0)")
        rel_file = f"assets/wasm/anneal_wasm_{key}.wasm.gz.bin"
        meta = write_gz_bin(out_dir / rel_file, raw)
        meta["file"] = rel_file
        meta["imports"] = imports
        tier1_map[key] = meta
        print(f"[tier1] {key}: raw={meta['bytes_raw']:,} B, gz={meta['bytes_gz']:,} B, imports=0")
    manifest["tier1"] = tier1_map

    # 2. Tier-2 Lean 4 v4.35.0 Wasm, Foundation Pack, Lazy Overlays, and rustc-capture Wasm
    fetched_tmp: tempfile.TemporaryDirectory[str] | None = None
    t2_dir: Path | None = args.tier2_dir.resolve() if args.tier2_dir is not None else None
    ndjson_dir: Path | None = args.ndjson_dir.resolve() if args.ndjson_dir is not None else None
    try:
        if args.fetch_tier2_release:
            if not pin:
                raise SystemExit(f"missing release pin: {pin_path}")
            if args.tier2_cache_dir is not None:
                cache_root = args.tier2_cache_dir.resolve()
            else:
                fetched_tmp = tempfile.TemporaryDirectory(prefix="anneal-tier2-fetch-")
                cache_root = Path(fetched_tmp.name)
            t2_dir, fetched_nd = fetch_tier2_release(
                pin, cache_root, release_base_url=args.release_base_url
            )
            if ndjson_dir is None and fetched_nd is not None:
                ndjson_dir = fetched_nd

        if t2_dir is not None:
            lean_src = t2_dir / "lean-v4.35.0.wasm.gz.bin"
            if not lean_src.is_file():
                lean_src = t2_dir / "lean.wasm.gz"
            found_src = t2_dir / "lean-foundation-v4.35.0.anol1.gz.bin"
            if not found_src.is_file():
                found_src = t2_dir / "lean_foundation_v4.35.0.bin.gz"
            rt_src = t2_dir / "lean-runtime.js"
            driver_src = repo_root / "site/static/js/worker-lean-driver.js"

            for p in (lean_src, found_src, rt_src, driver_src):
                if not p.is_file():
                    raise SystemExit(f"missing Tier-2 artifact: {p}")

            lean_raw, lean_gz = read_maybe_gz(lean_src)
            found_raw, found_gz = read_maybe_gz(found_src)
            rt_bytes = rt_src.read_bytes()

            if sha256_bytes(lean_raw) != pin["assets"]["lean_wasm"]["sha256_raw"]:
                raise SystemExit("Tier-2 lean.wasm raw SHA-256 mismatch against lean-release-pin.json")
            if sha256_bytes(found_raw) != pin["assets"]["foundation_pack"]["sha256_raw"]:
                raise SystemExit("Tier-2 foundation pack raw SHA-256 mismatch against lean-release-pin.json")
            if sha256_bytes(rt_bytes) != pin["assets"]["lean_runtime_js"]["sha256"]:
                raise SystemExit("Tier-2 lean-runtime.js SHA-256 mismatch against lean-release-pin.json")

            lean_rel = "assets/wasm/lean-v4.35.0.wasm.gz.bin"
            found_rel = "assets/wasm/lean-foundation-v4.35.0.anol1.gz.bin"
            lean_meta = write_gz_bin(out_dir / lean_rel, lean_raw, already_gz=lean_gz)
            lean_meta["file"] = lean_rel
            found_meta = write_gz_bin(out_dir / found_rel, found_raw, already_gz=found_gz)
            found_meta["file"] = found_rel
            found_meta["modules_count"] = pin["assets"]["foundation_pack"]["modules_count"]
            found_meta["files_packed"] = pin["assets"]["foundation_pack"]["files_packed"]

            overlays_out: dict[str, object] = {}
            for ov_key, ov_pin in (pin.get("overlays") or {}).items():
                ov_name = ov_pin["asset_name"]
                ov_src = t2_dir / ov_name
                if not ov_src.is_file():
                    raise SystemExit(f"missing Tier-2 overlay {ov_key}: {ov_src}")
                ov_raw, ov_gz = read_maybe_gz(ov_src)
                if sha256_bytes(ov_raw) != ov_pin["sha256_raw"]:
                    raise SystemExit(f"Tier-2 overlay {ov_key} raw SHA-256 mismatch against lean-release-pin.json")
                ov_rel = f"assets/wasm/{ov_name}"
                ov_meta = write_gz_bin(out_dir / ov_rel, ov_raw, already_gz=ov_gz)
                ov_meta["file"] = ov_rel
                ov_meta["modules_count"] = ov_pin["modules_count"]
                ov_meta["files_packed"] = ov_pin["files_packed"]
                overlays_out[ov_key] = ov_meta
                print(f"[tier2-overlay] {ov_key}: raw={ov_meta['bytes_raw']:,} B, gz={ov_meta['bytes_gz']:,} B")

            worker_js = rt_bytes.decode("utf-8") + "\n\n" + driver_src.read_text(encoding="utf-8")
            (wasm_out / "worker-lean.js").write_text(worker_js, encoding="utf-8")

            manifest["tier2_lean"] = {
                "toolchain": pin["toolchain"],
                "shared_array_buffer": False,
                "wasm": lean_meta,
                "foundation": found_meta,
                "overlays": overlays_out,
            }
            print(
                f"[tier2] lean={lean_meta['bytes_gz']:,} B gz, "
                f"foundation={found_meta['bytes_gz']:,} B gz, worker-lean.js={len(worker_js):,} B"
            )

            # 2b. Required Tier-2 In-Browser rustc Capture Wasm and Sysroot (fail closed)
            rustc_pin = pin.get("rustc_wasm") or {}
            rustc_assets_pin = rustc_pin.get("assets") or {}
            if not rustc_assets_pin:
                raise SystemExit("lean-release-pin.json missing rustc_wasm.assets")
            rustc_assets_out: dict[str, object] = {}
            for rkey, rpin in rustc_assets_pin.items():
                rname = rpin["asset_name"]
                rsrc = t2_dir / rname
                if not rsrc.is_file():
                    raise SystemExit(
                        f"missing Tier-2 rustc_wasm artifact {rkey}: {rsrc} "
                        "(refusing to emit a manifest without tier2_rustc)"
                    )
                r_raw, r_gz = read_maybe_gz(rsrc)
                if sha256_bytes(r_raw) != rpin["sha256_raw"]:
                    raise SystemExit(
                        f"Tier-2 rustc_wasm {rkey} raw SHA-256 mismatch against lean-release-pin.json"
                    )
                r_rel = f"assets/wasm/{rname}"
                r_meta = write_gz_bin(out_dir / r_rel, r_raw, already_gz=r_gz)
                r_meta["file"] = r_rel
                rustc_assets_out[rkey] = r_meta
                print(f"[tier2-rustc] {rkey}: raw={r_meta['bytes_raw']:,} B, gz={r_meta['bytes_gz']:,} B")
            manifest["tier2_rustc"] = {
                "toolchain": rustc_pin["toolchain"],
                "target": rustc_pin["target"],
                "shared_array_buffer": False,
                "assets": rustc_assets_out,
            }
            manifest["capture_service"] = {
                "enabled": False,
                "endpoint": None,
                "mode": "browser_wasm_opfs",
            }

        # 3. MIR & Receipt Fixtures
        fixtures_map: dict[str, object] = {}
        for fid, rel in MIR_SOURCES:
            src = repo_root / rel
            if not src.is_file():
                raise SystemExit(f"missing MIR fixture: {src}")
            raw = src.read_bytes()
            rel_file = f"assets/fixtures/mir/{fid}.json.gz.bin"
            meta = write_gz_bin(out_dir / rel_file, raw)
            meta["kind"] = "mir_capture"
            meta["file"] = rel_file
            fixtures_map[fid] = meta

        for fid, rel in RECEIPT_SOURCES:
            src = repo_root / rel
            if not src.is_file():
                raise SystemExit(f"missing Receipt fixture: {src}")
            raw = src.read_bytes()
            rel_file = f"assets/fixtures/receipts/{fid}.json.gz.bin"
            meta = write_gz_bin(out_dir / rel_file, raw)
            meta["kind"] = "receipt_v3"
            meta["file"] = rel_file
            fixtures_map[fid] = meta

        for fid, kind, rel in LIVE_SPEC_SOURCES:
            src = repo_root / rel
            if not src.is_file():
                raise SystemExit(f"missing live-spec fixture: {src}")
            raw = src.read_bytes()
            rel_file = f"assets/fixtures/live_spec/{fid}.gz.bin"
            meta = write_gz_bin(out_dir / rel_file, raw)
            meta["kind"] = kind
            meta["file"] = rel_file
            fixtures_map[fid] = meta

        # 4. NDJSON 2-kernel & Stage-1 5-file bundles
        if ndjson_dir is not None:
            nd_dir = ndjson_dir
            for fid, rel in TRACK_B_NDJSON:
                src = nd_dir / rel
                if not src.is_file():
                    continue
                raw, gz = read_maybe_gz(src)
                rel_file = f"assets/fixtures/ndjson/{fid}.ndjson.gz.bin"
                meta = write_gz_bin(out_dir / rel_file, raw, already_gz=gz)
                meta["kind"] = "ndjson_quorum"
                meta["file"] = rel_file
                fixtures_map[fid] = meta

            init_src = nd_dir / "anchors" / "init_primitives_cone.ndjson.gz"
            if init_src.is_file():
                raw, gz = read_maybe_gz(init_src)
                rel_file = "assets/fixtures/ndjson/init_primitives_cone.ndjson.gz.bin"
                meta = write_gz_bin(out_dir / rel_file, raw, already_gz=gz)
                meta["file"] = rel_file
                manifest["trusted_anchors"]["init_primitives_cone"] = meta

                for ch in ("zc03", "zc08"):
                    pins_src = nd_dir / "anchors" / f"{ch}_sysroot_pins.ndjson.gz"
                    exp_src = nd_dir / ch / "expected_cone.ndjson.gz"
                    meta_src = nd_dir / ch / "meta.json.gz"
                    proof_src = nd_dir / ch / "proof_full.ndjson.gz"
                    if not all(p.is_file() for p in (pins_src, exp_src, meta_src, proof_src)):
                        continue
                    ch_obj: dict[str, object] = {}
                    for slot, src_p, out_name in (
                        ("sysroot_pins", pins_src, f"{ch}_sysroot_pins.ndjson.gz.bin"),
                        ("expected_cone", exp_src, f"{ch}_expected_cone.ndjson.gz.bin"),
                        ("meta", meta_src, f"{ch}_meta.json.gz.bin"),
                    ):
                        r_b, g_b = read_maybe_gz(src_p)
                        r_f = f"assets/fixtures/ndjson/{out_name}"
                        m = write_gz_bin(out_dir / r_f, r_b, already_gz=g_b)
                        m["file"] = r_f
                        ch_obj[slot] = m
                    manifest["trusted_anchors"]["challenges"][ch] = ch_obj

                    # Clean proof bundle
                    pr_raw, pr_gz = read_maybe_gz(proof_src)
                    pr_rel = f"assets/fixtures/ndjson/{ch}_proof_full.ndjson.gz.bin"
                    pr_meta = write_gz_bin(out_dir / pr_rel, pr_raw, already_gz=pr_gz)
                    pr_meta["file"] = pr_rel
                    fixtures_map[f"{ch}_clean"] = {
                        "kind": "stage1_bundle",
                        "challenge_id": ch,
                        "proof": pr_meta,
                    }

                    # Statement swap attack (if present, e.g., zc03)
                    swap_src = nd_dir / ch / "attack_stmt_swap_proof_full.ndjson.gz"
                    if swap_src.is_file():
                        sw_raw, sw_gz = read_maybe_gz(swap_src)
                        sw_rel = f"assets/fixtures/ndjson/{ch}_stmt_swap.ndjson.gz.bin"
                        sw_meta = write_gz_bin(out_dir / sw_rel, sw_raw, already_gz=sw_gz)
                        sw_meta["file"] = sw_rel
                        fixtures_map[f"{ch}_stmt_swap"] = {
                            "kind": "stage1_bundle",
                            "challenge_id": ch,
                            "proof": sw_meta,
                        }

        manifest["fixtures"] = fixtures_map
        man_path = wasm_out / "manifest.json"
        man_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        print(f"[manifest] wrote {man_path} ({len(fixtures_map)} fixtures)")
        return 0
    finally:
        if fetched_tmp is not None:
            fetched_tmp.cleanup()


if __name__ == "__main__":
    sys.exit(main())
