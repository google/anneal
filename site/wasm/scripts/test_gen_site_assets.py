#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `site/wasm/scripts/gen_site_assets.py`."""

from __future__ import annotations

import functools
import gzip
import hashlib
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import sys
import tempfile
import threading
import unittest

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

import gen_site_assets  # noqa: E402

# Minimal valid WebAssembly module (magic + version, 0 imports)
MINIMAL_WASM = b"\x00asm\x01\x00\x00\x00"


def _sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _gz(raw: bytes) -> bytes:
    return gzip.compress(raw, compresslevel=9, mtime=0)


class _QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, format: str, *args: object) -> None:
        return


class GenSiteAssetsTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="anneal-gen-assets-test-")
        self.root = Path(self._tmp.name)
        self.repo = self.root / "repo"
        self.wasm_target = self.root / "wasm-target"
        self.release_dir = self.root / "release"
        self.out_dir = self.root / "out"
        self.cache_dir = self.root / "cache"

        # Populate minimal repo fixtures required by gen_site_assets.py
        for _, rel in gen_site_assets.MIR_SOURCES:
            p = self.repo / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text('{"schema":5}\n', encoding="utf-8")
        for _, rel in gen_site_assets.RECEIPT_SOURCES:
            p = self.repo / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text('{"schema_version":3}\n', encoding="utf-8")
        for _, _, rel in gen_site_assets.LIVE_SPEC_SOURCES:
            p = self.repo / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("-- fixture\n", encoding="utf-8")
        drv = self.repo / "site/static/js/worker-lean-driver.js"
        drv.parent.mkdir(parents=True, exist_ok=True)
        drv.write_text("// worker-lean-driver\n", encoding="utf-8")

        # Populate Tier-1 wasm binaries
        rel_dir = self.wasm_target / "wasm32-unknown-unknown" / "release"
        rel_dir.mkdir(parents=True, exist_ok=True)
        for k in ("core", "conron", "nanoda", "spec_lower"):
            (rel_dir / f"anneal_wasm_{k}.wasm").write_bytes(MINIMAL_WASM)

        # Populate synthetic Tier-2 release files + matching lean-release-pin.json
        self.release_dir.mkdir(parents=True, exist_ok=True)

        def stage_rel_gz(name: str, raw: bytes) -> dict[str, object]:
            gz = _gz(raw)
            (self.release_dir / name).write_bytes(gz)
            return {
                "asset_name": name,
                "bytes_gz": len(gz),
                "bytes_raw": len(raw),
                "sha256_gz": _sha256(gz),
                "sha256_raw": _sha256(raw),
            }

        rt_raw = b"var createLeanModule = () => {};\n"
        (self.release_dir / "lean-runtime.js").write_bytes(rt_raw)

        pin = {
            "schema": "anneal-lean-release-pin/1",
            "release_tag": "wasm-lean-v4.35.0-test",
            "repository": "google/anneal",
            "toolchain": "leanprover/lean4:v4.35.0",
            "shared_array_buffer": False,
            "assets": {
                "lean_wasm": stage_rel_gz("lean-v4.35.0.wasm.gz.bin", MINIMAL_WASM),
                "foundation_pack": {
                    **stage_rel_gz("lean-foundation-v4.35.0.anol1.gz.bin", b"ANOL1_FOUND"),
                    "modules_count": 51,
                    "files_packed": 156,
                },
                "lean_runtime_js": {
                    "asset_name": "lean-runtime.js",
                    "bytes": len(rt_raw),
                    "sha256": _sha256(rt_raw),
                },
            },
            "overlays": {
                "foundation_ir": {
                    **stage_rel_gz("lean-foundation-ir-v4.35.0.anol1.gz.bin", b"ANOL1_IR"),
                    "modules_count": 51,
                    "files_packed": 104,
                },
                "trusted": {
                    **stage_rel_gz("lean-trusted-v4.35.0.anol1.gz.bin", b"ANOL1_TRUSTED"),
                    "modules_count": 35,
                    "files_packed": 175,
                },
            },
            "rustc_wasm": {
                "toolchain": "nightly-2026-05-31",
                "target": "x86_64-unknown-linux-gnu",
                "shared_array_buffer": False,
                "assets": {
                    "capture_wasm": stage_rel_gz("anneal-rustc-capture-v1.98.0-nightly.wasm.gz.bin", MINIMAL_WASM),
                    "sysroot_core": stage_rel_gz("libcore-x86_64-v1.98.0-nightly.rmeta.gz.bin", b"LIBCORE"),
                    "sysroot_compiler_builtins": stage_rel_gz(
                        "libcompiler_builtins-x86_64-v1.98.0-nightly.rmeta.gz.bin", b"LIBCB"
                    ),
                },
            },
        }
        pin_p = self.repo / "site/wasm/lean-release-pin.json"
        pin_p.parent.mkdir(parents=True, exist_ok=True)
        pin_p.write_text(json.dumps(pin, indent=2) + "\n", encoding="utf-8")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_fails_closed_without_tier2_or_explicit_opt_in(self) -> None:
        with self.assertRaises(SystemExit) as cm:
            gen_site_assets.main([
                "--repo-root", str(self.repo),
                "--wasm-target-dir", str(self.wasm_target),
                "--out-dir", str(self.out_dir),
            ])
        self.assertIn("--fetch-tier2-release", str(cm.exception))

    def test_allow_missing_tier2_emits_explicit_nulls(self) -> None:
        rc = gen_site_assets.main([
            "--repo-root", str(self.repo),
            "--wasm-target-dir", str(self.wasm_target),
            "--out-dir", str(self.out_dir),
            "--allow-missing-tier2",
        ])
        self.assertEqual(rc, 0)
        man = json.loads((self.out_dir / "assets/wasm/manifest.json").read_text(encoding="utf-8"))
        self.assertIsNone(man["tier2_lean"])
        self.assertIsNone(man["tier2_rustc"])
        self.assertEqual(man["release_pin"]["release_tag"], "wasm-lean-v4.35.0-test")

    def test_missing_rustc_asset_in_tier2_dir_fails_closed(self) -> None:
        (self.release_dir / "anneal-rustc-capture-v1.98.0-nightly.wasm.gz.bin").unlink()
        with self.assertRaises(SystemExit) as cm:
            gen_site_assets.main([
                "--repo-root", str(self.repo),
                "--wasm-target-dir", str(self.wasm_target),
                "--out-dir", str(self.out_dir),
                "--tier2-dir", str(self.release_dir),
            ])
        self.assertIn("tier2_rustc", str(cm.exception))

    def test_fetch_tier2_release_verifies_sha256_and_populates_manifest(self) -> None:
        handler = functools.partial(_QuietHandler, directory=str(self.release_dir))
        server = ThreadingHTTPServer(("127.0.0.1", 0), handler)
        port = server.server_address[1]
        th = threading.Thread(target=server.serve_forever, daemon=True)
        th.start()
        try:
            rc = gen_site_assets.main([
                "--repo-root", str(self.repo),
                "--wasm-target-dir", str(self.wasm_target),
                "--out-dir", str(self.out_dir),
                "--fetch-tier2-release",
                "--tier2-cache-dir", str(self.cache_dir),
                "--release-base-url", f"http://127.0.0.1:{port}",
            ])
            self.assertEqual(rc, 0)
            man = json.loads((self.out_dir / "assets/wasm/manifest.json").read_text(encoding="utf-8"))
            self.assertIsNotNone(man["tier2_lean"])
            self.assertIsNotNone(man["tier2_rustc"])
            self.assertIn("capture_wasm", man["tier2_rustc"]["assets"])
            self.assertTrue((self.out_dir / "assets/wasm/worker-lean.js").is_file())

            # Tamper with a served file and verify integrity rejection fails closed
            (self.release_dir / "libcore-x86_64-v1.98.0-nightly.rmeta.gz.bin").write_bytes(_gz(b"TAMPERED"))
            with self.assertRaises(SystemExit) as cm:
                gen_site_assets.main([
                    "--repo-root", str(self.repo),
                    "--wasm-target-dir", str(self.wasm_target),
                    "--out-dir", str(self.out_dir),
                    "--fetch-tier2-release",
                    "--release-base-url", f"http://127.0.0.1:{port}",
                ])
            self.assertIn("SHA-256 mismatch", str(cm.exception))
        finally:
            server.shutdown()
            server.server_close()


if __name__ == "__main__":
    unittest.main()
