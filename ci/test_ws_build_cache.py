#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests and negative controls for `ci/ws_build_cache.py`."""

from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import ws_build_cache  # noqa: E402


def _require_zstd() -> str:
    zstd_bin = shutil.which("zstd")
    if not zstd_bin:
        msg = "required tool missing from PATH: zstd"
        if os.environ.get("ANNEAL_CI_STRICT") == "1":
            raise AssertionError(msg)
        raise unittest.SkipTest(msg)
    return zstd_bin


def _compress_zst(dest: Path, raw_bytes: bytes) -> None:
    zstd_bin = _require_zstd()
    subprocess.run(
        [zstd_bin, "-q", "-f", "-o", str(dest)],
        input=raw_bytes,
        check=True,
    )


def _make_tar_zst(
    dest: Path,
    entries: list[tuple[str, bytes, bytes, str]],
    *,
    trailing_bytes: bytes = b"",
) -> None:
    """Create a `.tar.zst` at `dest` from `(name, data, tar_type, linkname)` tuples."""
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tf:
        for name, data, ttype, linkname in entries:
            info = tarfile.TarInfo(name=name)
            info.type = ttype
            if linkname:
                info.linkname = linkname
            if ttype in (tarfile.REGTYPE, tarfile.AREGTYPE):
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
            elif ttype == tarfile.GNUTYPE_SPARSE:
                # Minimal valid regular-like sparse header carrying `data` for
                # parser coverage (verified via `tarfile` streaming inspection).
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
            else:
                info.size = 0
                tf.addfile(info)
    _compress_zst(dest, buf.getvalue() + trailing_bytes)


def _valid_nextest_archive_entries() -> list[tuple[str, bytes, bytes, str]]:
    return [
        ("target/nextest/binaries-metadata.json", b'{"rust-binaries":{}}\n', tarfile.REGTYPE, ""),
        ("target/nextest/cargo-metadata.json", b'{"packages":[]}\n', tarfile.REGTYPE, ""),
        ("target/debug/deps/sample_bin", b"\x7fELFsample-binary", tarfile.REGTYPE, ""),
    ]


class WsBuildCacheTests(unittest.TestCase):
    def _build_fixture(self, root: Path) -> dict[str, Path]:
        repo = root / "repo"
        rust_tc = root / "rust-tc"
        cache_cap = root / "cache-cap"
        cache_ws = root / "cache-ws"
        out_dir = root / "out"
        for d in (repo, rust_tc / "bin", rust_tc / "lib", cache_cap, cache_ws, out_dir):
            d.mkdir(parents=True, exist_ok=True)

        (rust_tc / "bin" / "rustc").write_bytes(b"\x7fELFfake-rustc-v1")
        (rust_tc / "bin" / "cargo").write_bytes(b"\x7fELFfake-cargo-v1")
        (rust_tc / "lib" / "librustc_driver-abc.so").write_bytes(b"\x7fELFdriver-v1")
        (rust_tc / "lib" / "libLLVM-21.so").write_bytes(b"\x7fELFllvm-v1")
        rustc_exec = root / "build-rustc"
        rustc_exec.write_text("#!/bin/sh\nexec true\n", encoding="utf-8")
        rustc_exec.chmod(0o755)
        nextest_bin = root / "cargo-nextest"
        nextest_bin.write_bytes(b"\x7fELFfake-nextest-0.9.152")
        nextest_bin.chmod(0o755)
        cargo_bin = root / "cargo-on-path"
        cargo_bin.write_bytes(b"\x7fELFfake-cargo-on-path-v1")
        cargo_bin.chmod(0o755)
        target_dir = root / "ws-nextest-extracted" / "target"

        mir_wp_bytes = b"-- MirWp v1\n"
        mir_wp_sha = hashlib.sha256(mir_wp_bytes).hexdigest()
        files: dict[str, bytes] = {
            "Cargo.toml": (
                '[workspace]\nmembers = [\n'
                '  "trusted/rustc-capture",\n'
                '  "trusted/mir-ir",\n'
                '  "tests/audit",\n'
                ']\n'
            ).encode("utf-8"),
            "Cargo.lock": b"version = 4\n",
            ".config/nextest.toml": b"[profile.default]\nretries = 0\n",
            "trusted/rustc-capture/Cargo.toml": b'[package]\nname = "anneal-rustc-capture"\n',
            "trusted/rustc-capture/src/lib.rs": b"pub fn capture() {}\n",
            "trusted/mir-ir/Cargo.toml": b'[package]\nname = "anneal-mir-ir"\n',
            "trusted/mir-ir/src/lib.rs": b"pub fn ir() {}\n",
            "tests/audit/Cargo.toml": b'[package]\nname = "anneal-audit-tests"\npublish = false\n',
            "tests/audit/tests/target_audit.rs": b"#[test] fn t() {}\n",
            "tests/corpora/schema_v5_golden.json": b'{"schema":5}\n',
            "trusted/lean/Trusted.lean": b"-- Trusted\n",
            "trusted/root-manifest.sha256": b"0" * 64 + b"  Cargo.toml\n",
            "theory/Anneal/MirWp.lean": mir_wp_bytes,
            "theory/bundle-manifest.json": (
                json.dumps(
                    {
                        "schema_version": 1,
                        "modules": [
                            {"path": "theory/Anneal/MirWp.lean", "sha256": mir_wp_sha}
                        ],
                    }
                )
                + "\n"
            ).encode("utf-8"),
        }
        for rel, content in files.items():
            p = repo / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(content)

        return {
            "repo": repo,
            "rust_tc": rust_tc,
            "rustc_exec": rustc_exec,
            "cargo_bin": cargo_bin,
            "nextest_bin": nextest_bin,
            "target_dir": target_dir,
            "cache_cap": cache_cap,
            "cache_ws": cache_ws,
            "out_dir": out_dir,
        }

    def test_rustc_capture_roundtrip_cli_leading_hyphens_and_1byte_sensitivity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fix = self._build_fixture(Path(tmp))
            src_bin = fix["out_dir"] / "built-capture"
            src_bin.write_bytes(b"\x7fELFanneal-rustc-capture-payload-v1")
            src_bin.chmod(0o755)
            restored = fix["out_dir"] / "restored-capture"

            common_cli = [
                sys.executable,
                "-I",
                "-B",
                str(_CI_DIR / "ws_build_cache.py"),
            ]
            common_args = [
                "--anneal-root",
                str(fix["repo"]),
                "--rust-toolchain",
                str(fix["rust_tc"]),
                "--rustc-exec",
                str(fix["rustc_exec"]),
                "--profile",
                "release",
                "--rustflags=-Lnative=/fake/rust/lib",
                "--cargo-arg=--locked",
                "--cargo-arg=--offline",
                "--cargo-arg=--release",
                "--cargo-arg=--manifest-path",
                "--cargo-arg=trusted/rustc-capture/Cargo.toml",
                "--cache-dir",
                str(fix["cache_cap"]),
            ]

            # Cold miss.
            miss_res = subprocess.run(
                [*common_cli, "restore-rustc-capture", *common_args, "--output", str(restored)],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertEqual(miss_res.stdout.strip(), "miss")
            self.assertFalse(restored.exists())

            # Store and verify warm hit.
            subprocess.run(
                [*common_cli, "store-rustc-capture", *common_args, "--source", str(src_bin)],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertTrue((fix["cache_cap"] / ".anneal-rustc-capture-cache").is_file())
            hit_res = subprocess.run(
                [*common_cli, "restore-rustc-capture", *common_args, "--output", str(restored)],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertEqual(hit_res.stdout.strip(), "hit")
            self.assertEqual(restored.read_bytes(), src_bin.read_bytes())

            # 1-byte change in RUSTFLAGS -> guaranteed miss!
            rf_args = [
                a if not a.startswith("--rustflags=") else "--rustflags=-Lnative=/other/rust/lib"
                for a in common_args
            ]
            rf_res = subprocess.run(
                [*common_cli, "restore-rustc-capture", *rf_args, "--output", str(restored)],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertEqual(rf_res.stdout.strip(), "miss")

            # 1-byte change in trusted/rustc-capture/src/lib.rs -> miss!
            (fix["repo"] / "trusted/rustc-capture/src/lib.rs").write_bytes(
                b"pub fn capture() { }\n"
            )
            src_edit_res = subprocess.run(
                [*common_cli, "restore-rustc-capture", *common_args, "--output", str(restored)],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertEqual(src_edit_res.stdout.strip(), "miss")

            # Restore file, mutate Cargo.lock by 1 byte -> guaranteed miss!
            (fix["repo"] / "trusted/rustc-capture/src/lib.rs").write_bytes(
                b"pub fn capture() {}\n"
            )
            (fix["repo"] / "Cargo.lock").write_bytes(b"version = 4 \n")
            lock_res = subprocess.run(
                [*common_cli, "restore-rustc-capture", *common_args, "--output", str(restored)],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertEqual(lock_res.stdout.strip(), "miss")

    def test_ws_archive_roundtrip_and_1byte_source_and_flag_sensitivity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fix = self._build_fixture(Path(tmp))
            src_arch = fix["out_dir"] / "src.tar.zst"
            _make_tar_zst(src_arch, _valid_nextest_archive_entries())
            restored = fix["out_dir"] / "restored.tar.zst"

            base_kwargs = dict(
                rust_tc=fix["rust_tc"],
                rustc_exec=fix["rustc_exec"],
                cargo_bin=fix["cargo_bin"],
                nextest_bin=fix["nextest_bin"],
                target_dir=fix["target_dir"],
                profile="test",
                rustflags="-Lnative=/fake/rust/lib -Clink-arg=-Wl,-rpath,/fake/rust/lib",
                cargo_args=["--workspace", "--locked", "--offline"],
            )
            digest0 = ws_build_cache.compute_ws_archive_input_digest(
                fix["repo"], **base_kwargs
            )
            ws_build_cache.store_cached_artifact(
                kind=ws_build_cache.KIND_WS_ARCHIVE,
                cache_dir=fix["cache_ws"],
                anneal_root=fix["repo"],
                input_digest=digest0,
                source_path=src_arch,
            )
            ok, reason = ws_build_cache.restore_cached_artifact(
                kind=ws_build_cache.KIND_WS_ARCHIVE,
                cache_dir=fix["cache_ws"],
                anneal_root=fix["repo"],
                expected_input_digest=digest0,
                output_path=restored,
            )
            self.assertTrue(ok, reason)
            self.assertEqual(restored.read_bytes(), src_arch.read_bytes())

            # Negative controls: 1-byte change in any surface changes digest.
            mutations = [
                ("trusted/rustc-capture/src/lib.rs", b"pub fn capture() { /*1*/ }\n"),
                ("trusted/mir-ir/src/lib.rs", b"pub fn ir() { /*1*/ }\n"),
                ("tests/audit/tests/target_audit.rs", b"#[test] fn t() { /*1*/ }\n"),
                ("tests/corpora/schema_v5_golden.json", b'{"schema":6}\n'),
                ("Cargo.lock", b"version = 4\n#1\n"),
                ("trusted/lean/Trusted.lean", b"-- Trusted 2\n"),
                (".config/nextest.toml", b"[profile.default]\nretries = 1\n"),
            ]
            for rel, mutated in mutations:
                with self.subTest(mutated=rel):
                    p = fix["repo"] / rel
                    orig = p.read_bytes()
                    try:
                        p.write_bytes(mutated)
                        d_mut = ws_build_cache.compute_ws_archive_input_digest(
                            fix["repo"], **base_kwargs
                        )
                        self.assertNotEqual(d_mut, digest0, rel)
                        ok_m, _ = ws_build_cache.restore_cached_artifact(
                            kind=ws_build_cache.KIND_WS_ARCHIVE,
                            cache_dir=fix["cache_ws"],
                            anneal_root=fix["repo"],
                            expected_input_digest=d_mut,
                            output_path=restored,
                        )
                        self.assertFalse(ok_m)
                    finally:
                        p.write_bytes(orig)

            # Mutating RUSTFLAGS, cargo_args, target_dir, anneal_root path,
            # cargo_bin, or nextest_bin changes the digest.
            d_rf = ws_build_cache.compute_ws_archive_input_digest(
                fix["repo"], **{**base_kwargs, "rustflags": "-Lnative=/other"}
            )
            self.assertNotEqual(d_rf, digest0)
            d_args = ws_build_cache.compute_ws_archive_input_digest(
                fix["repo"], **{**base_kwargs, "cargo_args": ["--workspace", "--locked"]}
            )
            self.assertNotEqual(d_args, digest0)
            d_td = ws_build_cache.compute_ws_archive_input_digest(
                fix["repo"],
                **{**base_kwargs, "target_dir": Path(tmp) / "other-extract" / "target"},
            )
            self.assertNotEqual(d_td, digest0)
            alt_repo = Path(tmp) / "repo-copy"
            shutil.copytree(fix["repo"], alt_repo)
            d_root = ws_build_cache.compute_ws_archive_input_digest(
                alt_repo, **base_kwargs
            )
            self.assertNotEqual(d_root, digest0)
            alt_cargo = Path(tmp) / "alt-cargo"
            alt_cargo.write_bytes(fix["cargo_bin"].read_bytes())
            alt_cargo.chmod(0o755)
            d_cargo_path = ws_build_cache.compute_ws_archive_input_digest(
                fix["repo"], **{**base_kwargs, "cargo_bin": alt_cargo}
            )
            self.assertNotEqual(d_cargo_path, digest0)
            orig_cargo = fix["cargo_bin"].read_bytes()
            try:
                fix["cargo_bin"].write_bytes(orig_cargo + b"x")
                d_cargo_bytes = ws_build_cache.compute_ws_archive_input_digest(
                    fix["repo"], **base_kwargs
                )
                self.assertNotEqual(d_cargo_bytes, digest0)
            finally:
                fix["cargo_bin"].write_bytes(orig_cargo)
            orig_nx = fix["nextest_bin"].read_bytes()
            try:
                fix["nextest_bin"].write_bytes(orig_nx + b"x")
                d_nx = ws_build_cache.compute_ws_archive_input_digest(
                    fix["repo"], **base_kwargs
                )
                self.assertNotEqual(d_nx, digest0)
            finally:
                fix["nextest_bin"].write_bytes(orig_nx)

            # Extra zero-block EOF padding inside a valid zstd frame must pass
            # cleanly without SIGPIPE while draining to true EOF.
            padded_arch = fix["out_dir"] / "padded.tar.zst"
            _make_tar_zst(
                padded_arch,
                _valid_nextest_archive_entries(),
                trailing_bytes=b"\x00" * (256 * 1024),
            )
            count, _total = ws_build_cache.verify_nextest_archive_members(padded_arch)
            self.assertEqual(count, len(_valid_nextest_archive_entries()))

    def test_negative_controls_corrupt_digest_symlinks_traversal_and_overlap(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fix = self._build_fixture(Path(tmp))
            src_arch = fix["out_dir"] / "src.tar.zst"
            _make_tar_zst(src_arch, _valid_nextest_archive_entries())
            restored = fix["out_dir"] / "restored.tar.zst"
            digest = "a" * 64

            # 1. Corrupt archive byte -> fail-closed rejection and purge.
            ws_build_cache.store_cached_artifact(
                kind=ws_build_cache.KIND_WS_ARCHIVE,
                cache_dir=fix["cache_ws"],
                anneal_root=fix["repo"],
                input_digest=digest,
                source_path=src_arch,
            )
            cached_arch = fix["cache_ws"] / "ws-nextest-archive.tar.zst"
            raw = bytearray(cached_arch.read_bytes())
            raw[-1] ^= 0xFF
            cached_arch.write_bytes(bytes(raw))
            ok, reason = ws_build_cache.restore_cached_artifact(
                kind=ws_build_cache.KIND_WS_ARCHIVE,
                cache_dir=fix["cache_ws"],
                anneal_root=fix["repo"],
                expected_input_digest=digest,
                output_path=restored,
                purge_corrupt=True,
            )
            self.assertFalse(ok)
            self.assertIn("SHA-256 mismatch", reason)
            self.assertFalse(restored.exists())
            self.assertFalse(cached_arch.exists())
            self.assertFalse((fix["cache_ws"] / "manifest.json").exists())
            self.assertTrue((fix["cache_ws"] / ".anneal-ws-nextest-archive-cache").is_file())

            # 2. Malicious tar members (symlink, hardlink, traversal, absolute,
            #    missing metadata, FIFO).
            bad_cases = [
                (
                    "symlink",
                    [
                        *_valid_nextest_archive_entries(),
                        ("target/debug/evil-link", b"", tarfile.SYMTYPE, "/etc/passwd"),
                    ],
                ),
                (
                    "hardlink",
                    [
                        *_valid_nextest_archive_entries(),
                        ("target/debug/evil-hlink", b"", tarfile.LNKTYPE, "target/debug/deps/sample_bin"),
                    ],
                ),
                (
                    "traversal",
                    [
                        *_valid_nextest_archive_entries(),
                        ("../escape", b"pwn", tarfile.REGTYPE, ""),
                    ],
                ),
                (
                    "absolute",
                    [
                        *_valid_nextest_archive_entries(),
                        ("/etc/evil", b"pwn", tarfile.REGTYPE, ""),
                    ],
                ),
                (
                    "missing_metadata",
                    [("target/debug/deps/only_bin", b"\x7fELF", tarfile.REGTYPE, "")],
                ),
                (
                    "fifo",
                    [
                        *_valid_nextest_archive_entries(),
                        ("target/debug/pipe", b"", tarfile.FIFOTYPE, ""),
                    ],
                ),
                (
                    "duplicate_member",
                    [
                        *_valid_nextest_archive_entries(),
                        ("target/debug/deps/sample_bin", b"\x7fELFdup", tarfile.REGTYPE, ""),
                    ],
                ),
                (
                    "file_with_trailing_slash",
                    [
                        *_valid_nextest_archive_entries(),
                        ("target/debug/deps/trailing/", b"\x7fELF", tarfile.REGTYPE, ""),
                    ],
                ),
            ]
            for label, entries in bad_cases:
                with self.subTest(bad_archive=label):
                    bad_arch = fix["out_dir"] / f"bad-{label}.tar.zst"
                    _make_tar_zst(bad_arch, entries)
                    with self.assertRaises(ValueError):
                        ws_build_cache.verify_nextest_archive_members(bad_arch)
                    # Even if manually planted with matching SHA-256 in cache,
                    # restore must reject fail-closed!
                    planted_dir = Path(tmp) / f"planted-{label}"
                    planted_dir.mkdir()
                    (planted_dir / ".anneal-ws-nextest-archive-cache").write_bytes(
                        b"anneal-ws-nextest-archive-cache-v1\n"
                    )
                    shutil.copy2(bad_arch, planted_dir / "ws-nextest-archive.tar.zst")
                    bad_bytes = bad_arch.read_bytes()
                    (planted_dir / "manifest.json").write_text(
                        json.dumps(
                            {
                                "schema_version": 1,
                                "kind": ws_build_cache.KIND_WS_ARCHIVE,
                                "input_digest": digest,
                                "artifact_name": "ws-nextest-archive.tar.zst",
                                "artifact_sha256": hashlib.sha256(bad_bytes).hexdigest(),
                                "artifact_size": len(bad_bytes),
                            }
                        ),
                        encoding="utf-8",
                    )
                    ok_b, _ = ws_build_cache.restore_cached_artifact(
                        kind=ws_build_cache.KIND_WS_ARCHIVE,
                        cache_dir=planted_dir,
                        anneal_root=fix["repo"],
                        expected_input_digest=digest,
                        output_path=restored,
                    )
                    self.assertFalse(ok_b, label)
                    self.assertFalse(restored.exists())

            # 3. Valid zstd frame wrapping corrupt non-tar bytes with matching
            #    manifest SHA-256: TarError is caught and corrupt cache purged.
            corrupt_tar_arch = fix["out_dir"] / "corrupt-tar.tar.zst"
            _compress_zst(corrupt_tar_arch, b"not a valid tar stream at all" * 64)
            corrupt_dir = Path(tmp) / "corrupt-tar-cache"
            corrupt_dir.mkdir()
            (corrupt_dir / ".anneal-ws-nextest-archive-cache").write_bytes(
                b"anneal-ws-nextest-archive-cache-v1\n"
            )
            shutil.copy2(corrupt_tar_arch, corrupt_dir / "ws-nextest-archive.tar.zst")
            corrupt_bytes = corrupt_tar_arch.read_bytes()
            (corrupt_dir / "manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "kind": ws_build_cache.KIND_WS_ARCHIVE,
                        "input_digest": digest,
                        "artifact_name": "ws-nextest-archive.tar.zst",
                        "artifact_sha256": hashlib.sha256(corrupt_bytes).hexdigest(),
                        "artifact_size": len(corrupt_bytes),
                    }
                ),
                encoding="utf-8",
            )
            ok_ct, reason_ct = ws_build_cache.restore_cached_artifact(
                kind=ws_build_cache.KIND_WS_ARCHIVE,
                cache_dir=corrupt_dir,
                anneal_root=fix["repo"],
                expected_input_digest=digest,
                output_path=restored,
                purge_corrupt=True,
            )
            self.assertFalse(ok_ct)
            self.assertIn("corrupt tar stream", reason_ct)
            self.assertFalse(restored.exists())
            self.assertFalse((corrupt_dir / "ws-nextest-archive.tar.zst").exists())
            self.assertFalse((corrupt_dir / "manifest.json").exists())

            # 4. Non-zero trailing garbage past tar EOF inside a valid zstd
            #    frame is rejected fail-closed.
            garbage_arch = fix["out_dir"] / "trailing-garbage.tar.zst"
            _make_tar_zst(
                garbage_arch,
                _valid_nextest_archive_entries(),
                trailing_bytes=(b"\x00" * 1024) + b"EVIL_TRAILING_BYTES",
            )
            with self.assertRaisesRegex(ValueError, "non-zero trailing"):
                ws_build_cache.verify_nextest_archive_members(garbage_arch)

            # 5. Unpadded (<10 KiB) tar stream with a smuggled member right
            #    after a single 512-byte zero EOF block is also rejected
            #    (regression test against tarfile's default 10240B RECORDSIZE
            #    discarding unread bytes in `_Stream.buf`).
            raw_blocks = bytearray()
            for name, payload, _, _ in _valid_nextest_archive_entries():
                ti = tarfile.TarInfo(name=name)
                ti.size = len(payload)
                raw_blocks.extend(ti.tobuf())
                raw_blocks.extend(payload)
                rem = len(payload) % tarfile.BLOCKSIZE
                if rem:
                    raw_blocks.extend(b"\x00" * (tarfile.BLOCKSIZE - rem))
            raw_blocks.extend(b"\x00" * tarfile.BLOCKSIZE)
            smuggled = tarfile.TarInfo(name="target/smuggled-link")
            smuggled.type = tarfile.SYMTYPE
            smuggled.linkname = "/etc/passwd"
            raw_blocks.extend(smuggled.tobuf())
            self.assertLess(len(raw_blocks), tarfile.RECORDSIZE)
            unpadded_arch = fix["out_dir"] / "unpadded-smuggled.tar.zst"
            _compress_zst(unpadded_arch, bytes(raw_blocks))
            with self.assertRaisesRegex(ValueError, "non-zero trailing"):
                ws_build_cache.verify_nextest_archive_members(unpadded_arch)

            # 6. Crafted SYMTYPE header at offset > 0 with non-octal devmajor
            #    (triggers InvalidHeaderError in Python tarfile, which stock
            #    TarFile.next() silently swallows at offset > 0) is rejected.
            def _recompute_tar_chksum(hdr: bytearray) -> bytes:
                hdr[148:156] = b"        "
                chk = sum(hdr)
                hdr[148:156] = f"{chk:06o}\x00 ".encode("ascii")
                return bytes(hdr)

            valid_prefix = bytearray()
            for name, payload, _, _ in _valid_nextest_archive_entries():
                ti = tarfile.TarInfo(name=name)
                ti.size = len(payload)
                valid_prefix.extend(ti.tobuf())
                valid_prefix.extend(payload)
                rem = len(payload) % tarfile.BLOCKSIZE
                if rem:
                    valid_prefix.extend(b"\x00" * (tarfile.BLOCKSIZE - rem))

            crafted_sym = tarfile.TarInfo(name="target/evil-link")
            crafted_sym.type = tarfile.SYMTYPE
            crafted_sym.linkname = "/etc/passwd"
            sym_hdr = bytearray(crafted_sym.tobuf())
            sym_hdr[329:337] = b"ZZZZZZZ\x00"
            crafted_sym_arch = fix["out_dir"] / "crafted-sym-offset.tar.zst"
            _compress_zst(
                crafted_sym_arch,
                bytes(valid_prefix) + _recompute_tar_chksum(sym_hdr) + (b"\x00" * 1024),
            )
            with self.assertRaisesRegex(ValueError, "corrupt tar stream"):
                ws_build_cache.verify_nextest_archive_members(crafted_sym_arch)

            # 7. Corrupt 512B garbage or truncated 100B header at offset > 0
            #    is rejected fail-closed.
            for label, tail in (
                ("garbage-512", b"X" * 512),
                ("trunc-100", b"Y" * 100),
            ):
                bad_arch = fix["out_dir"] / f"{label}.tar.zst"
                _compress_zst(bad_arch, bytes(valid_prefix) + tail)
                with self.assertRaisesRegex(ValueError, "corrupt tar stream"):
                    ws_build_cache.verify_nextest_archive_members(bad_arch)

            # 8. Truncated extended GNUTYPE_SPARSE header (isextended=1 + EOF)
            #    raises ValueError (never unhandled IndexError) and purges
            #    cleanly via restore_cached_artifact(..., purge_corrupt=True).
            sp_hdr = bytearray(tarfile.TarInfo(name="target/sparse.bin").tobuf())
            sp_hdr[156:157] = tarfile.GNUTYPE_SPARSE
            sp_hdr[482] = 1  # isextended = 1, followed immediately by EOF
            sparse_dir = Path(tmp) / "corrupt-sparse-cache"
            sparse_dir.mkdir()
            (sparse_dir / ".anneal-ws-nextest-archive-cache").write_bytes(
                b"anneal-ws-nextest-archive-cache-v1\n"
            )
            sparse_arch = sparse_dir / "ws-nextest-archive.tar.zst"
            _compress_zst(sparse_arch, bytes(valid_prefix) + _recompute_tar_chksum(sp_hdr))
            sparse_bytes = sparse_arch.read_bytes()
            (sparse_dir / "manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "kind": ws_build_cache.KIND_WS_ARCHIVE,
                        "input_digest": digest,
                        "artifact_name": "ws-nextest-archive.tar.zst",
                        "artifact_sha256": hashlib.sha256(sparse_bytes).hexdigest(),
                        "artifact_size": len(sparse_bytes),
                    }
                ),
                encoding="utf-8",
            )
            ok_sp, reason_sp = ws_build_cache.restore_cached_artifact(
                kind=ws_build_cache.KIND_WS_ARCHIVE,
                cache_dir=sparse_dir,
                anneal_root=fix["repo"],
                expected_input_digest=digest,
                output_path=restored,
                purge_corrupt=True,
            )
            self.assertFalse(ok_sp)
            self.assertIn("corrupt tar stream", reason_sp)
            self.assertFalse(sparse_arch.exists())
            self.assertFalse((sparse_dir / "manifest.json").exists())

    def test_non_zstd_negative_controls_symlinks_elf_overlap_and_best_effort(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fix = self._build_fixture(Path(tmp))
            digest = "b" * 64
            valid_elf = fix["out_dir"] / "valid-elf"
            valid_elf.write_bytes(b"\x7fELFvalid-capture-bin")
            valid_elf.chmod(0o755)

            # 1. Symlinked artifact inside cache dir rejected via O_NOFOLLOW.
            sym_cache = Path(tmp) / "sym-cache"
            sym_cache.mkdir()
            (sym_cache / "anneal-rustc-capture").symlink_to(valid_elf)
            (sym_cache / "manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "kind": ws_build_cache.KIND_RUSTC_CAPTURE,
                        "input_digest": digest,
                        "artifact_name": "anneal-rustc-capture",
                        "artifact_sha256": hashlib.sha256(valid_elf.read_bytes()).hexdigest(),
                        "artifact_size": len(valid_elf.read_bytes()),
                    }
                ),
                encoding="utf-8",
            )
            ok_sym, _ = ws_build_cache.restore_cached_artifact(
                kind=ws_build_cache.KIND_RUSTC_CAPTURE,
                cache_dir=sym_cache,
                anneal_root=fix["repo"],
                expected_input_digest=digest,
                output_path=fix["out_dir"] / "sym-out",
            )
            self.assertFalse(ok_sym)

            # 2. Non-ELF rustc-capture payload rejected on Linux.
            if sys.platform.startswith("linux"):
                non_elf = fix["out_dir"] / "not-elf"
                non_elf.write_bytes(b"#!/bin/sh\necho pwn\n")
                with self.assertRaises(ValueError):
                    ws_build_cache.store_cached_artifact(
                        kind=ws_build_cache.KIND_RUSTC_CAPTURE,
                        cache_dir=fix["cache_cap"],
                        anneal_root=fix["repo"],
                        input_digest=digest,
                        source_path=non_elf,
                    )

            # 3. Cache dir overlapping checkout, `/`, or symlinked is rejected.
            in_repo = fix["repo"] / "sub-cache"
            in_repo.mkdir()
            with self.assertRaises(ValueError):
                ws_build_cache.reject_cache_dir_checkout_overlap(in_repo, fix["repo"])
            with self.assertRaises(ValueError):
                ws_build_cache.reject_cache_dir_checkout_overlap(Path("/"), fix["repo"])
            sym_dir = Path(tmp) / "sym-dir"
            sym_dir.symlink_to(fix["cache_cap"])
            with self.assertRaises(ValueError):
                ws_build_cache.reject_cache_dir_checkout_overlap(sym_dir, fix["repo"])

            # 4. Unmarked non-empty cache dir: strict store fails, purge
            #    preserves files, and --best-effort-store warns and exits 0.
            unmarked = Path(tmp) / "unmarked"
            unmarked.mkdir()
            stray = unmarked / "important.txt"
            stray.write_text("keep-me\n", encoding="utf-8")
            with self.assertRaises(ws_build_cache.CacheDestinationError):
                ws_build_cache.store_cached_artifact(
                    kind=ws_build_cache.KIND_RUSTC_CAPTURE,
                    cache_dir=unmarked,
                    anneal_root=fix["repo"],
                    input_digest=digest,
                    source_path=valid_elf,
                )
            (unmarked / "manifest.json").write_text("{corrupt", encoding="utf-8")
            ok_u, _ = ws_build_cache.restore_cached_artifact(
                kind=ws_build_cache.KIND_RUSTC_CAPTURE,
                cache_dir=unmarked,
                anneal_root=fix["repo"],
                expected_input_digest=digest,
                output_path=fix["out_dir"] / "unmarked-out",
                purge_corrupt=True,
            )
            self.assertFalse(ok_u)
            self.assertTrue(stray.is_file())
            self.assertTrue((unmarked / "manifest.json").is_file())

            # CLI --best-effort-store on unmarked or dir-obstructed cache exits
            # 0 with warning, while checkout overlap remains fatal (non-zero).
            cli_base = [
                sys.executable,
                "-I",
                "-B",
                str(_CI_DIR / "ws_build_cache.py"),
                "store-rustc-capture",
                "--anneal-root",
                str(fix["repo"]),
                "--rust-toolchain",
                str(fix["rust_tc"]),
                "--rustc-exec",
                str(fix["rustc_exec"]),
                "--profile",
                "release",
                "--source",
                str(valid_elf),
                "--best-effort-store",
            ]
            be_unmarked = subprocess.run(
                [*cli_base, "--cache-dir", str(unmarked)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(be_unmarked.returncode, 0, be_unmarked.stderr)
            self.assertIn("skipped", be_unmarked.stderr)
            self.assertTrue(stray.is_file())

            obstructed = Path(tmp) / "obstructed"
            obstructed.mkdir()
            (obstructed / ".anneal-rustc-capture-cache").write_bytes(
                b"anneal-rustc-capture-cache-v1\n"
            )
            (obstructed / "manifest.json").mkdir()
            be_obstructed = subprocess.run(
                [*cli_base, "--cache-dir", str(obstructed)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(be_obstructed.returncode, 0, be_obstructed.stderr)
            self.assertIn("skipped", be_obstructed.stderr)

            be_overlap = subprocess.run(
                [*cli_base, "--cache-dir", str(in_repo)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(be_overlap.returncode, 0)

    def test_nested_target_source_dir_changes_digest_while_root_target_excluded(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fix = self._build_fixture(Path(tmp))
            def _digest() -> str:
                return ws_build_cache.compute_rustc_capture_input_digest(
                    anneal_root=fix["repo"],
                    rust_tc=fix["rust_tc"],
                    rustc_exec=fix["rustc_exec"],
                    profile="release",
                    rustflags="",
                    cargo_args=(),
                )

            digest_base = _digest()
            # Top-level `<member>/target` is a build dir and stays excluded.
            root_target = fix["repo"] / "trusted/rustc-capture/target/debug"
            root_target.mkdir(parents=True)
            (root_target / "scratch.o").write_bytes(b"build-artifact")
            self.assertEqual(digest_base, _digest())

            # Nested `src/target/*.rs` is tracked source and MUST change digest.
            nested_target = fix["repo"] / "trusted/rustc-capture/src/target"
            nested_target.mkdir(parents=True)
            nested_file = nested_target / "mod.rs"
            nested_file.write_text("pub fn v() -> u32 { 1 }\n", encoding="utf-8")
            digest_nested_1 = _digest()
            self.assertNotEqual(digest_base, digest_nested_1)
            nested_file.write_text("pub fn v() -> u32 { 2 }\n", encoding="utf-8")
            self.assertNotEqual(digest_nested_1, _digest())


if __name__ == "__main__":
    unittest.main()
