#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_downstream_projection.py`."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CI_DIR = Path(__file__).resolve().parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import check_downstream_projection as chk  # noqa: E402

H0 = "0" * 64


def _w(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def _make_minimal_repo(root: Path, *, dep_path: str = "../dep") -> None:
    for d in (root / "trusted" / "pkg", root / "trusted" / "dep",
              root / "theory", root / chk.INCUBATOR_DIR):
        d.mkdir(parents=True)
    _w(root / chk.INCUBATOR_DIR / "README.md", "hi\n")
    _w(root / "Cargo.toml",
       f'[workspace]\nmembers = ["trusted/pkg", "trusted/dep"]\n'
       f'exclude = ["{chk.INCUBATOR_DIR}"]\n')
    _w(root / "trusted" / "dep" / "Cargo.toml",
       '[package]\nname = "dep"\nversion = "0.1.0"\n')
    _w(root / "trusted" / "pkg" / "Cargo.toml",
       '[package]\nname = "pkg"\nversion = "0.1.0"\n'
       f'[dependencies]\ndep = {{ path = "{dep_path}" }}\n')
    sample = root / "trusted" / "pkg" / "lib.rs"
    _w(sample, "pub fn ok() {}\n")
    sha = hashlib.sha256(sample.read_bytes()).hexdigest()
    _w(root / "trusted" / "root-manifest.sha256",
       f"# Header\n{sha} *trusted/pkg/lib.rs\n")


def _prebuilt_manifest(sha: str, *, extra: dict | None = None) -> dict:
    entry = {
        "kind": "inspector", "module": "TrustedBoundary",
        "lean_sha256": H0, "sysroot_manifest_sha256": H0, "source_sha256": H0,
        "is_module": False, "flags": ["-j1"],
        "imports": [{"module": "Init", "is_exported": True,
                     "import_all": False, "is_meta": False,
                     "part_sha256s": [H0], "transitive_sha256": H0}],
        "parts": [{"suffix": "olean",
                   "path": "inspector/TrustedBoundary.olean", "sha256": sha}],
    }
    if extra:
        entry.update(extra)
    return {"schema_version": 2, "entries": [entry]}


def _make_prebuilt_bundle(pb: Path, payload: bytes = b"olean\x02ok") -> Path:
    part_file = pb / "inspector" / "TrustedBoundary.olean"
    part_file.parent.mkdir(parents=True, exist_ok=True)
    part_file.write_bytes(payload)
    sha = hashlib.sha256(payload).hexdigest()
    _w(pb / "manifest.json", json.dumps(_prebuilt_manifest(sha)))
    return part_file


class DownstreamProjectionTest(unittest.TestCase):
    def _has(self, findings: list[str], needle: str) -> None:
        self.assertTrue(any(needle in f for f in findings), findings)

    def test_minimal_repo_projects_cleanly_and_dedups_findings(self) -> None:
        with tempfile.TemporaryDirectory() as td_s:
            root = Path(td_s)
            _make_minimal_repo(root)
            self.assertTrue(chk.run_check(root)["ok"])
            _w(root / "trusted" / "pkg" / "lib.rs", "pub fn bad() {}\n")
            bad = chk.run_check(root)
            self.assertFalse(bad["ok"])
            self.assertEqual(
                sum("SHA-256 mismatch" in f for f in bad["findings"]), 1
            )

    def test_manifest_tamper_syntax_containment_and_symlinks(self) -> None:
        with tempfile.TemporaryDirectory() as td_s:
            root = Path(td_s)
            _make_minimal_repo(root)
            out = Path(td_s) / "outside.txt"
            _w(out, "secret\n")
            sha = hashlib.sha256(out.read_bytes()).hexdigest()
            rm = root / "trusted" / "root-manifest.sha256"

            _w(rm, f" # ind\n{sha}  ../out.txt\n")
            f1 = chk.check_root_manifest(root)
            for s in ("malformed", "unsafe or duplicate", "zero checksum"):
                self._has(f1, s)

            _w(rm, "# comment only\n")
            self._has(chk.check_root_manifest(root), "zero checksum entries")

            sub = root / "crates" / "realdir"
            _w(sub / "f.rs", "x\n")
            os.symlink(sub, root / "crates" / "symdir")
            f_sha = hashlib.sha256(b"x\n").hexdigest()
            _w(rm, f"{f_sha}  crates/symdir/f.rs\n")
            self._has(chk.check_root_manifest(root), "traverses symlink")

            _w(rm, f"{f_sha.upper()}  crates/realdir/f.rs\n")
            self._has(chk.check_root_manifest(root), "malformed")
            rm.write_bytes(
                f"# note\r{f_sha}  crates/realdir/f.rs\n"
                f"{f_sha}  crates/realdir/f.rs\n".encode("utf-8")
            )
            self._has(chk.check_root_manifest(root), "malformed")
            for bad_rel in ("crates//realdir/f.rs", "./crates/realdir/f.rs"):
                _w(rm, f"{f_sha}  {bad_rel}\n")
                self._has(chk.check_root_manifest(root), "unsafe or duplicate")
            rm.unlink()
            self.assertEqual(len(chk.run_check(root)["findings"]), 1)

    def test_workspace_exclude_globs_transitive_and_patch_escapes(self) -> None:
        with tempfile.TemporaryDirectory() as td_s:
            root = Path(td_s)
            _make_minimal_repo(root)
            c_toml = root / "Cargo.toml"

            _w(c_toml, '[workspace]\nmembers = ["trusted/*"]\nexclude = []\n')
            self._has(chk.check_workspace_projection(root), "exclude")
            _w(c_toml,
               f'[workspace]\nmembers = []\n'
               f'exclude = ["{chk.INCUBATOR_DIR}"]\n')
            self._has(chk.check_workspace_projection(root), "empty")
            _w(c_toml,
               f'[workspace]\nmembers = ["trusted/*"]\n'
               f'exclude = ["{chk.INCUBATOR_DIR}", "trusted/*"]\n')
            _w(
                root / "trusted" / "pkg" / "Cargo.toml",
                '[package]\nname = "pkg"\nversion = "0.1.0"\n'
                '[dependencies]\nbad = { path = "../missing/../../../esc" }\n',
            )
            self._has(chk.check_workspace_projection(root), "escapes root")

            _w(
                root / "crates" / "bridge" / "Cargo.toml",
                '[package]\nname = "bridge"\nversion = "0.1.0"\n'
                '[patch.crates-io]\nbar = { path = "../../../esc_patch" }\n'
                '[replace]\n"baz:0.1.0" = { path = "../../../esc_replace" }\n',
            )
            _w(root / "crates" / "bad_sym" / "Cargo.toml", "[package]\n")
            os.symlink(root, root / "crates" / "sym_ex")
            _w(
                c_toml,
                f'[workspace]\nmembers = ["trusted/*", "empty_glob/*", '
                f'"crates/*"]\nexclude = ["{chk.INCUBATOR_DIR}", '
                '"crates/sym_ex", "crates/bad_sym"]\n'
                '[workspace.dependencies]\n'
                'ws_bad = { path = "../ws_outside" }\n',
            )
            _w(
                root / "trusted" / "pkg" / "Cargo.toml",
                '[package]\nname = "pkg"\nversion = "0.1.0"\n'
                'build = "../../../esc_build.rs"\n'
                '[lib]\npath = "../../../esc_lib.rs"\n'
                '[[bin]]\nname = "b"\npath = "../../../esc_bin.rs"\n'
                '[dependencies]\nbridge = { path = "../../crates/bridge" }\n'
                f'abs_in = {{ path = "{root / "trusted" / "dep"}" }}\n'
                'sym_parent = { path = "../../crates/sym_ex/../real_d" }\n'
                '[target."cfg(unix)".dependencies]\n'
                f'inc_dep = {{ path = "../../{chk.INCUBATOR_DIR}/inc" }}\n',
            )
            _w(root / "crates" / "real_d" / "Cargo.toml", "[package]\n")
            f_all = chk.check_workspace_projection(root)
            for needle in ("workspace.dependencies.ws_bad escapes root",
                           "enters incubator", "esc_patch", "esc_replace",
                           "empty_glob/*", "esc_build.rs", "esc_lib.rs",
                           "esc_bin.rs", "clean relative POSIX path",
                           "traverses symlink: crates/sym_ex"):
                self._has(f_all, needle)
            self.assertFalse(any("crates/sym_ex" in f and "bad_sym" in f for f in f_all), f_all)

    def test_split_prebuilt_layout_schema_header_and_overlap(self) -> None:
        with tempfile.TemporaryDirectory() as td_s:
            td = Path(td_s)
            pb, repo = td / "prebuilt", td / "repo"
            repo.mkdir()
            part_file = _make_prebuilt_bundle(pb)
            self.assertEqual(
                chk.check_split_prebuilt_layout(pb, repo_root=repo), []
            )
            self._has(
                chk.check_split_prebuilt_layout(pb, repo_root=td), "overlaps"
            )

            part_file.write_bytes(b"corrupted")
            self._has(chk.check_split_prebuilt_layout(pb), "SHA-256 mismatch")
            _make_prebuilt_bundle(pb, b"bad_hdr")
            self._has(chk.check_split_prebuilt_layout(pb), "v2 header")
            _make_prebuilt_bundle(pb)
            srv = pb / "inspector" / "TrustedBoundary.olean.server"
            srv.write_bytes(b"bad_srv")
            srv_sha = hashlib.sha256(b"bad_srv").hexdigest()
            m_srv = _prebuilt_manifest(hashlib.sha256(b"olean\x02ok").hexdigest())
            m_srv["entries"][0]["parts"].append({
                "suffix": "olean.server",
                "path": "inspector/TrustedBoundary.olean.server",
                "sha256": srv_sha,
            })
            _w(pb / "manifest.json", json.dumps(m_srv))
            self._has(chk.check_split_prebuilt_layout(pb), "v2 header")
            m_dup = _prebuilt_manifest(hashlib.sha256(b"olean\x02ok").hexdigest())
            m_dup["entries"][0]["parts"].append(m_dup["entries"][0]["parts"][0])
            _w(pb / "manifest.json", json.dumps(m_dup))
            self._has(chk.check_split_prebuilt_layout(pb), "duplicate suffix")
            _make_prebuilt_bundle(pb)

            sha = hashlib.sha256(b"olean\x02ok").hexdigest()
            _w(pb / "manifest.json",
               json.dumps(_prebuilt_manifest(sha, extra={"x": 1})))
            self._has(chk.check_split_prebuilt_layout(pb), "invalid keys")
            _w(pb / "manifest.json",
               json.dumps({"schema_version": 2, "entries": {"k": {}}}))
            self._has(chk.check_split_prebuilt_layout(pb), "non-empty list")
            sym_dir = td / "sym_pb"
            os.symlink(pb, sym_dir)
            self._has(chk.check_split_prebuilt_layout(sym_dir), "non-symlink")
            pb2 = td / "pb_sym"
            pb2.mkdir()
            os.symlink(pb / "manifest.json", pb2 / "manifest.json")
            self._has(chk.check_split_prebuilt_layout(pb2), "symlink forbidden")
            _w(pb / "manifest.json",
               '{"schema_version": 2, "schema_version": 2, "entries": []}')
            self._has(chk.check_split_prebuilt_layout(pb), "duplicate key")

            m_dup_ent = _prebuilt_manifest(sha)
            m_dup_ent["entries"].append(_prebuilt_manifest(sha)["entries"][0])
            _w(pb / "manifest.json", json.dumps(m_dup_ent))
            self._has(chk.check_split_prebuilt_layout(pb), "duplicate entry")

            m_upper = _prebuilt_manifest(sha.upper())
            _w(pb / "manifest.json", json.dumps(m_upper))
            self._has(chk.check_split_prebuilt_layout(pb), "invalid suffix or sha256")

            for bad_pb_path in (
                "inspector//TrustedBoundary.olean",
                "./inspector/TrustedBoundary.olean",
            ):
                m_bad_p = _prebuilt_manifest(sha)
                m_bad_p["entries"][0]["parts"][0]["path"] = bad_pb_path
                _w(pb / "manifest.json", json.dumps(m_bad_p))
                self._has(chk.check_split_prebuilt_layout(pb), "unsafe path")

    def test_projection_strips_untracked_incubator_and_overrides(self) -> None:
        with tempfile.TemporaryDirectory() as td_s:
            td = Path(td_s)
            src, dst = td / "src", td / "dst"
            _make_minimal_repo(src)
            _w(src / ".cargo" / "config.toml", "")
            _w(src / "rust-toolchain.toml", "")
            chk.project_without_incubator(src, dst)
            for gone in (chk.INCUBATOR_DIR, ".cargo", "rust-toolchain.toml"):
                self.assertFalse((dst / gone).exists())

            gsrc, gdst = td / "gsrc", td / "gdst"
            _make_minimal_repo(gsrc)
            subprocess.run(["git", "-C", str(gsrc), "init", "-q"], check=True)
            subprocess.run(
                ["git", "-C", str(gsrc), "add", "Cargo.toml"], check=True
            )
            _w(gsrc / "untracked.txt", "scratch\n")
            chk.project_without_incubator(gsrc, gdst)
            self.assertTrue((gdst / "Cargo.toml").exists())
            self.assertFalse((gdst / "untracked.txt").exists())

            proj, ch = td / "p", td / "cargo_home"
            proj.mkdir()
            ch.mkdir()
            self.assertEqual(chk._check_ambient_cargo_overrides(proj, ch), [])
            _w(ch / "config.toml", "")
            self._has(
                chk._check_ambient_cargo_overrides(proj, ch), "CARGO_HOME"
            )
            (ch / "config.toml").unlink()
            _w(td / "rust-toolchain.toml", "")
            self._has(chk._check_ambient_cargo_overrides(proj, ch),
                      "rust-toolchain.toml")
            (td / "rust-toolchain.toml").unlink()
            _w(td / ".cargo" / "config.toml", "")
            self._has(chk._check_ambient_cargo_overrides(proj, ch),
                      "Cargo config override")

    def test_live_repository_passes_projection_checks(self) -> None:
        self.assertTrue(chk.run_check(CI_DIR.parent)["ok"])


if __name__ == "__main__":
    unittest.main()
