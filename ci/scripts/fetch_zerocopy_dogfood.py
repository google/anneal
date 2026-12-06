#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Fetch and SHA-256-verify the pinned google/zerocopy dogfood snapshot.

Extracts only `zerocopy/Cargo.toml`, `zerocopy/src/`, and `zerocopy/proofs/`
so CI images and performance runs do not carry `zerocopy/vendor/`,
`zerocopy-derive/`, `benches/`, or unrelated crate test trees.
"""

import hashlib
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import urllib.request


_KEEP_EXACT = frozenset(
    {"zerocopy", "zerocopy/Cargo.toml", "zerocopy/src", "zerocopy/proofs"}
)
_KEEP_PREFIXES = ("zerocopy/src/", "zerocopy/proofs/")


def _validate_clean_rel_path(rel: str, *, is_dir: bool) -> str:
    """Validate and normalize a tarball-relative POSIX path fail-closed.

    Rejects leading slashes, backslashes, NUL bytes, empty internal segments,
    and `.`/`..` traversal segments so allowlist prefix matching cannot be
    bypassed by paths such as `zerocopy/src/../vendor/x.rs`.
    """
    if "\x00" in rel or "\\" in rel or rel.startswith("/"):
        raise RuntimeError(f"invalid path in zerocopy dogfood tarball: {rel!r}")
    norm = rel[:-1] if (is_dir and rel.endswith("/")) else rel
    if not norm:
        return ""
    parts = norm.split("/")
    for seg in parts:
        if seg in ("", ".", ".."):
            raise RuntimeError(
                f"invalid path segment in zerocopy dogfood tarball: {rel!r}"
            )
    return norm


def _should_extract(norm_rel: str) -> bool:
    return norm_rel in _KEEP_EXACT or norm_rel.startswith(_KEEP_PREFIXES)


def extract_verified_zerocopy_tarball(tgz: Path, rev: str, dst: Path) -> None:
    dst.mkdir(parents=True, exist_ok=True)
    with tarfile.open(tgz, "r:gz") as tf:
        prefix = f"zerocopy-{rev}/"
        for member in tf.getmembers():
            if not member.name.startswith(prefix):
                continue
            raw_rel = member.name[len(prefix):]
            norm_rel = _validate_clean_rel_path(raw_rel, is_dir=member.isdir())
            if not norm_rel or not _should_extract(norm_rel):
                continue
            if member.issym() or member.islnk():
                raise RuntimeError(
                    f"disallowed link in zerocopy dogfood tarball: {norm_rel}"
                )
            if not (member.isreg() or member.isdir()):
                raise RuntimeError(
                    f"disallowed non-regular member in zerocopy dogfood tarball: {norm_rel}"
                )
            member.name = norm_rel
            tf.extract(member, dst, filter="data")
    required_files = (
        dst / "zerocopy" / "Cargo.toml",
        dst / "zerocopy" / "src" / "lib.rs",
    )
    for req in required_files:
        if not req.is_file() or req.is_symlink():
            raise RuntimeError(f"missing required zerocopy dogfood file: {req}")
    proofs_dir = dst / "zerocopy" / "proofs"
    if not proofs_dir.is_dir() or proofs_dir.is_symlink():
        raise RuntimeError(f"missing required zerocopy proofs dir: {proofs_dir}")


def main() -> int:
    if len(sys.argv) != 3:
        sys.stderr.write(f"usage: {sys.argv[0]} <pin.json> <dest_dir>\n")
        return 2
    pin_path = Path(sys.argv[1])
    dst = Path(sys.argv[2])
    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    rev = pin["revision"]
    want = pin["archive_sha256"]
    url = f"https://github.com/{pin['repository']}/archive/{rev}.tar.gz"
    req = urllib.request.Request(url, headers={"User-Agent": "anneal-ci/1.0"})
    data = urllib.request.urlopen(req, timeout=180).read()
    got = hashlib.sha256(data).hexdigest()
    if got != want:
        sys.stderr.write(
            f"zerocopy dogfood tarball sha256 mismatch: {got} != {want}\n"
        )
        return 1
    with tempfile.TemporaryDirectory(prefix="anneal-zerocopy-dogfood-") as tmp:
        tgz = Path(tmp) / "zerocopy-dogfood.tar.gz"
        tgz.write_bytes(data)
        extract_verified_zerocopy_tarball(tgz, rev, dst)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
