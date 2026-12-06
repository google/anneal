#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Fail-closed content-addressed cache for `ws-test` Rust build artifacts.

Manages two strictly non-audit CI cache slots:

1. `rustc-capture` (`anneal-rustc-capture` release binary)
2. `ws-nextest-archive` (`cargo nextest archive --workspace` `.tar.zst` archive)

Every cache lookup re-derives a cryptographic SHA-256 input digest across all
relevant workspace manifests, `Cargo.lock`, Rust sources, build scripts,
bundled Lean/theory inputs, compiler/driver binaries, `RUSTFLAGS`, Cargo
profile/config flags, and host architecture. Cached manifests and payloads are
read strictly via `O_NOFOLLOW` (`S_ISREG`), verified against exact byte size
and SHA-256 digests, and (for nextest archives) streamed through a single-pass
tar-member inspection rejecting symlinks, hardlinks, path traversal, special
files, and missing nextest metadata. Any mismatch or corruption fails closed
to a clean local rebuild.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import struct
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from typing import Sequence

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

from anneal_ci_lib import (  # noqa: E402
    atomic_write_text,
    default_anneal_root,
    is_exact_int,
    reject_duplicate_json_keys,
    sha256_raw_file,
)

SCHEMA_VERSION = 1
SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}\Z")

KIND_RUSTC_CAPTURE = "rustc-capture"
KIND_WS_ARCHIVE = "ws-nextest-archive"

ARTIFACT_SPECS: dict[str, dict[str, object]] = {
    KIND_RUSTC_CAPTURE: {
        "artifact_name": "anneal-rustc-capture",
        "marker_name": ".anneal-rustc-capture-cache",
        "marker_content": b"anneal-rustc-capture-cache-v1\n",
        "output_mode": 0o755,
        "max_bytes": 512 * 1024 * 1024,
    },
    KIND_WS_ARCHIVE: {
        "artifact_name": "ws-nextest-archive.tar.zst",
        "marker_name": ".anneal-ws-nextest-archive-cache",
        "marker_content": b"anneal-ws-nextest-archive-cache-v1\n",
        "output_mode": 0o644,
        "max_bytes": 2 * 1024 * 1024 * 1024,
    },
}

_MANIFEST_KEYS = frozenset(
    {
        "schema_version",
        "kind",
        "input_digest",
        "artifact_name",
        "artifact_sha256",
        "artifact_size",
    }
)
_MAX_MANIFEST_BYTES = 1024 * 1024
_MAX_ARCHIVE_MEMBERS = 10_000
_MAX_ARCHIVE_UNCOMPRESSED_BYTES = 16 * 1024 * 1024 * 1024
_REQUIRED_ARCHIVE_ENTRIES = frozenset(
    {
        "target/nextest/binaries-metadata.json",
        "target/nextest/cargo-metadata.json",
    }
)
_ALLOWED_TAR_TYPES = frozenset(
    {
        tarfile.REGTYPE,
        tarfile.AREGTYPE,
        tarfile.GNUTYPE_SPARSE,
        tarfile.DIRTYPE,
    }
)
_O_NOFOLLOW = getattr(os, "O_NOFOLLOW", 0)
_O_DIRECTORY = getattr(os, "O_DIRECTORY", 0)
_O_NONBLOCK = getattr(os, "O_NONBLOCK", 0)


def _feed_len_bytes(h: hashlib._Hash, raw: bytes) -> None:
    h.update(struct.pack("<Q", len(raw)))
    h.update(raw)


def _feed_len_str(h: hashlib._Hash, value: str) -> None:
    _feed_len_bytes(h, value.encode("utf-8"))


def _paths_overlap(a: Path, b: Path) -> bool:
    return a == b or a in b.parents or b in a.parents


def reject_cache_dir_checkout_overlap(cache_dir: Path, anneal_root: Path) -> None:
    """Reject a cache directory that is a symlink, `/`, or overlaps `anneal_root`."""
    if cache_dir.is_symlink():
        raise ValueError(f"--cache-dir must not be a symlink: {cache_dir}")
    cache_abs = Path(os.path.abspath(cache_dir))
    root_abs = Path(os.path.abspath(anneal_root))
    if cache_abs == Path("/"):
        raise ValueError("--cache-dir must not be /")
    if _paths_overlap(cache_abs, root_abs):
        raise ValueError(
            f"--cache-dir must not overlap anneal root: {cache_dir} vs {anneal_root}"
        )
    cache_res = cache_dir.resolve()
    root_res = anneal_root.resolve()
    if cache_res == Path("/") or _paths_overlap(cache_res, root_res):
        raise ValueError(
            f"--cache-dir must not overlap anneal root: {cache_dir} vs {anneal_root}"
        )


def _is_safe_rel_path(rel: str) -> bool:
    if not rel or rel.startswith("/") or "\\" in rel or "\x00" in rel:
        return False
    parts = rel.split("/")
    return all(p not in ("", ".", "..") for p in parts)


class CacheDestinationError(ValueError):
    """Raised when the cache destination directory is obstructed or unwritable."""


def _is_safe_archive_member_path(name: str, *, is_dir: bool) -> bool:
    if not name or "\\" in name or "\x00" in name:
        return False
    if name.startswith("/"):
        return False
    if is_dir:
        trimmed = name.rstrip("/")
    else:
        if name.endswith("/"):
            return False
        trimmed = name
    if not trimmed:
        return False
    parts = trimmed.split("/")
    return all(p not in ("", ".", "..") for p in parts)


def _open_nofollow_dir_fd(root: Path, *, create: bool) -> int | None:
    if root.is_symlink():
        return None
    if create:
        try:
            root.mkdir(parents=True, exist_ok=True)
        except OSError:
            return None
    try:
        return os.open(str(root), os.O_RDONLY | _O_DIRECTORY | _O_NOFOLLOW)
    except OSError:
        return None


def _open_nofollow_file_in_dir(root: Path, filename: str) -> int | None:
    if "/" in filename or not _is_safe_rel_path(filename):
        return None
    dir_fd = _open_nofollow_dir_fd(root, create=False)
    if dir_fd is None:
        return None
    try:
        fd = os.open(
            filename, os.O_RDONLY | _O_NOFOLLOW | _O_NONBLOCK, dir_fd=dir_fd
        )
    except OSError:
        return None
    finally:
        os.close(dir_fd)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            os.close(fd)
            return None
        return fd
    except BaseException:
        os.close(fd)
        raise


def _read_nofollow_file_in_dir(
    root: Path, filename: str, *, max_bytes: int
) -> bytes | None:
    fd = _open_nofollow_file_in_dir(root, filename)
    if fd is None:
        return None
    try:
        with os.fdopen(fd, "rb") as fh:
            data = fh.read(max_bytes + 1)
    except OSError:
        return None
    if len(data) > max_bytes:
        return None
    return data


def _has_valid_marker(cache_dir: Path, kind: str) -> bool:
    spec = ARTIFACT_SPECS[kind]
    raw = _read_nofollow_file_in_dir(
        cache_dir, str(spec["marker_name"]), max_bytes=128
    )
    return raw == spec["marker_content"]


def _ensure_cache_marker(cache_dir: Path, kind: str) -> None:
    """Verify or initialize a cache marker via `O_NOFOLLOW` on empty/marked dirs."""
    spec = ARTIFACT_SPECS[kind]
    marker_name = str(spec["marker_name"])
    marker_bytes = bytes(spec["marker_content"])
    if _has_valid_marker(cache_dir, kind):
        return
    if cache_dir.is_symlink():
        raise ValueError(f"cache dir must not be a symlink: {cache_dir}")
    try:
        cache_dir.mkdir(parents=True, exist_ok=True)
        existing = list(cache_dir.iterdir())
    except OSError as exc:
        raise CacheDestinationError(
            f"unable to inspect cache dir {cache_dir}: {exc}"
        ) from exc
    if existing:
        raise CacheDestinationError(
            f"refusing to populate non-empty unmarked cache dir: {cache_dir}"
        )
    dir_fd = _open_nofollow_dir_fd(cache_dir, create=False)
    if dir_fd is None:
        raise CacheDestinationError(
            f"failed to open cache dir via O_NOFOLLOW: {cache_dir}"
        )
    try:
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | _O_NOFOLLOW
        try:
            fd = os.open(marker_name, flags, 0o644, dir_fd=dir_fd)
        except OSError as exc:
            raise CacheDestinationError(
                f"failed to create cache marker in {cache_dir}: {exc}"
            ) from exc
        try:
            with os.fdopen(fd, "wb") as fh:
                fh.write(marker_bytes)
                fh.flush()
                os.fsync(fh.fileno())
        except OSError as exc:
            try:
                os.unlink(marker_name, dir_fd=dir_fd)
            except OSError:
                pass
            raise CacheDestinationError(
                f"failed to write cache marker in {cache_dir}: {exc}"
            ) from exc
        except BaseException:
            try:
                os.unlink(marker_name, dir_fd=dir_fd)
            except OSError:
                pass
            raise
    finally:
        os.close(dir_fd)


def _hash_regular_file(h: hashlib._Hash, label: str, path: Path) -> None:
    digest = sha256_raw_file(
        path,
        reject_symlink=True,
        missing_label=label,
        exc_type=RuntimeError,
    )
    _feed_len_str(h, label)
    h.update(digest)


def _hash_tree(
    h: hashlib._Hash,
    anneal_root: Path,
    rel_dir: str,
    *,
    exclude_dir_names: frozenset[str] = frozenset({"__pycache__"}),
    exclude_root_dir_names: frozenset[str] = frozenset({"target"}),
) -> None:
    root_dir = anneal_root / rel_dir
    if root_dir.is_symlink() or not root_dir.is_dir():
        raise RuntimeError(f"expected non-symlink directory: {root_dir}")
    files: list[tuple[str, Path]] = []
    for dirpath, dirnames, filenames in os.walk(root_dir, followlinks=False):
        dp = Path(dirpath)
        kept_dirs: list[str] = []
        for dname in sorted(dirnames):
            if dname in exclude_dir_names or (
                dp == root_dir and dname in exclude_root_dir_names
            ):
                continue
            child = dp / dname
            if child.is_symlink():
                raise RuntimeError(f"symlink forbidden in hashed tree: {child}")
            kept_dirs.append(dname)
        dirnames[:] = kept_dirs
        for fname in sorted(filenames):
            child = dp / fname
            if child.is_symlink():
                raise RuntimeError(f"symlink forbidden in hashed tree: {child}")
            if not child.is_file():
                raise RuntimeError(f"non-regular file in hashed tree: {child}")
            rel_posix = child.relative_to(anneal_root).as_posix()
            files.append((rel_posix, child))
    files.sort(key=lambda item: item[0].encode("utf-8"))
    _feed_len_str(h, f"tree:{rel_dir}")
    h.update(struct.pack("<Q", len(files)))
    for rel_posix, fpath in files:
        _hash_regular_file(h, rel_posix, fpath)


def _hash_resolved_binary(h: hashlib._Hash, label: str, path: Path) -> None:
    resolved = path.resolve(strict=True)
    if not resolved.is_file():
        raise RuntimeError(f"expected regular file for {label}: {path}")
    digest = sha256_raw_file(
        resolved,
        reject_symlink=True,
        missing_label=label,
        exc_type=RuntimeError,
    )
    _feed_len_str(h, label)
    h.update(digest)


def _hash_rust_toolchain(
    h: hashlib._Hash,
    rust_tc: Path,
    rustc_exec: Path,
    *,
    nextest_bin: Path | None = None,
) -> None:
    tc_root = rust_tc.resolve(strict=True)
    if not tc_root.is_dir():
        raise RuntimeError(f"expected rust toolchain directory: {rust_tc}")
    _hash_resolved_binary(h, "tool:rustc_exec", rustc_exec)
    _hash_resolved_binary(h, "tool:rustc", tc_root / "bin" / "rustc")
    _hash_resolved_binary(h, "tool:cargo", tc_root / "bin" / "cargo")
    lib_dir = tc_root / "lib"
    if lib_dir.is_dir():
        driver_libs = sorted(
            p
            for p in lib_dir.iterdir()
            if p.name.startswith(("librustc_driver-", "libLLVM"))
            and (p.is_file() or p.is_symlink())
        )
        h.update(struct.pack("<Q", len(driver_libs)))
        for lib_path in driver_libs:
            _hash_resolved_binary(h, f"tool:lib:{lib_path.name}", lib_path)
    else:
        h.update(struct.pack("<Q", 0))
    if nextest_bin is not None:
        _hash_resolved_binary(h, "tool:cargo-nextest", nextest_bin)


def _discover_local_path_deps(
    anneal_root: Path, manifest_rel: str
) -> list[str]:
    """Return sorted repo-relative dirs of transitive local Cargo path deps."""
    root_res = anneal_root.resolve()
    visited: set[str] = set()
    queue: list[str] = [manifest_rel]
    extra_dirs: set[str] = set()
    while queue:
        cur_rel = queue.pop()
        if cur_rel in visited:
            continue
        visited.add(cur_rel)
        manifest_path = anneal_root / cur_rel
        if manifest_path.is_symlink() or not manifest_path.is_file():
            raise RuntimeError(f"missing Cargo manifest: {manifest_path}")
        data = tomllib.loads(manifest_path.read_text(encoding="utf-8"))
        dep_tables: list[dict] = []
        for sec in ("dependencies", "build-dependencies", "build_dependencies"):
            tbl = data.get(sec)
            if isinstance(tbl, dict):
                dep_tables.append(tbl)
        targets = data.get("target")
        if isinstance(targets, dict):
            for tcfg in targets.values():
                if isinstance(tcfg, dict):
                    for sec in ("dependencies", "build-dependencies", "build_dependencies"):
                        tbl = tcfg.get(sec)
                        if isinstance(tbl, dict):
                            dep_tables.append(tbl)
        for tbl in dep_tables:
            for spec in tbl.values():
                if not isinstance(spec, dict) or "path" not in spec:
                    continue
                dep_dir = (manifest_path.parent / str(spec["path"])).resolve()
                dep_rel = dep_dir.relative_to(root_res).as_posix()
                if dep_rel not in extra_dirs:
                    extra_dirs.add(dep_rel)
                    queue.append(f"{dep_rel}/Cargo.toml")
    return sorted(extra_dirs)


def compute_rustc_capture_input_digest(
    anneal_root: Path,
    *,
    rust_tc: Path,
    rustc_exec: Path,
    profile: str,
    rustflags: str,
    cargo_args: Sequence[str],
    host_arch: str | None = None,
) -> str:
    """Compute fail-closed SHA-256 input digest for `anneal-rustc-capture`."""
    h = hashlib.sha256()
    h.update(b"anneal-rustc-capture-cache-v1\0")
    _hash_regular_file(h, "Cargo.toml", anneal_root / "Cargo.toml")
    _hash_regular_file(h, "Cargo.lock", anneal_root / "Cargo.lock")
    _hash_tree(h, anneal_root, "trusted/rustc-capture")
    for dep_dir in _discover_local_path_deps(
        anneal_root, "trusted/rustc-capture/Cargo.toml"
    ):
        if dep_dir != "trusted/rustc-capture":
            _hash_tree(h, anneal_root, dep_dir)
    _hash_rust_toolchain(h, rust_tc, rustc_exec)
    _feed_len_str(h, f"profile:{profile}")
    _feed_len_str(h, f"rustflags:{rustflags}")
    _feed_len_str(h, f"host_arch:{host_arch or platform.machine()}")
    h.update(struct.pack("<Q", len(cargo_args)))
    for arg in cargo_args:
        _feed_len_str(h, arg)
    return h.hexdigest()


def _hash_bundled_theory_inputs(h: hashlib._Hash, anneal_root: Path) -> None:
    manifest_path = anneal_root / "theory/bundle-manifest.json"
    _hash_regular_file(h, "theory/bundle-manifest.json", manifest_path)
    manifest = json.loads(
        manifest_path.read_text(encoding="utf-8"),
        object_pairs_hook=reject_duplicate_json_keys,
    )
    if not isinstance(manifest, dict) or not is_exact_int(
        manifest.get("schema_version"), 1
    ):
        raise RuntimeError(f"invalid theory/bundle-manifest.json: {manifest_path}")
    raw_mods = manifest.get("modules")
    if not isinstance(raw_mods, list) or not raw_mods:
        raise RuntimeError(f"empty modules in {manifest_path}")
    entries: list[tuple[str, str]] = []
    for entry in raw_mods:
        if not isinstance(entry, dict):
            raise RuntimeError(f"malformed theory manifest entry: {entry!r}")
        rel = entry.get("path")
        want_sha = entry.get("sha256")
        if (
            not isinstance(rel, str)
            or not _is_safe_rel_path(rel)
            or not rel.startswith("theory/")
            or not isinstance(want_sha, str)
            or not SHA256_HEX_RE.match(want_sha.lower())
        ):
            raise RuntimeError(f"invalid theory manifest entry: {entry!r}")
        entries.append((rel, want_sha.lower()))
    entries.sort(key=lambda item: item[0].encode("utf-8"))
    h.update(struct.pack("<Q", len(entries)))
    for rel, want_sha in entries:
        mod_path = anneal_root / rel
        digest = sha256_raw_file(
            mod_path,
            reject_symlink=True,
            missing_label=rel,
            exc_type=RuntimeError,
        )
        if digest.hex() != want_sha:
            raise RuntimeError(
                f"theory/bundle-manifest.json SHA-256 mismatch for {rel}: "
                f"expected {want_sha}, got {digest.hex()}"
            )
        _feed_len_str(h, rel)
        h.update(digest)


def compute_ws_archive_input_digest(
    anneal_root: Path,
    *,
    rust_tc: Path,
    rustc_exec: Path,
    cargo_bin: Path,
    nextest_bin: Path,
    target_dir: Path,
    profile: str,
    rustflags: str,
    cargo_args: Sequence[str],
    features: Sequence[str] = (),
    host_arch: str | None = None,
) -> str:
    """Compute fail-closed SHA-256 input digest for the `ws-test` nextest archive."""
    h = hashlib.sha256()
    h.update(b"anneal-ws-nextest-archive-v1\0")
    root_cargo = anneal_root / "Cargo.toml"
    _hash_regular_file(h, "Cargo.toml", root_cargo)
    _hash_regular_file(h, "Cargo.lock", anneal_root / "Cargo.lock")

    nextest_cfg = anneal_root / ".config/nextest.toml"
    if nextest_cfg.exists() or nextest_cfg.is_symlink():
        _hash_regular_file(h, ".config/nextest.toml", nextest_cfg)

    ws_data = tomllib.loads(root_cargo.read_text(encoding="utf-8"))
    members = ws_data.get("workspace", {}).get("members")
    if not isinstance(members, list) or not members:
        raise RuntimeError(f"missing [workspace].members in {root_cargo}")
    sorted_members = sorted(str(m) for m in members)
    for rel_member in sorted_members:
        if not _is_safe_rel_path(rel_member):
            raise RuntimeError(f"unsafe workspace member path: {rel_member!r}")
        _hash_tree(h, anneal_root, rel_member)

    # Hash all external files read by `trusted/cargo-anneal/build.rs` and
    # compiled into workspace binaries/tests.
    _hash_tree(h, anneal_root, "trusted/lean")
    for opt_dir in ("trusted/locks", "tests/corpora"):
        p = anneal_root / opt_dir
        if p.exists() or p.is_symlink():
            _hash_tree(h, anneal_root, opt_dir)
    for opt_file in (
        "trusted/root-manifest.sha256",
        "trusted/toolchain-epoch-lock.json",
        "vendor/lean-miri/UPSTREAM_PIN.json",
        "vendor/minirust/UPSTREAM_PIN.json",
    ):
        p = anneal_root / opt_file
        if p.exists() or p.is_symlink():
            _hash_regular_file(h, opt_file, p)
    _hash_bundled_theory_inputs(h, anneal_root)

    _hash_rust_toolchain(h, rust_tc, rustc_exec, nextest_bin=nextest_bin)
    _hash_resolved_binary(h, "tool:cargo_bin", cargo_bin)
    # Integration test binaries bake compile-time `env!("CARGO_MANIFEST_DIR")`,
    # `env!("CARGO_BIN_EXE_*")`, and `env!("CARGO")` paths.
    _feed_len_str(h, f"anneal_root_path:{anneal_root.resolve(strict=True)}")
    _feed_len_str(h, f"target_dir_path:{target_dir.resolve(strict=False)}")
    _feed_len_str(h, f"cargo_bin_path:{cargo_bin.resolve(strict=True)}")
    _feed_len_str(
        h, f"cargo_bin_raw_path:{os.path.normpath(os.path.abspath(str(cargo_bin)))}"
    )
    _feed_len_str(h, f"rust_tc_path:{rust_tc.resolve(strict=True)}")
    _feed_len_str(h, f"profile:{profile}")
    _feed_len_str(h, f"rustflags:{rustflags}")
    _feed_len_str(h, f"host_arch:{host_arch or platform.machine()}")
    h.update(struct.pack("<Q", len(features)))
    for feat in features:
        _feed_len_str(h, feat)
    h.update(struct.pack("<Q", len(cargo_args)))
    for arg in cargo_args:
        _feed_len_str(h, arg)
    return h.hexdigest()


class _StrictTarInfo(tarfile.TarInfo):
    """Fail-closed `TarInfo` refusing corrupt or truncated headers at any offset.

    Python's `tarfile.TarFile.next()` swallows `InvalidHeaderError`,
    `TruncatedHeaderError`, and `EmptyHeaderError` whenever `self.offset > 0`,
    and `TarInfo._proc_sparse` can raise `IndexError` on truncated extended
    GNU sparse headers. Translating all header/truncation errors into
    `tarfile.ReadError` while keeping `EOFHeaderError` (an exact 512-byte
    all-zero EOF block) intact forces fail-closed rejection across the entire
    stream.
    """

    @classmethod
    def fromtarfile(cls, tarfile_obj: tarfile.TarFile) -> "_StrictTarInfo":
        try:
            return super().fromtarfile(tarfile_obj)
        except tarfile.EOFHeaderError:
            raise
        except (tarfile.HeaderError, IndexError, EOFError) as exc:
            raise tarfile.ReadError(f"strict tar header error: {exc}") from exc


def verify_nextest_archive_members(archive_path: Path) -> tuple[int, int]:
    """Stream-verify every tar member in a `.tar.zst` nextest archive fail-closed.

    Rejects symlinks, hardlinks, path traversal, absolute paths, duplicate
    members, device/FIFO entries, oversized member counts or uncompressed
    payloads, corrupt tar headers, non-zero trailing garbage, truncated zstd
    streams, and archives missing `target/nextest/{binaries,cargo}-metadata.json`.
    Returns `(member_count, total_uncompressed_bytes)`.
    """
    if archive_path.is_symlink() or not archive_path.is_file():
        raise ValueError(f"archive must be a regular non-symlink file: {archive_path}")
    zstd_bin = shutil.which("zstd")
    if not zstd_bin:
        raise RuntimeError("zstd executable is required to verify nextest archives")
    proc = subprocess.Popen(
        [zstd_bin, "-dc", "--", str(archive_path)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert proc.stdout is not None and proc.stderr is not None
    member_count = 0
    total_bytes = 0
    seen_names: set[str] = set()
    seen_required: set[str] = set()
    try:
        try:
            try:
                # Use `bufsize=tarfile.BLOCKSIZE` (512B) and `_StrictTarInfo`
                # so `tarfile._Stream` stops only at an exact 512-byte zero EOF
                # block, leaves any trailing bytes unread for the drain loop
                # below, and fails closed on invalid/truncated headers or
                # truncated sparse headers at `offset > 0`.
                with tarfile.open(
                    fileobj=proc.stdout,
                    mode="r|",
                    bufsize=tarfile.BLOCKSIZE,
                    tarinfo=_StrictTarInfo,
                ) as tf:
                    for member in tf:
                        member_count += 1
                        if member_count > _MAX_ARCHIVE_MEMBERS:
                            raise ValueError(
                                f"archive exceeds max member limit ({_MAX_ARCHIVE_MEMBERS})"
                            )
                        if not _is_safe_archive_member_path(
                            member.name, is_dir=member.isdir()
                        ):
                            raise ValueError(
                                f"unsafe archive member path: {member.name!r}"
                            )
                        if member.issym():
                            raise ValueError(
                                f"symlink member forbidden in archive: {member.name!r} -> {member.linkname!r}"
                            )
                        if member.islnk():
                            raise ValueError(
                                f"hardlink member forbidden in archive: {member.name!r} -> {member.linkname!r}"
                            )
                        if member.type not in _ALLOWED_TAR_TYPES:
                            raise ValueError(
                                f"unsupported tar member type {member.type!r} for {member.name!r}"
                            )
                        if member.size < 0:
                            raise ValueError(
                                f"negative tar member size for {member.name!r}"
                            )
                        total_bytes += member.size
                        if total_bytes > _MAX_ARCHIVE_UNCOMPRESSED_BYTES:
                            raise ValueError(
                                f"archive uncompressed size exceeds limit: {total_bytes}"
                            )
                        norm_name = (
                            member.name.rstrip("/") if member.isdir() else member.name
                        )
                        if norm_name in seen_names:
                            raise ValueError(
                                f"duplicate archive member: {norm_name!r}"
                            )
                        seen_names.add(norm_name)
                        if norm_name in _REQUIRED_ARCHIVE_ENTRIES:
                            if member.isdir():
                                raise ValueError(
                                    f"required metadata entry must be a file: {norm_name}"
                                )
                            seen_required.add(norm_name)
            except (tarfile.TarError, IndexError, EOFError) as exc:
                raise ValueError(f"corrupt tar stream in archive: {exc}") from exc
            # Drain trailing zero-block EOF padding so `zstd -dc` verifies the
            # complete frame footer/checksum without SIGPIPE and rejects any
            # non-zero trailing payload past tar EOF.
            trailing_bytes = 0
            while True:
                chunk = proc.stdout.read(65536)
                if not chunk:
                    break
                trailing_bytes += len(chunk)
                if total_bytes + trailing_bytes > _MAX_ARCHIVE_UNCOMPRESSED_BYTES:
                    raise ValueError(
                        f"archive uncompressed size exceeds limit: {total_bytes + trailing_bytes}"
                    )
                if any(chunk):
                    raise ValueError(
                        "non-zero trailing bytes after tar EOF in archive"
                    )
        finally:
            try:
                proc.stdout.close()
            except OSError:
                pass
        stderr_bytes = proc.stderr.read()
        proc.stderr.close()
        rc = proc.wait()
        if rc != 0:
            err_msg = stderr_bytes.decode("utf-8", errors="replace").strip()
            raise ValueError(f"zstd decompression failed (exit {rc}): {err_msg}")
    except BaseException:
        try:
            proc.stderr.close()
        except OSError:
            pass
        if proc.poll() is None:
            proc.kill()
            proc.wait()
        raise
    missing = sorted(_REQUIRED_ARCHIVE_ENTRIES - seen_required)
    if missing:
        raise ValueError(f"archive missing required nextest metadata: {missing}")
    return member_count, total_bytes


def _validate_manifest(raw: bytes, *, kind: str, expected_input_digest: str) -> dict:
    try:
        data = json.loads(
            raw.decode("utf-8"), object_pairs_hook=reject_duplicate_json_keys
        )
    except (UnicodeDecodeError, ValueError) as exc:
        raise ValueError(f"corrupt cache manifest JSON: {exc}") from exc
    if not isinstance(data, dict):
        raise ValueError("cache manifest must be a JSON object")
    if set(data.keys()) != _MANIFEST_KEYS:
        raise ValueError(f"unexpected cache manifest keys: {sorted(data.keys())}")
    if not is_exact_int(data["schema_version"], SCHEMA_VERSION):
        raise ValueError(
            f"unsupported cache manifest schema_version: {data['schema_version']!r}"
        )
    if data["kind"] != kind:
        raise ValueError(
            f"cache manifest kind mismatch: expected {kind!r}, got {data['kind']!r}"
        )
    spec = ARTIFACT_SPECS[kind]
    if data["artifact_name"] != spec["artifact_name"]:
        raise ValueError(
            f"cache manifest artifact_name mismatch: {data['artifact_name']!r}"
        )
    for field in ("input_digest", "artifact_sha256"):
        val = data[field]
        if not isinstance(val, str) or not SHA256_HEX_RE.match(val):
            raise ValueError(f"invalid {field} in cache manifest: {val!r}")
    size = data["artifact_size"]
    if type(size) is not int or size <= 0 or size > int(spec["max_bytes"]):
        raise ValueError(f"invalid artifact_size in cache manifest: {size!r}")
    if data["input_digest"] != expected_input_digest:
        raise LookupError(
            f"input digest mismatch (cached={data['input_digest'][:12]}, "
            f"live={expected_input_digest[:12]})"
        )
    return data


def _purge_corrupt_cache_entry(cache_dir: Path, kind: str) -> None:
    """Remove manifest and artifact from a marked writable cache dir."""
    if not _has_valid_marker(cache_dir, kind):
        return
    spec = ARTIFACT_SPECS[kind]
    dir_fd = _open_nofollow_dir_fd(cache_dir, create=False)
    if dir_fd is None:
        return
    try:
        for fname in ("manifest.json", str(spec["artifact_name"])):
            try:
                os.unlink(fname, dir_fd=dir_fd)
            except OSError:
                pass
    finally:
        os.close(dir_fd)


def _check_elf_magic_if_linux(header: bytes) -> bool:
    if sys.platform.startswith("linux"):
        return header.startswith(b"\x7fELF")
    return True


def restore_cached_artifact(
    *,
    kind: str,
    cache_dir: Path,
    anneal_root: Path,
    expected_input_digest: str,
    output_path: Path,
    purge_corrupt: bool = False,
) -> tuple[bool, str]:
    """Verify and restore a cached artifact to `output_path` fail-closed.

    Returns `(True, "hit")` on exact verified hit, or `(False, reason)` on
    miss or fail-closed rejection (cleaning up any partial `output_path`).
    """
    reject_cache_dir_checkout_overlap(cache_dir, anneal_root)
    if output_path.is_symlink():
        raise ValueError(f"--output must not be a symlink: {output_path}")
    if not cache_dir.is_dir():
        return False, "cache directory absent"
    raw_manifest = _read_nofollow_file_in_dir(
        cache_dir, "manifest.json", max_bytes=_MAX_MANIFEST_BYTES
    )
    if raw_manifest is None:
        if purge_corrupt:
            _purge_corrupt_cache_entry(cache_dir, kind)
        return False, "manifest.json absent or unreadable"
    try:
        manifest = _validate_manifest(
            raw_manifest, kind=kind, expected_input_digest=expected_input_digest
        )
    except LookupError as exc:
        return False, str(exc)
    except ValueError as exc:
        if purge_corrupt:
            _purge_corrupt_cache_entry(cache_dir, kind)
        return False, str(exc)

    spec = ARTIFACT_SPECS[kind]
    artifact_name = str(spec["artifact_name"])
    fd = _open_nofollow_file_in_dir(cache_dir, artifact_name)
    if fd is None:
        if purge_corrupt:
            _purge_corrupt_cache_entry(cache_dir, kind)
        return False, f"cached artifact missing or non-regular: {artifact_name}"

    try:
        output_path.parent.mkdir(parents=True, exist_ok=True)
        tmp_fd, tmp_name = tempfile.mkstemp(
            prefix=f".{output_path.name}.",
            suffix=".tmp",
            dir=str(output_path.parent),
        )
    except BaseException:
        os.close(fd)
        raise
    tmp_path = Path(tmp_name)
    h = hashlib.sha256()
    total = 0
    header = bytearray()
    max_bytes = int(spec["max_bytes"])
    try:
        with os.fdopen(fd, "rb") as src_fh, os.fdopen(tmp_fd, "wb") as dst_fh:
            while chunk := src_fh.read(1024 * 1024):
                total += len(chunk)
                if total > max_bytes:
                    raise ValueError(f"cached artifact exceeds max_bytes ({max_bytes})")
                if len(header) < 4:
                    header.extend(chunk[: 4 - len(header)])
                h.update(chunk)
                dst_fh.write(chunk)
            dst_fh.flush()
            os.fchmod(dst_fh.fileno(), int(spec["output_mode"]))
            os.fsync(dst_fh.fileno())
        if total != manifest["artifact_size"]:
            raise ValueError(
                f"cached artifact size mismatch: expected {manifest['artifact_size']}, got {total}"
            )
        actual_sha = h.hexdigest()
        if actual_sha != manifest["artifact_sha256"]:
            raise ValueError(
                f"cached artifact SHA-256 mismatch: expected {manifest['artifact_sha256']}, got {actual_sha}"
            )
        if kind == KIND_RUSTC_CAPTURE and not _check_elf_magic_if_linux(bytes(header)):
            raise ValueError("cached rustc-capture binary failed ELF magic check")
        if kind == KIND_WS_ARCHIVE:
            verify_nextest_archive_members(tmp_path)
        os.replace(tmp_path, output_path)
        return True, "hit"
    except (OSError, ValueError) as exc:
        tmp_path.unlink(missing_ok=True)
        if output_path.exists() and not output_path.is_dir():
            output_path.unlink(missing_ok=True)
        if purge_corrupt:
            _purge_corrupt_cache_entry(cache_dir, kind)
        return False, str(exc)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def store_cached_artifact(
    *,
    kind: str,
    cache_dir: Path,
    anneal_root: Path,
    input_digest: str,
    source_path: Path,
) -> dict:
    """Validate and atomically publish an artifact and manifest to `cache_dir`."""
    reject_cache_dir_checkout_overlap(cache_dir, anneal_root)
    if source_path.is_symlink() or not source_path.is_file():
        raise ValueError(f"--source must be a regular non-symlink file: {source_path}")
    if not SHA256_HEX_RE.match(input_digest):
        raise ValueError(f"invalid input_digest: {input_digest!r}")

    spec = ARTIFACT_SPECS[kind]
    max_bytes = int(spec["max_bytes"])
    src_size = source_path.stat().st_size
    if src_size == 0:
        raise ValueError(f"refusing empty source artifact: {source_path}")
    if src_size > max_bytes:
        raise ValueError(f"source artifact exceeds cache max_bytes ({max_bytes})")
    if kind == KIND_RUSTC_CAPTURE:
        with source_path.open("rb") as fh:
            if not _check_elf_magic_if_linux(fh.read(4)):
                raise ValueError(
                    f"source rustc-capture binary failed ELF magic check: {source_path}"
                )
    if kind == KIND_WS_ARCHIVE:
        verify_nextest_archive_members(source_path)

    _ensure_cache_marker(cache_dir, kind)
    artifact_name = str(spec["artifact_name"])
    dest_artifact = cache_dir / artifact_name
    dest_manifest = cache_dir / "manifest.json"
    if dest_artifact.is_symlink() or dest_artifact.is_dir():
        raise CacheDestinationError(
            f"refusing obstructed cache artifact path: {dest_artifact}"
        )
    if dest_manifest.is_symlink() or dest_manifest.is_dir():
        raise CacheDestinationError(
            f"refusing obstructed cache manifest path: {dest_manifest}"
        )

    try:
        tmp_fd, tmp_name = tempfile.mkstemp(
            prefix=f".{artifact_name}.",
            suffix=".tmp",
            dir=str(cache_dir),
        )
    except OSError as exc:
        raise CacheDestinationError(
            f"failed to create temp file in cache dir {cache_dir}: {exc}"
        ) from exc
    tmp_path = Path(tmp_name)
    h = hashlib.sha256()
    total = 0
    header = bytearray()
    try:
        with source_path.open("rb") as src_fh, os.fdopen(tmp_fd, "wb") as dst_fh:
            while chunk := src_fh.read(1024 * 1024):
                total += len(chunk)
                if total > max_bytes:
                    raise ValueError(
                        f"source artifact exceeds cache max_bytes ({max_bytes})"
                    )
                if len(header) < 4:
                    header.extend(chunk[: 4 - len(header)])
                h.update(chunk)
                try:
                    dst_fh.write(chunk)
                except OSError as exc:
                    raise CacheDestinationError(
                        f"failed writing cache artifact in {cache_dir}: {exc}"
                    ) from exc
            try:
                dst_fh.flush()
                os.fchmod(dst_fh.fileno(), int(spec["output_mode"]))
                os.fsync(dst_fh.fileno())
            except OSError as exc:
                raise CacheDestinationError(
                    f"failed finalizing cache artifact in {cache_dir}: {exc}"
                ) from exc
        if total == 0:
            raise ValueError(f"refusing empty source artifact: {source_path}")
        if kind == KIND_RUSTC_CAPTURE and not _check_elf_magic_if_linux(bytes(header)):
            raise ValueError(f"source rustc-capture binary failed ELF magic check: {source_path}")
        try:
            os.replace(tmp_path, dest_artifact)
        except OSError as exc:
            raise CacheDestinationError(
                f"failed publishing cache artifact {dest_artifact}: {exc}"
            ) from exc
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise

    manifest = {
        "schema_version": SCHEMA_VERSION,
        "kind": kind,
        "input_digest": input_digest,
        "artifact_name": artifact_name,
        "artifact_sha256": h.hexdigest(),
        "artifact_size": total,
    }
    try:
        atomic_write_text(
            dest_manifest,
            json.dumps(manifest, indent=2, sort_keys=True) + "\n",
            mode=0o644,
        )
    except OSError as exc:
        raise CacheDestinationError(
            f"failed publishing cache manifest {dest_manifest}: {exc}"
        ) from exc
    return manifest


def _add_common_args(parser: argparse.ArgumentParser, *, need_nextest: bool) -> None:
    parser.add_argument(
        "--anneal-root",
        type=Path,
        default=default_anneal_root(__file__),
        help="Path to the Anneal repository root.",
    )
    parser.add_argument(
        "--rust-toolchain",
        type=Path,
        required=True,
        help="Path to the pinned Rust toolchain root.",
    )
    parser.add_argument(
        "--rustc-exec",
        type=Path,
        required=True,
        help="Path to the effective RUSTC executable/wrapper.",
    )
    if need_nextest:
        parser.add_argument(
            "--cargo-bin",
            type=Path,
            required=True,
            help="Path to the effective cargo executable on PATH.",
        )
        parser.add_argument(
            "--nextest-bin",
            type=Path,
            required=True,
            help="Path to the pinned cargo-nextest binary.",
        )
        parser.add_argument(
            "--target-dir",
            type=Path,
            required=True,
            help="Normalized CARGO_TARGET_DIR baked into archived test binaries.",
        )
    parser.add_argument("--profile", required=True)
    parser.add_argument("--rustflags", default="")
    parser.add_argument("--cargo-arg", action="append", default=[])
    if need_nextest:
        parser.add_argument("--feature", action="append", default=[])


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Fail-closed content-addressed cache for Anneal ws-test builds."
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    for cmd_name, need_nextest, mode in (
        ("digest-rustc-capture", False, "digest"),
        ("restore-rustc-capture", False, "restore"),
        ("store-rustc-capture", False, "store"),
        ("digest-ws-archive", True, "digest"),
        ("restore-ws-archive", True, "restore"),
        ("store-ws-archive", True, "store"),
    ):
        sp = sub.add_parser(cmd_name)
        _add_common_args(sp, need_nextest=need_nextest)
        if mode in ("restore", "store"):
            sp.add_argument("--cache-dir", type=Path, required=True)
        if mode == "restore":
            sp.add_argument("--output", type=Path, required=True)
            sp.add_argument("--purge-corrupt", action="store_true")
        elif mode == "store":
            sp.add_argument("--source", type=Path, required=True)
            sp.add_argument("--best-effort-store", action="store_true")

    args = parser.parse_args(argv)
    if args.cmd.endswith("rustc-capture"):
        kind = KIND_RUSTC_CAPTURE
        digest = compute_rustc_capture_input_digest(
            args.anneal_root,
            rust_tc=args.rust_toolchain,
            rustc_exec=args.rustc_exec,
            profile=args.profile,
            rustflags=args.rustflags,
            cargo_args=args.cargo_arg,
        )
    else:
        kind = KIND_WS_ARCHIVE
        digest = compute_ws_archive_input_digest(
            args.anneal_root,
            rust_tc=args.rust_toolchain,
            rustc_exec=args.rustc_exec,
            cargo_bin=args.cargo_bin,
            nextest_bin=args.nextest_bin,
            target_dir=args.target_dir,
            profile=args.profile,
            rustflags=args.rustflags,
            cargo_args=args.cargo_arg,
            features=args.feature,
        )

    if args.cmd.startswith("digest-"):
        print(digest)
        return 0
    if args.cmd.startswith("restore-"):
        hit, reason = restore_cached_artifact(
            kind=kind,
            cache_dir=args.cache_dir,
            anneal_root=args.anneal_root,
            expected_input_digest=digest,
            output_path=args.output,
            purge_corrupt=args.purge_corrupt,
        )
        if hit:
            print("hit")
        else:
            print(f"ws_build_cache: {kind} miss: {reason}", file=sys.stderr)
            print("miss")
        return 0
    if args.cmd.startswith("store-"):
        try:
            manifest = store_cached_artifact(
                kind=kind,
                cache_dir=args.cache_dir,
                anneal_root=args.anneal_root,
                input_digest=digest,
                source_path=args.source,
            )
        except CacheDestinationError as exc:
            if args.best_effort_store:
                print(
                    f"warning: ws_build_cache: skipped {kind} publish: {exc}",
                    file=sys.stderr,
                )
                return 0
            raise
        print(
            f"ws_build_cache: stored {kind} digest={manifest['input_digest'][:12]} "
            f"sha256={manifest['artifact_sha256'][:12]} size={manifest['artifact_size']}",
            file=sys.stderr,
        )
        return 0
    return 2


if __name__ == "__main__":
    sys.exit(main())
