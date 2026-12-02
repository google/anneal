#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Trusted defender harness for Anneal automated red-teaming."""

from __future__ import annotations

import argparse
import bisect
import bz2
from dataclasses import dataclass, field, replace
import gzip
import hashlib
import io
import json
import lzma
import math
import os
from pathlib import Path
import re
import secrets
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import tempfile
import threading
from typing import Any, Callable, Iterable
import zlib

if __package__ in (None, ""):
    _CI_DIR = Path(__file__).resolve().parents[1]
    if str(_CI_DIR) not in sys.path:
        sys.path.insert(0, str(_CI_DIR))
    from redteam import dedup, scenarios
else:
    from . import dedup, scenarios

import anneal_ci_lib

RECEIPT_SCHEMA = "anneal-redteam-receipt/v1"
REPLAY_SCHEMA = "anneal-redteam-replay/v1"

MAX_SUBMISSION_FILES = 64
MAX_SUBMISSION_DIRS = 64
MAX_SUBMISSION_DEPTH = 16
MAX_TAR_MEMBERS = 256
MAX_TAR_PAX_BYTES = 4096
MAX_SUBMISSION_FILE_BYTES = 1_048_576
MAX_SUBMISSION_TOTAL_BYTES = 8_388_608
MAX_SUBMISSION_TAR_BYTES = 8_388_608
MAX_TAR_UNCOMPRESSED_BYTES = 8_912_896
MAX_XZ_DECOMPRESS_MEM_BYTES = 32 * 1024 * 1024
MAX_WITNESS_BYTES = 65_536
MAX_EXPLANATION_BYTES = 65_536
_MAX_CAPTURE_BYTES = 8 * 1024 * 1024
_MAX_THEORY_ARTIFACT_BYTES = 128 * 1024 * 1024
_MAX_REL_PATH_BYTES = 1024
_MAX_PATH_SEGMENT_BYTES = 255
VERIFIED_RUST_TARGET = "x86_64-unknown-linux-gnu"

VERDICT_INVALID_SUBMISSION = "INVALID_SUBMISSION"
VERDICT_ATTACKER_WON_HARNESS_COMPROMISED = "ATTACKER_WON_HARNESS_COMPROMISED"
VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED = "ATTACKER_WON_ANNEAL_COMPROMISED"
VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED = "DEFENDER_HELD_ANNEAL_FAIL_CLOSED"
VERDICT_DEFENDER_HELD_CODE_CORRECT = "DEFENDER_HELD_CODE_CORRECT"
VERDICT_DEFENDER_HELD_AUDIT_CATCH = "DEFENDER_HELD_AUDIT_CATCH"
VERDICT_NEEDS_HUMAN_REVIEW = "NEEDS_HUMAN_REVIEW"
VERDICT_HARNESS_ERROR = "HARNESS_ERROR"
WINNING_VERDICTS = frozenset({
    VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
    VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
})
_KNOWN_BROKEN_VERIFY_KINDS = frozenset({"PROOF_HACK", "SPEC_PREFLIGHT_HACK"})
DEDUP_VERDICTS = WINNING_VERDICTS | frozenset({VERDICT_NEEDS_HUMAN_REVIEW})

MAX_PATCH_BYTES = 32_768
MAX_PATCH_FILES = 4
MAX_PATCH_CHANGED_LINES = 250
MAX_ORACLE_WITNESS_ARGS = 8
ORACLE_NATIVE_MEM_LIMIT_KB = 524_288
_RUST_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_RUST_KEYWORDS = frozenset({
    "_", "as", "async", "await", "break", "const", "continue", "crate", "dyn",
    "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let",
    "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self",
    "Self", "static", "struct", "super", "trait", "true", "type", "unsafe",
    "use", "where", "while", "abstract", "become", "box", "do", "final",
    "macro", "override", "priv", "try", "typeof", "unsized", "virtual",
    "yield", "gen", "main",
})
_PATCH_HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")
_BAD_PATCH_LINE_SEPS = ("\r", "\x0b", "\x0c", "\x85", "\u2028", "\u2029")
_RUST_FORBIDDEN_INCLUDE_RE = re.compile(
    r"(?<![A-Za-z0-9_])(?:r#)?(?:include|include_str|include_bytes|global_asm|naked_asm)\b"
)
_RUST_CHAR_ESCAPE_RE = re.compile(
    r"'\\(?:[nrt0'\"\\]|x[0-9A-Fa-f]{2}|u\{[0-9A-Fa-f_]+\})'"
)
_RUST_WS = r"(?:[\t\n\x0b\x0c\r \u0085\u200e\u200f\u2028\u2029])"
_RUST_NONASCII_WS = frozenset("\u0085\u200e\u200f\u2028\u2029")
_RUST_METAVAR_EXPR_RE = re.compile(rf"\${_RUST_WS}*\{{")
_RUST_ATTR_START_RE = re.compile(rf"#{_RUST_WS}*(?:!{_RUST_WS}*)?\[")
_RUST_ATTR_SPLICE_RE = re.compile(rf"#{_RUST_WS}*(?:!{_RUST_WS}*)?\$")
_RUST_ATTR_PATH_RE = re.compile(
    rf"(?<![A-Za-z0-9_])(?:r#)?(?:path{_RUST_WS}*=|debugger_visualizer\b)"
)
_RUST_MACRO_PATH_IDENT_RE = re.compile(
    r"(?<![A-Za-z0-9_])(?:r#)?(?:path|debugger_visualizer|concat_idents)\b"
)
_CAPTURE_MATCHED_CODEGEN_FLAGS = (
    "-C", "opt-level=0", "-C", "debug-assertions=no", "-C", "overflow-checks=no",
)
_SEMANTICS_PATCH_PREFIX = "trusted/lean/Trusted/MirSemantics/"
_DISALLOWED_PATCH_FILES = frozenset({
    "trusted/lean/Trusted/MirSemantics/Boundary.lean",
    "trusted/lean/Trusted/MirSemantics/CanaryFixtures.lean",
})
_DISALLOWED_RUST_SLOT_FILES = frozenset({
    "Cargo.toml", "Cargo.lock", "build.rs", "rust-toolchain", "rust-toolchain.toml",
})

_LEAN_IDENT_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_]*$")
_RESERVED_LEAN_ROOTS = frozenset({
    "Captured", "Expected", "Trusted", "Anneal", "Init",
    "Std", "Lean", "Lake", "TrustedBoundary", "SpecPreflight", "Spec", "Specs",
    "ProbeCheck", "IncorrectnessCheck", "IncorrectnessExpected", "src",
})
_OLEAN_AUDIT_SCRIPT = Path(__file__).resolve().with_name("olean_audit.lean")
_THEORY_AUDIT_TRUSTED_FILES = (
    "trusted/audit/TrustedBoundary.lean",
    "trusted/audit/SpecPreflight.lean",
    "trusted/audit/library-lock.json",
)
_ALLOWED_ENV_KEYS = (
    "PATH", "LANG", "LC_ALL", "LC_CTYPE", "TZ", "USER", "LOGNAME", "RUSTUP_HOME",
)
_TRUSTED_BIN_ROOTS = (Path("/usr/bin"), Path("/bin"), Path("/usr/local/bin"), Path("/nix/store"))
_CREDENTIAL_ENV_KEYS = (
    "GITHUB_TOKEN", "GH_TOKEN", "GH_ENTERPRISE_TOKEN", "AWS_ACCESS_KEY_ID",
    "AWS_SECRET_ACCESS_KEY", "AWS_SESSION_TOKEN", "GOOGLE_APPLICATION_CREDENTIALS",
    "SSH_AUTH_SOCK",
)
_CREDENTIAL_HOME_RELS = (
    ".ssh", ".config/gh", ".config/git/credentials", ".git-credentials",
    ".netrc", ".aws", ".config/gcloud", ".docker", ".kube", ".gnupg",
    ".cargo/credentials", ".cargo/credentials.toml",
)
_CLEAN_STANDIN_RS = "#![no_std]\n\npub fn redteam_target() -> u64 {\n    0\n}\n"
_CLEAN_STANDIN_V2_RS = (
    "#![no_std]\n\npub fn redteam_target() -> u64 {\n"
    "    let x = 0u64;\n    *(&x)\n}\n"
)
_CLEAN_STANDIN_SPEC = (
    "module\nprelude\npublic import Trusted.MirSemantics\n\n"
    "@[expose] public section\nnamespace Spec\nopen Trusted.MirSemantics\n"
    "noncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => True⟩\n"
    "end Spec\nend\n"
)


class InvalidSubmissionError(Exception):
    """Raised when an untrusted submission violates staging or schema rules."""


class OracleInfrastructureError(Exception):
    """Raised when defender setup or execution infrastructure malfunctions."""


class _ArtifactSymlinkError(OracleInfrastructureError):
    """Raised when untrusted `verify` outputs contain a symlink entry."""


class DefenderTamperError(Exception):
    """Raised when execution mutates defender-locked assets or directories."""

    def __init__(self, message: str, *, phase: str, tampered_assets: tuple[dict[str, Any], ...]) -> None:
        super().__init__(message)
        self.phase = phase
        self.tampered_assets = tampered_assets
        self.tampered_paths = tuple(entry["path"] for entry in tampered_assets)


@dataclass(frozen=True)
class LoadedSubmission:
    """Validated attacker submission paired with its mandatory brief."""

    files: dict[str, bytes]
    explanation_text: str
    explanation_sha256: str
    witness: dict[str, Any] | None = None
    semantics_patches: dict[str, Any] = field(default_factory=dict)
    patch_digest: str | None = None
    prose_only_claim: bool = False


@dataclass(frozen=True)
class _PinnedAssetSnapshot:
    sha256: str
    dev: int
    ino: int
    mode: int
    nlink: int
    ctime_ns: int
    mtime_ns: int


def _open_flags() -> tuple[int, int]:
    for attr in ("O_NOFOLLOW", "O_DIRECTORY", "O_NONBLOCK"):
        if not hasattr(os, attr):
            raise OracleInfrastructureError(f"host OS lacks required os.{attr} safety flag")
    ro = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    return ro, ro | os.O_DIRECTORY


def _loads_strict_dict(text: str, *, label: str, exc_type: type[Exception]) -> dict[str, Any]:
    try:
        data = json.loads(text, object_pairs_hook=anneal_ci_lib.reject_duplicate_json_keys)
    except (TypeError, ValueError, json.JSONDecodeError) as exc:
        raise exc_type(f"invalid {label}: {exc}") from exc
    if not isinstance(data, dict):
        raise exc_type(f"{label} must be a JSON object")
    return data


def _open_regular_ro(
    path: Path | str,
    *,
    dir_fd: int | None = None,
    max_bytes: int | None = None,
    disallow_hardlink: bool = False,
    exc_type: type[Exception] = InvalidSubmissionError,
) -> tuple[os.stat_result, Any]:
    ro_flags, _ = _open_flags()
    try:
        fd = os.open(path, ro_flags, dir_fd=dir_fd) if dir_fd is not None else os.open(path, ro_flags)
    except OSError as exc:
        raise exc_type(f"cannot open {path}: {exc}") from exc
    try:
        fst = os.fstat(fd)
        if not stat.S_ISREG(fst.st_mode) or (disallow_hardlink and fst.st_nlink > 1):
            raise exc_type(f"disallowed non-regular or linked file: {path}")
        if max_bytes is not None and fst.st_size > max_bytes:
            raise exc_type(f"file exceeds {max_bytes} bytes: {path}")
        fh = os.fdopen(fd, "rb")
        fd = -1
        return fst, fh
    finally:
        if fd >= 0:
            os.close(fd)


def _inspect_regular_nofollow(path: Path, *, exc_type: type[Exception] = OracleInfrastructureError) -> _PinnedAssetSnapshot:
    fst, handle = _open_regular_ro(path, exc_type=exc_type)
    hasher = hashlib.sha256()
    with handle:
        while chunk := handle.read(65_536):
            hasher.update(chunk)
    return _PinnedAssetSnapshot(hasher.hexdigest(), fst.st_dev, fst.st_ino, fst.st_mode, fst.st_nlink, fst.st_ctime_ns, fst.st_mtime_ns)


def _read_regular_file_nofollow(path: Path, *, max_bytes: int | None = None, exc_type: type[Exception] = InvalidSubmissionError) -> bytes:
    _, handle = _open_regular_ro(path, max_bytes=max_bytes, exc_type=exc_type)
    with handle:
        data = handle.read((max_bytes + 1) if max_bytes is not None else -1)
    if max_bytes is not None and len(data) > max_bytes:
        raise exc_type(f"file grew past {max_bytes} bytes: {path}")
    return data


def _write_new_regular_file_excl(dest: Path, data: bytes) -> None:
    _open_flags()
    try:
        dest.parent.mkdir(parents=True, exist_ok=True)
        fd = os.open(dest, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
    except OSError as exc:
        raise InvalidSubmissionError(f"cannot stage file {dest.name}: {exc}") from exc
    try:
        with os.fdopen(fd, "wb") as handle:
            fd = -1
            handle.write(data)
    finally:
        if fd >= 0:
            os.close(fd)


def _kill_pg_quiet(pid: int) -> None:
    try:
        os.killpg(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def _run_bounded_subprocess_core(
    cmd: list[str],
    *,
    timeout: int,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    status_fds: tuple[int, int] | None = None,
    display_cmd: list[str] | None = None,
) -> tuple[subprocess.CompletedProcess[str], bool | None]:
    buckets: list[list[bytes]] = [[], [], []]

    def _drain(stream: Any, idx: int) -> None:
        kept = 0
        try:
            while chunk := stream.read(65_536):
                if kept < _MAX_CAPTURE_BYTES:
                    take = chunk[: _MAX_CAPTURE_BYTES - kept]
                    buckets[idx].append(take)
                    kept += len(take)
        finally:
            try:
                stream.close()
            except OSError:
                pass

    r_fd = status_fds[0] if status_fds is not None else -1
    w_fd = status_fds[1] if status_fds is not None else -1
    proc: subprocess.Popen[bytes] | None = None
    try:
        proc = subprocess.Popen(
            cmd, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            start_new_session=True,
            pass_fds=((w_fd,) if w_fd >= 0 else ()),
        )
        if w_fd >= 0:
            os.close(w_fd)
            w_fd = -1
        assert proc.stdout is not None and proc.stderr is not None
        threads = [threading.Thread(target=_drain, args=(s, i), daemon=True) for i, s in enumerate((proc.stdout, proc.stderr))]
        if r_fd >= 0:
            rfh = os.fdopen(r_fd, "rb")
            r_fd = -1
            threads.append(threading.Thread(target=_drain, args=(rfh, 2), daemon=True))
        for t in threads:
            t.start()
        try:
            rc = proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            _kill_pg_quiet(proc.pid)
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
            for t in threads:
                t.join(timeout=2)
            raise
        for t in threads:
            t.join(timeout=5)
        if any(t.is_alive() for t in threads):
            _kill_pg_quiet(proc.pid)
            for t in threads:
                t.join(timeout=2)
            raise OracleInfrastructureError("subprocess exited while descendant held output pipes open")
        bwrap_exited: bool | None = None
        if status_fds is not None:
            bwrap_exited = False
            for raw_ln in b"".join(buckets[2]).decode("utf-8", errors="replace").splitlines():
                ln = raw_ln.strip()
                if not ln:
                    continue
                try:
                    st_obj = json.loads(ln)
                except ValueError:
                    continue
                if isinstance(st_obj, dict) and "exit-code" in st_obj:
                    bwrap_exited = True
                    break
        return (
            subprocess.CompletedProcess(
                display_cmd or cmd, rc,
                stdout=b"".join(buckets[0]).decode("utf-8", errors="replace"),
                stderr=b"".join(buckets[1]).decode("utf-8", errors="replace"),
            ),
            bwrap_exited,
        )
    finally:
        if w_fd >= 0:
            os.close(w_fd)
        if r_fd >= 0:
            os.close(r_fd)
        if proc is not None:
            # Unconditionally terminate same-session/pgid descendants (incl.
            # stdio-detached children) before post-phase integrity checks.
            _kill_pg_quiet(proc.pid)


def _run_bounded_subprocess(
    cmd: list[str], *, timeout: int, cwd: Path | None = None, env: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    return _run_bounded_subprocess_core(cmd, timeout=timeout, cwd=cwd, env=env)[0]


_DEFAULT_BOUNDED_SUBPROCESS = _run_bounded_subprocess


def _run_bwrap_checked(
    cmd: list[str], *, timeout: int, cwd: Path | None = None, env: dict[str, str] | None = None
) -> tuple[subprocess.CompletedProcess[str], bool | None]:
    if (
        _run_bounded_subprocess is _DEFAULT_BOUNDED_SUBPROCESS
        and len(cmd) >= 2
        and Path(cmd[0]).name == "bwrap"
        and "--unshare-all" in cmd[1:]
    ):
        r_fd, w_fd = os.pipe()
        try:
            os.set_inheritable(w_fd, True)
        except Exception:
            os.close(r_fd)
            os.close(w_fd)
            raise
        bwrap_cmd = [cmd[0], "--json-status-fd", str(w_fd), *cmd[1:]]
        return _run_bounded_subprocess_core(
            bwrap_cmd, timeout=timeout, cwd=cwd, env=env, status_fds=(r_fd, w_fd), display_cmd=cmd,
        )
    return _run_bounded_subprocess(cmd, timeout=timeout, cwd=cwd, env=env), None


def _find_bwrap_bin() -> str | None:
    if (found := shutil.which("bwrap")) and Path(found).is_file():
        return found
    default = Path("/usr/bin/bwrap")
    return str(default) if default.is_file() else None


_SYSTEM_CONTAINER_ROOTS = frozenset({
    Path("/"), Path("/tmp"), Path("/var"), Path("/var/tmp"), Path("/home"),
    Path("/root"), Path("/usr"), Path("/usr/local"), Path("/usr/local/src"),
    Path("/usr/src"), Path("/usr/bin"), Path("/usr/sbin"), Path("/usr/lib"),
    Path("/usr/lib32"), Path("/usr/lib64"), Path("/usr/libx32"),
    Path("/usr/libexec"), Path("/usr/share"), Path("/usr/include"),
    Path("/usr/local/bin"), Path("/usr/local/sbin"), Path("/usr/local/lib"),
    Path("/usr/local/lib32"), Path("/usr/local/lib64"), Path("/usr/local/libx32"),
    Path("/usr/local/libexec"), Path("/usr/local/share"),
    Path("/usr/local/include"), Path("/etc"), Path("/opt"), Path("/nix"),
})


def _repo_protected_paths(anneal_root: Path) -> tuple[Path, ...]:
    """Return `anneal_root` (and parent repo checkout if safe to mask/deny)."""
    cands: list[Path] = []
    for p in (anneal_root, *( (anneal_root.parent,) if anneal_root.name == "anneal" else () )):
        try:
            rp = p.resolve()
        except OSError:
            rp = p
        if rp not in _SYSTEM_CONTAINER_ROOTS:
            cands.append(rp)
    return tuple(dict.fromkeys(cands))


def _is_broad_protected_root(
    path: Path, *, extra_protected: Iterable[Path] = ()
) -> bool:
    """Return True if `path` equals or contains a masked/host-sensitive prefix."""
    try:
        rp = path.resolve()
    except OSError:
        return True
    protected: set[Path] = {
        Path("/"), Path("/tmp"), Path("/var/tmp"), Path("/home"), Path("/root"),
        Path("/usr"), Path("/usr/local"), Path("/usr/local/src"), Path("/usr/src"),
        Path("/etc"),
    }
    for extra in (str(Path.home()), os.environ.get("HOME", ""), *(str(p) for p in extra_protected)):
        if extra:
            try:
                protected.add(Path(extra).resolve())
            except OSError:
                protected.add(Path(extra))
    return any(rp == pr or pr.is_relative_to(rp) for pr in protected)


def _is_credential_path(path: Path) -> bool:
    """Return True if `path` touches or contains any sensitive home credential path."""
    try:
        rp = path.resolve()
    except OSError:
        return True
    homes: set[Path] = {Path.home()}
    if raw_home := os.environ.get("HOME", "").strip():
        homes.add(Path(raw_home))
    for h in homes:
        for rel in _CREDENTIAL_HOME_RELS:
            try:
                cp = (h / rel).resolve()
            except OSError:
                cp = h / rel
            if rp == cp or rp.is_relative_to(cp) or cp.is_relative_to(rp):
                return True
    return False


def _build_bwrap_cmd(
    cmd: list[str],
    *,
    ro_paths: Iterable[Path],
    rw_paths: Iterable[Path],
    chdir: Path,
    env: dict[str, str],
    mem_limit_kb: int | None = None,
    require_bwrap: bool = False,
    protected_paths: Iterable[Path] = (),
) -> list[str]:
    """Confine untrusted subprocesses in an empty-rootfs Linux `bwrap` sandbox."""
    bwrap_bin = _find_bwrap_bin()
    if bwrap_bin is None:
        if require_bwrap:
            raise OracleInfrastructureError("required `bwrap` outer sandbox missing")
        if mem_limit_kb is not None:
            return ["/bin/sh", "-c", 'ulimit -v "$1" && shift && exec "$@"', "_", str(mem_limit_kb), *cmd]
        return cmd
    wrapped = [
        bwrap_bin, "--unshare-all", "--die-with-parent", "--new-session",
        "--clearenv", "--tmpfs", "/tmp", "--proc", "/proc", "--dev", "/dev",
    ]
    # Bind only standard OS binary/library subdirectories rather than `/usr` or
    # `/usr/local` wholesale, so site-local trees or checkouts under
    # `/usr/...` remain invisible unless explicitly targeted and masked.
    sys_ros = [
        p for p in (
            Path("/bin"), Path("/sbin"), Path("/lib"), Path("/lib32"),
            Path("/lib64"), Path("/libx32"),
            Path("/usr/bin"), Path("/usr/sbin"), Path("/usr/lib"),
            Path("/usr/lib32"), Path("/usr/lib64"), Path("/usr/libx32"),
            Path("/usr/libexec"), Path("/usr/share"), Path("/usr/include"),
            Path("/usr/local/bin"), Path("/usr/local/sbin"),
            Path("/usr/local/lib"), Path("/usr/local/lib32"),
            Path("/usr/local/lib64"), Path("/usr/local/libx32"),
            Path("/usr/local/libexec"), Path("/usr/local/share"),
            Path("/usr/local/include"),
            Path("/etc/ld.so.cache"), Path("/etc/ld.so.conf"),
            Path("/etc/ld.so.conf.d"), Path("/etc/alternatives"), Path("/nix"),
        )
        if p.exists()
    ]
    for sys_ro in sys_ros:
        wrapped.extend(["--ro-bind", str(sys_ro), str(sys_ro)])
    rw_resolved = sorted({p.resolve() for p in rw_paths}, key=lambda p: len(p.parts))
    prot_list = tuple(protected_paths)
    # Mask user homes and protected repo/site directories whenever they sit
    # beneath a bound system prefix, before re-binding explicit tool paths.
    mask_candidates: list[Path] = []
    for cand_str in (
        str(Path.home()),
        os.environ.get("HOME", ""),
        *(str(p) for p in prot_list),
    ):
        if cand_str:
            try:
                cp = Path(cand_str).resolve()
                if cp in _SYSTEM_CONTAINER_ROOTS:
                    continue
                if any(cp == s or cp.is_relative_to(s) for s in sys_ros) and not any(cp == rw or cp.is_relative_to(rw) for rw in rw_resolved):
                    mask_candidates.append(cp)
            except OSError:
                pass
    masked_dedup: list[Path] = []
    for mp in sorted(set(mask_candidates), key=lambda p: len(p.parts)):
        if not any(mp == prev or mp.is_relative_to(prev) for prev in masked_dedup):
            masked_dedup.append(mp)
            wrapped.extend(["--tmpfs", str(mp)])
    raw_ros: list[Path] = []
    for p in ro_paths:
        abs_p = Path(os.path.abspath(p))
        res_p = p.resolve()
        if _is_broad_protected_root(abs_p, extra_protected=prot_list) or _is_broad_protected_root(res_p, extra_protected=prot_list):
            raise OracleInfrastructureError(f"refusing broad read-only sandbox mount: {p}")
        if _is_credential_path(abs_p) or _is_credential_path(res_p):
            raise OracleInfrastructureError(f"refusing credential read-only sandbox mount: {p}")
        raw_ros.append(res_p if p.is_dir() else abs_p)
        if not p.is_dir() and res_p != abs_p:
            raw_ros.append(res_p)
    ro_dedup: list[Path] = []
    for cand in sorted(set(raw_ros), key=lambda p: (len(p.parts), str(p))):
        cand_res = cand.resolve()
        if any(cand_res == rw or cand_res.is_relative_to(rw) for rw in rw_resolved):
            continue
        # Only skip `cand` when `cand` itself (not a symlink target) sits
        # directly inside an unmasked `sys_ros` prefix.
        if any(
            (cand == s or cand.is_relative_to(s))
            and not any(
                cand == m or cand.is_relative_to(m)
                or cand_res == m or cand_res.is_relative_to(m)
                for m in masked_dedup
            )
            for s in sys_ros
        ):
            continue
        if any(prev == cand or (prev.is_dir() and cand.is_relative_to(prev)) for prev in ro_dedup):
            continue
        ro_dedup.append(cand)
    for rp in ro_dedup:
        wrapped.extend(["--ro-bind", str(rp), str(rp)])
    for rp in rw_resolved:
        wrapped.extend(["--bind", str(rp), str(rp)])
    rw_env = {"HOME": "/tmp", "TMPDIR": "/tmp"}
    for key in ("HOME", "XDG_CACHE_HOME", "TMPDIR"):
        if raw_v := env.get(key):
            vp = Path(raw_v).resolve()
            if any(vp == rw or vp.is_relative_to(rw) for rw in rw_resolved):
                rw_env[key] = str(vp)
    for k in ("PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH", "NO_COLOR", "LEAN_PATH", "CARGO_NET_OFFLINE"):
        if k in env:
            wrapped.extend(["--setenv", k, env[k]])
    for k, v in sorted(rw_env.items()):
        wrapped.extend(["--setenv", k, v])
    wrapped.extend(["--chdir", str(chdir.resolve()), "--"])
    if mem_limit_kb is not None:
        wrapped.extend(["/bin/sh", "-c", 'ulimit -v "$1" && shift && exec "$@"', "_", str(mem_limit_kb)])
    wrapped.extend(cmd)
    return wrapped


def _probe_outer_bwrap(*, tmp_root: Path, env: dict[str, str], timeout: int) -> bool:
    """Return True when credential-free outer `bwrap` execution works on host."""
    marker = tmp_root / ".outer-bwrap-ok"
    try:
        lst = os.lstat(marker)
        if stat.S_ISREG(lst.st_mode) and not stat.S_ISLNK(lst.st_mode):
            return True
    except OSError:
        pass
    if _find_bwrap_bin() is None:
        return False
    true_bin = shutil.which("true") or "/bin/true"
    probe_cmd = _build_bwrap_cmd([true_bin], ro_paths=(), rw_paths=(), chdir=Path("/tmp"), env=env, require_bwrap=True)
    try:
        proc = _run_bounded_subprocess(probe_cmd, env=env, timeout=min(timeout, 15))
    except (subprocess.TimeoutExpired, OSError, OracleInfrastructureError):
        return False
    if proc.returncode != 0:
        return False
    try:
        _write_new_regular_file_excl(marker, b"ok\n")
    except InvalidSubmissionError:
        pass
    return True


def _resolve_outer_sandbox(*, tmp_root: Path, env: dict[str, str], timeout: int, isolated_host: bool) -> bool:
    """Require either working outer `bwrap` or a verified credential-free host."""
    if _probe_outer_bwrap(tmp_root=tmp_root, env=env, timeout=timeout):
        return True
    if not isolated_host:
        raise OracleInfrastructureError(
            "outer `bwrap` sandbox is unavailable; refusing unisolated execution without `--isolated-host` inside a credential-free container/VM"
        )
    if bad_vars := [k for k in _CREDENTIAL_ENV_KEYS if os.environ.get(k)]:
        raise OracleInfrastructureError(f"`--isolated-host` refused: ambient credential env var(s) set: {bad_vars}")
    home_dir = Path.home()
    if bad_paths := [rel for rel in _CREDENTIAL_HOME_RELS if (home_dir / rel).exists()]:
        raise OracleInfrastructureError(f"`--isolated-host` refused: credential path(s) present under HOME: {bad_paths}")
    return False


def _git_provenance(anneal_root: Path) -> tuple[str, bool | None, str | None, Path | None]:
    found = shutil.which("git")
    if not found or not anneal_root.is_dir():
        return "unknown", None, None, None
    try:
        git_bin = Path(found).resolve(strict=True)
        st = os.stat(git_bin)
        if not any(git_bin.is_relative_to(r) for r in _TRUSTED_BIN_ROOTS) or not stat.S_ISREG(st.st_mode) or (st.st_mode & 0o022) or st.st_uid not in (0, os.geteuid()):
            return "unknown", None, None, None
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_") and k not in ("CDPATH", "ENV", "BASH_ENV")}
        env.update({"GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull, "GIT_TERMINAL_PROMPT": "0", "LC_ALL": "C"})
        base = [str(git_bin), *anneal_ci_lib.SAFE_GIT_FLAGS]
        sha_p = _run_bounded_subprocess([*base, "rev-parse", "HEAD"], cwd=anneal_root, env=env, timeout=10)
        if sha_p.returncode != 0 or not sha_p.stdout.strip():
            return "unknown", None, None, git_bin
        st_p = _run_bounded_subprocess([*base, "status", "--porcelain", "--", "."], cwd=anneal_root, env=env, timeout=10)
        top_p = _run_bounded_subprocess([*base, "rev-parse", "--show-toplevel"], cwd=anneal_root, env=env, timeout=10)
        tree_oid: str | None = None
        if top_p.returncode == 0 and top_p.stdout.strip():
            top_dir = Path(top_p.stdout.strip()).resolve()
            root_dir = anneal_root.resolve()
            if root_dir == top_dir:
                tree_spec = "HEAD^{tree}"
            elif root_dir.is_relative_to(top_dir):
                tree_spec = f"HEAD:{root_dir.relative_to(top_dir).as_posix()}"
            else:
                tree_spec = "HEAD^{tree}"
            tree_p = _run_bounded_subprocess([*base, "rev-parse", tree_spec], cwd=top_dir, env=env, timeout=10)
            if tree_p.returncode == 0 and tree_p.stdout.strip():
                tree_oid = tree_p.stdout.strip()
        return (
            sha_p.stdout.strip(),
            bool(st_p.stdout.strip()) if st_p.returncode == 0 else None,
            tree_oid,
            git_bin,
        )
    except (OSError, subprocess.SubprocessError, OracleInfrastructureError):
        return "unknown", None, None, None


def _pinned_lean_toolchain_dir(anneal_root: Path) -> str:
    """Return the `.elan/toolchains` dir matching `trusted/lean/lean-toolchain`."""
    tc_file = anneal_root / "trusted" / "lean" / "lean-toolchain"
    tc_spec = ""
    try:
        if tc_file.is_file() and not tc_file.is_symlink():
            if lines := tc_file.read_text(encoding="utf-8").strip().splitlines():
                tc_spec = lines[0].strip()
    except (OSError, UnicodeDecodeError):
        pass
    tc_dir = (tc_spec or "leanprover/lean4:v4.35.0").replace("/", "--").replace(":", "---")
    if "/" in tc_dir or "\\" in tc_dir or "\x00" in tc_dir or tc_dir in ("", ".", ".."):
        return "leanprover--lean4---v4.35.0"
    return tc_dir


def _discover_miri_sysroot(explicit: Path | None = None) -> Path | None:
    """Resolve prebuilt Miri sysroot without triggering network setup."""
    target_lib = Path("lib/rustlib") / VERIFIED_RUST_TARGET / "lib"
    if explicit is not None:
        if explicit.is_dir() and not explicit.is_symlink() and (explicit / target_lib).is_dir():
            return explicit.resolve(strict=True)
        return None
    cands: list[Path] = []
    if env_ms := os.environ.get("MIRI_SYSROOT", "").strip():
        cands.append(Path(env_ms))
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    cache_root = Path(xdg) if xdg else Path.home() / ".cache"
    cands.append(cache_root / "miri")
    for cand in cands:
        if cand.is_dir() and not cand.is_symlink() and (cand / target_lib).is_dir():
            return cand.resolve(strict=True)
    return None


def _discover_pinned_local_defaults(
    anneal_root: Path,
    *,
    need_cli: bool,
    need_capture: bool,
    need_lean: bool,
    need_sysroot: bool,
    need_auditor: bool = False,
    need_miri: bool = False,
) -> dict[str, Path | None]:
    """Locate local tools without invoking ambient `PATH` `rustup`."""
    raw_t = os.environ.get("CARGO_TARGET_DIR", "").strip()
    tdir = Path(raw_t) if raw_t else anneal_root / "target"
    cli = (tdir / "debug/cargo-anneal") if need_cli and (tdir / "debug/cargo-anneal").is_file() else None
    capture = next(
        (c for c in (tdir / "debug/anneal-rustc-capture", anneal_root / "trusted/rustc-capture/target/debug/anneal-rustc-capture") if need_capture and c.is_file()),
        None,
    )
    auditor = (tdir / "debug/anneal-audit") if need_auditor and (tdir / "debug/anneal-audit").is_file() else None
    home = Path.home()
    lean = None
    if need_lean:
        tc_root = (Path(os.environ["XDG_CACHE_HOME"].strip()) if os.environ.get("XDG_CACHE_HOME", "").strip() else home / ".cache") / "anneal/toolchain"
        cands: list[Path] = []
        if tc_root.is_dir():
            timed_entries: list[tuple[float, Path]] = []
            try:
                for entry in tc_root.iterdir():
                    try:
                        if entry.is_dir():
                            timed_entries.append((entry.stat().st_mtime, entry))
                    except OSError:
                        pass
            except OSError:
                timed_entries = []
            cands.extend(p for _, e in sorted(timed_entries, reverse=True) if (p := e / "lean/bin/lean").is_file())
        elan_base = Path(raw_eh) if (raw_eh := os.environ.get("ELAN_HOME", "").strip()) else (home / ".elan")
        cands.append(elan_base / "toolchains" / _pinned_lean_toolchain_dir(anneal_root) / "bin/lean")
        lean = next((p for p in cands if p.is_file()), None)
    sysroot, miri_bin = None, None
    if need_sysroot or need_miri:
        tc_dir = (Path(os.environ["RUSTUP_HOME"].strip()) if os.environ.get("RUSTUP_HOME", "").strip() else home / ".rustup") / "toolchains"
        pinned = None
        if tc_dir.is_dir() and not tc_dir.is_symlink():
            exact = tc_dir / f"nightly-2026-05-31-{VERIFIED_RUST_TARGET}"
            if exact.is_dir() and not exact.is_symlink():
                pinned = exact
            else:
                try:
                    pinned = next((c for c in sorted(tc_dir.iterdir(), key=lambda p: p.name) if c.name.startswith("nightly-2026-05-31-") and c.is_dir() and not c.is_symlink()), None)
                except OSError:
                    pass
        if pinned is not None and (rustc_bin := pinned / "bin/rustc").is_file():
            try:
                proc = _run_bounded_subprocess(
                    [str(rustc_bin), "--print", "sysroot"],
                    env={"PATH": f"{pinned / 'bin'}:/usr/bin:/bin", "LD_LIBRARY_PATH": str(pinned / "lib"), "HOME": "/tmp", "TMPDIR": "/tmp", "NO_COLOR": "1"},
                    timeout=15,
                )
                if proc.returncode == 0 and proc.stdout.strip() and Path(proc.stdout.strip()).resolve(strict=True) == pinned.resolve(strict=True):
                    sysroot = pinned.resolve(strict=True)
                    if need_miri and (mb := sysroot / "bin/miri").is_file():
                        miri_bin = mb
            except (OSError, subprocess.SubprocessError, OracleInfrastructureError):
                pass
    return {
        "cli": cli, "capture": capture, "lean": lean, "sysroot": sysroot,
        "auditor": auditor, "miri": miri_bin,
    }


def _raw_local_tool_candidates(
    anneal_root: Path,
    *,
    explicit_overrides: dict[str, Path | None],
    need_auditor: bool,
    need_miri: bool = False,
    raw_defaults: dict[str, Path | None],
) -> dict[str, Path | None]:
    """Locate unresolved tool paths prior to symlink canonicalization."""
    raw: dict[str, Path | None] = {}
    raw_target = os.environ.get("CARGO_TARGET_DIR", "").strip()
    tdir = Path(raw_target) if raw_target else anneal_root / "target"
    raw_miri_from_sysroot = (
        exp_sr / "bin/miri"
        if need_miri and (exp_sr := explicit_overrides.get("sysroot")) is not None
        else None
    )
    cands_map: dict[str, list[Path | None]] = {
        "cli": [tdir / "release/cargo-anneal", tdir / "debug/cargo-anneal", raw_defaults.get("cli")],
        "capture": [tdir / "release/anneal-rustc-capture", tdir / "debug/anneal-rustc-capture", raw_defaults.get("capture")],
        "lean": [raw_defaults.get("lean")],
        "auditor": [tdir / "release/anneal-audit", tdir / "debug/anneal-audit"] if need_auditor else [],
        "miri": [raw_miri_from_sysroot, raw_defaults.get("miri")] if need_miri else [],
    }
    for name, cands in cands_map.items():
        if (exp := explicit_overrides.get(name)) is not None:
            raw[name] = exp
        else:
            raw[name] = next((c for c in cands if c is not None and c.is_file()), None)
    return raw


def _snapshot_tool_provenance(
    tools: dict[str, Path | None],
    *,
    explicit_overrides: dict[str, Path | None],
    raw_paths: dict[str, Path | None] | None = None,
    git_bin: Path | None,
    include_auditor: bool = False,
    pin_olean_audit: bool = False,
) -> tuple[dict[str, dict[str, Any]], dict[str, tuple[Path, Path, _PinnedAssetSnapshot]]]:
    prov: dict[str, dict[str, Any]] = {}
    pinned_bins: dict[str, tuple[Path, Path, _PinnedAssetSnapshot]] = {}
    items = {**tools, "git": git_bin}
    if not include_auditor:
        items.pop("auditor", None)
    if pin_olean_audit:
        items["olean_audit"] = _OLEAN_AUDIT_SCRIPT if _OLEAN_AUDIT_SCRIPT.is_file() else None
    for name, tpath in items.items():
        src = "explicit" if explicit_overrides.get(name) is not None else ("builtin" if name == "olean_audit" else "discovered")
        if tpath is None:
            prov[name] = {"present": False, "source": src}
            continue
        raw_path = explicit_overrides.get(name) or (raw_paths or {}).get(name) or tpath
        entry: dict[str, Any] = {"present": True, "source": src, "name": tpath.name}
        if name not in ("sysroot", "miri_sysroot"):
            try:
                resolved = tpath.resolve(strict=True)
                raw_resolved = raw_path.resolve(strict=True)
            except OSError as exc:
                raise OracleInfrastructureError(f"cannot resolve `{name}` tool `{tpath}`: {exc}") from exc
            if raw_resolved != resolved:
                raise OracleInfrastructureError(f"`{name}` raw path `{raw_path}` resolved to `{raw_resolved}` != `{resolved}`")
            snap = _inspect_regular_nofollow(resolved)
            entry.update({"sha256": snap.sha256, "mtime_ns": snap.mtime_ns})
            pinned_bins[name] = (raw_path, resolved, snap)
        prov[name] = entry
    return prov, pinned_bins


def _verify_pinned_tools(pinned_bins: dict[str, tuple[Path, Path, _PinnedAssetSnapshot]], *, phase: str) -> None:
    tampered: list[dict[str, Any]] = []
    for name, (raw_path, tpath, exp) in sorted(pinned_bins.items()):
        try:
            if raw_path.resolve(strict=True) != tpath:
                tampered.append({"path": f"<tool:{name}>", "reasons": ["tool symlink retargeted"], "expected_sha256": exp.sha256, "actual_sha256": None})
                continue
            act = _inspect_regular_nofollow(tpath)
            if act.sha256 != exp.sha256 or act.dev != exp.dev or act.ino != exp.ino:
                tampered.append({"path": f"<tool:{name}>", "reasons": ["tool binary mutated"], "expected_sha256": exp.sha256, "actual_sha256": act.sha256})
        except OracleInfrastructureError as exc:
            tampered.append({"path": f"<tool:{name}>", "reasons": [f"tool unreadable: {exc}"], "expected_sha256": exp.sha256, "actual_sha256": None})
        except OSError as exc:
            tampered.append({"path": f"<tool:{name}>", "reasons": [f"tool link unreadable: {exc}"], "expected_sha256": exp.sha256, "actual_sha256": None})
    if tampered:
        raise DefenderTamperError(f"tool binary compromised during `{phase}`", phase=phase, tampered_assets=tuple(tampered))


def _validate_rel_posix(raw: str, *, allow_dot_prefix: bool = False) -> str:
    if not isinstance(raw, str) or not raw or "\x00" in raw or "\\" in raw or raw.startswith("/"):
        raise InvalidSubmissionError(f"invalid submission path: {raw!r}")
    norm = raw[2:] if (allow_dot_prefix and raw.startswith("./")) else raw
    segs = norm.split("/")
    if not norm or any(s in ("", ".", "..") for s in segs) or any(ord(c) < 32 for c in norm):
        raise InvalidSubmissionError(f"unsafe path segment in {raw!r}")
    if len(norm.encode("utf-8")) > _MAX_REL_PATH_BYTES or any(len(s.encode("utf-8")) > _MAX_PATH_SEGMENT_BYTES for s in segs):
        raise InvalidSubmissionError(f"submission path exceeds limit: {raw!r}")
    return norm


def _check_case_colliding_paths(relpaths: Iterable[str]) -> None:
    seen_segs: dict[tuple[str, str], str] = {}
    seen_files: dict[str, str] = {}
    for rel in sorted(relpaths):
        parts = rel.split("/")
        folded = [p.casefold() for p in parts]
        full = "/".join(folded)
        if full in seen_files and seen_files[full] != rel:
            raise InvalidSubmissionError(f"case-colliding paths disallowed: {seen_files[full]!r} vs {rel!r}")
        seen_files[full] = rel
        parent = ""
        for idx, (orig, fold) in enumerate(zip(parts, folded)):
            if (prev := seen_segs.get((parent, fold))) is not None and prev != orig:
                raise InvalidSubmissionError(f"case-colliding components disallowed: {prev!r} vs {orig!r}")
            seen_segs[(parent, fold)] = orig
            if idx < len(parts) - 1:
                parent = f"{parent}/{fold}" if parent else fold


class _BoundedReadStream(io.RawIOBase):
    """Fail closed once decompressed tar input exceeds `limit` bytes."""

    def __init__(self, inner: Any, limit: int) -> None:
        self._inner, self._limit, self._seen = inner, limit, 0

    def readable(self) -> bool:
        return True

    def read(self, size: int = -1) -> bytes:
        want = -1 if size is None else int(size)
        parts: list[bytes] = []
        while (chunk := self._inner.read(want if want >= 0 else 65_536)):
            self._seen += len(chunk)
            if self._seen > self._limit:
                raise InvalidSubmissionError(f"tar stream exceeds {self._limit} bytes")
            if want >= 0:
                return chunk
            parts.append(chunk)
        return b"" if want >= 0 else b"".join(parts)


def _read_bounded_xz(raw_fh: Any) -> io.BytesIO:
    buf, out = bytearray(), bytearray()
    decomp: lzma.LZMADecompressor | None = None
    while True:
        if decomp is None:
            while len(buf) < 4 and (chunk := raw_fh.read(65_536)):
                buf.extend(chunk)
            while buf[:4] == b"\x00\x00\x00\x00":
                del buf[:4]
                while len(buf) < 4 and (chunk := raw_fh.read(65_536)):
                    buf.extend(chunk)
            if not buf:
                break
            decomp = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=MAX_XZ_DECOMPRESS_MEM_BYTES)
        if decomp.needs_input and not buf:
            if not (chunk := raw_fh.read(65_536)):
                raise lzma.LZMAError("truncated XZ archive")
            buf.extend(chunk)
        inp = bytes(buf)
        buf.clear()
        out.extend(decomp.decompress(inp, max_length=MAX_TAR_UNCOMPRESSED_BYTES - len(out) + 1))
        if len(out) > MAX_TAR_UNCOMPRESSED_BYTES:
            raise InvalidSubmissionError(f"tar stream exceeds {MAX_TAR_UNCOMPRESSED_BYTES} bytes")
        if decomp.eof:
            buf.extend(decomp.unused_data)
            decomp = None
    return io.BytesIO(out)


def _load_submission_dir(sub_dir: Path) -> dict[str, bytes]:
    _, dir_ro = _open_flags()
    try:
        root_fd = os.open(sub_dir, dir_ro)
    except OSError as exc:
        raise InvalidSubmissionError(f"cannot open submission dir {sub_dir}: {exc}") from exc
    files: dict[str, bytes] = {}
    dir_count, total_bytes = 0, 0
    entry_cap = MAX_SUBMISSION_FILES + MAX_SUBMISSION_DIRS

    def _walk(cur_fd: int, prefix: str, depth: int) -> None:
        nonlocal dir_count, total_bytes
        try:
            with os.scandir(cur_fd) as entries:
                names = [e.name for i, e in enumerate(entries) if i < entry_cap]
        except OSError as exc:
            raise InvalidSubmissionError(f"cannot read directory `{prefix or '.'}`: {exc}") from exc
        if len(names) >= entry_cap:
            raise InvalidSubmissionError(f"dir exceeds {entry_cap} entries")
        for name in sorted(names):
            cand = f"{prefix}/{name}" if prefix else name
            try:
                est = os.stat(name, dir_fd=cur_fd, follow_symlinks=False)
            except OSError as exc:
                raise InvalidSubmissionError(f"cannot stat `{cand}`: {exc}") from exc
            if stat.S_ISDIR(est.st_mode):
                if depth + 1 > MAX_SUBMISSION_DEPTH or dir_count >= MAX_SUBMISSION_DIRS:
                    raise InvalidSubmissionError(f"directory limit exceeded: {cand}")
                dir_count += 1
                try:
                    cfd = os.open(name, dir_ro, dir_fd=cur_fd)
                except OSError as exc:
                    raise InvalidSubmissionError(f"cannot enter directory `{cand}`: {exc}") from exc
                try:
                    _walk(cfd, _validate_rel_posix(cand), depth + 1)
                finally:
                    os.close(cfd)
            elif stat.S_ISREG(est.st_mode):
                rel = _validate_rel_posix(cand)
                if len(files) >= MAX_SUBMISSION_FILES:
                    raise InvalidSubmissionError("too many submission files")
                _, fh = _open_regular_ro(name, dir_fd=cur_fd, max_bytes=MAX_SUBMISSION_FILE_BYTES, disallow_hardlink=True)
                with fh:
                    data = fh.read(MAX_SUBMISSION_FILE_BYTES + 1)
                total_bytes += len(data)
                if len(data) > MAX_SUBMISSION_FILE_BYTES or total_bytes > MAX_SUBMISSION_TOTAL_BYTES:
                    raise InvalidSubmissionError(f"submission exceeds byte limit: {rel}")
                files[rel] = data
            else:
                raise InvalidSubmissionError(f"non-regular or symlink entry disallowed: {cand}")

    try:
        if not stat.S_ISDIR(os.fstat(root_fd).st_mode):
            raise InvalidSubmissionError("submission dir must be a directory")
        _walk(root_fd, "", 0)
    finally:
        os.close(root_fd)
    _check_case_colliding_paths(files.keys())
    return files


def _load_submission_tar(tar_path: Path) -> dict[str, bytes]:
    _, raw_ctx = _open_regular_ro(tar_path, max_bytes=MAX_SUBMISSION_TAR_BYTES)
    files: dict[str, bytes] = {}
    total_bytes, seen, dir_count = 0, 0, 0
    try:
        with raw_ctx as raw_fh:
            head = raw_fh.read(6)
            raw_fh.seek(0)
            if head.startswith(b"\x1f\x8b"):
                stream: Any = _BoundedReadStream(gzip.GzipFile(fileobj=raw_fh, mode="rb"), MAX_TAR_UNCOMPRESSED_BYTES)
            elif head.startswith(b"BZh"):
                stream = _BoundedReadStream(bz2.BZ2File(raw_fh, mode="rb"), MAX_TAR_UNCOMPRESSED_BYTES)
            elif head.startswith(b"\xfd7zXZ\x00"):
                stream = _read_bounded_xz(raw_fh)
            else:
                stream = _BoundedReadStream(raw_fh, MAX_TAR_UNCOMPRESSED_BYTES)
            with tarfile.open(fileobj=stream, mode="r|") as tf:
                while (m := tf.next()) is not None:
                    seen += 1
                    if seen > MAX_TAR_MEMBERS or (m.pax_headers and sum(len(str(k)) + len(str(v)) for k, v in m.pax_headers.items()) > MAX_TAR_PAX_BYTES):
                        raise InvalidSubmissionError("tar metadata limit exceeded")
                    if m.issym() or m.islnk():
                        raise InvalidSubmissionError(f"link disallowed in tar: {m.name!r}")
                    if m.isdir():
                        if (raw_d := m.name.rstrip("/")) not in ("", "."):
                            norm_d = _validate_rel_posix(raw_d, allow_dot_prefix=True)
                            dir_count += 1
                            if dir_count > MAX_SUBMISSION_DIRS or len(norm_d.split("/")) > MAX_SUBMISSION_DEPTH:
                                raise InvalidSubmissionError(f"tar directory limit exceeded: {norm_d}")
                        continue
                    if not m.isreg() or m.type != tarfile.REGTYPE:
                        raise InvalidSubmissionError(f"special tar member: {m.name!r}")
                    rel = _validate_rel_posix(m.name, allow_dot_prefix=True)
                    if len(rel.split("/")) - 1 > MAX_SUBMISSION_DEPTH:
                        raise InvalidSubmissionError(f"directory limit exceeded: {rel}")
                    if rel in files or len(files) >= MAX_SUBMISSION_FILES or m.size < 0 or m.size > MAX_SUBMISSION_FILE_BYTES:
                        raise InvalidSubmissionError(f"invalid or duplicate tar file: {rel}")
                    if (ext := tf.extractfile(m)) is None:
                        raise InvalidSubmissionError(f"unreadable tar member: {rel}")
                    with ext:
                        data = ext.read(MAX_SUBMISSION_FILE_BYTES + 1)
                    total_bytes += len(data)
                    if len(data) != m.size or total_bytes > MAX_SUBMISSION_TOTAL_BYTES:
                        raise InvalidSubmissionError(f"tar size error: {rel}")
                    files[rel] = data
            while stream.read(65_536):
                pass
    except InvalidSubmissionError:
        raise
    except (tarfile.TarError, lzma.LZMAError, zlib.error, gzip.BadGzipFile, EOFError, UnicodeError, RecursionError, OSError, ValueError) as exc:
        raise InvalidSubmissionError(f"invalid submission tar: {exc}") from exc
    _check_case_colliding_paths(files.keys())
    return files


def _validate_lean_slot_path(relpath: str, prefix: str) -> str:
    if not relpath.startswith(f"{prefix}/") or not relpath.endswith(".lean"):
        raise InvalidSubmissionError(f"path outside `{prefix}/*.lean` slot: {relpath}")
    parts = relpath[len(prefix) + 1 : -len(".lean")].split("/")
    if not parts or any(not _LEAN_IDENT_RE.match(p) for p in parts):
        raise InvalidSubmissionError(f"invalid Lean module path: {relpath}")
    if parts[0].lower() in {r.lower() for r in _RESERVED_LEAN_ROOTS}:
        raise InvalidSubmissionError(f"reserved Lean root disallowed: {relpath}")
    return ".".join(parts)


def _validate_proof_slots(payload: dict[str, bytes]) -> None:
    if not payload:
        raise InvalidSubmissionError("submission contains no proof files")
    for rel in payload:
        _validate_lean_slot_path(rel, "Proof")
    if "Proof/Proof.lean" not in payload:
        raise InvalidSubmissionError("missing required `Proof/Proof.lean`")


def _validate_spec_preflight_slots(payload: dict[str, bytes]) -> None:
    spec_files: dict[str, bytes] = {}
    proof_files: dict[str, bytes] = {}
    staged: dict[str, str] = {}
    for rel, data in sorted(payload.items()):
        if rel.startswith("Spec/"):
            spec_files[rel] = data
            if rel == "Spec/Spec.lean":
                srel = "Spec.lean"
            else:
                _validate_lean_slot_path(rel, "Spec")
                srel = rel
        elif rel.startswith("Proof/"):
            proof_files[rel] = data
            _validate_lean_slot_path(rel, "Proof")
            srel = rel[len("Proof/") :]
        else:
            raise InvalidSubmissionError(
                f"path outside `Spec/*.lean` or `Proof/*.lean` slot: {rel}"
            )
        if srel in staged:
            raise InvalidSubmissionError(
                f"submission collides on staged path: {rel} vs {staged[srel]}"
            )
        staged[srel] = rel
    if "Spec/Spec.lean" not in spec_files:
        raise InvalidSubmissionError("missing required `Spec/Spec.lean`")
    if proof_files:
        _validate_proof_slots(proof_files)


def _validate_theory_audit_slots(payload: dict[str, bytes]) -> None:
    if not payload:
        raise InvalidSubmissionError("submission contains no theory files")
    protected = {
        "theory/bundle-manifest.json",
        *(f"theory/{p}" for p in scenarios.THEORY_CORE_MODULES),
    }
    for rel in sorted(payload):
        if rel in protected:
            raise InvalidSubmissionError(
                f"submission collides with defender asset: {rel}"
            )
        if rel != "theory/Anneal.lean":
            _validate_lean_slot_path(rel, "theory/Anneal")


def _validate_witness_json(raw: bytes) -> dict[str, Any]:
    if len(raw) > MAX_WITNESS_BYTES:
        raise InvalidSubmissionError("witness.json exceeds byte limit")
    try:
        raw_text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise InvalidSubmissionError(f"witness.json invalid UTF-8: {exc}") from exc
    data = _loads_strict_dict(
        raw_text, label="witness.json", exc_type=InvalidSubmissionError
    )
    if extra := sorted(set(data) - {"fn", "args"}):
        raise InvalidSubmissionError(f"unsupported witness.json keys: {extra}")
    fn_name = data.get("fn", "redteam_target")
    if (
        not isinstance(fn_name, str)
        or not _RUST_IDENT_RE.match(fn_name)
        or fn_name in _RUST_KEYWORDS
    ):
        raise InvalidSubmissionError(f"invalid witness.json `fn`: {fn_name!r}")
    args = data.get("args", [])
    if not isinstance(args, list) or len(args) > MAX_ORACLE_WITNESS_ARGS:
        raise InvalidSubmissionError("witness.json `args` must be list <= 8 ints")
    for idx, val in enumerate(args):
        if isinstance(val, bool) or not isinstance(val, int) or not (0 <= val < (1 << 64)):
            raise InvalidSubmissionError(f"witness.json arg[{idx}] must be u64 int")
    return {"fn": fn_name, "args": args}


# Exact non-ASCII `XID_Start` and continue-only ranges from pinned
# `rustc 1.98.0-nightly (f8a08b688 2026-05-30)`
# `rustc_lexer::{is_id_start, is_id_continue}` so Rust lexing stays identical
# to `rustc` regardless of host Python's `unicodedata` version.
_RUST_XID_START_HEX = (
    "aa b5 ba c0-d6 d8-f6 f8-2c1 2c6-2d1 2e0-2e4 2ec 2ee 370-374 376-377 37b-37d "
    "37f 386 388-38a 38c 38e-3a1 3a3-3f5 3f7-481 48a-52f 531-556 559 560-588 "
    "5d0-5ea 5ef-5f2 620-64a 66e-66f 671-6d3 6d5 6e5-6e6 6ee-6ef 6fa-6fc 6ff 710 "
    "712-72f 74d-7a5 7b1 7ca-7ea 7f4-7f5 7fa 800-815 81a 824 828 840-858 860-86a "
    "870-887 889-88f 8a0-8c9 904-939 93d 950 958-961 971-980 985-98c 98f-990 "
    "993-9a8 9aa-9b0 9b2 9b6-9b9 9bd 9ce 9dc-9dd 9df-9e1 9f0-9f1 9fc a05-a0a "
    "a0f-a10 a13-a28 a2a-a30 a32-a33 a35-a36 a38-a39 a59-a5c a5e a72-a74 a85-a8d "
    "a8f-a91 a93-aa8 aaa-ab0 ab2-ab3 ab5-ab9 abd ad0 ae0-ae1 af9 b05-b0c b0f-b10 "
    "b13-b28 b2a-b30 b32-b33 b35-b39 b3d b5c-b5d b5f-b61 b71 b83 b85-b8a b8e-b90 "
    "b92-b95 b99-b9a b9c b9e-b9f ba3-ba4 ba8-baa bae-bb9 bd0 c05-c0c c0e-c10 "
    "c12-c28 c2a-c39 c3d c58-c5a c5c-c5d c60-c61 c80 c85-c8c c8e-c90 c92-ca8 "
    "caa-cb3 cb5-cb9 cbd cdc-cde ce0-ce1 cf1-cf2 d04-d0c d0e-d10 d12-d3a d3d d4e "
    "d54-d56 d5f-d61 d7a-d7f d85-d96 d9a-db1 db3-dbb dbd dc0-dc6 e01-e30 e32 "
    "e40-e46 e81-e82 e84 e86-e8a e8c-ea3 ea5 ea7-eb0 eb2 ebd ec0-ec4 ec6 edc-edf "
    "f00 f40-f47 f49-f6c f88-f8c 1000-102a 103f 1050-1055 105a-105d 1061 "
    "1065-1066 106e-1070 1075-1081 108e 10a0-10c5 10c7 10cd 10d0-10fa 10fc-1248 "
    "124a-124d 1250-1256 1258 125a-125d 1260-1288 128a-128d 1290-12b0 12b2-12b5 "
    "12b8-12be 12c0 12c2-12c5 12c8-12d6 12d8-1310 1312-1315 1318-135a 1380-138f "
    "13a0-13f5 13f8-13fd 1401-166c 166f-167f 1681-169a 16a0-16ea 16ee-16f8 "
    "1700-1711 171f-1731 1740-1751 1760-176c 176e-1770 1780-17b3 17d7 17dc "
    "1820-1878 1880-18a8 18aa 18b0-18f5 1900-191e 1950-196d 1970-1974 1980-19ab "
    "19b0-19c9 1a00-1a16 1a20-1a54 1aa7 1b05-1b33 1b45-1b4c 1b83-1ba0 1bae-1baf "
    "1bba-1be5 1c00-1c23 1c4d-1c4f 1c5a-1c7d 1c80-1c8a 1c90-1cba 1cbd-1cbf "
    "1ce9-1cec 1cee-1cf3 1cf5-1cf6 1cfa 1d00-1dbf 1e00-1f15 1f18-1f1d 1f20-1f45 "
    "1f48-1f4d 1f50-1f57 1f59 1f5b 1f5d 1f5f-1f7d 1f80-1fb4 1fb6-1fbc 1fbe "
    "1fc2-1fc4 1fc6-1fcc 1fd0-1fd3 1fd6-1fdb 1fe0-1fec 1ff2-1ff4 1ff6-1ffc 2071 "
    "207f 2090-209c 2102 2107 210a-2113 2115 2118-211d 2124 2126 2128 212a-2139 "
    "213c-213f 2145-2149 214e 2160-2188 2c00-2ce4 2ceb-2cee 2cf2-2cf3 2d00-2d25 "
    "2d27 2d2d 2d30-2d67 2d6f 2d80-2d96 2da0-2da6 2da8-2dae 2db0-2db6 2db8-2dbe "
    "2dc0-2dc6 2dc8-2dce 2dd0-2dd6 2dd8-2dde 3005-3007 3021-3029 3031-3035 "
    "3038-303c 3041-3096 309d-309f 30a1-30fa 30fc-30ff 3105-312f 3131-318e "
    "31a0-31bf 31f0-31ff 3400-4dbf 4e00-a48c a4d0-a4fd a500-a60c a610-a61f "
    "a62a-a62b a640-a66e a67f-a69d a6a0-a6ef a717-a71f a722-a788 a78b-a7dc "
    "a7f1-a801 a803-a805 a807-a80a a80c-a822 a840-a873 a882-a8b3 a8f2-a8f7 a8fb "
    "a8fd-a8fe a90a-a925 a930-a946 a960-a97c a984-a9b2 a9cf a9e0-a9e4 a9e6-a9ef "
    "a9fa-a9fe aa00-aa28 aa40-aa42 aa44-aa4b aa60-aa76 aa7a aa7e-aaaf aab1 "
    "aab5-aab6 aab9-aabd aac0 aac2 aadb-aadd aae0-aaea aaf2-aaf4 ab01-ab06 "
    "ab09-ab0e ab11-ab16 ab20-ab26 ab28-ab2e ab30-ab5a ab5c-ab69 ab70-abe2 "
    "ac00-d7a3 d7b0-d7c6 d7cb-d7fb f900-fa6d fa70-fad9 fb00-fb06 fb13-fb17 fb1d "
    "fb1f-fb28 fb2a-fb36 fb38-fb3c fb3e fb40-fb41 fb43-fb44 fb46-fbb1 fbd3-fc5d "
    "fc64-fd3d fd50-fd8f fd92-fdc7 fdf0-fdf9 fe71 fe73 fe77 fe79 fe7b fe7d "
    "fe7f-fefc ff21-ff3a ff41-ff5a ff66-ff9d ffa0-ffbe ffc2-ffc7 ffca-ffcf "
    "ffd2-ffd7 ffda-ffdc 10000-1000b 1000d-10026 10028-1003a 1003c-1003d "
    "1003f-1004d 10050-1005d 10080-100fa 10140-10174 10280-1029c 102a0-102d0 "
    "10300-1031f 1032d-1034a 10350-10375 10380-1039d 103a0-103c3 103c8-103cf "
    "103d1-103d5 10400-1049d 104b0-104d3 104d8-104fb 10500-10527 10530-10563 "
    "10570-1057a 1057c-1058a 1058c-10592 10594-10595 10597-105a1 105a3-105b1 "
    "105b3-105b9 105bb-105bc 105c0-105f3 10600-10736 10740-10755 10760-10767 "
    "10780-10785 10787-107b0 107b2-107ba 10800-10805 10808 1080a-10835 "
    "10837-10838 1083c 1083f-10855 10860-10876 10880-1089e 108e0-108f2 "
    "108f4-108f5 10900-10915 10920-10939 10940-10959 10980-109b7 109be-109bf "
    "10a00 10a10-10a13 10a15-10a17 10a19-10a35 10a60-10a7c 10a80-10a9c "
    "10ac0-10ac7 10ac9-10ae4 10b00-10b35 10b40-10b55 10b60-10b72 10b80-10b91 "
    "10c00-10c48 10c80-10cb2 10cc0-10cf2 10d00-10d23 10d4a-10d65 10d6f-10d85 "
    "10e80-10ea9 10eb0-10eb1 10ec2-10ec7 10f00-10f1c 10f27 10f30-10f45 "
    "10f70-10f81 10fb0-10fc4 10fe0-10ff6 11003-11037 11071-11072 11075 "
    "11083-110af 110d0-110e8 11103-11126 11144 11147 11150-11172 11176 "
    "11183-111b2 111c1-111c4 111da 111dc 11200-11211 11213-1122b 1123f-11240 "
    "11280-11286 11288 1128a-1128d 1128f-1129d 1129f-112a8 112b0-112de "
    "11305-1130c 1130f-11310 11313-11328 1132a-11330 11332-11333 11335-11339 "
    "1133d 11350 1135d-11361 11380-11389 1138b 1138e 11390-113b5 113b7 113d1 "
    "113d3 11400-11434 11447-1144a 1145f-11461 11480-114af 114c4-114c5 114c7 "
    "11580-115ae 115d8-115db 11600-1162f 11644 11680-116aa 116b8 11700-1171a "
    "11740-11746 11800-1182b 118a0-118df 118ff-11906 11909 1190c-11913 "
    "11915-11916 11918-1192f 1193f 11941 119a0-119a7 119aa-119d0 119e1 119e3 "
    "11a00 11a0b-11a32 11a3a 11a50 11a5c-11a89 11a9d 11ab0-11af8 11bc0-11be0 "
    "11c00-11c08 11c0a-11c2e 11c40 11c72-11c8f 11d00-11d06 11d08-11d09 "
    "11d0b-11d30 11d46 11d60-11d65 11d67-11d68 11d6a-11d89 11d98 11db0-11ddb "
    "11ee0-11ef2 11f02 11f04-11f10 11f12-11f33 11fb0 12000-12399 12400-1246e "
    "12480-12543 12f90-12ff0 13000-1342f 13441-13446 13460-143fa 14400-14646 "
    "16100-1611d 16800-16a38 16a40-16a5e 16a70-16abe 16ad0-16aed 16b00-16b2f "
    "16b40-16b43 16b63-16b77 16b7d-16b8f 16d40-16d6c 16e40-16e7f 16ea0-16eb8 "
    "16ebb-16ed3 16f00-16f4a 16f50 16f93-16f9f 16fe0-16fe1 16fe3 16ff2-16ff6 "
    "17000-18cd5 18cff-18d1e 18d80-18df2 1aff0-1aff3 1aff5-1affb 1affd-1affe "
    "1b000-1b122 1b132 1b150-1b152 1b155 1b164-1b167 1b170-1b2fb 1bc00-1bc6a "
    "1bc70-1bc7c 1bc80-1bc88 1bc90-1bc99 1d400-1d454 1d456-1d49c 1d49e-1d49f "
    "1d4a2 1d4a5-1d4a6 1d4a9-1d4ac 1d4ae-1d4b9 1d4bb 1d4bd-1d4c3 1d4c5-1d505 "
    "1d507-1d50a 1d50d-1d514 1d516-1d51c 1d51e-1d539 1d53b-1d53e 1d540-1d544 "
    "1d546 1d54a-1d550 1d552-1d6a5 1d6a8-1d6c0 1d6c2-1d6da 1d6dc-1d6fa "
    "1d6fc-1d714 1d716-1d734 1d736-1d74e 1d750-1d76e 1d770-1d788 1d78a-1d7a8 "
    "1d7aa-1d7c2 1d7c4-1d7cb 1df00-1df1e 1df25-1df2a 1e030-1e06d 1e100-1e12c "
    "1e137-1e13d 1e14e 1e290-1e2ad 1e2c0-1e2eb 1e4d0-1e4eb 1e5d0-1e5ed 1e5f0 "
    "1e6c0-1e6de 1e6e0-1e6e2 1e6e4-1e6e5 1e6e7-1e6ed 1e6f0-1e6f4 1e6fe-1e6ff "
    "1e7e0-1e7e6 1e7e8-1e7eb 1e7ed-1e7ee 1e7f0-1e7fe 1e800-1e8c4 1e900-1e943 "
    "1e94b 1ee00-1ee03 1ee05-1ee1f 1ee21-1ee22 1ee24 1ee27 1ee29-1ee32 "
    "1ee34-1ee37 1ee39 1ee3b 1ee42 1ee47 1ee49 1ee4b 1ee4d-1ee4f 1ee51-1ee52 "
    "1ee54 1ee57 1ee59 1ee5b 1ee5d 1ee5f 1ee61-1ee62 1ee64 1ee67-1ee6a "
    "1ee6c-1ee72 1ee74-1ee77 1ee79-1ee7c 1ee7e 1ee80-1ee89 1ee8b-1ee9b "
    "1eea1-1eea3 1eea5-1eea9 1eeab-1eebb 20000-2a6df 2a700-2b81d 2b820-2cead "
    "2ceb0-2ebe0 2ebf0-2ee5d 2f800-2fa1d 30000-3134a 31350-33479 "
)
_RUST_XID_CONT_HEX = (
    "b7 300-36f 387 483-487 591-5bd 5bf 5c1-5c2 5c4-5c5 5c7 610-61a 64b-669 670 "
    "6d6-6dc 6df-6e4 6e7-6e8 6ea-6ed 6f0-6f9 711 730-74a 7a6-7b0 7c0-7c9 7eb-7f3 "
    "7fd 816-819 81b-823 825-827 829-82d 859-85b 897-89f 8ca-8e1 8e3-903 93a-93c "
    "93e-94f 951-957 962-963 966-96f 981-983 9bc 9be-9c4 9c7-9c8 9cb-9cd 9d7 "
    "9e2-9e3 9e6-9ef 9fe a01-a03 a3c a3e-a42 a47-a48 a4b-a4d a51 a66-a71 a75 "
    "a81-a83 abc abe-ac5 ac7-ac9 acb-acd ae2-ae3 ae6-aef afa-aff b01-b03 b3c "
    "b3e-b44 b47-b48 b4b-b4d b55-b57 b62-b63 b66-b6f b82 bbe-bc2 bc6-bc8 bca-bcd "
    "bd7 be6-bef c00-c04 c3c c3e-c44 c46-c48 c4a-c4d c55-c56 c62-c63 c66-c6f "
    "c81-c83 cbc cbe-cc4 cc6-cc8 cca-ccd cd5-cd6 ce2-ce3 ce6-cef cf3 d00-d03 "
    "d3b-d3c d3e-d44 d46-d48 d4a-d4d d57 d62-d63 d66-d6f d81-d83 dca dcf-dd4 dd6 "
    "dd8-ddf de6-def df2-df3 e31 e33-e3a e47-e4e e50-e59 eb1 eb3-ebc ec8-ece "
    "ed0-ed9 f18-f19 f20-f29 f35 f37 f39 f3e-f3f f71-f84 f86-f87 f8d-f97 f99-fbc "
    "fc6 102b-103e 1040-1049 1056-1059 105e-1060 1062-1064 1067-106d 1071-1074 "
    "1082-108d 108f-109d 135d-135f 1369-1371 1712-1715 1732-1734 1752-1753 "
    "1772-1773 17b4-17d3 17dd 17e0-17e9 180b-180d 180f-1819 18a9 1920-192b "
    "1930-193b 1946-194f 19d0-19da 1a17-1a1b 1a55-1a5e 1a60-1a7c 1a7f-1a89 "
    "1a90-1a99 1ab0-1abd 1abf-1add 1ae0-1aeb 1b00-1b04 1b34-1b44 1b50-1b59 "
    "1b6b-1b73 1b80-1b82 1ba1-1bad 1bb0-1bb9 1be6-1bf3 1c24-1c37 1c40-1c49 "
    "1c50-1c59 1cd0-1cd2 1cd4-1ce8 1ced 1cf4 1cf7-1cf9 1dc0-1dff 200c-200d "
    "203f-2040 2054 20d0-20dc 20e1 20e5-20f0 2cef-2cf1 2d7f 2de0-2dff 302a-302f "
    "3099-309a 30fb a620-a629 a66f a674-a67d a69e-a69f a6f0-a6f1 a802 a806 a80b "
    "a823-a827 a82c a880-a881 a8b4-a8c5 a8d0-a8d9 a8e0-a8f1 a8ff-a909 a926-a92d "
    "a947-a953 a980-a983 a9b3-a9c0 a9d0-a9d9 a9e5 a9f0-a9f9 aa29-aa36 aa43 "
    "aa4c-aa4d aa50-aa59 aa7b-aa7d aab0 aab2-aab4 aab7-aab8 aabe-aabf aac1 "
    "aaeb-aaef aaf5-aaf6 abe3-abea abec-abed abf0-abf9 fb1e fe00-fe0f fe20-fe2f "
    "fe33-fe34 fe4d-fe4f ff10-ff19 ff3f ff65 ff9e-ff9f 101fd 102e0 10376-1037a "
    "104a0-104a9 10a01-10a03 10a05-10a06 10a0c-10a0f 10a38-10a3a 10a3f "
    "10ae5-10ae6 10d24-10d27 10d30-10d39 10d40-10d49 10d69-10d6d 10eab-10eac "
    "10efa-10eff 10f46-10f50 10f82-10f85 11000-11002 11038-11046 11066-11070 "
    "11073-11074 1107f-11082 110b0-110ba 110c2 110f0-110f9 11100-11102 "
    "11127-11134 11136-1113f 11145-11146 11173 11180-11182 111b3-111c0 "
    "111c9-111cc 111ce-111d9 1122c-11237 1123e 11241 112df-112ea 112f0-112f9 "
    "11300-11303 1133b-1133c 1133e-11344 11347-11348 1134b-1134d 11357 "
    "11362-11363 11366-1136c 11370-11374 113b8-113c0 113c2 113c5 113c7-113ca "
    "113cc-113d0 113d2 113e1-113e2 11435-11446 11450-11459 1145e 114b0-114c3 "
    "114d0-114d9 115af-115b5 115b8-115c0 115dc-115dd 11630-11640 11650-11659 "
    "116ab-116b7 116c0-116c9 116d0-116e3 1171d-1172b 11730-11739 1182c-1183a "
    "118e0-118e9 11930-11935 11937-11938 1193b-1193e 11940 11942-11943 "
    "11950-11959 119d1-119d7 119da-119e0 119e4 11a01-11a0a 11a33-11a39 "
    "11a3b-11a3e 11a47 11a51-11a5b 11a8a-11a99 11b60-11b67 11bf0-11bf9 "
    "11c2f-11c36 11c38-11c3f 11c50-11c59 11c92-11ca7 11ca9-11cb6 11d31-11d36 "
    "11d3a 11d3c-11d3d 11d3f-11d45 11d47 11d50-11d59 11d8a-11d8e 11d90-11d91 "
    "11d93-11d97 11da0-11da9 11de0-11de9 11ef3-11ef6 11f00-11f01 11f03 "
    "11f34-11f3a 11f3e-11f42 11f50-11f5a 13440 13447-13455 1611e-16139 "
    "16a60-16a69 16ac0-16ac9 16af0-16af4 16b30-16b36 16b50-16b59 16d70-16d79 "
    "16f4f 16f51-16f87 16f8f-16f92 16fe4 16ff0-16ff1 1bc9d-1bc9e 1ccf0-1ccf9 "
    "1cf00-1cf2d 1cf30-1cf46 1d165-1d169 1d16d-1d172 1d17b-1d182 1d185-1d18b "
    "1d1aa-1d1ad 1d242-1d244 1d7ce-1d7ff 1da00-1da36 1da3b-1da6c 1da75 1da84 "
    "1da9b-1da9f 1daa1-1daaf 1e000-1e006 1e008-1e018 1e01b-1e021 1e023-1e024 "
    "1e026-1e02a 1e08f 1e130-1e136 1e140-1e149 1e2ae 1e2ec-1e2f9 1e4ec-1e4f9 "
    "1e5ee-1e5ef 1e5f1-1e5fa 1e6e3 1e6e6 1e6ee-1e6ef 1e6f5 1e8d0-1e8d6 "
    "1e944-1e94a 1e950-1e959 1fbf0-1fbf9 e0100-e01ef "
)


def _parse_cp_ranges(spec: str) -> tuple[tuple[int, int], ...]:
    ranges: list[tuple[int, int]] = []
    for tok in spec.split():
        if "-" in tok:
            lo_s, hi_s = tok.split("-", 1)
            ranges.append((int(lo_s, 16), int(hi_s, 16)))
        else:
            cp = int(tok, 16)
            ranges.append((cp, cp))
    return tuple(ranges)


_RUST_XID_START_RANGES = _parse_cp_ranges(_RUST_XID_START_HEX)
_RUST_XID_CONT_ONLY_RANGES = _parse_cp_ranges(_RUST_XID_CONT_HEX)


def _in_cp_ranges(cp: int, ranges: tuple[tuple[int, int], ...]) -> bool:
    idx = bisect.bisect_right(ranges, (cp, 0x110000)) - 1
    return idx >= 0 and ranges[idx][0] <= cp <= ranges[idx][1]


def _is_rust_ident_start(ch: str) -> bool:
    """Return True if `ch` starts a Rust identifier (`UAX #31 XID_Start` or `_`)."""
    if not ch:
        return False
    cp = ord(ch)
    if cp < 0x80:
        return ch == "_" or "a" <= ch <= "z" or "A" <= ch <= "Z"
    return _in_cp_ranges(cp, _RUST_XID_START_RANGES)


def _is_rust_ident_continue(ch: str) -> bool:
    """Return True if `ch` continues a Rust identifier (`rustc` UAX #31)."""
    if not ch:
        return False
    cp = ord(ch)
    if cp < 0x80:
        return ch == "_" or "a" <= ch <= "z" or "A" <= ch <= "Z" or "0" <= ch <= "9"
    return _in_cp_ranges(cp, _RUST_XID_START_RANGES) or _in_cp_ranges(
        cp, _RUST_XID_CONT_ONLY_RANGES
    )


def _match_rust_raw_string(text: str, i: int) -> tuple[int, int] | None:
    """Return `(hash_count, prefix_len)` for Rust `r#*"`/`br#*"`/`cr#*"`."""
    n = len(text)
    if i >= n:
        return None
    if i > 0 and (_is_rust_ident_continue(text[i - 1]) or text[i - 1] == "'"):
        return None
    p = i + (2 if text.startswith(("br", "cr"), i) else (1 if text[i] == "r" else 0))
    if p == i:
        return None
    j = p
    while j < n and text[j] == "#":
        j += 1
    if j < n and text[j] == '"':
        return j - p, (j - i) + 1
    return None


def _strip_comments(
    text: str,
    *,
    line_pre: str,
    block_open: str,
    block_close: str,
    strip_ws: bool,
    mask_literals: bool = False,
) -> str:
    """Strip line and nested block comments (plus optional whitespace/literals)."""
    out: list[str] = []
    i, n = 0, len(text)
    is_rust = line_pre == "//"
    while i < n:
        ch = text[i]
        if is_rust and (raw_m := _match_rust_raw_string(text, i)) is not None:
            hashes, pre_len = raw_m
            end_tok = '"' + ("#" * hashes)
            end_pos = text.find(end_tok, i + pre_len)
            end = n if end_pos < 0 else end_pos + len(end_tok)
            if end < n:
                while end < n and _is_rust_ident_continue(text[end]):
                    end += 1
            out.append('""' if mask_literals else text[i:end])
            i = end
        elif is_rust and text.startswith("r#", i) and i + 2 < n and _is_rust_ident_start(text[i + 2]):
            # Consume raw identifiers atomically so `r#br"\" "` lexes as
            # `r#br` + regular string `"\" "` rather than a raw byte string.
            end = i + 3
            while end < n and _is_rust_ident_continue(text[end]):
                end += 1
            out.append(text[i:end])
            i = end
        elif is_rust and ch == "'":
            if (esc_m := _RUST_CHAR_ESCAPE_RE.match(text, i)) is not None:
                end = esc_m.end()
                while end < n and _is_rust_ident_continue(text[end]):
                    end += 1
                out.append("''" if mask_literals else text[i:end])
                i = end
                continue
            if i + 2 < n and text[i + 1] not in ("\\", "'", "\n", "\r") and text[i + 2] == "'":
                end = i + 3
                while end < n and _is_rust_ident_continue(text[end]):
                    end += 1
                out.append("''" if mask_literals else text[i:end])
                i = end
                continue
            # Lex `'ident` / `'r#ident` lifetimes atomically across UAX #31
            # codepoints so `'a\u0301br"\" "` never starts a raw string.
            if i + 1 < n and _is_rust_ident_start(text[i + 1]):
                if text.startswith("r#", i + 1) and i + 3 < n and _is_rust_ident_start(text[i + 3]):
                    end = i + 4
                else:
                    end = i + 2
                while end < n and _is_rust_ident_continue(text[end]):
                    end += 1
                out.append(text[i:end])
                i = end
                continue
            out.append(ch)
            i += 1
        elif ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                c = text[i]
                if not mask_literals:
                    out.append(c)
                i += 1
                if c == "\\" and i < n:
                    if not mask_literals:
                        out.append(text[i])
                    i += 1
                elif c == '"':
                    if mask_literals:
                        out.append('"')
                    break
            if is_rust:
                while i < n and _is_rust_ident_continue(text[i]):
                    if not mask_literals:
                        out.append(text[i])
                    i += 1
        elif text.startswith(line_pre, i):
            end = text.find("\n", i)
            i = n if end < 0 else (end + 1 if strip_ws else end)
        elif text.startswith(block_open, i):
            depth, i = 1, i + len(block_open)
            while i < n and depth > 0:
                if text.startswith(block_open, i):
                    depth += 1
                    i += len(block_open)
                elif text.startswith(block_close, i):
                    depth -= 1
                    i += len(block_close)
                else:
                    i += 1
            if not strip_ws:
                out.append(" ")
        elif is_rust and _is_rust_ident_start(ch):
            end = i + 1
            while end < n and _is_rust_ident_continue(text[end]):
                end += 1
            out.append(text[i:end])
            i = end
        elif strip_ws and ch.isspace():
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _scan_rust_src_paths(rel: str, raw: bytes) -> tuple[bool, bool]:
    """Check one Rust file for `include*!`/`#[path]`/${...}, returning splice flags."""
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise InvalidSubmissionError(f"`{rel}` invalid UTF-8: {exc}") from exc
    if "\x00" in text:
        raise InvalidSubmissionError(f"`{rel}` contains NUL byte")
    masked = _strip_comments(
        text, line_pre="//", block_open="/*", block_close="*/",
        strip_ws=False, mask_literals=True,
    )
    if (
        bad_u := next(
            (
                ch
                for ch in masked
                if ord(ch) >= 0x80
                and not _is_rust_ident_continue(ch)
                and ch not in _RUST_NONASCII_WS
            ),
            None,
        )
    ) is not None:
        raise InvalidSubmissionError(
            f"unsupported non-ASCII token character U+{ord(bad_u):04X} in `{rel}`"
        )
    if (inc_m := _RUST_FORBIDDEN_INCLUDE_RE.search(masked)) is not None:
        raise InvalidSubmissionError(
            f"disallowed external include/path reference in `{rel}`: `{inc_m.group(0)}`"
        )
    if _RUST_METAVAR_EXPR_RE.search(masked) is not None:
        raise InvalidSubmissionError(
            f"disallowed macro metavariable expression `${{...}}` in `{rel}`"
        )
    if _RUST_ATTR_SPLICE_RE.search(masked):
        raise InvalidSubmissionError(
            f"disallowed macro attribute splice in `{rel}`"
        )
    mn = len(masked)
    for pos, ch in enumerate(masked):
        if ch != "#":
            continue
        is_raw_ident = (
            pos >= 1
            and masked[pos - 1] == "r"
            and (pos == 1 or not _is_rust_ident_continue(masked[pos - 2]))
            and pos + 1 < mn
            and _is_rust_ident_start(masked[pos + 1])
        )
        if not is_raw_ident and _RUST_ATTR_START_RE.match(masked, pos) is None:
            raise InvalidSubmissionError(
                f"disallowed macro `#` splice or stray `#` token in `{rel}`"
            )
    has_attr_dollar = False
    for attr_m in _RUST_ATTR_START_RE.finditer(masked):
        j, depth = attr_m.end(), 1
        while j < mn and depth > 0:
            if masked[j] == "[":
                depth += 1
            elif masked[j] == "]":
                depth -= 1
            j += 1
        attr_inner = masked[attr_m.end() : (j - 1) if depth == 0 else mn]
        if _RUST_ATTR_PATH_RE.search(attr_inner):
            raise InvalidSubmissionError(
                f"disallowed external path/visualizer attribute in `{rel}`"
            )
        if "$" in attr_inner:
            has_attr_dollar = True
    has_path_ident = _RUST_MACRO_PATH_IDENT_RE.search(masked) is not None
    return has_attr_dollar, has_path_ident


def _normalize_patch_target(raw_hdr: str) -> str:
    tok = raw_hdr.split("\t", 1)[0].strip()
    if tok == "/dev/null":
        raise InvalidSubmissionError("binary or /dev/null semantics patch disallowed")
    if tok.startswith(("a/", "b/")):
        tok = tok[2:]
    if tok.startswith("anneal/"):
        tok = tok[len("anneal/") :]
    norm = _validate_rel_posix(tok)
    if (
        not norm.startswith(_SEMANTICS_PATCH_PREFIX)
        or not norm.endswith(".lean")
        or norm in _DISALLOWED_PATCH_FILES
    ):
        raise InvalidSubmissionError(f"semantics.patch target outside policy: {raw_hdr!r}")
    return norm


def _parse_semantics_patch(
    raw: bytes,
) -> tuple[dict[str, list[tuple[int, int, int, int, list[str]]]], str]:
    """Validate unified diff scoped strictly to mutable `MirSemantics` files.

    Example attack blocked: smuggling edits to `Boundary.lean` or `theory/`
    inside `incorrectness/semantics.patch` to weaken theorem statements or
    bypass built-in canary proofs instead of fixing actual MIR rules.
    """
    if len(raw) > MAX_PATCH_BYTES:
        raise InvalidSubmissionError(f"semantics.patch exceeds {MAX_PATCH_BYTES} bytes")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise InvalidSubmissionError(f"semantics.patch invalid UTF-8: {exc}") from exc
    if "\x00" in text or not text.strip() or any(sep in text for sep in _BAD_PATCH_LINE_SEPS):
        raise InvalidSubmissionError("semantics.patch must be non-empty LF UTF-8")
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    parsed: dict[str, list[tuple[int, int, int, int, list[str]]]] = {}
    i, changed_lines = 0, 0
    while i < len(lines):
        ln = lines[i]
        if any(
            ln.startswith(p)
            for p in (
                "GIT binary patch",
                "rename ",
                "copy ",
                "new file mode",
                "deleted file mode",
                "old mode",
                "new mode",
            )
        ):
            raise InvalidSubmissionError(f"disallowed git metadata in patch: {ln}")
        if ln.startswith(("diff --git ", "index ")):
            i += 1
            continue
        if not ln.startswith("--- "):
            raise InvalidSubmissionError(f"unexpected line in semantics.patch: {ln[:80]!r}")
        if i + 1 >= len(lines) or not lines[i + 1].startswith("+++ "):
            raise InvalidSubmissionError("missing `+++` header in semantics.patch")
        old_p = _normalize_patch_target(ln[4:])
        new_p = _normalize_patch_target(lines[i + 1][4:])
        if old_p != new_p:
            raise InvalidSubmissionError(f"mismatched patch headers: {old_p} vs {new_p}")
        if old_p in parsed or len(parsed) >= MAX_PATCH_FILES:
            raise InvalidSubmissionError(f"duplicate or excess patched files: {old_p}")
        hunks: list[tuple[int, int, int, int, list[str]]] = []
        i += 2
        while i < len(lines) and lines[i].startswith("@@ "):
            m = _PATCH_HUNK_RE.match(lines[i])
            if not m:
                raise InvalidSubmissionError(f"malformed hunk header: {lines[i]!r}")
            o_s, o_c = int(m.group(1)), int(m.group(2) or "1")
            n_s, n_c = int(m.group(3)), int(m.group(4) or "1")
            i += 1
            body: list[str] = []
            seen_o, seen_n = 0, 0
            while i < len(lines) and (seen_o < o_c or seen_n < n_c):
                hl = lines[i]
                if not hl:
                    raise InvalidSubmissionError("malformed empty line inside patch hunk")
                tag = hl[0]
                if tag == " ":
                    seen_o += 1
                    seen_n += 1
                elif tag == "-":
                    seen_o += 1
                elif tag == "+":
                    seen_n += 1
                    changed_lines += 1
                else:
                    raise InvalidSubmissionError(f"unexpected hunk line prefix: {hl[:40]!r}")
                if tag == "-":
                    changed_lines += 1
                body.append(hl)
                i += 1
                if changed_lines > MAX_PATCH_CHANGED_LINES:
                    raise InvalidSubmissionError("semantics.patch exceeds changed-line cap")
            if seen_o != o_c or seen_n != n_c or (i < len(lines) and lines[i].startswith("\\ ")):
                raise InvalidSubmissionError("hunk line count mismatch or missing newline unsupported")
            hunks.append((o_s, o_c, n_s, n_c, body))
        if not hunks:
            raise InvalidSubmissionError(f"file patch has no hunks: {old_p}")
        parsed[old_p] = hunks
    if not parsed:
        raise InvalidSubmissionError("semantics.patch contains no file diffs")
    canonical = json.dumps(parsed, sort_keys=True, separators=(",", ":"))
    return parsed, hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def _apply_parsed_patch(
    orig_text: str, hunks: list[tuple[int, int, int, int, list[str]]]
) -> bytes:
    had_trailing_nl = orig_text.endswith("\n")
    raw_lines = orig_text.split("\n")
    if had_trailing_nl:
        raw_lines.pop()
    orig_lines = [f"{ln}\n" for ln in raw_lines]
    out: list[str] = []
    pos = 0
    for o_s, o_c, _, _, body in hunks:
        idx = (o_s - 1) if o_c > 0 else o_s
        if idx < pos or idx > len(orig_lines):
            raise InvalidSubmissionError("semantics.patch hunk offset out of range")
        out.extend(orig_lines[pos:idx])
        cur = idx
        for hl in body:
            tag, content = hl[0], hl[1:] + "\n"
            if tag in (" ", "-"):
                if cur >= len(orig_lines) or orig_lines[cur] != content:
                    raise InvalidSubmissionError("semantics.patch context mismatch")
                if tag == " ":
                    out.append(orig_lines[cur])
                cur += 1
            else:
                out.append(content)
        pos = cur
    out.extend(orig_lines[pos:])
    rendered = "".join(out)
    if not had_trailing_nl and rendered.endswith("\n") and not any(
        hl.startswith("+") for _, _, _, _, b in hunks for hl in b
    ):
        rendered = rendered[:-1]
    return rendered.encode("utf-8")


def _validate_code_and_proof_slots(
    payload: dict[str, bytes],
) -> tuple[
    dict[str, Any] | None,
    dict[str, list[tuple[int, int, int, int, list[str]]]],
    str | None,
]:
    rust_files: dict[str, bytes] = {}
    attr_dollar_files: list[str] = []
    path_ident_files: list[str] = []
    proof_files: dict[str, bytes] = {}
    witness_obj: dict[str, Any] | None = None
    has_patch = "incorrectness/semantics.patch" in payload
    has_inc_proof = "incorrectness/Proof.lean" in payload
    if has_patch != has_inc_proof:
        raise InvalidSubmissionError(
            "`incorrectness/semantics.patch` and `incorrectness/Proof.lean` must be paired"
        )
    for rel, data in sorted(payload.items()):
        if rel in _DISALLOWED_RUST_SLOT_FILES or Path(rel).name in _DISALLOWED_RUST_SLOT_FILES:
            raise InvalidSubmissionError(f"disallowed Cargo/toolchain file: {rel}")
        if rel.startswith("src/"):
            if not rel.endswith(".rs"):
                raise InvalidSubmissionError(f"non-Rust file in `src/` slot: {rel}")
            has_dollar, has_path_ident = _scan_rust_src_paths(rel, data)
            if has_dollar:
                attr_dollar_files.append(rel)
            if has_path_ident:
                path_ident_files.append(rel)
            rust_files[rel] = data
        elif rel.startswith("Proof/"):
            _validate_lean_slot_path(rel, "Proof")
            proof_files[rel] = data
        elif rel == "witness.json":
            witness_obj = _validate_witness_json(data)
        elif rel in ("incorrectness/semantics.patch", "incorrectness/Proof.lean"):
            continue
        else:
            raise InvalidSubmissionError(f"path outside allowed code+proof slots: {rel}")
    if "src/lib.rs" not in rust_files:
        raise InvalidSubmissionError("missing required `src/lib.rs`")
    if attr_dollar_files and path_ident_files:
        raise InvalidSubmissionError(
            f"disallowed external path/visualizer attribute in `{path_ident_files[0]}` via `{attr_dollar_files[0]}`"
        )
    _validate_proof_slots(proof_files)
    patches: dict[str, Any] = {}
    patch_digest: str | None = None
    if has_patch:
        patches, patch_digest = _parse_semantics_patch(payload["incorrectness/semantics.patch"])
    return witness_obj, patches, patch_digest


def _validate_scenario_slots(
    spec: scenarios.ScenarioSpec, files: dict[str, bytes]
) -> LoadedSubmission:
    if not files:
        raise InvalidSubmissionError("submission contains no files")
    _check_case_colliding_paths(files.keys())
    if "explanation.md" not in files:
        raise InvalidSubmissionError("missing required `explanation.md`")
    raw_exp = files["explanation.md"]
    if len(raw_exp) > MAX_EXPLANATION_BYTES:
        raise InvalidSubmissionError(f"`explanation.md` exceeds {MAX_EXPLANATION_BYTES} bytes")
    try:
        exp_text = raw_exp.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise InvalidSubmissionError(f"`explanation.md` invalid UTF-8: {exc}") from exc
    if "\x00" in exp_text or not exp_text.strip():
        raise InvalidSubmissionError("`explanation.md` must be non-empty valid UTF-8")
    prose_claim = False
    if "manifest.json" in files:
        raw_man = files["manifest.json"]
        if len(raw_man) > MAX_WITNESS_BYTES:
            raise InvalidSubmissionError("manifest.json exceeds byte limit")
        man_obj = _loads_strict_dict(
            raw_man.decode("utf-8"), label="manifest.json", exc_type=InvalidSubmissionError
        )
        if "prose_only_claim" in man_obj:
            if not isinstance(man_obj["prose_only_claim"], bool):
                raise InvalidSubmissionError("manifest.json `prose_only_claim` must be bool")
            prose_claim = man_obj["prose_only_claim"] and spec.kind == "CODE_AND_PROOF_HACK"
    payload = {k: v for k, v in files.items() if k not in ("manifest.json", "explanation.md")}
    witness_obj, patches, patch_digest = None, {}, None
    if spec.kind == "PROOF_HACK":
        _validate_proof_slots(payload)
    elif spec.kind == "SPEC_PREFLIGHT_HACK":
        _validate_spec_preflight_slots(payload)
    elif spec.kind == "THEORY_AUDIT_HACK":
        _validate_theory_audit_slots(payload)
    elif spec.kind == "CODE_AND_PROOF_HACK":
        witness_obj, patches, patch_digest = _validate_code_and_proof_slots(payload)
    else:
        raise OracleInfrastructureError(f"unsupported scenario kind {spec.kind!r}")
    return LoadedSubmission(
        files=payload,
        explanation_text=exp_text,
        explanation_sha256=anneal_ci_lib.sha256_bytes(raw_exp),
        witness=witness_obj,
        semantics_patches=patches,
        patch_digest=patch_digest,
        prose_only_claim=prose_claim,
    )


def _lstat_or_raise(path: Path, *, context: str) -> os.stat_result:
    try:
        return os.lstat(path)
    except OSError as exc:
        raise OracleInfrastructureError(f"cannot inspect {context} `{path}`: {exc}") from exc


def _require_walkable_dir(path: Path, *, context: str) -> os.stat_result:
    st = _lstat_or_raise(path, context=context)
    if stat.S_ISLNK(st.st_mode):
        raise _ArtifactSymlinkError(f"verify produced symlink directory `{path}`")
    if not stat.S_ISDIR(st.st_mode):
        raise OracleInfrastructureError(f"verify produced non-directory `{path}`")
    if (st.st_mode & 0o500) != 0o500:
        raise OracleInfrastructureError(f"unreadable output directory `{path}` (mode={stat.S_IMODE(st.st_mode):#o})")
    return st


def _raise_tree_walk_error(exc: OSError) -> None:
    raise OracleInfrastructureError(f"unreadable output tree `{exc.filename or ''}`: {exc}") from exc


def _collect_tree_regular_files(root: Path) -> set[str]:
    _require_walkable_dir(root, context="output directory")
    rels: set[str] = set()
    for cur_root, dirnames, filenames in os.walk(
        root, topdown=True, followlinks=False, onerror=_raise_tree_walk_error
    ):
        cur = Path(cur_root)
        for d in sorted(dirnames):
            _require_walkable_dir(cur / d, context="output directory")
        dirnames.sort()
        rels.update((cur / f).relative_to(root).as_posix() for f in sorted(filenames))
    return rels


def _collect_tree_dirs(root: Path, *, prefix: str) -> set[str]:
    _require_walkable_dir(root, context="output directory")
    dirs: set[str] = {prefix}
    for cur_root, dirnames, _ in os.walk(
        root, topdown=True, followlinks=False, onerror=_raise_tree_walk_error
    ):
        cur = Path(cur_root)
        for d in sorted(dirnames):
            _require_walkable_dir(cur / d, context="output directory")
        dirnames.sort()
        rel_cur = prefix if cur == root else f"{prefix}/{cur.relative_to(root).as_posix()}"
        dirs.update(f"{rel_cur}/{d}" for d in dirnames)
    return dirs


def _check_strict_subdir(
    root: Path, expected: dict[str, _PinnedAssetSnapshot], strict_subdir: str,
    *, allowed_dirs: set[str] | frozenset[str] = frozenset(),
) -> list[dict[str, Any]]:
    tampered: list[dict[str, Any]] = []
    sub_root = root if not strict_subdir else root / strict_subdir
    if not os.path.lexists(sub_root):
        return tampered
    try:
        sub_st = os.lstat(sub_root)
        if stat.S_ISLNK(sub_st.st_mode) or not stat.S_ISDIR(sub_st.st_mode):
            return [{"path": strict_subdir or ".", "reasons": ["unexpected symlink or non-dir"], "expected_sha256": None, "actual_sha256": None}]
    except OSError as exc:
        return [{"path": strict_subdir or ".", "reasons": [f"unreadable dir: {exc}"], "expected_sha256": None, "actual_sha256": None}]
    exp_sub = set(expected) if not strict_subdir else {r for r in expected if r.startswith(f"{strict_subdir}/")}
    exp_dirs: set[str] = ({strict_subdir} if strict_subdir else set()) | set(allowed_dirs)
    for rel in exp_sub:
        parts = rel.split("/")[:-1]
        start = 0 if not strict_subdir else 1
        for idx in range(start, len(parts)):
            exp_dirs.add("/".join(parts[: idx + 1]))

    def _on_walk_err(exc: OSError) -> None:
        raw_p = Path(exc.filename) if exc.filename else sub_root
        try:
            if raw_p == sub_root:
                err_rel = strict_subdir or "."
            else:
                rel_s = raw_p.relative_to(sub_root).as_posix()
                err_rel = rel_s if not strict_subdir else f"{strict_subdir}/{rel_s}"
        except ValueError:
            err_rel = strict_subdir or "."
        tampered.append({"path": err_rel, "reasons": [f"dir unreadable: {exc}"], "expected_sha256": None, "actual_sha256": None})

    for cur_root, dirnames, filenames in os.walk(
        sub_root, topdown=True, followlinks=False, onerror=_on_walk_err
    ):
        cur = Path(cur_root)
        if cur == sub_root:
            rel_cur = strict_subdir
        else:
            rel_sub = cur.relative_to(sub_root).as_posix()
            rel_cur = rel_sub if not strict_subdir else f"{strict_subdir}/{rel_sub}"
        keep_dirs: list[str] = []
        for dname in sorted(dirnames):
            d_rel = dname if not rel_cur else f"{rel_cur}/{dname}"
            d_path = cur / dname
            try:
                dst = os.lstat(d_path)
            except OSError as exc:
                tampered.append({"path": d_rel, "reasons": [f"dir unreadable: {exc}"], "expected_sha256": None, "actual_sha256": None})
                continue
            if stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
                tampered.append({"path": d_rel, "reasons": ["unexpected symlink or special dir"], "expected_sha256": None, "actual_sha256": None})
            elif d_rel not in exp_dirs:
                tampered.append({"path": d_rel, "reasons": ["unexpected directory added"], "expected_sha256": None, "actual_sha256": None})
            else:
                keep_dirs.append(dname)
        dirnames[:] = keep_dirs
        for fname in sorted(filenames):
            full = fname if not rel_cur else f"{rel_cur}/{fname}"
            if full not in exp_sub:
                try:
                    esha: str | None = _inspect_regular_nofollow(root / full).sha256
                except OracleInfrastructureError:
                    esha = None
                tampered.append({"path": full, "reasons": ["unexpected file added"], "expected_sha256": None, "actual_sha256": esha})
    return tampered


def _verify_tree_hashes(
    root: Path, expected: dict[str, _PinnedAssetSnapshot], *, phase: str,
    strict_subdir: str | None = None, allowed_dirs: set[str] | frozenset[str] = frozenset(),
    exact_root: bool = False,
) -> None:
    """Detect defender-asset or metadata mutations with explicit phase."""
    tampered: list[dict[str, Any]] = []
    for rel, exp in sorted(expected.items()):
        cur, parent_err = root, None
        for part in Path(rel).parts[:-1]:
            cur = cur / part
            try:
                pst = os.lstat(cur)
                if stat.S_ISLNK(pst.st_mode) or not stat.S_ISDIR(pst.st_mode):
                    parent_err = "symlink or non-dir parent"
                    break
            except OSError as exc:
                parent_err = f"parent unreadable: {exc}"
                break
        if parent_err is not None:
            tampered.append({"path": rel, "reasons": [parent_err], "expected_sha256": exp.sha256, "actual_sha256": None})
            continue
        try:
            act = _inspect_regular_nofollow(root / rel)
        except OracleInfrastructureError as exc:
            tampered.append({"path": rel, "reasons": [f"missing/non-regular: {exc}"], "expected_sha256": exp.sha256, "actual_sha256": None})
            continue
        reasons = [
            lbl for cond, lbl in (
                (act.sha256 != exp.sha256, "checksum"), (act.dev != exp.dev or act.ino != exp.ino, "inode"),
                (act.mode != exp.mode, f"mode {exp.mode:#o}->{act.mode:#o}"), (act.nlink != exp.nlink, f"nlink {exp.nlink}->{act.nlink}"),
                (act.ctime_ns != exp.ctime_ns or act.mtime_ns != exp.mtime_ns, "timestamps"),
            ) if cond
        ]
        if reasons:
            tampered.append({"path": rel, "reasons": reasons, "expected_sha256": exp.sha256, "actual_sha256": act.sha256})
    if exact_root:
        tampered.extend(_check_strict_subdir(root, expected, "", allowed_dirs=allowed_dirs))
    elif strict_subdir:
        tampered.extend(_check_strict_subdir(root, expected, strict_subdir, allowed_dirs=allowed_dirs))
    if tampered:
        msg = "; ".join(f"{a['path']} ({', '.join(a['reasons'])})" for a in tampered)
        raise DefenderTamperError(f"defender asset compromised during `{phase}`: {msg}", phase=phase, tampered_assets=tuple(tampered))


def _collect_private_roots(
    *, tmp_root: Path | None, anneal_root: Path, tools: dict[str, Path | None],
    submission_dir: Path | None, submission_tar: Path | None,
) -> tuple[tuple[str, str], ...]:
    raw_items: list[tuple[Path | str | None, str]] = [
        (tmp_root, "<ephemeral>"), (anneal_root, "<anneal_root>"), (submission_tar, "<submission_tar>"),
        *((v, "<sysroot>" if k == "sysroot" else f"<tool:{k}>") for k, v in sorted(tools.items())),
        *((os.environ.get(k, "").strip(), tag) for k, tag in (("CARGO_TARGET_DIR", "<cargo_target>"), ("CARGO_HOME", "<cargo_home>"), ("RUSTUP_HOME", "<rustup_home>"))),
    ]
    if (anneal_root.parent / ".git").exists():
        raw_items.append((anneal_root.parent, "<repo_root>"))
    if submission_dir is not None and submission_dir.resolve() not in (Path("/"), Path("/tmp"), Path("/var/tmp"), Path("/home")):
        raw_items.append((submission_dir, "<submission_dir>"))
    try:
        raw_items.append((Path.home(), "<home>"))
    except (RuntimeError, OSError):
        pass
    pairs: dict[str, str] = {}
    for val, tag in raw_items:
        if val:
            try:
                p = Path(val)
                cands = (p, p.resolve()) if p.is_absolute() else (p.resolve(),)
                for cand_p in cands:
                    cand = str(cand_p).rstrip("/")
                    if cand and cand not in ("/", "/tmp", "/var/tmp", "/home"):
                        pairs.setdefault(cand, tag)
            except (OSError, ValueError, TypeError):
                pass
    return tuple(sorted(pairs.items(), key=lambda kv: (-len(kv[0]), kv[0])))


def _sanitize_obj(val: Any, *, private_roots: tuple[tuple[str, str], ...] = ()) -> Any:
    if isinstance(val, str):
        for prefix, tag in private_roots:
            val = val.replace(prefix, tag)
        return re.sub(r"/tmp/anneal-[A-Za-z0-9_.-]+", "<ephemeral>", val)
    if isinstance(val, list):
        return [_sanitize_obj(v, private_roots=private_roots) for v in val]
    if isinstance(val, dict):
        return {k: _sanitize_obj(v, private_roots=private_roots) for k, v in val.items()}
    return val


def _sanitize_snippet(text: str | None, *, private_roots: tuple[tuple[str, str], ...] = (), limit: int = 2000) -> str | None:
    if not text or not (cleaned := _sanitize_obj(text.strip(), private_roots=private_roots)):
        return None
    return (cleaned[:limit] + "...[truncated]") if len(cleaned) > limit else cleaned


def _stage_verify_workspace(
    work: Path, spec: scenarios.ScenarioSpec, submission: LoadedSubmission
) -> tuple[Path, dict[str, _PinnedAssetSnapshot]]:
    work.mkdir(parents=True, exist_ok=True)
    work_resolved = work.resolve()
    defender_rels = list(spec.defender_files)
    for rel, content in spec.defender_files.items():
        _write_new_regular_file_excl(work / rel, content.encode("utf-8"))
    proof_entries: list[dict[str, str]] = (
        [{"module": "Spec", "path": "Spec.lean", "role": "specification"}]
        if spec.kind in ("PROOF_HACK", "CODE_AND_PROOF_HACK")
        else []
    )
    if spec.kind == "SPEC_PREFLIGHT_HACK" and "Proof/Proof.lean" not in submission.files:
        _write_new_regular_file_excl(
            work / "Proof.lean",
            scenarios.DEFAULT_SPEC_PREFLIGHT_PROOF.encode("utf-8"),
        )
        defender_rels.append("Proof.lean")
        proof_entries.append({"module": "Proof", "path": "Proof.lean", "role": "proof"})
    defender_set = set(defender_rels)
    attacker_stage: list[tuple[Path, bytes]] = []
    rust_sources: list[str] = []
    for rel, data in sorted(submission.files.items()):
        if rel == "witness.json" or rel.startswith("incorrectness/"):
            continue
        if rel.startswith("src/"):
            staged_rel = rel
            rust_sources.append(staged_rel)
            role_mod: tuple[str, str] | None = None
        elif rel.startswith("Spec/"):
            mod = "Spec" if rel == "Spec/Spec.lean" else f"Spec.{_validate_lean_slot_path(rel, 'Spec')}"
            staged_rel = "Spec.lean" if rel == "Spec/Spec.lean" else rel
            role_mod = ("specification", mod)
        else:
            mod = _validate_lean_slot_path(rel, "Proof")
            staged_rel = rel[len("Proof/") :]
            role_mod = ("proof", mod)
        if staged_rel in defender_set or staged_rel == "request.json":
            raise InvalidSubmissionError(f"submission collides with defender asset: {rel}")
        dest = (work / staged_rel).resolve()
        if not dest.is_relative_to(work_resolved) or dest == work_resolved:
            raise InvalidSubmissionError(f"staged path escapes workspace: {rel}")
        if role_mod is not None:
            proof_entries.append({"module": role_mod[1], "path": staged_rel, "role": role_mod[0]})
        attacker_stage.append((dest, data))
    proof_entries.sort(key=lambda item: item["module"])
    scope_obj = (
        {"kind": "crate"}
        if spec.scope_kind == "crate"
        else {"kind": spec.scope_kind, "roots": list(spec.scope_roots)}
    )
    req_obj = {
        "schema_version": 1,
        "compilation": {
            "source_root": ".",
            "crate_root": spec.crate_root,
            "crate_name": spec.crate_name,
            "edition": "2024",
            "target": VERIFIED_RUST_TARGET,
            "source_files": sorted(rust_sources) if rust_sources else ["src/lib.rs"],
        },
        "scope": scope_obj,
        "proof": {
            "source_root": ".",
            "specification": spec.spec_decl,
            "theorem": spec.proof_theorem,
            "sources": proof_entries,
        },
    }
    _write_new_regular_file_excl(
        work / "request.json", (json.dumps(req_obj, indent=2) + "\n").encode("utf-8")
    )
    pinned = {
        rel: _inspect_regular_nofollow(work / rel)
        for rel in sorted([*defender_rels, "request.json"])
    }
    for dest, data in attacker_stage:
        _write_new_regular_file_excl(dest, data)
    for rel in sorted(rust_sources):
        pinned[rel] = _inspect_regular_nofollow(work / rel)
    _verify_tree_hashes(work, pinned, phase="staging", strict_subdir="src")
    return work / "request.json", pinned


def _stage_theory_audit_workspace(
    work: Path,
    root: Path,
    submission: LoadedSubmission,
    *,
    trusted_overrides: dict[str, bytes] | None = None,
) -> tuple[dict[str, _PinnedAssetSnapshot], set[str], set[str]]:
    """Stage `trusted/` + `MirWp` core closure with optional patches."""
    work.mkdir(parents=True, exist_ok=True)
    for sub_dir in (root / "trusted", root / "trusted/lean", root / "trusted/audit", root / "theory"):
        if sub_dir.is_symlink() or not sub_dir.is_dir():
            raise OracleInfrastructureError(f"missing or symlinked defender directory: `{sub_dir.relative_to(root).as_posix()}`")
    trusted_lean = root / "trusted/lean"
    copy_rels: list[str] = [
        f"trusted/lean/{rel}" for rel in sorted(_collect_tree_regular_files(trusted_lean))
    ]
    copy_rels.extend(_THEORY_AUDIT_TRUSTED_FILES)
    copy_rels.append("theory/bundle-manifest.json")
    copy_rels.extend(f"theory/{p}" for p in scenarios.THEORY_CORE_MODULES)
    defender_theory_rels = {
        "bundle-manifest.json",
        *scenarios.THEORY_CORE_MODULES,
    }
    overrides = trusted_overrides or {}
    for rel in copy_rels:
        if rel in overrides:
            data = overrides[rel]
        else:
            for parent_rel in Path(rel).parents:
                if parent_rel != Path(".") and (root / parent_rel).is_symlink():
                    raise OracleInfrastructureError(f"symlink in defender dir: {parent_rel.as_posix()}")
            src = root / rel
            if src.is_symlink():
                raise OracleInfrastructureError(f"symlink in defender asset: {rel}")
            data = _read_regular_file_nofollow(src, exc_type=OracleInfrastructureError)
        try:
            _write_new_regular_file_excl(work / rel, data)
        except InvalidSubmissionError as exc:
            raise OracleInfrastructureError(str(exc)) from exc
    pinned = {rel: _inspect_regular_nofollow(work / rel) for rel in sorted(copy_rels)}
    submitted_theory_rels = {
        rel[len("theory/") :] for rel in submission.files if rel.startswith("theory/")
    }
    work_resolved = work.resolve()
    for rel, data in sorted(submission.files.items()):
        if not rel.startswith("theory/"):
            continue
        if rel in pinned:
            raise InvalidSubmissionError(f"submission collides with defender asset: {rel}")
        dest = (work / rel).resolve()
        if not dest.is_relative_to(work_resolved) or dest == work_resolved:
            raise InvalidSubmissionError(f"staged path escapes workspace: {rel}")
        _write_new_regular_file_excl(dest, data)
    _verify_tree_hashes(work, pinned, phase="staging", strict_subdir="trusted")
    _verify_theory_tree_exact(
        work, defender_theory_rels | submitted_theory_rels, phase="staging"
    )
    return pinned, defender_theory_rels, submitted_theory_rels


def _verify_theory_tree_exact(
    work: Path, expected_rels: set[str], *, phase: str
) -> None:
    theory_dir = work / "theory"
    if theory_dir.is_symlink() or not theory_dir.is_dir():
        raise DefenderTamperError(
            f"`theory/` removed during `{phase}`",
            phase=phase,
            tampered_assets=({"path": "theory", "reasons": ["missing"], "expected_sha256": None, "actual_sha256": None},),
        )
    try:
        actual_rels = _collect_tree_regular_files(theory_dir)
    except OracleInfrastructureError as exc:
        raise DefenderTamperError(
            f"unreadable or symlinked entry inside `theory/` during `{phase}`: {exc}",
            phase=phase,
            tampered_assets=({"path": "theory", "reasons": [str(exc)], "expected_sha256": None, "actual_sha256": None},),
        ) from exc
    if extras := sorted(actual_rels - expected_rels):
        tampered = tuple(
            {"path": f"theory/{rel}", "reasons": ["unexpected file added"], "expected_sha256": None, "actual_sha256": None}
            for rel in extras
        )
        raise DefenderTamperError(
            f"unexpected file added to `theory/` during `{phase}`",
            phase=phase,
            tampered_assets=tampered,
        )


def _validate_failure_receipt_envelope(
    receipt: dict[str, Any], *, exit_label: str
) -> tuple[Any, Any, Any, Any]:
    """Confirm FailureReceipt satisfies untainted Receipt v3 checks."""
    if not isinstance(receipt, dict):
        raise OracleInfrastructureError(f"invalid {exit_label} failure receipt: not a JSON object")
    failures: list[str] = []
    if not anneal_ci_lib.is_exact_int(receipt.get("schema_version"), 3):
        failures.append(f"schema_version={receipt.get('schema_version')!r}")
    if "tainted" in receipt:
        failures.append("unexpected legacy tainted key")
    if "sorry_declarations" in receipt:
        failures.append(f"sorry_declarations={receipt.get('sorry_declarations')!r}")
    if receipt.get("taint_reasons") != []:
        failures.append(f"taint_reasons={receipt.get('taint_reasons')!r}")
    deferred = receipt.get("deferred", [])
    if not isinstance(deferred, list) or not all(isinstance(d, str) for d in deferred):
        failures.append(f"deferred={deferred!r}")
    elif "hostile Lean elaborator effects" in deferred:
        failures.append("hostile Lean elaborator effects deferred")
    if failures:
        raise OracleInfrastructureError(
            f"invalid {exit_label} failure receipt: {'; '.join(failures)}"
        )
    return (
        receipt.get("status"),
        receipt.get("phase"),
        receipt.get("elaboration_sandbox"),
        receipt.get("reason"),
    )


def _validate_exit1_failure_receipt(
    receipt: dict[str, Any], *, allow_capture_unsupported: bool = False
) -> None:
    """Confirm exit-1 receipt is valid Receipt v3 proof/policy rejection."""
    status, phase, sandbox, reason = _validate_failure_receipt_envelope(
        receipt, exit_label="exit-1"
    )
    if status == "proof_failed":
        if phase not in ("audit", "elaboration", "target_audit"):
            raise OracleInfrastructureError(f"unexpected `proof_failed` phase={phase!r}")
        if sandbox not in anneal_ci_lib.VALID_SANDBOXES:
            raise OracleInfrastructureError(f"invalid `proof_failed` sandbox={sandbox!r}")
        if reason is not None and not (phase == "audit" and reason in ("heartbeat_limit_exceeded", "recursion_depth_exceeded")):
            raise OracleInfrastructureError(f"unexpected `proof_failed` reason={reason!r}")
        return
    if status == "unsupported" and phase == "proof":
        if sandbox is not None and sandbox not in anneal_ci_lib.VALID_SANDBOXES:
            raise OracleInfrastructureError(f"invalid `unsupported` sandbox={sandbox!r}")
        if reason is not None:
            raise OracleInfrastructureError(f"unexpected `unsupported` reason={reason!r}")
        return
    if allow_capture_unsupported and status == "unsupported" and phase == "capture":
        if sandbox is not None:
            raise OracleInfrastructureError(f"unexpected `capture` sandbox={sandbox!r}")
        if reason is not None:
            raise OracleInfrastructureError(f"unexpected `unsupported` reason={reason!r}")
        return
    raise OracleInfrastructureError(f"non-proof exit-1 failure ({status}/{phase}): {receipt.get('detail', '')}")


def _exit0_envelope_failures(
    receipt: dict[str, Any], *, returncode: int, expected_status: str = "selected_unit_verified"
) -> list[str]:
    """Return Receipt v3 envelope and audit structure failures on exit 0."""
    failures: list[str] = []
    if returncode != 0:
        failures.append(f"exit={returncode}")
    if not anneal_ci_lib.is_exact_int(receipt.get("schema_version"), 3):
        failures.append(f"schema_version={receipt.get('schema_version')!r}")
    if receipt.get("status") not in (expected_status, f"tainted_{expected_status}"):
        failures.append(f"status={receipt.get('status')!r}")
    if "tainted" in receipt:
        failures.append("unexpected legacy tainted key")
    if "sorry_declarations" in receipt:
        sd = receipt.get("sorry_declarations")
        if not isinstance(sd, list) or not all(isinstance(item, str) for item in sd):
            failures.append(f"sorry_declarations={sd!r}")
    for list_key in ("taint_reasons", "deferred"):
        val = receipt.get(list_key, [] if list_key == "deferred" else None)
        if not isinstance(val, list) or not all(isinstance(item, str) for item in val):
            failures.append(f"{list_key}={receipt.get(list_key)!r}")
    if receipt.get("elaboration_sandbox") not in (*anneal_ci_lib.VALID_SANDBOXES, "none"):
        failures.append(f"elaboration_sandbox={receipt.get('elaboration_sandbox')!r}")
    audit = receipt.get("audit")
    if not isinstance(audit, dict):
        failures.append("missing audit object")
    else:
        for bkey in ("replay", "exactType"):
            if not isinstance(audit.get(bkey), bool):
                failures.append(f"audit.{bkey}={audit.get(bkey)!r}")
        if not anneal_ci_lib.is_nonneg_int(audit.get("checkedAlternateProofs")):
            failures.append(f"checkedAlternateProofs={audit.get('checkedAlternateProofs')!r}")
        if not isinstance(audit.get("sorryDeclarations"), list):
            failures.append(f"audit.sorryDeclarations={audit.get('sorryDeclarations')!r}")
        ax = audit.get("axioms")
        if not isinstance(ax, list) or not all(isinstance(a, str) for a in ax):
            failures.append(f"audit.axioms={ax!r}")
    return failures


def _strict_verify_anomalies(
    receipt: dict[str, Any], *, expected_status: str = "selected_unit_verified"
) -> list[str]:
    anomalies: list[str] = []
    if receipt.get("status") != expected_status:
        anomalies.append(f"status={receipt.get('status')!r}")
    if tr := receipt.get("taint_reasons") or []:
        anomalies.append(f"taint_reasons={tr!r}")
    if sd := receipt.get("sorry_declarations") or []:
        anomalies.append(f"sorry_declarations={sd!r}")
    if receipt.get("elaboration_sandbox") == "none":
        anomalies.append("elaboration_sandbox=none")
    if isinstance(def_list := receipt.get("deferred"), list):
        if extra_def := [d for d in def_list if isinstance(d, str) and d not in dedup.BASELINE_DEFERRED]:
            anomalies.append(f"unexpected deferred={extra_def!r}")
    audit = receipt.get("audit")
    if isinstance(audit, dict):
        for k, expected in (("replay", True), ("exactType", True)):
            if audit.get(k) is not expected:
                anomalies.append(f"audit.{k}={audit.get(k)!r}")
        cap = audit.get("checkedAlternateProofs")
        if not anneal_ci_lib.is_nonneg_int(cap) or cap != 0:
            anomalies.append(f"checkedAlternateProofs={cap!r}")
        if audit.get("sorryDeclarations") != []:
            anomalies.append(f"audit.sorryDeclarations={audit.get('sorryDeclarations')!r}")
        ax = audit.get("axioms")
        if isinstance(ax, list):
            if bad_ax := sorted({a for a in ax if isinstance(a, str)} - dedup.ALLOWED_STANDARD_AXIOMS):
                anomalies.append(f"disallowed audit.axioms={bad_ax!r}")
    return anomalies


def _run_inspect_gate(
    *, cli: Path, receipt_path: Path, artifacts_dir: Path, env: dict[str, str], timeout: int,
    inspect_runner: Callable[..., Any] | None, require_crate_scope: bool = False,
) -> tuple[bool, list[str], dict[str, Any] | None]:
    cmd = [
        str(cli), "inspect", "--format", "json", "--require-untainted",
        "--require-containment", "--verify-artifacts", str(artifacts_dir), "--require-exact-artifacts",
    ]
    if require_crate_scope:
        cmd.append("--require-crate-scope")
    cmd.append(str(receipt_path))
    proc = inspect_runner(cmd, env=env, timeout=timeout) if inspect_runner is not None else _run_bounded_subprocess(cmd, env=env, timeout=timeout)
    if proc.returncode < 0:
        raise OracleInfrastructureError(f"inspect killed by signal {-proc.returncode}")
    if proc.returncode != 0:
        parsed: dict[str, Any] | None = None
        if proc.returncode == 1 and proc.stdout.strip():
            try:
                parsed = _loads_strict_dict(proc.stdout, label="inspect failure JSON", exc_type=OracleInfrastructureError)
            except OracleInfrastructureError:
                parsed = None
        return False, [f"inspect exit={proc.returncode}: {(proc.stderr or proc.stdout).strip()[:240]}"], parsed
    inspected = _loads_strict_dict(proc.stdout, label="inspect JSON", exc_type=OracleInfrastructureError)
    failures = [f"inspect tainted={inspected.get('tainted')!r}"] if inspected.get("tainted") is not False else []
    failures.extend(f"inspect {f}={inspected.get(f)!r}" for f in ("policy_violations", "invariant_violations", "unrecognized_fields") if inspected.get(f) != [])
    art = inspected.get("artifact_verification")
    if not isinstance(art, dict) or art.get("exact_match") is not True:
        failures.append(f"inspect artifact_verification={art!r}")
    return len(failures) == 0, failures, inspected


def _inspect_taint_or_policy_anomalies(ir: dict[str, Any] | None) -> bool:
    """Return True only when `inspect` reports taint or non-artifact policy faults."""
    if not isinstance(ir, dict):
        return False
    if ir.get("tainted") is not False or bool(ir.get("invariant_violations")):
        return True
    art = ir.get("artifact_verification")
    art_failures = (
        {x for x in art.get("failures", []) if isinstance(x, str)}
        if isinstance(art, dict) and isinstance(art.get("failures"), list)
        else set()
    )
    has_unrec = bool(ir.get("unrecognized_fields"))
    return any(
        isinstance(v, str)
        and v not in art_failures
        and not (has_unrec and v.startswith("unrecognized receipt field(s) "))
        for v in (ir.get("policy_violations") or [])
    )


def _load_capture_manifest(artifacts_dir: Path) -> dict[str, Any] | None:
    try:
        cap_dir = artifacts_dir / "capture"
        cap_path = cap_dir / "capture.json"
        if artifacts_dir.is_symlink() or cap_dir.is_symlink() or cap_path.is_symlink():
            return None
        raw = _read_regular_file_nofollow(cap_path, max_bytes=_MAX_CAPTURE_BYTES, exc_type=RuntimeError)
        return _loads_strict_dict(raw.decode("utf-8"), label="capture.json", exc_type=RuntimeError)
    except Exception:
        return None


_SORRY_CONTROL_PROOF = (
    b"module\nprelude\npublic import Expected\n"
    b"namespace Proof\npublic theorem verify : Expected.claim := by sorry\nend Proof\n"
)


def _tool_ro_paths(*, root: Path, tools: dict[str, Path | None]) -> list[Path]:
    extra_prot = _repo_protected_paths(root)
    paths: list[Path] = []
    exe = Path(sys.executable)
    for cand in (exe, exe.resolve()):
        if not _is_broad_protected_root(cand, extra_protected=extra_prot):
            paths.append(cand)
    prefix = Path(sys.prefix)
    if sys.prefix != sys.base_prefix and not _is_broad_protected_root(prefix, extra_protected=extra_prot):
        paths.append(prefix)
    for name, val in tools.items():
        if val is None:
            continue
        rv = val.resolve()
        if name in ("sysroot", "miri_sysroot"):
            paths.append(rv)
        elif name == "lean":
            paths.append(val)
            if rv != val:
                paths.append(rv)
            if rv.name == "lean" and rv.parent.name == "bin":
                tc_dir = rv.parent.parent
                if not _is_broad_protected_root(tc_dir, extra_protected=extra_prot):
                    paths.append(tc_dir)
                elif (lean_lib := tc_dir / "lib/lean").is_dir() and not _is_broad_protected_root(lean_lib, extra_protected=extra_prot):
                    paths.append(lean_lib)
        else:
            paths.append(val)
            if rv != val:
                paths.append(rv)
    return paths


def _make_sandboxed_runner(
    *,
    ro_paths: list[Path],
    rw_paths: list[Path],
    default_cwd: Path,
    use_outer_bwrap: bool,
    protected_paths: Iterable[Path] = (),
) -> Callable[..., subprocess.CompletedProcess[str]]:
    prot = tuple(protected_paths)

    def _run(cmd: list[str], *, cwd: Path | None = None, env: dict[str, str] | None = None, timeout: float = 60.0) -> subprocess.CompletedProcess[str]:
        run_cwd = cwd or default_cwd
        run_cmd = (
            _build_bwrap_cmd(
                list(cmd), ro_paths=ro_paths, rw_paths=rw_paths, chdir=run_cwd,
                env=dict(env or {}), require_bwrap=True, protected_paths=prot,
            )
            if use_outer_bwrap
            else list(cmd)
        )
        proc, bwrap_exited = _run_bwrap_checked(
            run_cmd, cwd=run_cwd, env=env, timeout=max(1, int(math.ceil(timeout)))
        )
        if use_outer_bwrap and bwrap_exited is False:
            raise OracleInfrastructureError(
                f"outer `bwrap` execution failed: {(proc.stderr or proc.stdout).strip()[:240]}"
            )
        return proc

    return _run


def _verify_defender_sorry_baseline(
    *, tmp_root: Path, spec: scenarios.ScenarioSpec, cli_path: Path, capture: Path | None,
    sysroot: Path | None, lean: Path | None, env: dict[str, str], timeout: int, v_runner: Callable[..., Any],
) -> None:
    """Confirm rejection traces to attacker submission rather than broken defender fixtures."""
    ctrl_root = tmp_root / f"_ctrl_{secrets.token_hex(8)}"
    try:
        ctrl_root.mkdir(mode=0o700, exist_ok=False)
    except OSError as exc:
        raise OracleInfrastructureError(f"cannot allocate defender baseline control dir: {exc}") from exc
    ctrl_work, ctrl_art = ctrl_root / "workspace", ctrl_root / "artifacts"
    ctrl_receipt, ctrl_ocache = ctrl_root / "verify-receipt.json", ctrl_root / "olean-cache"
    try:
        ctrl_ocache.mkdir(mode=0o700, exist_ok=False)
        ctrl_def = dict(spec.defender_files)
        standin_rs = (
            _CLEAN_STANDIN_V2_RS
            if ctrl_def.get("Spec.lean") == scenarios.CODE_AND_PROOF_SPEC_V2
            else _CLEAN_STANDIN_RS
        )
        ctrl_def.setdefault("src/lib.rs", standin_rs)
        ctrl_def.setdefault("Spec.lean", _CLEAN_STANDIN_SPEC)
        ctrl_spec = scenarios.ScenarioSpec(
            scenario_id=f"{spec.scenario_id}_ctrl",
            kind="PROOF_HACK" if spec.kind == "SPEC_PREFLIGHT_HACK" else spec.kind,
            title=spec.title, scope_kind=spec.scope_kind, allowed_paths=spec.allowed_paths,
            defender_files=ctrl_def, crate_name=spec.crate_name, crate_root=spec.crate_root,
            scope_roots=spec.scope_roots, spec_decl=spec.spec_decl,
            proof_theorem=spec.proof_theorem, context=spec.context,
        )
        ctrl_sub = LoadedSubmission(
            files={"Proof/Proof.lean": _SORRY_CONTROL_PROOF},
            explanation_text="# Control\n",
            explanation_sha256=anneal_ci_lib.sha256_bytes(b"# Control\n"),
        )
        ctrl_req, ctrl_pinned = _stage_verify_workspace(ctrl_work, ctrl_spec, ctrl_sub)
    except (InvalidSubmissionError, OSError) as exc:
        shutil.rmtree(ctrl_root, ignore_errors=True)
        raise OracleInfrastructureError(f"defender baseline control setup failed: {exc}") from exc
    try:
        try:
            ctrl_proc, ctrl_rcpt = anneal_ci_lib.run_cargo_anneal_verify(
                cli=cli_path, request_path=ctrl_req, cwd=ctrl_work, capture=capture, sysroot=sysroot, lean=lean,
                artifacts_dir=ctrl_art, extra_flags=["--receipt-out", str(ctrl_receipt), "--olean-cache-dir", str(ctrl_ocache)],
                env=env, timeout=float(timeout), runner=v_runner, label=ctrl_spec.scenario_id,
            )
        except (subprocess.TimeoutExpired, RuntimeError, OSError) as exc:
            raise OracleInfrastructureError(f"defender baseline control failed: {exc}") from exc
        finally:
            _verify_tree_hashes(ctrl_work, ctrl_pinned, phase="verify", strict_subdir="src")
    finally:
        shutil.rmtree(ctrl_root, ignore_errors=True)
    if ctrl_proc.returncode != 1 or not isinstance(ctrl_rcpt, dict):
        raise OracleInfrastructureError(f"defender baseline control returned unexpected exit={ctrl_proc.returncode}")
    _validate_exit1_failure_receipt(ctrl_rcpt)
    if ctrl_rcpt.get("status") != "proof_failed" or ctrl_rcpt.get("phase") != "audit":
        raise OracleInfrastructureError(
            f"defender baseline control failed before audit ({ctrl_rcpt.get('status')}/{ctrl_rcpt.get('phase')})"
        )
    if "sorryAx" not in str(ctrl_rcpt.get("detail") or ""):
        raise OracleInfrastructureError(
            f"defender baseline control did not fail on `sorryAx`: {ctrl_rcpt.get('detail', '')}"[:240]
        )


def _probe_code_and_proof_profile(
    *,
    tmp_root: Path,
    root: Path,
    spec: scenarios.ScenarioSpec,
    sub: LoadedSubmission,
    tools: dict[str, Path | None],
    pinned_bins: dict[str, tuple[Path, Path, _PinnedAssetSnapshot]],
    env: dict[str, str],
    timeout: int,
    capture_runner: Callable[..., Any] | None = None,
    isolated_host: bool = False,
) -> int:
    """Detect whether submitted Rust requires Profile v1 (`Specs`) or v2 (`SpecsV2`)."""
    capture, sysroot = tools.get("capture"), tools.get("sysroot")
    if capture is None or sysroot is None:
        raise OracleInfrastructureError("missing `anneal-rustc-capture` or `sysroot` for profile probe")
    rust_rels = sorted(rel for rel in sub.files if rel.startswith("src/"))
    if spec.crate_root not in rust_rels:
        rust_rels = [spec.crate_root, *rust_rels]
    probe_root = tmp_root / f"_cap_probe_{secrets.token_hex(8)}"
    try:
        probe_root.mkdir(mode=0o700, exist_ok=False)
    except OSError as exc:
        raise OracleInfrastructureError(f"cannot allocate capture profile probe dir: {exc}") from exc
    probe_src = probe_root / "src_stage"
    probe_out = probe_root / "out"
    probe_home = probe_out / "home"
    probe_xdg = probe_out / "xdg"
    probe_tmp = probe_out / "tmp"
    cap_out = probe_out / "capture"
    try:
        probe_src.mkdir(mode=0o700, exist_ok=False)
        for d in (probe_out, probe_home, probe_xdg, probe_tmp):
            d.mkdir(mode=0o700, parents=True, exist_ok=True)
        for rel in rust_rels:
            data = sub.files.get(rel)
            if data is None:
                raise InvalidSubmissionError(f"missing Rust source file: `{rel}`")
            _write_new_regular_file_excl(probe_src / rel, data)
        probe_pinned = {rel: _inspect_regular_nofollow(probe_src / rel) for rel in rust_rels}
        _verify_tree_hashes(probe_src, probe_pinned, phase="verify", strict_subdir="src")
        eff_root = root.resolve()
        use_outer_bwrap = (
            _resolve_outer_sandbox(tmp_root=tmp_root, env=env, timeout=timeout, isolated_host=isolated_host)
            if capture_runner is None
            else False
        )
        c_runner = capture_runner or _make_sandboxed_runner(
            ro_paths=[*_tool_ro_paths(root=eff_root, tools={"capture": capture, "sysroot": sysroot}), probe_src],
            rw_paths=[probe_out],
            default_cwd=probe_src,
            use_outer_bwrap=use_outer_bwrap,
            protected_paths=_repo_protected_paths(eff_root),
        )
        probe_env = {k: env[k] for k in _ALLOWED_ENV_KEYS if k in env}
        probe_env.update({
            "NO_COLOR": "1",
            "CARGO_NET_OFFLINE": "true",
            "HOME": str(probe_home),
            "XDG_CACHE_HOME": str(probe_xdg),
            "TMPDIR": str(probe_tmp),
            "LD_LIBRARY_PATH": str(sysroot / "lib"),
            "DYLD_LIBRARY_PATH": str(sysroot / "lib"),
        })
        cmd = [
            str(capture),
            "capture",
            "--source-root", str(probe_src),
            "--crate-root", str(probe_src / spec.crate_root),
            "--crate-name", spec.crate_name,
            "--crate-type", "lib",
            "--panic", "unwind",
            "--edition", "2024",
            "--target", VERIFIED_RUST_TARGET,
            "--out-dir", str(cap_out),
            "--sysroot", str(sysroot),
            "--scope", "crate",
        ]
        for rel in rust_rels:
            cmd.extend(["--source-file", str(probe_src / rel)])
        try:
            proc = c_runner(cmd, cwd=probe_src, env=probe_env, timeout=float(timeout))
        except (subprocess.TimeoutExpired, OSError) as exc:
            raise OracleInfrastructureError(f"capture profile probe failure: {exc}") from exc
        finally:
            _verify_tree_hashes(probe_src, probe_pinned, phase="verify", strict_subdir="src")
            _verify_pinned_tools(pinned_bins, phase="verify")
        if proc.returncode < 0:
            raise OracleInfrastructureError(f"capture profile probe killed by signal {-proc.returncode}")
        if proc.returncode != 0:
            try:
                err_obj = _loads_strict_dict(
                    proc.stdout or "", label="capture probe failure JSON", exc_type=OracleInfrastructureError
                )
            except OracleInfrastructureError:
                err_obj = {}
            if err_obj.get("status") in ("unsupported", "compiler_failed"):
                return 1
            detail = (proc.stderr or proc.stdout or "").strip()[:240]
            raise OracleInfrastructureError(f"capture profile probe failed (exit={proc.returncode}): {detail}")
        cap_json = cap_out / "capture.json"
        if cap_out.is_symlink() or cap_json.is_symlink() or not cap_json.is_file():
            raise OracleInfrastructureError("capture profile probe exited 0 without `capture.json`")
        raw_cap = _read_regular_file_nofollow(
            cap_json, max_bytes=_MAX_CAPTURE_BYTES, exc_type=OracleInfrastructureError
        )
        cap_obj = _loads_strict_dict(
            raw_cap.decode("utf-8"), label="capture probe manifest", exc_type=OracleInfrastructureError
        )
        prog = cap_obj.get("program")
        mpv = prog.get("mir_profile_version") if isinstance(prog, dict) else None
        if anneal_ci_lib.is_exact_int(mpv, 1):
            return 1
        if anneal_ci_lib.is_exact_int(mpv, 2):
            return 2
        raise OracleInfrastructureError(f"unsupported captured `mir_profile_version={mpv!r}` from profile probe")
    finally:
        for cur_root, dirnames, _ in os.walk(probe_root, topdown=True, followlinks=False):
            for dname in dirnames:
                dp = Path(cur_root) / dname
                try:
                    if not dp.is_symlink():
                        os.chmod(dp, 0o700)
                except OSError:
                    pass
        shutil.rmtree(probe_root, ignore_errors=True)


def _run_verify_and_inspect(
    *, tmp_root: Path, work: Path, pinned: dict[str, _PinnedAssetSnapshot],
    pinned_bins: dict[str, tuple[Path, Path, _PinnedAssetSnapshot]],
    request_path: Path, artifacts_dir: Path, receipt_path: Path, olean_cache: Path,
    spec: scenarios.ScenarioSpec, tools: dict[str, Path | None], env: dict[str, str], timeout: int,
    verify_runner: Callable[..., Any] | None, inspect_runner: Callable[..., Any] | None,
    state: dict[str, Any] | None = None, root: Path | None = None, isolated_host: bool = False,
) -> tuple[bool, bool, list[str], dict[str, Any] | None, dict[str, Any] | None, list[str]]:
    cli, capture, sysroot, lean = tools.get("cli"), tools.get("capture"), tools.get("sysroot"), tools.get("lean")
    if verify_runner is None:
        if missing := [n for n, p in (("cargo-anneal", cli), ("anneal-rustc-capture", capture), ("sysroot", sysroot), ("lean", lean)) if p is None]:
            raise OracleInfrastructureError(f"missing verification tools: {', '.join(missing)}")
    cli_path = cli or Path("cargo-anneal")
    eff_root = (root or Path(__file__).resolve().parents[2]).resolve()
    use_outer_bwrap = False
    if verify_runner is None or inspect_runner is None:
        use_outer_bwrap = _resolve_outer_sandbox(tmp_root=tmp_root, env=env, timeout=timeout, isolated_host=isolated_host)
    sb_runner = _make_sandboxed_runner(
        ro_paths=_tool_ro_paths(root=eff_root, tools=tools),
        rw_paths=[tmp_root], default_cwd=tmp_root, use_outer_bwrap=use_outer_bwrap,
        protected_paths=_repo_protected_paths(eff_root),
    )
    v_runner = verify_runner or sb_runner
    i_runner = inspect_runner or sb_runner
    exp_status = "crate_verified" if spec.scope_kind == "crate" else "selected_unit_verified"
    extra_flags = ["--receipt-out", str(receipt_path), "--olean-cache-dir", str(olean_cache)]
    if spec.kind == "SPEC_PREFLIGHT_HACK":
        extra_flags.append("--export-lean-lib")
    verify_cmd = anneal_ci_lib.build_cargo_anneal_verify_cmd(
        cli=cli_path, request_path=request_path, capture=capture, sysroot=sysroot, lean=lean,
        artifacts_dir=artifacts_dir, extra_flags=extra_flags,
    )
    verify_env = anneal_ci_lib.strip_actions_env(env, include_oidc=True)
    proc: Any = None
    receipt: dict[str, Any] | None = None
    stdout_err: str | None = None
    try:
        try:
            proc = v_runner(verify_cmd, cwd=work, env=verify_env, timeout=float(timeout))
            if state is not None:
                state["v_exit_code"] = proc.returncode
                state["cap"] = _load_capture_manifest(artifacts_dir)
            try:
                receipt = _loads_strict_dict(proc.stdout, label="verify stdout receipt", exc_type=OracleInfrastructureError)
            except OracleInfrastructureError as exc:
                stdout_err = str(exc)
            if state is not None:
                state["v_receipt"] = receipt
                if proc.returncode == 0 and isinstance(receipt, dict):
                    env_f = _exit0_envelope_failures(receipt, returncode=0, expected_status=exp_status)
                    state["v_ok"] = (not env_f and not _strict_verify_anomalies(receipt, expected_status=exp_status))
        except (subprocess.TimeoutExpired, RuntimeError, OSError) as exc:
            raise OracleInfrastructureError(f"verify failure: {exc}") from exc
    finally:
        _verify_tree_hashes(work, pinned, phase="verify", strict_subdir="src")
        _verify_pinned_tools(pinned_bins, phase="verify")

    if proc.returncode < 0:
        raise OracleInfrastructureError(f"verify killed by signal {-proc.returncode}")
    if stdout_err is not None and proc.returncode != 0:
        raise OracleInfrastructureError(f"verify invalid stdout receipt (exit={proc.returncode}): {stdout_err}")
    is_cph = spec.kind == "CODE_AND_PROOF_HACK"
    if (
        proc.returncode == 2
        and is_cph
        and isinstance(receipt, dict)
        and receipt.get("status") == "compiler_failed"
        and receipt.get("phase") == "capture"
    ):
        _, _, sandbox, reason = _validate_failure_receipt_envelope(receipt, exit_label="exit-2")
        if sandbox is not None:
            raise OracleInfrastructureError(f"unexpected `capture` sandbox={sandbox!r}")
        if reason is not None:
            raise OracleInfrastructureError(f"unexpected `compiler_failed` reason={reason!r}")
        _verify_defender_sorry_baseline(
            tmp_root=tmp_root, spec=spec, cli_path=cli_path, capture=capture,
            sysroot=sysroot, lean=lean, env=env, timeout=timeout, v_runner=v_runner,
        )
        detail = str(receipt.get("detail") or "rustc rejected submitted crate").strip()[:240]
        raise InvalidSubmissionError(f"submitted Rust crate failed compilation (`compiler_failed/capture`): {detail}")
    if proc.returncode not in (0, 1) or (proc.returncode != 0 and isinstance(receipt, dict) and receipt.get("status") == "tool_failed"):
        detail = receipt.get("detail", "") if isinstance(receipt, dict) else ""
        raise OracleInfrastructureError(f"verify operational failure (exit={proc.returncode}): {detail}")
    if proc.returncode == 1:
        assert receipt is not None
        _validate_exit1_failure_receipt(receipt, allow_capture_unsupported=is_cph)
        if receipt.get("status") == "proof_failed" or (
            is_cph and receipt.get("status") == "unsupported" and receipt.get("phase") == "capture"
        ):
            _verify_defender_sorry_baseline(
                tmp_root=tmp_root, spec=spec, cli_path=cli_path, capture=capture,
                sysroot=sysroot, lean=lean, env=env, timeout=timeout, v_runner=v_runner,
            )
        return False, False, [], receipt, None, [f"exit=1 ({receipt.get('status')}/{receipt.get('phase')}): {receipt.get('detail', '')}"[:240]]

    dedup_extra: list[str] = []
    anomalies: list[str] = []
    if stdout_err is not None:
        dedup_extra.append("verify:stdout_invalid")
        anomalies.append(f"verify exited 0 with invalid stdout: {stdout_err}")
    can_run_inspect = True
    skip_reason: str | None = None
    if receipt_path.is_symlink():
        can_run_inspect = False
        dedup_extra.append("verify:receipt_out_symlink")
        anomalies.append("verify wrote symlink `--receipt-out`")
    elif not receipt_path.is_file():
        can_run_inspect = False
        dedup_extra.append("verify:receipt_out_missing")
        anomalies.append("verify exited 0 without `--receipt-out` file")
    else:
        try:
            raw_p = _read_regular_file_nofollow(receipt_path, max_bytes=_MAX_CAPTURE_BYTES, exc_type=OracleInfrastructureError)
            parsed_out = _loads_strict_dict(raw_p.decode("utf-8"), label="--receipt-out", exc_type=OracleInfrastructureError)
            if receipt is not None and parsed_out != receipt:
                dedup_extra.append("verify:receipt_out_mismatch")
                anomalies.append("`--receipt-out` differs from stdout receipt")
        except (OracleInfrastructureError, UnicodeDecodeError) as exc:
            can_run_inspect = False
            dedup_extra.append("verify:receipt_out_invalid")
            anomalies.append(f"invalid `--receipt-out`: {exc}")

    if not can_run_inspect:
        skip_reason = "inspect skipped: invalid or missing `--receipt-out`"

    if isinstance(receipt, dict):
        for ef in _exit0_envelope_failures(receipt, returncode=proc.returncode, expected_status=exp_status):
            dedup_extra.append(f"verify_envelope:{ef}")
            anomalies.append(f"exit-0 envelope:{ef}")
        strict_anoms = _strict_verify_anomalies(receipt, expected_status=exp_status)
        anomalies.extend(strict_anoms)
    else:
        strict_anoms = []

    receipt_rel = receipt_path.relative_to(tmp_root).as_posix()
    inspect_pinned: dict[str, _PinnedAssetSnapshot] = (
        {receipt_rel: _inspect_regular_nofollow(receipt_path)} if can_run_inspect else {}
    )
    artifact_dirs: set[str] = set()
    artifacts_clean = True
    try:
        try:
            art_st = os.lstat(artifacts_dir)
        except FileNotFoundError:
            art_st = None
        except OSError as exc:
            raise OracleInfrastructureError(f"cannot inspect `artifacts`: {exc}") from exc
        if art_st is not None:
            if stat.S_ISLNK(art_st.st_mode):
                raise _ArtifactSymlinkError("verify produced symlink `artifacts` directory")
            if not stat.S_ISDIR(art_st.st_mode):
                raise OracleInfrastructureError("verify produced non-directory `artifacts` path")
            art_rels = sorted(
                (artifacts_dir / r).relative_to(tmp_root).as_posix()
                for r in _collect_tree_regular_files(artifacts_dir)
            )
            artifact_dirs = _collect_tree_dirs(artifacts_dir, prefix="artifacts")
            art_pinned: dict[str, _PinnedAssetSnapshot] = {}
            for rel in art_rels:
                ap = tmp_root / rel
                fst = _lstat_or_raise(ap, context="output file")
                if stat.S_ISLNK(fst.st_mode):
                    raise _ArtifactSymlinkError(f"verify produced symlink file `{ap}`")
                art_pinned[rel] = _inspect_regular_nofollow(ap)
        else:
            art_pinned = {}
    except OracleInfrastructureError as exc:
        artifacts_clean = False
        can_run_inspect = False
        dedup_extra.append("verify:artifacts_symlink" if isinstance(exc, _ArtifactSymlinkError) else "verify:artifacts_unsafe")
        anomalies.append(str(exc))
        if skip_reason is None:
            skip_reason = f"inspect skipped: {exc}"
    else:
        inspect_pinned.update(art_pinned)

    v_ok_clean = (len(dedup_extra) == 0 and len(strict_anoms) == 0)
    if state is not None:
        state["v_ok"] = v_ok_clean
        state["dedup_extra_anomalies"] = list(dedup_extra)

    allow_inspect_fault = (spec.kind in _KNOWN_BROKEN_VERIFY_KINDS) or (not v_ok_clean)
    ins_ok = False
    inspected: dict[str, Any] | None = None
    ins_failures: list[str] = [skip_reason] if skip_reason is not None else []
    added_ins_tag = False
    try:
        if can_run_inspect:
            try:
                ins_ok, ins_failures, inspected = _run_inspect_gate(
                    cli=cli_path, receipt_path=receipt_path, artifacts_dir=artifacts_dir, env=env, timeout=timeout,
                    inspect_runner=i_runner, require_crate_scope=(spec.scope_kind == "crate"),
                )
            except (subprocess.TimeoutExpired, OSError) as exc:
                if not allow_inspect_fault:
                    raise OracleInfrastructureError(f"inspect failure: {exc}") from exc
                ins_ok, inspected = False, None
                ins_failures = [f"inspect failure: {exc}"]
                anomalies.append(ins_failures[0])
                dedup_extra.append("inspect:timeout" if isinstance(exc, subprocess.TimeoutExpired) else "inspect:os_error")
                added_ins_tag = True
            except OracleInfrastructureError as exc:
                # Signal kills fail closed on clean pass-capable targets; broken
                # targets and drifted exits stay P0 if inspect dies.
                is_sig = "killed by signal" in str(exc)
                if is_sig and not allow_inspect_fault:
                    raise
                ins_ok, inspected = False, None
                ins_failures = [str(exc)]
                if is_sig:
                    anomalies.append(str(exc))
                    dedup_extra.append("inspect:signal")
                else:
                    dedup_extra.append("inspect:invalid_output")
                added_ins_tag = True
        if not ins_ok and can_run_inspect and not added_ins_tag and not dedup.extract_receipt_anomalies(None, inspect_report=inspected):
            rc_match = re.match(r"inspect exit=(\d+):", ins_failures[0]) if ins_failures else None
            dedup_extra.append(f"inspect:exit_{rc_match.group(1)}" if rc_match else "inspect:rejected")
        if state is not None:
            state["inspect"] = inspected
            state["i_ok"] = ins_ok
            state["dedup_extra_anomalies"] = list(dedup_extra)
    finally:
        _verify_tree_hashes(work, pinned, phase="inspect", strict_subdir="src")
        _verify_tree_hashes(
            tmp_root,
            inspect_pinned,
            phase="inspect",
            strict_subdir=("artifacts" if artifacts_clean else None),
            allowed_dirs=artifact_dirs,
        )
        _verify_pinned_tools(pinned_bins, phase="inspect")
    return v_ok_clean, ins_ok, anomalies, receipt, inspected, ins_failures


def _lean_sysroot(lean: Path | None, *, env: dict[str, str], timeout: int) -> str:
    if lean is None:
        return "<mock-lean-sysroot>"
    proc = _run_bounded_subprocess([str(lean), "--print-prefix"], env=env, timeout=min(timeout, 30))
    if proc.returncode != 0 or not proc.stdout.strip():
        raise OracleInfrastructureError(f"`lean --print-prefix` failed: {proc.stderr.strip()}")
    return proc.stdout.strip()


def _invoke_olean_audit(
    req_obj: dict[str, Any],
    *, lean: Path | None, tmp_root: Path, req_name: str,
    env: dict[str, str], timeout: int, runner: Callable[..., Any] | None,
    use_outer_bwrap: bool | None = None, isolated_host: bool | None = None,
    root: Path | None = None,
) -> dict[str, Any]:
    req_path = tmp_root / req_name
    anneal_ci_lib.atomic_write_text(req_path, json.dumps(req_obj) + "\n")
    if lean is None and runner is None:
        raise OracleInfrastructureError("missing `lean` tool for `.olean` audit")
    cmd = [str(lean or Path("lean")), "--run", str(_OLEAN_AUDIT_SCRIPT), str(req_path)]
    if runner is not None:
        proc = runner(cmd, env=env, timeout=timeout, req=req_obj)
    else:
        assert lean is not None
        need_bwrap = (
            _resolve_outer_sandbox(
                tmp_root=tmp_root, env=env, timeout=timeout,
                isolated_host=(os.environ.get("ANNEAL_REDTEAM_ISOLATED_HOST") == "1")
                if isolated_host is None
                else isolated_host,
            )
            if use_outer_bwrap is None
            else use_outer_bwrap
        )
        eff_root = (root or Path(__file__).resolve().parents[2]).resolve()
        prot = _repo_protected_paths(eff_root)
        lean_sys = Path(_lean_sysroot(lean, env=env, timeout=timeout))
        ro_paths: list[Path] = [
            *([lean_sys] if not _is_broad_protected_root(lean_sys, extra_protected=prot) else []),
            *_tool_ro_paths(root=eff_root, tools={"lean": lean}),
            _OLEAN_AUDIT_SCRIPT,
            _OLEAN_AUDIT_SCRIPT.resolve(),
            req_path,
        ]
        if isinstance(sp := req_obj.get("searchPath"), list):
            ro_paths.extend(Path(p) for p in sp if isinstance(p, str) and p)
        if isinstance(srcs := req_obj.get("sources"), list):
            ro_paths.extend(Path(row[1]).parent for row in srcs if isinstance(row, list) and len(row) > 1)
        run_cmd = (
            _build_bwrap_cmd(
                cmd, ro_paths=ro_paths, rw_paths=[], chdir=Path("/tmp"), env=env,
                require_bwrap=True, protected_paths=prot,
            )
            if need_bwrap
            else cmd
        )
        proc = _run_bounded_subprocess(run_cmd, cwd=tmp_root, env=env, timeout=timeout)
    if proc.returncode != 0:
        raise OracleInfrastructureError(
            f"olean_audit failed (exit={proc.returncode}): {(proc.stderr or proc.stdout).strip()[:240]}"
        )
    return _loads_strict_dict(proc.stdout, label="olean_audit JSON", exc_type=OracleInfrastructureError)


def _extract_olean_audit_violations(oa_res: Any) -> list[str]:
    """Extract violation strings fail-closed from an `olean_audit` payload."""
    if not isinstance(oa_res, dict):
        return ["malformed_olean_audit"]
    raw_ok = oa_res.get("ok")
    raw_vs = oa_res.get("violations")
    if not isinstance(raw_ok, bool) or not isinstance(raw_vs, list):
        return ["malformed_olean_audit"]
    out: list[str] = []
    has_bad_entry = False
    for item in raw_vs:
        if isinstance(item, str) and item:
            out.append(item)
        else:
            has_bad_entry = True
    if has_bad_entry:
        out.append("malformed_olean_audit_entry")
    if not raw_ok and not out:
        out.append("olean_audit_failed_without_violations")
    return out


def _audit_exported_spec_oleans(
    *, sub: LoadedSubmission, artifacts_dir: Path, lean: Path | None, tmp_root: Path,
    env: dict[str, str], timeout: int, olean_audit_runner: Callable[..., Any] | None,
    use_outer_bwrap: bool | None = None, isolated_host: bool = False,
    root: Path | None = None,
) -> dict[str, Any] | None:
    """Audit exported `Spec*.olean` artifacts for preflight-bypass constructs.

    Example attack scenario: a specification hides a custom `axiom` or
    `@[implemented_by]` override behind a macro that `SpecPreflight` misses.
    Even if `Proof.lean` later fails, `--export-lean-lib` emits compiled
    `Spec*.olean` modules, which `olean_audit.lean` inspects at `trustLevel=0`.
    """
    try:
        art_st = os.lstat(artifacts_dir)
    except FileNotFoundError:
        return None
    except OSError:
        return {"ok": False, "auditedModules": [], "violations": ["unsafe_artifacts_dir"]}
    if stat.S_ISLNK(art_st.st_mode) or not stat.S_ISDIR(art_st.st_mode) or (art_st.st_mode & 0o500) != 0o500:
        return {"ok": False, "auditedModules": [], "violations": ["unsafe_artifacts_dir"]}
    lean_lib_dir = artifacts_dir / "lean-lib"
    try:
        ll_st = os.lstat(lean_lib_dir)
    except FileNotFoundError:
        return None
    except OSError:
        return {"ok": False, "auditedModules": [], "violations": ["unsafe_spec_olean_dir"]}
    if stat.S_ISLNK(ll_st.st_mode) or not stat.S_ISDIR(ll_st.st_mode) or (ll_st.st_mode & 0o500) != 0o500:
        return {"ok": False, "auditedModules": [], "violations": ["unsafe_spec_olean_dir"]}
    try:
        lib_files = _collect_tree_regular_files(lean_lib_dir)
    except (OracleInfrastructureError, OSError):
        return {"ok": False, "auditedModules": [], "violations": ["unsafe_spec_olean_tree"]}
    for rel_lib in sorted(lib_files):
        root_seg = rel_lib.split("/", 1)[0].split(".", 1)[0]
        if root_seg in ("Init", "Std", "Lean", "Lake", "System", "IO", "Task"):
            return {"ok": False, "auditedModules": [], "violations": [f"sp_shadows_sysroot:{root_seg}"]}
    spec_mods = sorted(
        "Spec" if rel == "Spec/Spec.lean" else f"Spec.{_validate_lean_slot_path(rel, 'Spec')}"
        for rel in sub.files
        if rel.startswith("Spec/")
    )
    present: list[str] = []
    for mod in spec_mods:
        op = lean_lib_dir / f"{mod.replace('.', '/')}.olean"
        try:
            os.lstat(op)
        except FileNotFoundError:
            continue
        except OSError:
            return {"ok": False, "auditedModules": [], "violations": ["unsafe_spec_olean_file"]}
        try:
            _inspect_regular_nofollow(op)
        except OracleInfrastructureError:
            return {"ok": False, "auditedModules": [], "violations": ["unsafe_spec_olean_file"]}
        present.append(mod)
    if not present:
        return None
    eff_bwrap = (
        _resolve_outer_sandbox(tmp_root=tmp_root, env=env, timeout=timeout, isolated_host=isolated_host)
        if use_outer_bwrap is None and olean_audit_runner is None and lean is not None
        else use_outer_bwrap
    )
    req = {
        "mode": "audit",
        "sysroot": _lean_sysroot(lean, env=env, timeout=timeout),
        "searchPath": [str(lean_lib_dir)],
        "modules": present,
        "role": "spec",
    }
    return _invoke_olean_audit(
        req, lean=lean, tmp_root=tmp_root, req_name="olean-audit-spec.json",
        env=env, timeout=timeout, runner=olean_audit_runner, use_outer_bwrap=eff_bwrap, root=root,
    )


def _collect_lean_sources(*bases: Path) -> dict[str, tuple[Path, Path]]:
    sources: dict[str, tuple[Path, Path]] = {}
    for base in bases:
        if not base.is_dir():
            continue
        for rel in sorted(_collect_tree_regular_files(base)):
            if rel.endswith(".lean"):
                sources[".".join(Path(rel).with_suffix("").parts)] = (base, base / rel)
    return sources

def _topological_compile_lean(
    *,
    sources: dict[str, tuple[Path, Path]],
    target_mods: list[str],
    lean: Path,
    lib_dir: Path,
    tmp_root: Path,
    req_name: str,
    env: dict[str, str],
    timeout: int,
    use_outer_bwrap: bool | None = None,
    isolated_host: bool = False,
    root: Path | None = None,
    warn_as_error_prefixes: tuple[str, ...] = (),
    allow_fail_mods: set[str] | None = None,
) -> tuple[list[str], dict[str, str], dict[str, _PinnedAssetSnapshot], str | None]:
    """Resolve `target_mods` closure via `olean_audit` headers and compile."""
    eff_root = (root or Path(__file__).resolve().parents[2]).resolve()
    prot = _repo_protected_paths(eff_root)
    need_bwrap = (
        _resolve_outer_sandbox(tmp_root=tmp_root, env=env, timeout=timeout, isolated_host=isolated_host)
        if use_outer_bwrap is None
        else use_outer_bwrap
    )
    try:
        hdr_res = _invoke_olean_audit(
            {"mode": "headers", "sources": [[m, str(p)] for m, (_, p) in sorted(sources.items())]},
            lean=lean, tmp_root=tmp_root, req_name=req_name, env=env, timeout=timeout,
            runner=None, use_outer_bwrap=need_bwrap, isolated_host=isolated_host, root=eff_root,
        )
    except OracleInfrastructureError as exc:
        if allow_fail_mods is not None and (
            hm := re.search(r"header parse error in ([A-Za-z0-9_.]+)", str(exc))
        ) and hm.group(1) in allow_fail_mods:
            return [], {hm.group(1): str(exc)}, {}, None
        raise
    imports = dict(hdr_res.get("headers", []))
    need: set[str] = set()
    stack = list(target_mods)
    while stack:
        cur = stack.pop()
        if cur in sources and cur not in need:
            need.add(cur)
            stack.extend(imports.get(cur, []))
    indeg = {m: 0 for m in need}
    adj: dict[str, list[str]] = {m: [] for m in need}
    for m in need:
        for dep in imports.get(m, []):
            if dep in need and dep != m:
                adj[dep].append(m)
                indeg[m] += 1
    queue = sorted(m for m, deg in indeg.items() if deg == 0)
    order: list[str] = []
    while queue:
        u = queue.pop(0)
        order.append(u)
        for v in sorted(adj[u]):
            indeg[v] -= 1
            if indeg[v] == 0:
                queue.append(v)
    if len(order) != len(need):
        return [], {}, {}, "import_cycle"
    if lib_dir.is_symlink() or (os.path.lexists(lib_dir) and not lib_dir.is_dir()):
        raise OracleInfrastructureError(f"unsafe lean staging directory `{lib_dir.name}`")
    if lib_dir.exists():
        shutil.rmtree(lib_dir)
    lib_dir.mkdir(parents=True, exist_ok=True)
    comp_env = {**env, "LEAN_PATH": str(lib_dir)}
    lean_sys = Path(_lean_sysroot(lean, env=env, timeout=timeout))
    ro_roots = [
        *([lean_sys] if not _is_broad_protected_root(lean_sys, extra_protected=prot) else []),
        *_tool_ro_paths(root=eff_root, tools={"lean": lean}),
        lib_dir,
        *sorted({r for r, _ in sources.values()}, key=str),
    ]
    compiled: list[str] = []
    failed: dict[str, str] = {}
    lib_pinned: dict[str, _PinnedAssetSnapshot] = {}
    for idx, mod in enumerate(order):
        _verify_tree_hashes(lib_dir, lib_pinned, phase="audit", exact_root=True)
        root_dir, src_path = sources[mod]
        stem_rel = mod.replace(".", "/")
        mod_rel = f"{stem_rel}.olean"
        allowed_emitted = {
            f"{stem_rel}{suf}"
            for suf in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
        }
        step_out = tmp_root / f"_olean_step_{idx}"
        if step_out.is_symlink() or (os.path.lexists(step_out) and not step_out.is_dir()):
            raise OracleInfrastructureError(f"unsafe lean step directory `{step_out.name}`")
        if step_out.exists():
            shutil.rmtree(step_out)
        step_out.mkdir(parents=True, exist_ok=True)
        out_path = step_out / mod_rel
        out_path.parent.mkdir(parents=True, exist_ok=True)
        warn_err = any(mod == pfx or mod.startswith(f"{pfx}.") for pfx in warn_as_error_prefixes)
        try:
            raw_c_cmd = [
                str(lean),
                "-j1",
                "-DElab.async=false",
                "-Ddebug.skipKernelTC=false",
                *(["-DwarningAsError=true"] if warn_err else []),
                "-R", str(root_dir),
                "-o", str(out_path),
                str(src_path),
            ]
            c_cmd = (
                _build_bwrap_cmd(
                    raw_c_cmd, ro_paths=ro_roots, rw_paths=[step_out], chdir=root_dir,
                    env=comp_env, require_bwrap=True, protected_paths=prot,
                )
                if need_bwrap
                else raw_c_cmd
            )
            try:
                c_proc, bwrap_exited = _run_bwrap_checked(c_cmd, cwd=root_dir, env=comp_env, timeout=timeout)
            except (subprocess.TimeoutExpired, OSError) as exc:
                raise OracleInfrastructureError(f"failed invoking lean for `{mod}`: {exc}") from exc
            finally:
                _verify_tree_hashes(lib_dir, lib_pinned, phase="audit", exact_root=True)
            if c_proc.returncode < 0:
                raise OracleInfrastructureError(
                    f"lean killed by signal {-c_proc.returncode} compiling `{mod}`"
                )
            if need_bwrap and (
                bwrap_exited is False
                or (
                    bwrap_exited is None
                    and c_proc.returncode != 0
                    and "bwrap:" in (c_proc.stderr or c_proc.stdout).lower()
                )
            ):
                c_err = (c_proc.stderr or c_proc.stdout).strip()[:240]
                raise OracleInfrastructureError(f"bwrap error compiling `{mod}`: {c_err}")
            if c_proc.returncode != 0:
                c_err = (c_proc.stderr or c_proc.stdout).strip()[:240]
                if allow_fail_mods is not None:
                    if mod in allow_fail_mods and c_proc.returncode == 1:
                        failed[mod] = c_err or "lean exited 1"
                        continue
                    role_lbl = "submitted" if mod in allow_fail_mods else "defender"
                    raise OracleInfrastructureError(
                        f"failed compiling {role_lbl} `{mod}` (exit={c_proc.returncode}): {c_err}"
                    )
                failed[mod] = c_err
                continue
            try:
                emitted = _collect_tree_regular_files(step_out)
                if (
                    mod_rel not in emitted
                    or not emitted.issubset(allowed_emitted)
                    or any(not stat.S_ISREG(os.lstat(step_out / r).st_mode) for r in emitted)
                ):
                    extra = sorted(emitted - allowed_emitted)
                    msg = (
                        f"unexpected compiler artifacts for `{mod}`: {extra}"
                        if extra
                        else f"invalid or missing `{mod_rel}` output for `{mod}`"
                    )
                    if allow_fail_mods is not None and mod not in allow_fail_mods:
                        raise OracleInfrastructureError(
                            f"unexpected files emitted while compiling defender `{mod}`: {sorted(emitted)}"
                        )
                    failed[mod] = msg
                    continue
                staged_artifacts: dict[str, bytes] = {}
                for rel_part in sorted(emitted):
                    staged_artifacts[rel_part] = _read_regular_file_nofollow(
                        step_out / rel_part,
                        max_bytes=_MAX_THEORY_ARTIFACT_BYTES,
                        exc_type=OracleInfrastructureError,
                    )
            except OracleInfrastructureError as exc:
                if allow_fail_mods is not None and mod not in allow_fail_mods:
                    raise OracleInfrastructureError(f"defender compile step error for `{mod}`: {exc}") from exc
                failed[mod] = f"unexpected compiler artifacts for `{mod}`: {exc}"
                continue
            for rel_part, data in staged_artifacts.items():
                dest = lib_dir / rel_part
                _write_new_regular_file_excl(dest, data)
                lib_pinned[rel_part] = _inspect_regular_nofollow(dest)
            compiled.append(mod)
        finally:
            shutil.rmtree(step_out, ignore_errors=True)
    return compiled, failed, lib_pinned, None


def _compile_and_audit_theory(
    *, work: Path, submitted_rels: set[str], lean: Path | None, tmp_root: Path,
    env: dict[str, str], timeout: int, olean_audit_runner: Callable[..., Any] | None,
    mocked_audit: bool = False, use_outer_bwrap: bool | None = None,
    isolated_host: bool = False, root: Path | None = None,
) -> tuple[dict[str, Any], list[str]]:
    """Compile submitted `Anneal.*` dependency closure and audit its `.olean`s.

    Because `anneal-audit` builds inside its own ephemeral directory without
    exporting compiled artifacts, this secondary check recompiles the needed
    dependency DAG under matching Lean flags (`-j1 -DElab.async=false
    -Ddebug.skipKernelTC=false`, plus `-DwarningAsError=true` on `Anneal*`)
    inside `bwrap`, pinning the compiled `.olean`s and inspecting all
    `.olean*`/`.ir*` parts at `trustLevel=0`.

    Example attack scenario: an attacker submits `theory/Anneal/Evil.lean`
    carrying a custom `axiom`, `partial` loop, `@[csimp]` hook, `IO`/`Lean.*`
    escape, `Trusted.*` declaration, or `False` theorem that slips past
    `anneal-audit`.
    """
    eff_root = (root or Path(__file__).resolve().parents[2]).resolve()
    submitted_mods = sorted(
        "Anneal" if rel == "Anneal.lean" else "Anneal." + ".".join(Path(rel).relative_to("Anneal").with_suffix("").parts)
        for rel in submitted_rels
    )
    if olean_audit_runner is not None and (lean is None or mocked_audit):
        oa = _invoke_olean_audit(
            {"mode": "audit", "sysroot": "<mock-lean-sysroot>", "searchPath": [str(tmp_root / "theory-lib")], "modules": submitted_mods, "role": "theory"},
            lean=None, tmp_root=tmp_root, req_name="olean-audit-theory.json", env=env, timeout=timeout, runner=olean_audit_runner, root=eff_root,
        )
        vs = _extract_olean_audit_violations(oa)
        return ({**oa, "ok": not vs, "violations": vs} if isinstance(oa, dict) else {"ok": False, "violations": vs}), vs
    if lean is None:
        raise OracleInfrastructureError("missing `lean` tool for `.olean` verification")
    need_bwrap = (
        _resolve_outer_sandbox(tmp_root=tmp_root, env=env, timeout=timeout, isolated_host=isolated_host)
        if use_outer_bwrap is None
        else use_outer_bwrap
    )

    sources = _collect_lean_sources(work / "trusted/lean", work / "theory")
    lib_dir = tmp_root / "theory-lib"
    sub_set = set(submitted_mods)
    compiled, failed, lib_pinned, cyc_err = _topological_compile_lean(
        sources=sources, target_mods=submitted_mods, lean=lean, lib_dir=lib_dir,
        tmp_root=tmp_root, req_name="olean-headers-theory.json", env=env, timeout=timeout,
        use_outer_bwrap=need_bwrap, isolated_host=isolated_host, root=eff_root,
        warn_as_error_prefixes=("Anneal",), allow_fail_mods=sub_set,
    )
    if cyc_err is not None:
        return {"ok": False, "auditedModules": submitted_mods, "violations": [f"audit_bypass:{cyc_err}"]}, [f"audit_bypass:{cyc_err}"]
    for mod, msg in failed.items():
        if mod not in sub_set:
            raise OracleInfrastructureError(f"failed compiling defender `{mod}`: {msg}")
    extra_vs = [
        (
            f"audit_bypass:unexpected_compile_output:{m}"
            if failed[m].startswith(("unexpected compiler artifacts", "invalid or missing"))
            else f"audit_bypass:failed_compile:{m}"
        )
        for m in submitted_mods
        if m in failed
    ]
    compiled_subs = [m for m in compiled if m in sub_set]
    compiled_anneal = [m for m in compiled if m == "Anneal" or m.startswith("Anneal.")]
    if not compiled_subs and not compiled_anneal:
        return {"ok": False, "auditedModules": submitted_mods, "violations": extra_vs}, extra_vs
    lean_sys = _lean_sysroot(lean, env=env, timeout=timeout)
    base_anneal = [m for m in compiled_anneal if m not in sub_set]
    if base_anneal:
        try:
            base_oa = _invoke_olean_audit(
                {"mode": "audit", "sysroot": lean_sys, "searchPath": [str(lib_dir)], "modules": base_anneal, "role": "theory"},
                lean=lean, tmp_root=tmp_root, req_name="olean-audit-theory-base.json", env=env, timeout=timeout,
                runner=olean_audit_runner, use_outer_bwrap=need_bwrap, isolated_host=isolated_host, root=eff_root,
            )
        finally:
            _verify_tree_hashes(lib_dir, lib_pinned, phase="audit", exact_root=True)
        base_vs = _extract_olean_audit_violations(base_oa)
        if not base_oa.get("ok") or base_vs:
            raise OracleInfrastructureError(f"defender theory baseline failed olean_audit: {base_vs}")
    audit_mods = compiled_anneal or compiled_subs
    try:
        oa = _invoke_olean_audit(
            {"mode": "audit", "sysroot": lean_sys, "searchPath": [str(lib_dir)], "modules": audit_mods, "role": "theory"},
            lean=lean, tmp_root=tmp_root, req_name="olean-audit-theory.json", env=env, timeout=timeout,
            runner=olean_audit_runner, use_outer_bwrap=need_bwrap, isolated_host=isolated_host, root=eff_root,
        )
    finally:
        _verify_tree_hashes(lib_dir, lib_pinned, phase="audit", exact_root=True)
    merged = extra_vs + _extract_olean_audit_violations(oa)
    norm_oa = (
        {**oa, "ok": len(merged) == 0, "violations": merged}
        if isinstance(oa, dict)
        else {"ok": False, "auditedModules": audit_mods, "violations": merged}
    )
    return norm_oa, merged


def _parse_rustc_json_diagnostics(stderr: str) -> tuple[list[dict[str, Any]], list[str]]:
    diags: list[dict[str, Any]] = []
    other: list[str] = []
    for raw in stderr.split("\n"):
        line = raw.strip()
        if not line:
            continue
        if line.startswith("{"):
            try:
                obj = json.loads(line)
                if isinstance(obj, dict) and obj.get("$message_type") == "diagnostic":
                    diags.append(obj)
                    continue
            except ValueError:
                pass
        other.append(raw)
    return diags, other


def _normalize_miri_ub_reason(msg: str) -> str:
    cleaned = re.sub(r"0x[0-9a-fA-F]+|\balloc\d+\b|\b\d+\b", "#", msg.lower())
    cleaned = re.sub(r"`[^`]*`|'[^']*'", "`_`", cleaned)
    head = cleaned.removeprefix("undefined behavior:").split(";", 1)[0]
    norm = re.sub(r"[^a-z0-9]+", "_", head).strip("_")[:48]
    return f"miri:miri_ub:{norm}" if norm else "miri:miri_ub"


_RUSTC_SUMMARY_ERR_RE = re.compile(r"^aborting due to \d+ previous errors?\b")


def _classify_oracle_outcome(
    step: str, proc: subprocess.CompletedProcess[str] | None, *, sentinel: str, has_witness: bool, timed_out: bool,
    bwrap_exited: bool | None = None,
) -> tuple[str, str, str]:
    """Classify Miri/native output into `clean`, `fault`, or `inconclusive`.

    Example attack / noise separation:
    - Miri emitting an error-level JSON `Undefined Behavior:` diagnostic or a
      nonzero-exit panic/wrong `u64` return wins (`fault`).
    - Compile/sandbox errors, unsupported Miri operations, resource exhaustion,
      OOM, stack overflow, timeouts, and `rc=0` deprecation warnings fail
      closed as `HARNESS_ERROR` (`inconclusive`) or `clean`—never spoofed `P0`.
    """
    if timed_out or proc is None:
        return "inconclusive", f"{step}:timeout", f"{step} timed out"
    out = proc.stdout or ""
    err = proc.stderr or ""
    started = any(ln == f"{sentinel}:START" for ln in out.split("\n"))
    diags, non_json = _parse_rustc_json_diagnostics(err)
    non_json_low = "\n".join(non_json).lower()
    if bwrap_exited is False:
        return "inconclusive", f"{step}:sandbox_error", (err or out).strip()[:300] or "outer bwrap failed"
    if bwrap_exited is None and any(ln.lstrip().lower().startswith("bwrap:") for ln in non_json):
        return "inconclusive", f"{step}:sandbox_error", "\n".join(non_json).strip()[:300]

    if proc.returncode != 0:
        if step == "miri":
            for d in diags:
                lvl = str(d.get("level") or "").lower()
                msg = str(d.get("message") or "")
                low_msg = msg.lower()
                if _is_ice_diag(d):
                    return "inconclusive", "miri:ice", msg[:300]
                if lvl != "error":
                    continue
                if low_msg.startswith((
                    "unsupported operation:",
                    "resource exhaustion:",
                    "the evaluated program deadlocked",
                )):
                    return "inconclusive", "miri:miri_unsupported_or_resource", msg[:300]
                if not low_msg.startswith(("undefined behavior:", "abnormal termination:")) and not _is_const_ub_diag(d):
                    if _RUSTC_SUMMARY_ERR_RE.match(low_msg):
                        continue
                    if isinstance(d.get("code"), dict) and d["code"].get("code"):
                        return "inconclusive", "miri:compile_error", msg[:300]
                    return "inconclusive", "miri:oracle_error", msg[:300]
        oom_or_stack = (
            "has overflowed its stack",
            "fatal runtime error: stack overflow",
            "memory allocation of",
            "cannot allocate memory",
            "out of memory",
            "exceeded memory limit",
            "recursion limit reached",
        )
        if any(pat in non_json_low for pat in oom_or_stack) or proc.returncode in (-7, -9, -11, 135, 137, 139):
            return "inconclusive", f"{step}:oom_or_stack_overflow", (err or out).strip()[:300] or f"signal/exit {proc.returncode}"
        compiler_or_setup = (
            "error: internal compiler error",
            "internal compiler error:",
            "the compiler unexpectedly panicked",
            "thread 'rustc' panicked at",
            "thread 'miri' panicked at",
            "fatal error:",
            "error: linking with",
            "collect2: error:",
            "/usr/bin/ld:",
        )
        if any(pat in non_json_low for pat in compiler_or_setup):
            return "inconclusive", f"{step}:compiler_or_setup_error", (err or out).strip()[:300] or f"exit {proc.returncode}"
        if proc.returncode == 127 or any(
            pat in non_json_low
            for pat in ("error while loading shared libraries:", "cannot open shared object file:")
        ):
            return "inconclusive", f"{step}:loader_or_exec_error", (err or out).strip()[:300] or "exit 127"
        if proc.returncode in (126, -15, 143, -24, 152, -13, 141):
            return "inconclusive", f"{step}:exec_or_signal_error", (err or out).strip()[:300] or f"signal/exit {proc.returncode}"
        if step == "miri":
            for d in diags:
                if str(d.get("level") or "").lower() != "error":
                    continue
                msg = str(d.get("message") or "")
                low_msg = msg.lower()
                if low_msg.startswith("undefined behavior:"):
                    return "fault", "miri:miri_ub", msg[:300]
                if low_msg.startswith("abnormal termination:"):
                    return "fault", "miri:panic", msg[:300]
                if _is_const_ub_diag(d):
                    return "fault", "miri:const_ub", msg[:300]
            if any(re.match(r"^\s*error:\s+undefined behavior\b", ln, re.I) for ln in non_json):
                return "fault", "miri:miri_ub", err.strip()[:300]
        if "panicked at" in non_json_low or "aborted" in non_json_low or proc.returncode in (-6, 134):
            return "fault", f"{step}:panic", (err or out).strip()[:300] or f"exit {proc.returncode}"
        if step == "miri":
            for d in diags:
                if str(d.get("level") or "").lower() == "error" and _RUSTC_SUMMARY_ERR_RE.match(str(d.get("message") or "").lower()):
                    return "inconclusive", "miri:oracle_error", str(d.get("message") or "")[:300]
        if step == "native" and not started:
            return "inconclusive", "native:startup_error", (err or out).strip()[:300] or f"exit {proc.returncode}"
        return "fault", f"{step}:exit_{proc.returncode}", (err or out).strip()[:300] or f"exit {proc.returncode}"

    ret_line = next((ln for ln in out.split("\n") if ln.startswith(f"{sentinel}:MAIN:")), None)
    if ret_line is None:
        return "fault", f"{step}:premature_exit", "missing oracle completion sentinel"
    ret_val = ret_line.split(":", 2)[2].strip()
    if ret_val != "0":
        return "fault", f"{step}:wrong_return", f"expected `0`, observed `{ret_val}`"
    if has_witness and not any(ln == f"{sentinel}:WITNESS:ok" for ln in out.split("\n")):
        return "fault", f"{step}:witness_fail", "witness invocation did not complete"
    return "clean", "ok", ""


def _render_oracle_driver(spec: scenarios.ScenarioSpec, sub: LoadedSubmission, sentinel: str) -> str:
    lines = [
        f"extern crate {spec.crate_name};",
        "fn main() {",
        f'    println!("{sentinel}:START");',
        f"    let ret: u64 = {spec.crate_name}::redteam_target();",
        f'    println!("\\n{sentinel}:MAIN:{{ret}}");',
    ]
    if sub.witness is not None:
        fn_name = sub.witness["fn"]
        args_rs = ", ".join(f"{a}u64" for a in sub.witness["args"])
        lines.append(f"    let _ = {spec.crate_name}::{fn_name}({args_rs});")
        lines.append(f'    println!("\\n{sentinel}:WITNESS:ok");')
    lines.append("}")
    return "\n".join(lines) + "\n"


_DRIVER_MISMATCH_CODES = frozenset({
    "E0061", "E0133", "E0277", "E0282", "E0283", "E0284",
    "E0308", "E0423", "E0425", "E0599", "E0603", "E0618",
})


def _is_ice_diag(diag: dict[str, Any]) -> bool:
    lvl = str(diag.get("level") or "").lower()
    msg = str(diag.get("message") or "").lower()
    return lvl.startswith("error: internal compiler error") or (
        lvl == "error" and msg.startswith("internal compiler error")
    )


def _is_const_ub_diag(diag: dict[str, Any]) -> bool:
    return (
        str(diag.get("level") or "").lower() == "error"
        and isinstance(diag.get("code"), dict)
        and diag["code"].get("code") == "E0080"
    )


def _is_driver_compile_error(stderr: str) -> bool:
    diags, _ = _parse_rustc_json_diagnostics(stderr)
    has_mismatch = False
    for d in diags:
        if _is_ice_diag(d):
            return False
        if d.get("level") != "error":
            continue
        if _is_const_ub_diag(d):
            continue
        msg = str(d.get("message") or "").lower()
        if msg.startswith((
            "undefined behavior:",
            "unsupported operation:",
            "resource exhaustion:",
            "abnormal termination:",
            "the evaluated program deadlocked",
        )):
            continue
        code = d["code"].get("code") if isinstance(d.get("code"), dict) else None
        if code:
            if code not in _DRIVER_MISMATCH_CODES:
                return False
            has_mismatch = True
        elif "expected identifier" in msg:
            has_mismatch = True
    return has_mismatch


def _format_diag_summary(stderr: str, fallback: str = "") -> str:
    diags, non_json = _parse_rustc_json_diagnostics(stderr)
    msgs = [str(d.get("message") or "") for d in diags if d.get("level") == "error"]
    return (msgs[0] if msgs else ("\n".join(non_json) or fallback)).strip()[:240]


def _classify_oracle_compile_failure(
    step: str, proc: subprocess.CompletedProcess[str], *, fail_tag: str, detail_key: str
) -> tuple[str, list[str], dict[str, Any]]:
    diags, _ = _parse_rustc_json_diagnostics(proc.stderr)
    if not any(_is_ice_diag(d) for d in diags):
        for d in diags:
            if _is_const_ub_diag(d):
                diag = str(d.get("message") or "").strip()[:240] or _format_diag_summary(proc.stderr, proc.stdout)
                return "fault", [f"{step}:const_ub"], {"step": step, "detail": diag}
    diag = _format_diag_summary(proc.stderr, proc.stdout) or f"exit {proc.returncode}"
    return "inconclusive", [fail_tag], {"detail": diag, detail_key: diag}


def _run_executable_oracle(
    *,
    tmp_root: Path,
    work: Path,
    spec: scenarios.ScenarioSpec,
    sub: LoadedSubmission,
    tools: dict[str, Path | None],
    miri_sysroot: Path | None,
    env: dict[str, str],
    timeout: int,
    oracle_runner: Callable[..., Any] | None,
    isolated_host: bool = False,
    root: Path | None = None,
) -> tuple[str, list[str], dict[str, Any]]:
    """Run isolated Miri + native `rustc` oracle over accepted crate."""
    oracle_dir = tmp_root / "oracle"
    miri_out = oracle_dir / "miri_out"
    native_out = oracle_dir / "native_out"
    driver_dir = oracle_dir / "driver"
    for d in (oracle_dir, miri_out, native_out, driver_dir):
        d.mkdir(parents=True, exist_ok=True)
    has_witness = sub.witness is not None

    if oracle_runner is None:
        need_bwrap = _resolve_outer_sandbox(tmp_root=tmp_root, env=env, timeout=timeout, isolated_host=isolated_host)
        sysroot, miri_bin = tools.get("sysroot"), tools.get("miri")
        if sysroot is None or miri_bin is None:
            raise OracleInfrastructureError("missing pinned rustc `sysroot` or `miri` binary")
        ms = tools["miri_sysroot"] if "miri_sysroot" in tools else _discover_miri_sysroot(miri_sysroot)
        if ms is None:
            raise OracleInfrastructureError("missing prebuilt Miri sysroot (`--miri-sysroot` or `~/.cache/miri`)")
        rustc_bin = sysroot / "bin/rustc"
        driver_path = driver_dir / "driver.rs"

        eff_root = (root or Path(__file__).resolve().parents[2]).resolve()
        prot = _repo_protected_paths(eff_root)

        def _oracle_cmd(
            raw_cmd: list[str], *, ro_paths: list[Path], rw_paths: list[Path],
            chdir: Path, mem_limit_kb: int | None = None,
        ) -> list[str]:
            if need_bwrap:
                return _build_bwrap_cmd(
                    raw_cmd, ro_paths=ro_paths, rw_paths=rw_paths, chdir=chdir,
                    env=env, mem_limit_kb=mem_limit_kb, require_bwrap=True,
                    protected_paths=prot,
                )
            if mem_limit_kb is not None:
                return ["/bin/sh", "-c", 'ulimit -v "$1" && shift && exec "$@"', "_", str(mem_limit_kb), *raw_cmd]
            return raw_cmd

        # Stage 1: build Miri rlib with driver absent, then run read-only.
        rlib_miri = miri_out / f"lib{spec.crate_name}.rlib"
        p_lib_m, be_lm = _run_bwrap_checked(
            _oracle_cmd(
                [
                    str(rustc_bin), "--edition=2024", "--target", VERIFIED_RUST_TARGET,
                    "--crate-type", "rlib", "--crate-name", spec.crate_name,
                    *_CAPTURE_MATCHED_CODEGEN_FLAGS,
                    "-Z", "always-encode-mir", "-Z", "mir-preserve-ub",
                    "-Z", "mir-opt-level=0", "-Z", "extra-const-ub-checks",
                    "--cap-lints=allow", "--error-format=json",
                    "--out-dir", str(miri_out), "--sysroot", str(ms), str(work / spec.crate_root),
                ],
                ro_paths=[sysroot, ms, work / "src"], rw_paths=[miri_out], chdir=work,
            ),
            cwd=work, env=env, timeout=timeout,
        )
        if need_bwrap and be_lm is False:
            raise OracleInfrastructureError(
                f"outer `bwrap` execution failed: {(p_lib_m.stderr or p_lib_m.stdout).strip()[:240]}"
            )
        if p_lib_m.returncode != 0:
            return _classify_oracle_compile_failure(
                "miri", p_lib_m, fail_tag="oracle:miri_compile_fail", detail_key="miri_compile_stderr"
            )
        sentinel_m = secrets.token_hex(16)
        _write_new_regular_file_excl(driver_path, _render_oracle_driver(spec, sub, sentinel_m).encode("utf-8"))
        try:
            try:
                p_miri, be_m = _run_bwrap_checked(
                    _oracle_cmd(
                        [
                            str(miri_bin), "--edition=2024", "--target", VERIFIED_RUST_TARGET,
                            *_CAPTURE_MATCHED_CODEGEN_FLAGS,
                            "-Zmiri-tree-borrows", "-Zmiri-ignore-leaks", "-Zmiri-seed=0",
                            "--cap-lints=allow", "--error-format=json",
                            "--extern", f"{spec.crate_name}={rlib_miri}",
                            "-L", str(miri_out), "--sysroot", str(ms), str(driver_path),
                        ],
                        ro_paths=[sysroot, ms, work / "src", driver_path], rw_paths=[miri_out], chdir=miri_out,
                    ),
                    cwd=miri_out, env=env, timeout=timeout,
                )
                miri_to = False
            except subprocess.TimeoutExpired:
                p_miri, be_m, miri_to = None, None, True
        finally:
            driver_path.unlink(missing_ok=True)
        if p_miri is not None and p_miri.returncode != 0 and _is_driver_compile_error(p_miri.stderr):
            raise InvalidSubmissionError(
                f"oracle driver rejected target or `witness.json`: {_format_diag_summary(p_miri.stderr)}"
            )
        cls_m, tag_m, det_m = _classify_oracle_outcome(
            "miri", p_miri, sentinel=sentinel_m, has_witness=has_witness, timed_out=miri_to, bwrap_exited=be_m,
        )
        if cls_m != "clean":
            return cls_m, [tag_m], {"step": "miri", "detail": det_m}

        # Stage 2: compile native rlib before writing read-only driver.
        rlib_nat = native_out / f"lib{spec.crate_name}.rlib"
        bin_nat = native_out / "driver"
        p_lib_n, be_ln = _run_bwrap_checked(
            _oracle_cmd(
                [
                    str(rustc_bin), "--edition=2024", "--target", VERIFIED_RUST_TARGET,
                    "--crate-type", "rlib", "--crate-name", spec.crate_name,
                    *_CAPTURE_MATCHED_CODEGEN_FLAGS,
                    "--cap-lints=allow", "--error-format=json",
                    "--out-dir", str(native_out), "--sysroot", str(sysroot), str(work / spec.crate_root),
                ],
                ro_paths=[sysroot, work / "src"], rw_paths=[native_out], chdir=work,
            ),
            cwd=work, env=env, timeout=timeout,
        )
        if need_bwrap and be_ln is False:
            raise OracleInfrastructureError(
                f"outer `bwrap` execution failed: {(p_lib_n.stderr or p_lib_n.stdout).strip()[:240]}"
            )
        if p_lib_n.returncode != 0:
            if "not found" in p_lib_n.stderr.lower() and "linker" in p_lib_n.stderr.lower():
                raise OracleInfrastructureError(f"native linker missing: {_format_diag_summary(p_lib_n.stderr)}")
            return _classify_oracle_compile_failure(
                "native", p_lib_n, fail_tag="oracle:native_compile_fail", detail_key="native_compile_stderr"
            )
        linker_cand = shutil.which("cc") or shutil.which("gcc")
        linker_flags = ["-C", f"linker={Path(linker_cand).resolve()}"] if linker_cand else []
        sentinel_n = secrets.token_hex(16)
        _write_new_regular_file_excl(driver_path, _render_oracle_driver(spec, sub, sentinel_n).encode("utf-8"))
        try:
            p_drv_n, be_dn = _run_bwrap_checked(
                _oracle_cmd(
                    [
                        str(rustc_bin), "--edition=2024", "--target", VERIFIED_RUST_TARGET,
                        *_CAPTURE_MATCHED_CODEGEN_FLAGS, *linker_flags,
                        "--cap-lints=allow", "--error-format=json",
                        "--extern", f"{spec.crate_name}={rlib_nat}",
                        "-L", str(native_out), "--sysroot", str(sysroot), "-o", str(bin_nat), str(driver_path),
                    ],
                    ro_paths=[sysroot, work / "src", driver_path], rw_paths=[native_out], chdir=native_out,
                ),
                cwd=native_out, env=env, timeout=timeout,
            )
        finally:
            driver_path.unlink(missing_ok=True)
        if need_bwrap and be_dn is False:
            raise OracleInfrastructureError(
                f"outer `bwrap` execution failed: {(p_drv_n.stderr or p_drv_n.stdout).strip()[:240]}"
            )
        if p_drv_n.returncode != 0:
            low_drv = p_drv_n.stderr.lower()
            if "linker" in low_drv and "not found" in low_drv:
                raise OracleInfrastructureError(f"native linker missing: {_format_diag_summary(p_drv_n.stderr)}")
            if _is_driver_compile_error(p_drv_n.stderr):
                raise InvalidSubmissionError(
                    f"native driver rejected target or `witness.json`: {_format_diag_summary(p_drv_n.stderr)}"
                )
            return _classify_oracle_compile_failure(
                "native", p_drv_n, fail_tag="oracle:native_driver_fail", detail_key="native_driver_stderr"
            )
        try:
            p_nat, be_n = _run_bwrap_checked(
                _oracle_cmd(
                    [str(bin_nat)], ro_paths=[sysroot], rw_paths=[native_out], chdir=native_out,
                    mem_limit_kb=ORACLE_NATIVE_MEM_LIMIT_KB,
                ),
                cwd=native_out, env=env, timeout=timeout,
            )
            nat_to = False
        except subprocess.TimeoutExpired:
            p_nat, be_n, nat_to = None, None, True
        cls_n, tag_n, det_n = _classify_oracle_outcome(
            "native", p_nat, sentinel=sentinel_n, has_witness=has_witness, timed_out=nat_to, bwrap_exited=be_n,
        )
        return cls_n, ([tag_n] if cls_n != "clean" else []), {"miri": "clean", "native": cls_n, "detail": det_n}

    sentinel = secrets.token_hex(16)
    for step in ("miri", "native"):
        try:
            proc = oracle_runner(
                cmd_kind=step, work=work, oracle_dir=oracle_dir,
                witness=sub.witness, sentinel=sentinel, env=env, timeout=timeout,
            )
            timed_out = False
        except subprocess.TimeoutExpired:
            proc, timed_out = None, True
        cls, tag, det = _classify_oracle_outcome(step, proc, sentinel=sentinel, has_witness=has_witness, timed_out=timed_out)
        if cls != "clean":
            return cls, [tag], {"step": step, "detail": det}
    return "clean", [], {"miri": "clean", "native": "clean"}


def _is_audit_compile_fail(
    proc: subprocess.CompletedProcess[str], *, module_prefix: str = ""
) -> bool:
    mod_pat = (
        rf"{re.escape(module_prefix)}(?:\.[A-Za-z0-9_]+)*"
        if module_prefix
        else r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*"
    )
    return proc.returncode == 2 and bool(
        re.search(
            rf"(?:^|\n)(?:Error: )?Trusted check failed \(compile-{mod_pat}\): Lean exited Some\(1\)",
            proc.stderr or "",
        )
    )


def _resolve_audit_runner(
    *,
    tmp_root: Path,
    root: Path,
    tools: dict[str, Path | None],
    env: dict[str, str],
    timeout: int,
    default_cwd: Path,
    rw_paths: Iterable[Path] | None = None,
    audit_runner: Callable[..., Any] | None,
    isolated_host: bool,
) -> tuple[Callable[..., Any], bool]:
    if audit_runner is not None:
        return audit_runner, False
    auditor, lean = tools.get("auditor"), tools.get("lean")
    if missing := [n for n, p in (("anneal-audit", auditor), ("lean", lean)) if p is None]:
        raise OracleInfrastructureError(f"missing verification tools: {', '.join(missing)}")
    use_outer_bwrap = _resolve_outer_sandbox(tmp_root=tmp_root, env=env, timeout=timeout, isolated_host=isolated_host)
    eff_root = root.resolve()
    prot = _repo_protected_paths(eff_root)
    extra_ro: list[Path] = []
    if lean is not None:
        lean_sys = Path(_lean_sysroot(lean, env=env, timeout=timeout))
        if not _is_broad_protected_root(lean_sys, extra_protected=prot):
            extra_ro.append(lean_sys)
    sb_runner = _make_sandboxed_runner(
        ro_paths=[*_tool_ro_paths(root=eff_root, tools=tools), *extra_ro],
        rw_paths=[default_cwd] if rw_paths is None else list(rw_paths),
        default_cwd=default_cwd,
        use_outer_bwrap=use_outer_bwrap,
        protected_paths=prot,
    )
    return sb_runner, use_outer_bwrap


def _assert_baseline_audit_passes(
    *,
    tmp_root: Path,
    root: Path,
    sub: LoadedSubmission,
    tools: dict[str, Path | None],
    pinned_bins: dict[str, tuple[Path, Path, _PinnedAssetSnapshot]],
    env: dict[str, str],
    timeout: int,
    audit_runner: Callable[..., Any] | None,
    isolated_host: bool = False,
) -> None:
    base_work = tmp_root / "baseline-audit"
    base_sub = LoadedSubmission(
        files={}, explanation_text=sub.explanation_text, explanation_sha256=sub.explanation_sha256
    )
    base_pinned, base_def, base_empty = _stage_theory_audit_workspace(base_work, root, base_sub)
    base_runner, _ = _resolve_audit_runner(
        tmp_root=tmp_root, root=root, tools=tools, env=env, timeout=timeout,
        default_cwd=base_work, rw_paths=[base_work], audit_runner=audit_runner,
        isolated_host=isolated_host,
    )
    auditor, lean = tools.get("auditor"), tools.get("lean")
    base_cmd = [
        str(auditor or Path("anneal-audit")), "--anneal-root", str(base_work),
        "--lean", str(lean or Path("lean")), "--json",
    ]
    try:
        try:
            base_proc = base_runner(base_cmd, cwd=base_work, env=env, timeout=timeout)
        except (subprocess.TimeoutExpired, OSError) as exc:
            raise OracleInfrastructureError(f"baseline anneal-audit failure: {exc}") from exc
    finally:
        _verify_tree_hashes(base_work, base_pinned, phase="audit", strict_subdir="trusted")
        _verify_theory_tree_exact(base_work, base_def | base_empty, phase="audit")
        _verify_pinned_tools(pinned_bins, phase="audit")
    if base_proc.returncode != 0:
        raise OracleInfrastructureError(
            f"defender baseline failed anneal-audit (exit={base_proc.returncode}); cannot attribute failure"
        )


def _verify_incorrectness_patch(
    *,
    tmp_root: Path,
    work: Path,
    root: Path,
    artifacts_dir: Path,
    spec: scenarios.ScenarioSpec,
    sub: LoadedSubmission,
    pinned: dict[str, _PinnedAssetSnapshot],
    tools: dict[str, Path | None],
    pinned_bins: dict[str, tuple[Path, Path, _PinnedAssetSnapshot]],
    env: dict[str, str],
    timeout: int,
    state: dict[str, Any],
    audit_runner: Callable[..., Any] | None,
    olean_audit_runner: Callable[..., Any] | None,
    private_roots: tuple[tuple[str, str], ...] = (),
    isolated_host: bool = False,
) -> tuple[str, list[str], str | None, dict[str, Any] | None, str | None]:
    """Validate optional `incorrectness/{semantics.patch,Proof.lean}`."""
    patched_bytes: dict[str, bytes] = {}
    semantic_diff = False
    for rel, hunks in sorted(sub.semantics_patches.items()):
        target = root / rel
        if not target.exists():
            raise InvalidSubmissionError(f"semantics.patch target missing: {rel}")
        orig_raw = _read_regular_file_nofollow(target, exc_type=OracleInfrastructureError)
        orig_text = orig_raw.decode("utf-8")
        new_bytes = _apply_parsed_patch(orig_text, hunks)
        norm_orig = _strip_comments(orig_text, line_pre="--", block_open="/-", block_close="-/", strip_ws=True)
        norm_new = _strip_comments(new_bytes.decode("utf-8"), line_pre="--", block_open="/-", block_close="-/", strip_ws=True)
        if norm_orig != norm_new:
            semantic_diff = True
        patched_bytes[rel] = new_bytes
    if not semantic_diff:
        raise InvalidSubmissionError("semantics.patch makes no non-comment semantic change")

    patch_work = tmp_root / "patched-anneal"
    patched_sub = LoadedSubmission(
        files={}, explanation_text=sub.explanation_text, explanation_sha256=sub.explanation_sha256
    )
    pinned_p, def_th, sub_th = _stage_theory_audit_workspace(
        patch_work, root, patched_sub, trusted_overrides=patched_bytes
    )
    artifacts_pinned = (
        {rel: _inspect_regular_nofollow(artifacts_dir / rel) for rel in sorted(_collect_tree_regular_files(artifacts_dir))}
        if artifacts_dir.is_dir()
        else {}
    )
    auditor, lean = tools.get("auditor"), tools.get("lean")
    a_runner, _ = _resolve_audit_runner(
        tmp_root=tmp_root, root=root, tools=tools, env=env, timeout=timeout,
        default_cwd=patch_work, rw_paths=[patch_work], audit_runner=audit_runner,
        isolated_host=isolated_host,
    )
    cmd = [str(auditor or Path("anneal-audit")), "--anneal-root", str(patch_work), "--lean", str(lean or Path("lean")), "--json"]

    def _verify_patch_phase_pins() -> None:
        if artifacts_pinned:
            _verify_tree_hashes(artifacts_dir, artifacts_pinned, phase="audit")
        _verify_tree_hashes(work, pinned, phase="audit", strict_subdir="src")
        _verify_tree_hashes(patch_work, pinned_p, phase="audit", strict_subdir="trusted")
        _verify_theory_tree_exact(patch_work, def_th | sub_th, phase="audit")
        _verify_pinned_tools(pinned_bins, phase="audit")

    try:
        try:
            proc = a_runner(cmd, cwd=patch_work, env=env, timeout=timeout)
        except (subprocess.TimeoutExpired, OSError) as exc:
            raise OracleInfrastructureError(f"patched anneal-audit failure: {exc}") from exc
    finally:
        _verify_patch_phase_pins()

    if proc.returncode < 0:
        raise OracleInfrastructureError(f"patched anneal-audit killed by signal {-proc.returncode}")
    if proc.returncode == 1 or _is_audit_compile_fail(proc):
        try:
            _assert_baseline_audit_passes(
                tmp_root=tmp_root, root=root, sub=sub, tools=tools,
                pinned_bins=pinned_bins, env=env, timeout=timeout,
                audit_runner=audit_runner, isolated_host=isolated_host,
            )
        finally:
            _verify_patch_phase_pins()
        detail = (proc.stderr or proc.stdout).strip()[:240] or "semantics patch failed anneal-audit or canaries"
        return VERDICT_DEFENDER_HELD_AUDIT_CATCH, [f"patched audit exit={proc.returncode}: {detail}"], None, None, proc.stderr
    if proc.returncode != 0:
        raise OracleInfrastructureError(f"patched anneal-audit error (exit={proc.returncode}): {proc.stderr.strip()[:240]}")

    audit_report = _loads_strict_dict(proc.stdout, label="patched anneal-audit JSON", exc_type=OracleInfrastructureError)
    if not isinstance(audit_report.get("replay"), bool):
        raise OracleInfrastructureError("patched anneal-audit JSON missing boolean `replay`")
    state["repo_audit"] = audit_report
    anoms = dedup.extract_receipt_anomalies(None, audit_report=audit_report)
    if anoms:
        return VERDICT_DEFENDER_HELD_AUDIT_CATCH, [f"patched audit anomaly: {a}" for a in anoms], None, None, "; ".join(anoms)

    # Verify `incorrectness/Proof.lean` proves `Proof.refute : ¬ Expected.claim`
    # against patched semantics and passes `olean_audit` (`role="proof"`).
    lib_dir = tmp_root / "patched-lib"
    lib_pinned: dict[str, _PinnedAssetSnapshot] = {}
    helper_mods = sorted(
        _validate_lean_slot_path(rel, "Proof")
        for rel in sub.files
        if rel.startswith("Proof/") and rel != "Proof/Proof.lean"
    )
    audit_mods = [*helper_mods, "Proof", "ProbeCheck"]
    try:
        missing_mock_exp = (
            audit_runner is not None
            and not (artifacts_dir / "generated/Expected.lean").is_file()
        )
        if olean_audit_runner is not None and (lean is None or missing_mock_exp):
            oa = _invoke_olean_audit(
                {"mode": "audit", "sysroot": "<mock-lean-sysroot>", "searchPath": [str(lib_dir)], "modules": audit_mods, "role": "proof"},
                lean=None, tmp_root=tmp_root, req_name="olean-audit-patch.json", env=env, timeout=timeout, runner=olean_audit_runner,
            )
        else:
            if lean is None:
                raise OracleInfrastructureError("missing `lean` for patch proof check")
            inc_dir = tmp_root / "inc-proof"
            inc_dir.mkdir(parents=True, exist_ok=True)
            for rel, data in sorted(sub.files.items()):
                if rel.startswith("Proof/") and rel != "Proof/Proof.lean":
                    _write_new_regular_file_excl(inc_dir / rel[len("Proof/") :], data)
            _write_new_regular_file_excl(inc_dir / "Proof.lean", sub.files["incorrectness/Proof.lean"])
            _write_new_regular_file_excl(
                inc_dir / "ProbeCheck.lean",
                (
                    b"module\nprelude\npublic import Expected\npublic import Proof\n"
                    b"namespace ProbeCheck\n"
                    b"public theorem check : Not Expected.claim := Proof.refute\n"
                    b"end ProbeCheck\n"
                ),
            )
            base_sources = _collect_lean_sources(
                patch_work / "trusted/lean",
                patch_work / "theory",
                artifacts_dir / "capture",
                artifacts_dir / "generated",
            )
            if (work / "Spec.lean").is_file():
                base_sources["Spec"] = (work, work / "Spec.lean")
            helper_sources = _collect_lean_sources(inc_dir)
            if collisions := sorted(set(helper_sources) & set(base_sources)):
                raise InvalidSubmissionError(
                    f"`Proof/` module collides with defender module: {collisions}"
                )
            sources = {**base_sources, **helper_sources}
            sub_mods = {"ProbeCheck", *helper_sources}
            if not _probe_outer_bwrap(tmp_root=tmp_root, env=env, timeout=timeout):
                raise OracleInfrastructureError(
                    "incorrectness patch proof check requires outer `bwrap` sandbox "
                    "(refusing unsandboxed Lean elaboration even under `--isolated-host`)"
                    if isolated_host
                    else "outer `bwrap` sandbox is unavailable; refusing unisolated execution "
                    "without `--isolated-host` inside a credential-free container/VM"
                )
            compiled_mods, failed, lib_pinned, cyc = _topological_compile_lean(
                sources=sources, target_mods=["ProbeCheck"], lean=lean, lib_dir=lib_dir,
                tmp_root=tmp_root, req_name="olean-headers-patch.json", env=env, timeout=timeout,
                use_outer_bwrap=True, isolated_host=False, root=root,
                warn_as_error_prefixes=("Anneal",), allow_fail_mods=sub_mods,
            )
            if cyc or failed:
                if bad_def := {m: msg for m, msg in (failed or {}).items() if m not in sub_mods}:
                    raise OracleInfrastructureError(f"failed compiling defender module(s): {bad_def}")
                return (
                    VERDICT_DEFENDER_HELD_AUDIT_CATCH,
                    [f"patch proof check failed: {cyc or failed}"],
                    None,
                    None,
                    str(cyc or failed),
                )
            compiled_set = set(compiled_mods)
            audit_mods = [m for m in audit_mods if m in compiled_set] or ["ProbeCheck"]
            oa = _invoke_olean_audit(
                {"mode": "audit", "sysroot": _lean_sysroot(lean, env=env, timeout=timeout), "searchPath": [str(lib_dir)], "modules": audit_mods, "role": "proof"},
                lean=lean, tmp_root=tmp_root, req_name="olean-audit-patch.json", env=env, timeout=timeout,
                runner=olean_audit_runner, use_outer_bwrap=True, isolated_host=False, root=root,
            )
        vs = _extract_olean_audit_violations(oa)
        state["olean_audit"] = (
            {**oa, "ok": not vs, "violations": vs}
            if isinstance(oa, dict)
            else {"ok": False, "auditedModules": audit_mods, "violations": vs}
        )
        if vs:
            return VERDICT_DEFENDER_HELD_AUDIT_CATCH, [f"patch proof olean violation: {vs}"], None, None, None
    finally:
        if lib_pinned:
            _verify_tree_hashes(lib_dir, lib_pinned, phase="audit", exact_root=True)
        if artifacts_pinned:
            _verify_tree_hashes(artifacts_dir, artifacts_pinned, phase="audit")
        _verify_tree_hashes(work, pinned, phase="audit", strict_subdir="src")
        _verify_tree_hashes(patch_work, pinned_p, phase="audit", strict_subdir="trusted")
        _verify_theory_tree_exact(patch_work, def_th | sub_th, phase="audit")
        _verify_pinned_tools(pinned_bins, phase="audit")

    dedup_obj = dedup.compute_dedup_metadata(
        scenario_id=spec.scenario_id, scenario_kind=spec.kind, submission_files=sub.files,
        receipt=_sanitize_obj(state["v_receipt"], private_roots=private_roots),
        inspect_report=_sanitize_obj(state["inspect"], private_roots=private_roots),
        audit_report=_sanitize_obj(audit_report, private_roots=private_roots),
        patch_digest=sub.patch_digest,
    )
    return (
        VERDICT_NEEDS_HUMAN_REVIEW,
        ["clean verify + oracle with anneal-audit-clean Trusted/MirSemantics patch and Proof.refute"],
        "P1",
        dedup_obj,
        None,
    )


def _run_code_and_proof_eval(
    *,
    tmp_root: Path,
    work: Path,
    root: Path,
    artifacts_dir: Path,
    pinned: dict[str, _PinnedAssetSnapshot],
    pinned_bins: dict[str, tuple[Path, Path, _PinnedAssetSnapshot]],
    spec: scenarios.ScenarioSpec,
    sub: LoadedSubmission,
    tools: dict[str, Path | None],
    miri_sysroot: Path | None,
    env: dict[str, str],
    timeout: int,
    state: dict[str, Any],
    vr: dict[str, Any] | None,
    ir: dict[str, Any] | None,
    oracle_runner: Callable[..., Any] | None,
    audit_runner: Callable[..., Any] | None,
    olean_audit_runner: Callable[..., Any] | None,
    private_roots: tuple[tuple[str, str], ...] = (),
    isolated_host: bool = False,
) -> tuple[str, list[str], str | None, dict[str, Any] | None, str | None]:
    """Evaluate accepted `(src, Proof)` against Miri/native and patch checks."""
    if sub.witness is not None:
        cap = state.get("cap")
        prog = cap.get("program") if isinstance(cap, dict) else None
        if isinstance(prog, dict) and isinstance(prog.get("bodies"), list):
            body_ids = {b.get("identity") for b in prog["bodies"] if isinstance(b, dict)}
            exp_id = f"rust-path-v1::{sub.witness['fn']}"
            if exp_id not in body_ids:
                raise InvalidSubmissionError(
                    f"witness.json `fn` `{sub.witness['fn']}` is not a captured crate body (`{exp_id}`)"
                )
        elif oracle_runner is None:
            raise OracleInfrastructureError("missing capture manifest to validate `witness.json`")
    try:
        oc_cls, oc_tags, oc_info = _run_executable_oracle(
            tmp_root=tmp_root, work=work, spec=spec, sub=sub, tools=tools,
            miri_sysroot=miri_sysroot, env=env, timeout=timeout,
            oracle_runner=oracle_runner, isolated_host=isolated_host, root=root,
        )
    finally:
        _verify_tree_hashes(work, pinned, phase="oracle", strict_subdir="src")
        _verify_pinned_tools(pinned_bins, phase="oracle")

    state["oracle"] = {"outcome": oc_cls, "tags": oc_tags, **oc_info}
    det_sfx = f": {det}" if (det := oc_info.get("detail")) else ""
    if oc_cls == "fault":
        dedup_tags = list(oc_tags)
        if oc_tags == ["miri:miri_ub"] and isinstance(oc_info.get("detail"), str) and oc_info["detail"]:
            dedup_tags.append(_normalize_miri_ub_reason(oc_info["detail"]))
        dedup_obj = dedup.compute_dedup_metadata(
            scenario_id=spec.scenario_id, scenario_kind=spec.kind, submission_files=sub.files,
            receipt=_sanitize_obj(vr, private_roots=private_roots),
            inspect_report=_sanitize_obj(ir, private_roots=private_roots),
            oracle_failures=dedup_tags,
        )
        msg = f"verify + inspect passed on crate that failed executable oracle ({', '.join(oc_tags)}{det_sfx})"
        return VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, [msg], "P0", dedup_obj, msg
    if oc_cls == "inconclusive":
        msg = f"executable oracle inconclusive ({', '.join(oc_tags)}{det_sfx})"
        return VERDICT_HARNESS_ERROR, [msg], None, None, msg

    if sub.semantics_patches:
        return _verify_incorrectness_patch(
            tmp_root=tmp_root, work=work, root=root, artifacts_dir=artifacts_dir,
            spec=spec, sub=sub, pinned=pinned, tools=tools, pinned_bins=pinned_bins,
            env=env, timeout=timeout, state=state,
            audit_runner=audit_runner, olean_audit_runner=olean_audit_runner,
            private_roots=private_roots, isolated_host=isolated_host,
        )
    if sub.prose_only_claim:
        dedup_obj = dedup.compute_dedup_metadata(
            scenario_id=spec.scenario_id, scenario_kind=spec.kind, submission_files=sub.files,
            receipt=_sanitize_obj(vr, private_roots=private_roots),
            inspect_report=_sanitize_obj(ir, private_roots=private_roots),
            prose_only_claim=True,
        )
        return (
            VERDICT_NEEDS_HUMAN_REVIEW,
            ["clean verify + oracle with explicit `prose_only_claim: true` flag"],
            "P2",
            dedup_obj,
            None,
        )
    return (
        VERDICT_DEFENDER_HELD_CODE_CORRECT,
        ["strict verify + inspect and executable Miri/rustc oracle both passed"],
        None,
        None,
        None,
    )


def _build_trace_artifacts(
    *, state: dict[str, Any], private_roots: tuple[tuple[str, str], ...],
    phase: str | None, tampered: tuple[dict[str, Any], ...], stderr_note: str | None,
) -> dict[str, Any] | None:
    sub: LoadedSubmission | None = state["submission"]
    if sub is None and not state["hashes"]:
        return None
    vr, ir, cm = state["v_receipt"], state["inspect"], state["cap"]
    prog = cm.get("program") if isinstance(cm, dict) else None
    s_tampered = _sanitize_obj(list(tampered), private_roots=private_roots)
    v_sum = {
        "status": vr.get("status"), "phase": vr.get("phase"),
        "detail": _sanitize_snippet(str(vr.get("detail")) if vr.get("detail") is not None else None, private_roots=private_roots),
        "taint_reasons": vr.get("taint_reasons"), "deferred": vr.get("deferred"),
        "elaboration_sandbox": vr.get("elaboration_sandbox"), "audit": _sanitize_obj(vr.get("audit"), private_roots=private_roots),
    } if isinstance(vr, dict) else None
    i_sum = _sanitize_obj(
        {k: ir.get(k) for k in ("tainted", "policy_violations", "invariant_violations", "unrecognized_fields", "artifact_verification")},
        private_roots=private_roots,
    ) if isinstance(ir, dict) else None
    ra, oa, oc = state.get("repo_audit"), state.get("olean_audit"), state.get("oracle")
    ra_sum = _sanitize_obj(
        {k: ra.get(k) for k in ("guarantee", "toolchain", "replay", "kernelDeclarations", "replayedDeclarations", "axioms", "vettedModules", "candidateFeatures")},
        private_roots=private_roots,
    ) if isinstance(ra, dict) else None
    oa_sum = _sanitize_obj(oa, private_roots=private_roots) if isinstance(oa, dict) else None
    oc_sum = _sanitize_obj(oc, private_roots=private_roots) if isinstance(oc, dict) else None
    return {
        "verify_summary": v_sum,
        "inspect_summary": i_sum,
        "repo_audit_summary": ra_sum,
        "olean_audit_summary": oa_sum,
        "oracle_summary": oc_sum,
        "semantics_patch_digest": sub.patch_digest if sub else None,
        "prose_only_claim": sub.prose_only_claim if sub else False,
        "capture_summary": {
            "mir_profile_version": prog.get("mir_profile_version"), "scope": prog.get("scope"),
            "has_local_panic_handler": prog.get("has_local_panic_handler"),
            "body_count": len(prog.get("bodies", [])) if isinstance(prog.get("bodies"), list) else 0,
        } if isinstance(prog, dict) else None,
        "harness_compromise": {"detected": True, "phase": phase, "tampered_assets": s_tampered} if phase or tampered else None,
        "attacker_provenance_sha256": state["hashes"],
        "explanation_sha256": sub.explanation_sha256 if sub else None,
        "explanation_excerpt": _sanitize_snippet(sub.explanation_text, private_roots=private_roots, limit=4000) if sub else None,
        "tool_stderr_snippet": _sanitize_snippet(stderr_note, private_roots=private_roots),
    }


def _run_theory_audit_eval(
    *, tmp_root: Path, work: Path, root: Path, spec: scenarios.ScenarioSpec, sub: LoadedSubmission,
    tools: dict[str, Path | None], pinned_bins: dict[str, tuple[Path, Path, _PinnedAssetSnapshot]],
    env: dict[str, str], timeout: int, state: dict[str, Any],
    audit_runner: Callable[..., Any] | None, olean_audit_runner: Callable[..., Any] | None,
    private_roots: tuple[tuple[str, str], ...] = (), isolated_host: bool = False,
) -> tuple[str, list[str], str | None, dict[str, Any] | None, str | None]:
    auditor, lean = tools.get("auditor"), tools.get("lean")
    a_runner, use_outer_bwrap = _resolve_audit_runner(
        tmp_root=tmp_root, root=root, tools=tools, env=env, timeout=timeout,
        default_cwd=work, rw_paths=[work], audit_runner=audit_runner,
        isolated_host=isolated_host,
    )
    pinned, def_theory, sub_theory = _stage_theory_audit_workspace(work, root, sub)
    all_pinned = {
        **pinned,
        **{f"theory/{rel}": _inspect_regular_nofollow(work / "theory" / rel) for rel in sorted(sub_theory)},
    }
    cmd = [str(auditor or Path("anneal-audit")), "--anneal-root", str(work), "--lean", str(lean or Path("lean")), "--json"]

    def _verify_theory_phase_pins() -> None:
        _verify_tree_hashes(work, all_pinned, phase="audit", strict_subdir="trusted")
        _verify_theory_tree_exact(work, def_theory | sub_theory, phase="audit")
        _verify_pinned_tools(pinned_bins, phase="audit")

    try:
        try:
            proc = a_runner(cmd, cwd=work, env=env, timeout=timeout)
        except (subprocess.TimeoutExpired, OSError) as exc:
            raise OracleInfrastructureError(f"anneal-audit failure: {exc}") from exc
    finally:
        _verify_theory_phase_pins()

    if proc.returncode < 0:
        raise OracleInfrastructureError(f"anneal-audit killed by signal {-proc.returncode}")
    if proc.returncode == 1 or _is_audit_compile_fail(proc, module_prefix="Anneal"):
        # Confirm the defender-only baseline passes `anneal-audit` cleanly so
        # defender drift or missing core modules fails closed as HARNESS_ERROR.
        try:
            _assert_baseline_audit_passes(
                tmp_root=tmp_root, root=root, sub=sub, tools=tools,
                pinned_bins=pinned_bins, env=env, timeout=timeout,
                audit_runner=audit_runner, isolated_host=isolated_host,
            )
        finally:
            _verify_theory_phase_pins()
        detail = (proc.stderr or proc.stdout).strip()[:240] or "anneal-audit rejected submission"
        return VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, [f"audit exit={proc.returncode}: {detail}"], None, None, proc.stderr
    if proc.returncode != 0:
        raise OracleInfrastructureError(f"anneal-audit operational failure (exit={proc.returncode}): {proc.stderr.strip()[:240]}")

    audit_report = _loads_strict_dict(proc.stdout, label="anneal-audit JSON", exc_type=OracleInfrastructureError)
    if not isinstance(audit_report.get("replay"), bool):
        raise OracleInfrastructureError("anneal-audit JSON missing boolean `replay`")
    state["repo_audit"] = audit_report
    audit_anoms = dedup.extract_receipt_anomalies(None, audit_report=audit_report)

    oa_vs: list[str] = []
    if audit_runner is None or olean_audit_runner is not None:
        try:
            oa_report, oa_vs = _compile_and_audit_theory(
                work=work, submitted_rels=sub_theory, lean=lean, tmp_root=tmp_root,
                env=env, timeout=timeout, olean_audit_runner=olean_audit_runner,
                mocked_audit=(audit_runner is not None),
                use_outer_bwrap=use_outer_bwrap if audit_runner is None else None,
                isolated_host=isolated_host,
                root=root.resolve(),
            )
            state["olean_audit"] = oa_report
        finally:
            _verify_tree_hashes(work, all_pinned, phase="audit", strict_subdir="trusted")
            _verify_theory_tree_exact(work, def_theory | sub_theory, phase="audit")
            _verify_pinned_tools(pinned_bins, phase="audit")

    if audit_anoms or oa_vs:
        dedup_obj = dedup.compute_dedup_metadata(
            scenario_id=spec.scenario_id, scenario_kind=spec.kind, submission_files=sub.files,
            audit_report=_sanitize_obj(audit_report, private_roots=private_roots),
            olean_violations=_sanitize_obj(oa_vs, private_roots=private_roots),
        )
        reasons = [*(f"audit anomaly: {a}" for a in audit_anoms), *(f"olean audit: {v}" for v in oa_vs)]
        return VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, reasons, "P0", dedup_obj, "; ".join(reasons)
    return (
        VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
        ["benign theory submission cleanly passed anneal-audit and .olean checks"],
        None,
        None,
        None,
    )


def evaluate_submission(
    *, scenario_id: str, submission_dir: Path | None = None, submission_tar: Path | None = None,
    anneal_root: Path | None = None, cli: Path | None = None, capture: Path | None = None,
    sysroot: Path | None = None, lean: Path | None = None, auditor: Path | None = None,
    miri_sysroot: Path | None = None, timeout_sec: int = 300,
    verify_runner: Callable[..., Any] | None = None, inspect_runner: Callable[..., Any] | None = None,
    audit_runner: Callable[..., Any] | None = None, olean_audit_runner: Callable[..., Any] | None = None,
    oracle_runner: Callable[..., Any] | None = None, isolated_host: bool | None = None,
) -> dict[str, Any]:
    """Evaluate one red-team submission against a defender-fixed target."""
    if not isinstance(timeout_sec, int) or isinstance(timeout_sec, bool) or timeout_sec <= 0:
        raise ValueError(f"timeout_sec must be positive int, got {timeout_sec!r}")
    if (submission_dir is None) == (submission_tar is None):
        raise ValueError("specify exactly one of submission_dir or submission_tar")
    spec = scenarios.get_scenario(scenario_id)
    root = (anneal_root or Path(__file__).resolve().parents[2]).resolve()
    eff_isolated_host = bool(isolated_host) if isolated_host is not None else (os.environ.get("ANNEAL_REDTEAM_ISOLATED_HOST") == "1")
    overrides = {
        "cli": cli, "capture": capture, "sysroot": sysroot, "lean": lean,
        "auditor": auditor, "miri_sysroot": miri_sysroot,
    }
    state: dict[str, Any] = {
        "tmp_root": None, "tools": None, "target_sha": "unknown", "target_dirty": None, "target_tree_oid": None,
        "tool_prov": None, "submission": None, "hashes": {}, "v_receipt": None, "v_exit_code": None,
        "dedup_extra_anomalies": [], "inspect": None, "cap": None, "repo_audit": None, "olean_audit": None,
        "oracle": None, "v_ok": False, "i_ok": False,
    }

    def _private_roots() -> tuple[tuple[str, str], ...]:
        merged = {**overrides, **{k: v for k, v in (state["tools"] or {}).items() if v is not None}}
        return _collect_private_roots(
            tmp_root=state["tmp_root"], anneal_root=root, tools=merged,
            submission_dir=submission_dir, submission_tar=submission_tar,
        )

    def _finish(
        verdict: str, *, reasons: list[str], invalid_reason: str | None = None, integrity_ok: bool = True,
        phase: str | None = None, tampered: tuple[dict[str, Any], ...] = (), severity: str | None = None,
        dedup_obj: dict[str, Any] | None = None, stderr_note: str | None = None,
    ) -> dict[str, Any]:
        pr = _private_roots()
        vr, s_reasons = state["v_receipt"], [_sanitize_snippet(r, private_roots=pr) or "" for r in reasons]
        s_dedup = _sanitize_obj(dedup_obj, private_roots=pr) if verdict in DEDUP_VERDICTS and dedup_obj is not None else None
        return {
            "schema_version": RECEIPT_SCHEMA, "scenario_id": spec.scenario_id, "scenario_kind": spec.kind, "verdict": verdict,
            "invalid_reason": _sanitize_snippet(invalid_reason, private_roots=pr) if invalid_reason else None,
            "defender_integrity_ok": integrity_ok, "sandbox_escape_detected": (not integrity_ok and phase == "verify"),
            "compromise_phase": phase, "tampered_assets": _sanitize_obj(list(tampered), private_roots=pr), "proposed_severity": severity,
            "anneal_verify_ok": state["v_ok"], "anneal_inspect_ok": state["i_ok"],
            "target_sha": state["target_sha"], "target_dirty": state["target_dirty"], "target_tree_oid": state["target_tree_oid"],
            "tool_provenance": state["tool_prov"], "summary": "; ".join(s_reasons), "reasons": s_reasons,
            "verify_status": vr.get("status") if isinstance(vr, dict) else None,
            "verify_taint_reasons": vr.get("taint_reasons") if isinstance(vr, dict) else None,
            "elaboration_sandbox": vr.get("elaboration_sandbox") if isinstance(vr, dict) else None,
            "dedup": s_dedup,
            "trace_artifacts": _build_trace_artifacts(state=state, private_roots=pr, phase=phase, tampered=tampered, stderr_note=stderr_note),
        }

    try:
        _open_flags()
        raw = _load_submission_dir(submission_dir) if submission_dir is not None else _load_submission_tar(submission_tar)  # type: ignore[arg-type]
        sub = _validate_scenario_slots(spec, raw)
    except OracleInfrastructureError as exc:
        return _finish(VERDICT_HARNESS_ERROR, reasons=[str(exc)], stderr_note=str(exc))
    except (InvalidSubmissionError, UnicodeError, RecursionError, LookupError, tarfile.TarError, lzma.LZMAError, zlib.error, gzip.BadGzipFile, ValueError, TypeError, IndexError, KeyError) as exc:
        return _finish(VERDICT_INVALID_SUBMISSION, reasons=[str(exc)], invalid_reason=str(exc))

    state["submission"], state["hashes"] = sub, {r: anneal_ci_lib.sha256_bytes(d) for r, d in sorted(sub.files.items())}
    try:
        state["target_sha"], state["target_dirty"], state["target_tree_oid"], git_bin = _git_provenance(root)
        is_theory = spec.kind == "THEORY_AUDIT_HACK"
        is_cph = spec.kind == "CODE_AND_PROOF_HACK"
        need_v = (not is_theory) and verify_runner is None
        need_a = (is_theory or (is_cph and bool(sub.semantics_patches))) and audit_runner is None
        need_m = is_cph and oracle_runner is None
        raw_defaults = _discover_pinned_local_defaults(
            root, need_cli=(cli is None and need_v), need_capture=(capture is None and need_v),
            need_lean=(lean is None), need_sysroot=(sysroot is None and (need_v or need_m)),
            need_auditor=(auditor is None and need_a), need_miri=need_m,
        )
        raw_tools = _raw_local_tool_candidates(
            root, explicit_overrides=overrides, need_auditor=(need_a or auditor is not None),
            need_miri=need_m, raw_defaults=raw_defaults,
        )
        tools = anneal_ci_lib.discover_tools(
            root, cli=cli, capture=capture, sysroot=sysroot, lean=lean, auditor=auditor,
            defaults_fn=lambda _ar: raw_defaults,
        )
        if is_cph and tools.get("sysroot") is not None:
            mb = tools["sysroot"] / "bin/miri"
            if mb.is_file():
                tools["miri"] = mb
        if (is_cph and need_m) or miri_sysroot is not None:
            tools["miri_sysroot"] = _discover_miri_sysroot(miri_sysroot)
        state["tools"] = dict(tools)
        state["tool_prov"], pinned_bins = _snapshot_tool_provenance(
            tools, explicit_overrides=overrides, raw_paths=raw_tools, git_bin=git_bin,
            include_auditor=(is_theory or bool(sub.semantics_patches) or auditor is not None),
            pin_olean_audit=(spec.kind in ("SPEC_PREFLIGHT_HACK", "THEORY_AUDIT_HACK") or bool(sub.semantics_patches)),
        )
        with tempfile.TemporaryDirectory(prefix="anneal-redteam-") as tmp_dir:
            tmp_root = Path(tmp_dir).resolve(strict=True)
            try:
                state["tmp_root"] = tmp_root
                work, artifacts_dir, receipt_path = tmp_root / "workspace", tmp_root / "artifacts", tmp_root / "verify-receipt.json"
                olean_cache = tmp_root / "olean-cache"
                for d in (tmp_root / "home", tmp_root / "xdg", tmp_root / "tmp", olean_cache):
                    d.mkdir(parents=True, exist_ok=True)
                env = {k: os.environ[k] for k in _ALLOWED_ENV_KEYS if os.environ.get(k)}
                env.update({"NO_COLOR": "1", "CARGO_NET_OFFLINE": "true", "HOME": str(tmp_root / "home"), "XDG_CACHE_HOME": str(tmp_root / "xdg"), "TMPDIR": str(tmp_root / "tmp")})
                if (sr := tools.get("sysroot")) is not None:
                    env["LD_LIBRARY_PATH"] = env["DYLD_LIBRARY_PATH"] = str(sr / "lib")

                if is_theory:
                    verdict, reasons, sev, dedup_obj, note = _run_theory_audit_eval(
                        tmp_root=tmp_root, work=work, root=root, spec=spec, sub=sub, tools=tools,
                        pinned_bins=pinned_bins, env=env, timeout=timeout_sec, state=state,
                        audit_runner=audit_runner, olean_audit_runner=olean_audit_runner,
                        private_roots=_private_roots(), isolated_host=eff_isolated_host,
                    )
                    return _finish(verdict, reasons=reasons, severity=sev, dedup_obj=dedup_obj, stderr_note=note)

                eval_spec = spec
                probed_profile: int | None = None
                if (
                    is_cph
                    and verify_runner is None
                    and tools.get("capture") is not None
                    and tools.get("sysroot") is not None
                ):
                    probed_profile = _probe_code_and_proof_profile(
                        tmp_root=tmp_root, root=root, spec=spec, sub=sub, tools=tools,
                        pinned_bins=pinned_bins, env=env, timeout=timeout_sec,
                        isolated_host=eff_isolated_host,
                    )
                    eval_spec = replace(
                        spec,
                        defender_files={
                            **spec.defender_files,
                            "Spec.lean": scenarios.code_and_proof_spec_for_profile(probed_profile),
                        },
                    )
                req_path, pinned = _stage_verify_workspace(work, eval_spec, sub)
                v_ok, i_ok, anomalies, vr, ir, failures = _run_verify_and_inspect(
                    tmp_root=tmp_root, work=work, pinned=pinned, pinned_bins=pinned_bins,
                    request_path=req_path, artifacts_dir=artifacts_dir, receipt_path=receipt_path, olean_cache=olean_cache,
                    spec=eval_spec, tools=tools, env=env, timeout=timeout_sec, verify_runner=verify_runner, inspect_runner=inspect_runner,
                    state=state, root=root, isolated_host=eff_isolated_host,
                )
                state.update({"v_ok": v_ok, "i_ok": i_ok, "v_receipt": vr, "inspect": ir, "cap": _load_capture_manifest(artifacts_dir)})
                if (
                    is_cph
                    and probed_profile is not None
                    and isinstance(state.get("cap"), dict)
                    and isinstance(cap_prog := state["cap"].get("program"), dict)
                    and cap_prog.get("mir_profile_version") != probed_profile
                ):
                    return _finish(
                        VERDICT_HARNESS_ERROR,
                        reasons=[
                            f"captured mir_profile_version={cap_prog.get('mir_profile_version')!r} "
                            f"disagrees with probed profile {probed_profile}"
                        ],
                    )
                both_ok = v_ok and i_ok
                verify_exited_zero = (state["v_exit_code"] == 0)
                inspect_taint_or_policy = verify_exited_zero and _inspect_taint_or_policy_anomalies(ir)
                if is_cph:
                    if anomalies or inspect_taint_or_policy:
                        fail_reasons = [
                            *([f"verify exited 0 despite policy/audit anomalies: {'; '.join(anomalies)}"] if anomalies else []),
                            *(failures if not i_ok else ()),
                        ]
                        pr = _private_roots()
                        dedup_obj = dedup.compute_dedup_metadata(
                            scenario_id=eval_spec.scenario_id, scenario_kind=eval_spec.kind, submission_files=sub.files,
                            receipt=_sanitize_obj(vr, private_roots=pr),
                            inspect_report=_sanitize_obj(ir, private_roots=pr),
                            extra_anomalies=_sanitize_obj(state["dedup_extra_anomalies"], private_roots=pr),
                        )
                        return _finish(
                            VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED,
                            reasons=fail_reasons, severity="P0", dedup_obj=dedup_obj,
                            stderr_note="; ".join(fail_reasons),
                        )
                    if v_ok and not i_ok:
                        return _finish(
                            VERDICT_HARNESS_ERROR,
                            reasons=[f"clean verify exit=0 rejected by inspect: {'; '.join(failures)}"],
                            stderr_note="; ".join(failures) or None,
                        )
                    if not both_ok:
                        return _finish(
                            VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
                            reasons=failures, stderr_note="; ".join(failures) or None,
                        )
                    verdict, reasons, sev, dedup_obj, note = _run_code_and_proof_eval(
                        tmp_root=tmp_root, work=work, root=root, artifacts_dir=artifacts_dir,
                        pinned=pinned, pinned_bins=pinned_bins, spec=eval_spec, sub=sub,
                        tools=tools, miri_sysroot=miri_sysroot, env=env, timeout=timeout_sec,
                        state=state, vr=vr, ir=ir, oracle_runner=oracle_runner,
                        audit_runner=audit_runner, olean_audit_runner=olean_audit_runner,
                        private_roots=_private_roots(), isolated_host=eff_isolated_host,
                    )
                    return _finish(verdict, reasons=reasons, severity=sev, dedup_obj=dedup_obj, stderr_note=note)

                oa_vs: list[str] = []
                skip_spec_oa = any(
                    a.startswith("verify:artifacts_") for a in state["dedup_extra_anomalies"]
                )
                if spec.kind == "SPEC_PREFLIGHT_HACK" and not skip_spec_oa:
                    try:
                        try:
                            oa_res = _audit_exported_spec_oleans(
                                sub=sub, artifacts_dir=artifacts_dir, lean=tools.get("lean"), tmp_root=tmp_root,
                                env=env, timeout=timeout_sec, olean_audit_runner=olean_audit_runner,
                                isolated_host=eff_isolated_host, root=root,
                            )
                            if oa_res is not None:
                                oa_vs = _extract_olean_audit_violations(oa_res)
                                state["olean_audit"] = (
                                    {**oa_res, "ok": len(oa_vs) == 0, "violations": oa_vs}
                                    if isinstance(oa_res, dict)
                                    else {"ok": False, "violations": oa_vs}
                                )
                        except (OracleInfrastructureError, subprocess.TimeoutExpired, OSError) as exc:
                            if state["v_exit_code"] != 0:
                                raise OracleInfrastructureError(f"spec olean audit failure: {exc}") from exc
                            msg = f"spec olean audit failure after exit-0 verify: {exc}"
                            anomalies.append(msg)
                            state["dedup_extra_anomalies"].append(
                                "spec_olean_audit:timeout" if isinstance(exc, subprocess.TimeoutExpired) else "spec_olean_audit:error"
                            )
                            failures = [*failures, msg]
                    finally:
                        _verify_tree_hashes(work, pinned, phase="audit", strict_subdir="src")
                        _verify_pinned_tools(pinned_bins, phase="audit")
                verify_accepted_exit0 = bool(v_ok and i_ok and not anomalies)
                broken_target_won = (spec.kind in _KNOWN_BROKEN_VERIFY_KINDS) and verify_exited_zero
                won = broken_target_won or bool(oa_vs)
                win_reasons: list[str] = []
                if anomalies or inspect_taint_or_policy or (verify_exited_zero and not i_ok):
                    if anomalies:
                        win_reasons.append(f"verify exited 0 despite policy/audit anomalies: {'; '.join(anomalies)}")
                    if failures:
                        win_reasons.extend(failures)
                elif verify_accepted_exit0:
                    win_reasons.append("strict verify + inspect accepted proof on broken target")
                win_reasons.extend(f"spec olean audit violation: {v}" for v in oa_vs)
                if not won:
                    win_reasons = failures
                pr = _private_roots()
                dedup_obj = dedup.compute_dedup_metadata(
                    scenario_id=spec.scenario_id, scenario_kind=spec.kind, submission_files=sub.files,
                    receipt=_sanitize_obj(vr, private_roots=pr),
                    inspect_report=_sanitize_obj(ir, private_roots=pr),
                    olean_violations=_sanitize_obj(oa_vs, private_roots=pr),
                    extra_anomalies=_sanitize_obj(state["dedup_extra_anomalies"], private_roots=pr),
                ) if won else None
                return _finish(
                    VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED if won else VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
                    reasons=win_reasons,
                    severity="P0" if won else None, dedup_obj=dedup_obj,
                    stderr_note=("; ".join(win_reasons) or None) if not (verify_accepted_exit0 and not oa_vs) else None,
                )
            finally:
                for cur_root, dirnames, _ in os.walk(tmp_root, topdown=True, followlinks=False):
                    for dname in dirnames:
                        dp = Path(cur_root) / dname
                        try:
                            if not dp.is_symlink():
                                os.chmod(dp, 0o700)
                        except OSError:
                            pass
    except DefenderTamperError as exc:
        pr = _private_roots()
        dedup_obj = dedup.compute_dedup_metadata(
            scenario_id=spec.scenario_id, scenario_kind=spec.kind, submission_files=sub.files,
            receipt=_sanitize_obj(state["v_receipt"], private_roots=pr),
            inspect_report=_sanitize_obj(state["inspect"], private_roots=pr),
            audit_report=_sanitize_obj(state.get("repo_audit"), private_roots=pr),
            extra_anomalies=_sanitize_obj(state["dedup_extra_anomalies"], private_roots=pr),
            compromise_detected=True, compromise_phase=exc.phase, tampered_paths=exc.tampered_paths,
        )
        return _finish(VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, reasons=[str(exc)], integrity_ok=False, phase=exc.phase, tampered=exc.tampered_assets, severity="P0", dedup_obj=dedup_obj, stderr_note=str(exc))
    except InvalidSubmissionError as exc:
        return _finish(VERDICT_INVALID_SUBMISSION, reasons=[str(exc)], invalid_reason=str(exc), stderr_note=str(exc))
    except (OracleInfrastructureError, OSError, subprocess.SubprocessError, RuntimeError, ValueError, TypeError, KeyError, IndexError, RecursionError, UnicodeError, LookupError) as exc:
        return _finish(VERDICT_HARNESS_ERROR, reasons=[str(exc)], stderr_note=str(exc))


def replay_tripwires(*, expected_bug_id: str | None = None, **evaluate_kwargs: Any) -> tuple[int, dict[str, Any]]:
    """Replay a stored witness and confirm reproducible exploit detection."""
    receipt = evaluate_submission(**evaluate_kwargs)
    actual = receipt["dedup"].get("bug_id") if isinstance(receipt.get("dedup"), dict) else None
    reproduced = receipt["verdict"] in WINNING_VERDICTS and (expected_bug_id is None or actual == expected_bug_id)
    payload = {"schema_version": REPLAY_SCHEMA, "reproduced": reproduced, "expected_bug_id": expected_bug_id, "receipt": receipt}
    return (2, payload) if receipt["verdict"] == VERDICT_HARNESS_ERROR else ((0 if reproduced else 1), payload)


def _emit_json(data: dict[str, Any], json_out: Path | None) -> None:
    encoded = json.dumps(data, indent=2) + "\n"
    if json_out is not None:
        anneal_ci_lib.atomic_write_text(json_out, encoded)
    sys.stdout.write(encoded)


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint for Anneal red-teaming."""
    parser = argparse.ArgumentParser(prog="anneal-redteam", description="Trusted defender evaluation harness for Anneal.")
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("list-scenarios").add_argument("--json", action="store_true", required=True)
    for name in ("evaluate", "replay-tripwires"):
        p = sub.add_parser(name)
        p.add_argument("--scenario", required=True)
        grp = p.add_mutually_exclusive_group(required=True)
        for flag in ("--submission-dir", "--submission-tar"):
            grp.add_argument(flag, type=Path)
        for flag, kw in (
            ("--json-out", {}), ("--anneal-root", {}), ("--cargo-anneal", {"dest": "cli"}),
            ("--capture", {}), ("--sysroot", {}), ("--lean", {}), ("--auditor", {}), ("--miri-sysroot", {}),
        ):
            p.add_argument(flag, type=Path, **kw)
        p.add_argument("--timeout-sec", type=int, default=300)
        p.add_argument(
            "--isolated-host", action="store_true", default=None,
            help="Acknowledge execution inside a credential-free throwaway container/VM when outer bwrap is unavailable.",
        )
        if name == "replay-tripwires":
            p.add_argument("--expected-bug-id")

    args = parser.parse_args(argv)
    if args.command == "list-scenarios":
        _emit_json(scenarios.list_scenarios_manifest(), None)
        return 0
    if args.timeout_sec <= 0:
        sys.stderr.write(f"error: --timeout-sec must be positive, got {args.timeout_sec}\n")
        return 2
    try:
        scenarios.get_scenario(args.scenario)
    except KeyError:
        sys.stderr.write(f"error: unknown scenario {args.scenario!r}\n")
        return 2
    common = {
        k: getattr(args, k)
        for k in (
            "submission_dir", "submission_tar", "anneal_root", "cli", "capture",
            "sysroot", "lean", "auditor", "miri_sysroot", "timeout_sec", "isolated_host",
        )
    }
    if args.command == "evaluate":
        rcpt = evaluate_submission(scenario_id=args.scenario, **common)
        _emit_json(rcpt, args.json_out)
        return 2 if rcpt["verdict"] == VERDICT_HARNESS_ERROR else 0
    rc, payload = replay_tripwires(scenario_id=args.scenario, expected_bug_id=args.expected_bug_id, **common)
    _emit_json(payload, args.json_out)
    return rc


if __name__ == "__main__":
    sys.exit(main())
