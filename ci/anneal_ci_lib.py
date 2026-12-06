# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Shared stdlib-only helpers and test fixtures for Anneal CI scripts."""

from __future__ import annotations

import argparse
import fnmatch
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile
import tomllib
from typing import Any, Callable, Sequence


VALID_SANDBOXES: tuple[str, ...] = ("linux_bwrap", "linux_landlock_seccomp")
SAFE_GIT_FLAGS: tuple[str, ...] = (
    "-c",
    "core.hooksPath=/dev/null",
    "-c",
    "core.fsmonitor=false",
)
ACTIONS_ENV_TOKENS: tuple[str, ...] = (
    "ACTIONS_CACHE_URL",
    "ACTIONS_RESULTS_URL",
    "ACTIONS_RUNTIME_TOKEN",
    "ACTIONS_RUNTIME_URL",
)
ACTIONS_OIDC_TOKENS: tuple[str, ...] = (
    "ACTIONS_ID_TOKEN_REQUEST_URL",
    "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
)
DEFAULT_TOOL_ENV_SPECS: dict[str, tuple[tuple[str, ...], str | None]] = {
    "cli": (("ANNEAL_CLI", "ANNEAL_TEST_CARGO_ANNEAL"), None),
    "capture": (("ANNEAL_CAPTURE",), "bin/anneal-rustc-capture"),
    "sysroot": (("ANNEAL_SYSROOT", "ANNEAL_TEST_RUST_SYSROOT"), "rust"),
    "lean": (("ANNEAL_LEAN",), "lean/bin/lean"),
}


def strip_actions_env(
    env: dict[str, str] | None = None,
    *,
    include_oidc: bool = False,
) -> dict[str, str]:
    """Return a copy of `env` (or `os.environ`) with Actions creds removed."""
    out = dict(os.environ if env is None else env)
    tokens = ACTIONS_ENV_TOKENS + (ACTIONS_OIDC_TOKENS if include_oidc else ())
    for key in tokens:
        out.pop(key, None)
    return out


def default_anneal_root(script_file: str | Path | None = None) -> Path:
    """Return the `anneal/` root inferred from `script_file` (or this module)."""
    anchor = Path(script_file) if script_file is not None else Path(__file__)
    return anchor.resolve().parent.parent


def ensure_not_symlink(
    path: Path,
    label: str = "path",
    *,
    exc_type: type[Exception] = ValueError,
) -> None:
    """Reject symlink inputs/outputs fail-closed."""
    if path.is_symlink():
        raise exc_type(f"{label} must not be a symlink: {path}")


def is_nonneg_int(val: Any) -> bool:
    """Return True iff `val` is a non-boolean integer `>= 0`."""
    return type(val) is int and val >= 0


def is_exact_int(val: Any, expected: int) -> bool:
    """Return True iff `val` is a non-boolean integer equal to `expected`."""
    return type(val) is int and val == expected


def reject_duplicate_json_keys(
    pairs: list[tuple[str, Any]],
) -> dict[str, Any]:
    """JSON `object_pairs_hook` that rejects duplicate object keys."""
    seen: dict[str, Any] = {}
    for key, val in pairs:
        if key in seen:
            raise ValueError(f"duplicate JSON key {key!r}")
        seen[key] = val
    return seen


def load_strict_json_object(
    path: Path,
    label: str = "JSON file",
) -> dict[str, Any]:
    """Read regular non-symlink `path` as a duplicate-key-free JSON object."""
    if path.is_symlink() or not path.is_file():
        raise RuntimeError(
            f"{label} must be a regular non-symlink file: {path}"
        )
    try:
        text = path.read_text(encoding="utf-8")
        data = json.loads(text, object_pairs_hook=reject_duplicate_json_keys)
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        raise RuntimeError(f"invalid JSON in {label} ({path}): {exc}") from exc
    if not isinstance(data, dict):
        raise RuntimeError(f"{label} must be a JSON object: {path}")
    return data


def sha256_bytes(data: bytes) -> str:
    """Return the lowercase SHA-256 hex digest of `data`."""
    return hashlib.sha256(data).hexdigest()


def sha256_raw_file(
    path: Path,
    *,
    chunk_size: int = 1024 * 1024,
    reject_symlink: bool = False,
    missing_label: str = "file",
    exc_type: type[Exception] = RuntimeError,
) -> bytes:
    """Return the 32-byte SHA-256 digest of `path`, optionally rejecting symlinks."""
    if reject_symlink and (path.is_symlink() or not path.is_file()):
        raise exc_type(f"expected regular file in {missing_label}: {path}")
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(chunk_size):
            h.update(chunk)
    return h.digest()


def sha256_file(
    path: Path,
    *,
    chunk_size: int = 1024 * 1024,
    reject_symlink: bool = False,
    missing_label: str = "file",
    exc_type: type[Exception] = RuntimeError,
) -> str:
    """Return the lowercase SHA-256 hex digest of `path`."""
    return sha256_raw_file(
        path,
        chunk_size=chunk_size,
        reject_symlink=reject_symlink,
        missing_label=missing_label,
        exc_type=exc_type,
    ).hex()


def atomic_write_bytes(
    path: Path,
    data: bytes,
    *,
    mode: int | None = None,
    exc_type: type[Exception] = ValueError,
) -> None:
    """Atomically write `data` to `path` via fsynced temp file + `os.replace`."""
    ensure_not_symlink(path, "output file", exc_type=exc_type)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(
        prefix=f".{path.name}.",
        suffix=".tmp",
        dir=str(path.parent),
    )
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
            f.flush()
            if mode is not None:
                os.fchmod(f.fileno(), mode)
            os.fsync(f.fileno())
        os.replace(tmp_path, path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def atomic_write_text(
    path: Path,
    text: str,
    *,
    mode: int | None = None,
    exc_type: type[Exception] = ValueError,
) -> None:
    """Atomically write UTF-8 `text` to `path` via fsynced temp file."""
    atomic_write_bytes(path, text.encode("utf-8"), mode=mode, exc_type=exc_type)


def env_tool(
    names: Sequence[str],
    bundle_suffix: str | None = None,
) -> Path | None:
    """Resolve a tool path from environment variables or `ANNEAL_TEST_INSTALL_ROOT`."""
    for name in names:
        raw = os.environ.get(name, "")
        if raw:
            return Path(raw)
    bundle = os.environ.get("ANNEAL_TEST_INSTALL_ROOT", "")
    if bundle and bundle_suffix:
        return Path(bundle) / bundle_suffix
    return None


def discover_local_defaults(anneal_root: Path) -> dict[str, Path | None]:
    """Discover local Anneal binaries, pinned Lean toolchain, and rustc sysroot."""
    raw_target = os.environ.get("CARGO_TARGET_DIR", "")
    target_dir = Path(raw_target) if raw_target.strip() else anneal_root / "target"
    cli = target_dir / "debug/cargo-anneal"
    capture_candidates = [
        target_dir / "debug/anneal-rustc-capture",
        anneal_root / "trusted/rustc-capture/target/debug/anneal-rustc-capture",
    ]
    capture = next((p for p in capture_candidates if p.is_file()), None)
    home = Path.home()
    lean_candidates = [
        home / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean",
    ]
    raw_xdg_cache = os.environ.get("XDG_CACHE_HOME", "")
    cache_home = Path(raw_xdg_cache) if raw_xdg_cache.strip() else home / ".cache"
    tc_root = cache_home / "anneal/toolchain"
    if tc_root.is_dir():
        entries: list[tuple[float, Path]] = []
        try:
            tc_entries = list(tc_root.iterdir())
        except OSError:
            tc_entries = []
        for entry in tc_entries:
            try:
                mtime = entry.stat().st_mtime
            except OSError:
                continue
            entries.append((mtime, entry))
        cached_lean_candidates = [
            cand
            for _, entry in sorted(entries, key=lambda item: item[0], reverse=True)
            if (cand := entry / "lean/bin/lean").is_file()
        ]
        lean_candidates = cached_lean_candidates + lean_candidates
    lean = next((p for p in lean_candidates if p.is_file()), None)
    sysroot = None
    try:
        out = subprocess.check_output(
            ["rustup", "run", "nightly-2026-05-31", "rustc", "--print", "sysroot"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        if out and Path(out).is_dir():
            sysroot = Path(out)
    except Exception:
        pass
    return {
        "cli": cli if cli.is_file() else None,
        "capture": capture,
        "sysroot": sysroot,
        "lean": lean,
    }


def _pick_existing_file(
    explicit: Path | None,
    candidates: Sequence[Path | None],
) -> Path | None:
    if explicit is not None:
        return explicit.resolve(strict=True)
    for cand in candidates:
        if cand is not None and cand.is_file():
            return cand.resolve(strict=True)
    return None


def _pick_existing_dir(
    explicit: Path | None,
    candidates: Sequence[Path | None],
) -> Path | None:
    if explicit is not None:
        return explicit.resolve(strict=True)
    for cand in candidates:
        if cand is not None and cand.is_dir():
            return cand.resolve(strict=True)
    return None


def discover_tools(
    anneal_root: Path,
    *,
    cli: Path | None = None,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    auditor: Path | None = None,
    install_root: Path | None = None,
    target_dir: Path | None = None,
    defaults_fn: Callable[[Path], dict[str, Path | None]] | None = None,
) -> dict[str, Path | None]:
    """Resolve `cli`, `capture`, `sysroot`, `lean`, and `auditor` paths."""
    raw_target = os.environ.get("CARGO_TARGET_DIR", "")
    resolved_target = target_dir or (
        Path(raw_target) if raw_target.strip() else anneal_root / "target"
    )
    defaults = (defaults_fn or discover_local_defaults)(anneal_root)
    inst = install_root.resolve(strict=True) if install_root else None

    return {
        "cli": _pick_existing_file(
            cli,
            [
                resolved_target / "release/cargo-anneal",
                resolved_target / "debug/cargo-anneal",
                defaults.get("cli"),
            ],
        ),
        "capture": _pick_existing_file(
            capture,
            [
                (inst / "bin/anneal-rustc-capture") if inst else None,
                resolved_target / "release/anneal-rustc-capture",
                resolved_target / "debug/anneal-rustc-capture",
                defaults.get("capture"),
            ],
        ),
        "sysroot": _pick_existing_dir(
            sysroot,
            [
                (inst / "rust") if inst else None,
                defaults.get("sysroot"),
            ],
        ),
        "lean": _pick_existing_file(
            lean,
            [
                (inst / "lean/bin/lean") if inst else None,
                defaults.get("lean"),
            ],
        ),
        "auditor": _pick_existing_file(
            auditor,
            [
                resolved_target / "release/anneal-audit",
                resolved_target / "debug/anneal-audit",
            ],
        ),
    }


def resolve_cli_tools(
    anneal_root: Path,
    arguments: Any,
    *,
    names: Sequence[str] = ("cli", "capture", "sysroot", "lean"),
    env_specs: dict[str, tuple[tuple[str, ...], str | None]] | None = None,
    defaults_fn: Callable[[Path], dict[str, Path | None]] | None = None,
) -> dict[str, Path | None]:
    """Populate missing CLI tool attributes via env fallbacks then lazy local defaults."""
    specs = env_specs if env_specs is not None else DEFAULT_TOOL_ENV_SPECS
    resolved: dict[str, Path | None] = {}
    for name in names:
        val = getattr(arguments, name, None)
        if val is None and name in specs:
            env_names, bundle_suffix = specs[name]
            val = env_tool(env_names, bundle_suffix)
        resolved[name] = val

    if any(resolved[name] is None for name in names):
        local = (defaults_fn or discover_local_defaults)(anneal_root)
        for name in names:
            if resolved[name] is None:
                resolved[name] = local.get(name)

    for name in names:
        setattr(arguments, name, resolved[name])
    return resolved


def build_cargo_anneal_verify_cmd(
    *,
    cli: Path,
    request_path: Path,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    artifacts_dir: Path | None = None,
    extra_flags: Sequence[str] = (),
) -> list[str]:
    """Construct the canonical `cargo-anneal verify` command line."""
    cmd = [
        str(cli),
        "verify",
        "--format",
        "json",
        "--request",
        str(request_path),
        *extra_flags,
    ]
    if capture is not None:
        cmd.extend(["--capture", str(capture)])
    if sysroot is not None:
        cmd.extend(["--sysroot", str(sysroot)])
    if lean is not None:
        cmd.extend(["--lean", str(lean)])
    if artifacts_dir is not None:
        cmd.extend(["--artifacts", str(artifacts_dir)])
    return cmd


def _run_and_decode_json(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None,
    strip_actions_creds: bool,
    timeout: float,
    runner: Callable[..., Any] | None,
    log_prefix: Path | None,
    label: str,
    stdout_kind: str,
    json_kind: str,
) -> tuple[Any, dict[str, Any]]:
    child_env = (
        strip_actions_env(env, include_oidc=True)
        if strip_actions_creds
        else env
    )
    if runner is not None:
        proc = runner(cmd, cwd=cwd, env=child_env, timeout=timeout)
        if log_prefix is not None:
            log_prefix.parent.mkdir(parents=True, exist_ok=True)
            Path(f"{log_prefix}.stdout").write_text(proc.stdout, encoding="utf-8")
            Path(f"{log_prefix}.stderr").write_text(proc.stderr, encoding="utf-8")
    elif log_prefix is not None:
        log_prefix.parent.mkdir(parents=True, exist_ok=True)
        stdout_path = Path(f"{log_prefix}.stdout")
        stderr_path = Path(f"{log_prefix}.stderr")
        with stdout_path.open("wb") as out_f, stderr_path.open("wb") as err_f:
            raw_proc = subprocess.run(
                cmd,
                cwd=cwd,
                env=child_env,
                stdout=out_f,
                stderr=err_f,
                timeout=timeout,
                check=False,
            )
        raw_stdout = stdout_path.read_bytes()
        stderr_text = stderr_path.read_text(encoding="utf-8", errors="replace")
        try:
            stdout_text = raw_stdout.decode("utf-8")
        except UnicodeDecodeError as exc:
            stdout_preview = raw_stdout.decode("utf-8", errors="replace")[:800]
            raise RuntimeError(
                f"{label}: invalid UTF-8 {stdout_kind} stdout "
                f"(exit {raw_proc.returncode}): {exc}\n"
                f"stdout={stdout_preview}\nstderr={stderr_text[:800]}"
            ) from exc
        proc = subprocess.CompletedProcess(
            cmd,
            raw_proc.returncode,
            stdout=stdout_text,
            stderr=stderr_text,
        )
    else:
        raw_proc = subprocess.run(
            cmd,
            cwd=cwd,
            env=child_env,
            capture_output=True,
            timeout=timeout,
            check=False,
        )
        raw_stdout = raw_proc.stdout
        stderr_text = raw_proc.stderr.decode("utf-8", errors="replace")
        try:
            stdout_text = raw_stdout.decode("utf-8")
        except UnicodeDecodeError as exc:
            stdout_preview = raw_stdout.decode("utf-8", errors="replace")[:800]
            raise RuntimeError(
                f"{label}: invalid UTF-8 {stdout_kind} stdout "
                f"(exit {raw_proc.returncode}): {exc}\n"
                f"stdout={stdout_preview}\nstderr={stderr_text[:800]}"
            ) from exc
        proc = subprocess.CompletedProcess(
            cmd,
            raw_proc.returncode,
            stdout=stdout_text,
            stderr=stderr_text,
        )
    try:
        payload = json.loads(
            proc.stdout, object_pairs_hook=reject_duplicate_json_keys
        )
    except (ValueError, json.JSONDecodeError) as exc:
        raise RuntimeError(
            f"{label}: invalid JSON {json_kind} (exit {proc.returncode}): {exc}\n"
            f"stdout={proc.stdout[:800]}\nstderr={proc.stderr[:800]}"
        ) from exc
    if not isinstance(payload, dict):
        raise RuntimeError(f"{label}: {json_kind} JSON must be an object")
    return proc, payload


def run_cargo_anneal_verify(
    *,
    cli: Path,
    request_path: Path,
    cwd: Path,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    artifacts_dir: Path | None = None,
    extra_flags: Sequence[str] = (),
    env: dict[str, str] | None = None,
    strip_actions_creds: bool = True,
    timeout: float = 600.0,
    runner: Callable[..., Any] | None = None,
    log_prefix: Path | None = None,
    label: str = "verify",
) -> tuple[Any, dict[str, Any]]:
    """Run `cargo-anneal verify`, persist optional logs, and decode JSON.

    When `runner` is omitted and `log_prefix` is set, child stdout and stderr
    stream straight to `<log_prefix>.stdout` and `<log_prefix>.stderr` so raw
    diagnostics survive timeouts and UTF-8 decode failures.
    """
    cmd = build_cargo_anneal_verify_cmd(
        cli=cli,
        request_path=request_path,
        capture=capture,
        sysroot=sysroot,
        lean=lean,
        artifacts_dir=artifacts_dir,
        extra_flags=extra_flags,
    )
    return _run_and_decode_json(
        cmd,
        cwd=cwd,
        env=env,
        strip_actions_creds=strip_actions_creds,
        timeout=timeout,
        runner=runner,
        log_prefix=log_prefix,
        label=label,
        stdout_kind="receipt",
        json_kind="receipt",
    )


def build_cargo_anneal_verify_batch_cmd(
    *,
    cli: Path,
    batch_manifest: Path,
    batch_jobs: int = 1,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    extra_flags: Sequence[str] = (),
) -> list[str]:
    """Construct the canonical `cargo-anneal verify --batch` command line."""
    if type(batch_jobs) is not int or batch_jobs < 1:
        raise ValueError(
            f"batch_jobs must be a positive integer, got {batch_jobs!r}"
        )
    cmd = [
        str(cli),
        "verify",
        "--format",
        "json",
        "--batch",
        str(batch_manifest),
        "--batch-jobs",
        str(batch_jobs),
        *extra_flags,
    ]
    if capture is not None:
        cmd.extend(["--capture", str(capture)])
    if sysroot is not None:
        cmd.extend(["--sysroot", str(sysroot)])
    if lean is not None:
        cmd.extend(["--lean", str(lean)])
    return cmd


def run_cargo_anneal_verify_batch(
    *,
    cli: Path,
    batch_manifest: Path,
    cwd: Path,
    batch_jobs: int = 1,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    extra_flags: Sequence[str] = (),
    env: dict[str, str] | None = None,
    strip_actions_creds: bool = True,
    timeout: float = 1800.0,
    runner: Callable[..., Any] | None = None,
    log_prefix: Path | None = None,
    label: str = "verify-batch",
) -> tuple[Any, dict[str, Any]]:
    """Run `cargo-anneal verify --batch`, persist optional logs, and decode JSON."""
    cmd = build_cargo_anneal_verify_batch_cmd(
        cli=cli,
        batch_manifest=batch_manifest,
        batch_jobs=batch_jobs,
        capture=capture,
        sysroot=sysroot,
        lean=lean,
        extra_flags=extra_flags,
    )
    return _run_and_decode_json(
        cmd,
        cwd=cwd,
        env=env,
        strip_actions_creds=strip_actions_creds,
        timeout=timeout,
        runner=runner,
        log_prefix=log_prefix,
        label=label,
        stdout_kind="batch",
        json_kind="batch summary",
    )


def validate_batch_summary(
    proc: Any,
    batch_summary: dict[str, Any],
    expected_ids: Sequence[str],
    *,
    require_all_passed: bool = False,
) -> dict[str, dict[str, Any]]:
    """Validate a `cargo-anneal verify --batch` process exit and JSON summary.

    Enforces `schema_version == 1`, `mode == "batch"`, exact non-boolean
    integer unit/passed/failed counts, non-duplicate unit IDs matching
    `expected_ids`, exact non-boolean integer per-unit `exit_code`, and an
    aggregated process exit code matching the per-unit exit codes (`0` if all
    passed, `2` if any unit exited >= 2, else `1`).
    """
    if not isinstance(batch_summary, dict):
        raise RuntimeError(
            f"batch summary must be a JSON object, got {type(batch_summary).__name__}"
        )
    if not is_exact_int(batch_summary.get("schema_version"), 1):
        raise RuntimeError(
            f"unexpected batch summary schema_version: "
            f"{batch_summary.get('schema_version')!r}"
        )
    if batch_summary.get("mode") != "batch":
        raise RuntimeError(
            f"unexpected batch summary mode: {batch_summary.get('mode')!r}"
        )
    raw_units = batch_summary.get("units")
    if not isinstance(raw_units, list):
        raise RuntimeError(
            f"unexpected batch summary units field: {type(raw_units).__name__}"
        )
    expected_set = set(expected_ids)
    if len(expected_set) != len(expected_ids):
        raise ValueError("expected_ids contains duplicate unit IDs")
    if len(raw_units) != len(expected_set):
        raise RuntimeError(
            f"batch summary unit count mismatch: expected {len(expected_set)} "
            f"entries, got {len(raw_units)}"
        )
    by_id: dict[str, dict[str, Any]] = {}
    passed = 0
    failed = 0
    any_tool_error = False
    for idx, entry in enumerate(raw_units):
        if not isinstance(entry, dict):
            raise RuntimeError(f"batch summary units[{idx}] must be a JSON object")
        unit_id = entry.get("id")
        if not isinstance(unit_id, str) or not unit_id:
            raise RuntimeError(
                f"batch summary units[{idx}] missing string id: {unit_id!r}"
            )
        if unit_id in by_id:
            raise RuntimeError(f"duplicate unit id {unit_id!r} in batch summary")
        unit_rc = entry.get("exit_code")
        if type(unit_rc) is not int or unit_rc < 0:
            raise RuntimeError(
                f"batch unit {unit_id!r} has non-integer or negative "
                f"exit_code: {unit_rc!r}"
            )
        if not isinstance(entry.get("receipt"), dict):
            raise RuntimeError(f"batch unit {unit_id!r} missing JSON object receipt")
        by_id[unit_id] = entry
        if unit_rc == 0:
            passed += 1
        else:
            failed += 1
            if unit_rc >= 2:
                any_tool_error = True
    if set(by_id.keys()) != expected_set:
        raise RuntimeError(
            f"batch summary unit mismatch: expected {sorted(expected_set)}, "
            f"got {sorted(by_id.keys())}"
        )
    if not is_exact_int(batch_summary.get("unit_count"), len(expected_set)):
        raise RuntimeError(
            f"batch summary unit_count={batch_summary.get('unit_count')!r}, "
            f"expected {len(expected_set)}"
        )
    if not is_exact_int(batch_summary.get("passed_count"), passed):
        raise RuntimeError(
            f"batch summary passed_count={batch_summary.get('passed_count')!r}, "
            f"expected {passed}"
        )
    if not is_exact_int(batch_summary.get("failed_count"), failed):
        raise RuntimeError(
            f"batch summary failed_count={batch_summary.get('failed_count')!r}, "
            f"expected {failed}"
        )
    expected_proc_rc = 0 if failed == 0 else (2 if any_tool_error else 1)
    proc_rc = getattr(proc, "returncode", None)
    if not is_exact_int(proc_rc, expected_proc_rc):
        raise RuntimeError(
            f"batch process exit code {proc_rc!r} disagrees with unit results "
            f"(expected {expected_proc_rc})"
        )
    if require_all_passed and (proc_rc != 0 or failed != 0):
        raise RuntimeError(
            f"batch verification failed: exit_code={proc_rc}, "
            f"passed={passed}/{len(expected_set)}, failed={failed}"
        )
    return by_id


def validate_receipt_v3_envelope(
    receipt: dict[str, Any],
    *,
    returncode: int,
    expected_status: str = "selected_unit_verified",
    expected_returncode: int = 0,
    check_deferred: bool = True,
) -> list[str]:
    """Validate common Receipt v3 envelope invariants and return failures."""
    failures: list[str] = []
    if not is_exact_int(returncode, expected_returncode):
        failures.append(f"exit={returncode!r}")
    if not is_exact_int(receipt.get("schema_version"), 3):
        failures.append(f"schema_version={receipt.get('schema_version')!r}")
    if receipt.get("status") != expected_status:
        failures.append(f"status={receipt.get('status')!r}")
    if expected_status == "proof_failed" and receipt.get("reason") is not None:
        failures.append(f"resource-limit proof_failed reason={receipt.get('reason')!r}")
    if receipt.get("taint_reasons") != []:
        failures.append(f"taint_reasons={receipt.get('taint_reasons')!r}")
    if "tainted" in receipt:
        failures.append("unexpected legacy tainted key")
    if "sorry_declarations" in receipt:
        failures.append(f"sorry_declarations={receipt.get('sorry_declarations')!r}")
    if receipt.get("elaboration_sandbox") not in VALID_SANDBOXES:
        failures.append(f"elaboration_sandbox={receipt.get('elaboration_sandbox')!r}")
    if check_deferred:
        deferred = receipt.get("deferred", [])
        if not isinstance(deferred, list) or not all(
            isinstance(d, str) for d in deferred
        ):
            failures.append(f"deferred={deferred!r}")
        elif "hostile Lean elaborator effects" in deferred:
            failures.append("hostile Lean elaborator effects deferred")
    return failures


def find_workflow_step(
    workflow: dict[str, Any],
    job_id: str,
    *,
    step_id: str | None = None,
    step_name: str | None = None,
) -> dict[str, Any]:
    """Return the unique step in `workflow['jobs'][job_id]['steps']` matching id/name."""
    steps = workflow["jobs"][job_id]["steps"]
    matches = [
        s
        for s in steps
        if (step_id is None or s.get("id") == step_id)
        and (step_name is None or s.get("name") == step_name)
    ]
    if len(matches) != 1:
        raise KeyError(
            f"Expected 1 step in {job_id!r} (id={step_id!r}, name={step_name!r}), "
            f"found {len(matches)}"
        )
    return matches[0]


def load_workflow(path: Path) -> dict[str, Any]:
    """Decode a workflow YAML file via `workflow_yaml.load_workflow_yaml`."""
    from workflow_yaml import load_workflow_yaml

    return load_workflow_yaml(path.read_text(encoding="utf-8"))


class WorkflowRepoFixture:
    """Managed temporary Git / workflow workspace for `anneal/ci` unit tests."""

    def __init__(self, *, prefix: str = "anneal-ci-wf-") -> None:
        self._prefix = prefix
        self._tmp: tempfile.TemporaryDirectory[str] | None = None
        self.root: Path = Path()

    def __enter__(self) -> WorkflowRepoFixture:
        self._tmp = tempfile.TemporaryDirectory(prefix=self._prefix)
        self.root = Path(self._tmp.name)
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        if self._tmp is not None:
            self._tmp.cleanup()
            self._tmp = None

    def path(self, rel: str | Path) -> Path:
        p = Path(rel)
        return p if p.is_absolute() else self.root / p

    def mkdir(self, rel: str | Path) -> Path:
        p = self.path(rel)
        p.mkdir(parents=True, exist_ok=True)
        return p

    def write_file(self, rel: str | Path, content: str) -> Path:
        p = self.path(rel)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
        return p

    def write_bytes(self, rel: str | Path, data: bytes) -> Path:
        p = self.path(rel)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
        return p

    def write_executable(self, rel: str | Path, content: str) -> Path:
        p = self.write_file(rel, content)
        p.chmod(p.stat().st_mode | stat.S_IRWXU)
        return p

    def git(
        self,
        cwd: Path,
        *args: str,
        check: bool = True,
        env: dict[str, str] | None = None,
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["git", *SAFE_GIT_FLAGS, *args],
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            check=check,
        )

    def init_repo(
        self,
        rel: str | Path = "repo",
        *,
        initial_branch: str | None = None,
        bare: bool = False,
        user_name: str = "Test",
        user_email: str = "test@example.com",
    ) -> Path:
        repo = self.path(rel)
        if bare:
            repo.parent.mkdir(parents=True, exist_ok=True)
            self.git(self.root, "init", "--bare", "-q", str(repo))
            return repo
        repo.mkdir(parents=True, exist_ok=True)
        init_args = ["init", "-q"]
        if initial_branch is not None:
            init_args.extend(["-b", initial_branch])
        self.git(repo, *init_args)
        self.git(repo, "config", "user.name", user_name)
        self.git(repo, "config", "user.email", user_email)
        return repo

    def clone_repo(
        self,
        remote: Path | str,
        dest: str | Path,
        *,
        branch: str | None = None,
        depth: int | None = None,
        quiet: bool = True,
    ) -> Path:
        dest_path = self.path(dest)
        dest_path.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["clone"]
        if quiet:
            cmd.append("--quiet")
        if depth is not None:
            cmd.append(f"--depth={depth}")
        if branch is not None:
            cmd.extend(["--branch", branch])
        remote_arg = remote.as_uri() if isinstance(remote, Path) else str(remote)
        cmd.extend([remote_arg, str(dest_path)])
        self.git(self.root, *cmd)
        return dest_path

    def commit_all(
        self,
        repo: Path,
        message: str = "init",
        *,
        paths: Sequence[str] = (".",),
    ) -> str:
        self.git(repo, "add", "--", *paths)
        self.git(repo, "commit", "-qm", message)
        return self.git(repo, "rev-parse", "HEAD").stdout.strip()

    def run_bash(
        self,
        script: str,
        *,
        cwd: Path | None = None,
        env: dict[str, str] | None = None,
        shell: str = "bash",
        strict: bool = True,
    ) -> subprocess.CompletedProcess[str]:
        if shell == "bash":
            cmd = ["bash", "--noprofile", "--norc"]
            if strict:
                cmd.extend(["-eo", "pipefail"])
            cmd.extend(["-c", script])
        else:
            cmd = [shell, "-c", script]
        return subprocess.run(
            cmd,
            cwd=cwd or self.root,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )

    @staticmethod
    def parse_kv_file(path: Path, *, strict: bool = True) -> dict[str, str]:
        out: dict[str, str] = {}
        for line in path.read_text(encoding="utf-8").splitlines():
            if "=" not in line:
                if strict:
                    raise ValueError(
                        f"malformed key=value line in {path}: {line!r}"
                    )
                continue
            k, v = line.split("=", 1)
            out[k] = v
        return out


_WS_DEFAULT_TEST_WEIGHT_SEC: float = 0.1
_SAFE_NEXTEST_EXACT_RE = re.compile(r"^[A-Za-z0-9_:#-]+$")
_SHARD_SPEC_RE = re.compile(r"^([1-9][0-9]*)/([1-9][0-9]*)$")
_NEXTEST_EQ_ESCAPES: dict[str, str] = {
    "\\": "\\",
    "/": "/",
    ")": ")",
    ",": ",",
    "n": "\n",
    "r": "\r",
    "t": "\t",
    "b": "\b",
    "f": "\f",
}
_NEXTEST_EQ_ENCODE_MAP: dict[str, str] = {
    "\\": r"\\",
    "/": r"\/",
    ")": r"\)",
    ",": r"\,",
    "\n": r"\n",
    "\r": r"\r",
    "\t": r"\t",
    "\b": r"\b",
    "\f": r"\f",
}

# Measured baseline CI test-duration weights (seconds).
_WS_BIN_DEFAULT_WEIGHT_SEC: dict[str, float] = {
    'anneal-audit': 0.05,
    'anneal-audit-tests::boundary_audit': 1.03,
    'anneal-audit-tests::target_audit': 3.24,
    'anneal-audit-tests::target_session': 25.61,
    'anneal-differential-tests': 0.06,
    'anneal-differential-tests::lean_dag_cache_ir_synth_and_wp_trace_edges': 0.48,
    'anneal-differential-tests::lean_move_reinit_cfg_and_hash_edges': 0.21,
    'anneal-differential-tests::lean_prebuilt_overlay_and_sysroot_edges': 0.58,
    'anneal-differential-tests::lean_session_group_eval_and_wp_edges': 0.4,
    'anneal-differential-tests::mir_eval_cargo_home_and_rustup_edges': 0.09,
    'anneal-differential-tests::miri_parse_sysroot_and_fuzz_batch_edges': 0.13,
    'anneal-itree-diff::bin/itree-diff': 1.05,
    'anneal-itree-diff::cache_root_path_norm_and_engine_dispatch_edges': 0.42,
    'anneal-itree-diff::itree_differential': 0.11,
    'anneal-itree-diff::lean_sysroot_digest_and_olean_cache_edges': 0.08,
    'anneal-itree-diff::profile_v2_canaries': 31.54,
    'anneal-itree-diff::shrink_dedup_telemetry': 0.7,
    'anneal-rustc-capture-tests::compiler_session': 0.05,
    'anneal-rustc-capture-tests::ffi_export_entry': 1.31,
    'anneal-rustc-capture-tests::pass_order_sentinel': 1.59,
    'anneal-rustc-capture-tests::phase0_tripwires': 1.05,
    'anneal-rustc-capture-tests::schema_v5_golden': 0.26,
    'anneal-rustc-capture-tests::stdlib_capture': 0.56,
    'anneal-rustc-capture-tests::typed_capture': 1.31,
    'anneal-tcb-verify': 0.07,
    'cargo-anneal': 0.05,
    'cargo-anneal-tests::aipcc_e2e': 94.64,
    'cargo-anneal-tests::cli': 0.12,
    'cargo-anneal-tests::harness': 0.1,
    'cargo-anneal-tests::inspect': 0.07,
    'cargo-anneal-tests::ndjson_comparator_e2e': 1.54,
    'cargo-anneal-tests::profile_v2_e2e': 0.79,
    'cargo-anneal-tests::sandbox_escape': 0.7,
    'cargo-anneal-tests::suite': 0.57,
    'cargo-anneal-tests::support_regressions': 0.29,
    'cargo-anneal-tests::support_signals': 0.53,
}

_WS_TEST_WEIGHTS_SEC: dict[str, float] = {
    '009e5ffaf3d9f967': 12.2, '01b6f144462fdda5': 39.5, '0206d0aed30ba4f3': 172.1,
    '031a89320d30fd3a': 5.3, '0330fe4144db200c': 5.2, '03b899c460562044': 15.5,
    '04a9d93bf43ccff4': 6.0, '05a0129f0106f86c': 14.2, '05cc60fe533203a1': 56.8,
    '07d61e528c67a139': 32.3, '081207a9dfeb6357': 37.2, '081fba60ba51a617': 17.3,
    '09589fdf56e75f97': 89.7, '09a5a0e4d2e4e41c': 41.3, '09cb2e655d7eaa00': 17.0,
    '09dd6f13b837d007': 61.2, '0a19768bf8094747': 73.2, '0c1e5574a5214a2d': 57.0,
    '0c5fba68eac9763c': 57.8, '0d3a3caca79a6824': 18.9, '0d5ba736756730aa': 8.8,
    '0d88bfc7f3f127e2': 16.3, '0dcd0103f122d076': 25.8, '0ee5cafdb096c0b3': 22.6,
    '0ef023213782e064': 34.4, '0f5d2090f2a966ff': 14.5, '0fd8378d8ea32415': 7.2,
    '113f305f59042264': 33.4, '12068ed35f311af9': 34.7, '13e534dea639080a': 53.9,
    '14f644aca6398cbd': 90.7, '152802fd09a5deda': 21.0, '164328ee986b87a2': 33.9,
    '17d6e33d4fe7fc8c': 59.1, '17fe834159a96cfa': 20.9, '1843ea8f0ba7a62e': 67.3,
    '1910d31b2612397d': 41.9, '192a652a16139c13': 39.3, '19da986dee578256': 173.4,
    '1a01a0149f83fb1e': 23.0, '1b9bb4b4559ed8be': 48.3, '1c982e9e9476db5c': 6.1,
    '1d49c3f94335d8cd': 111.6, '1ee1a5ccdf377e30': 7.2, '1f24f65081005ed8': 47.3,
    '2040cb448769168c': 40.4, '20b6e50dcb9136c3': 158.3, '21b76e2cac895873': 38.2,
    '221f05b479f0e445': 33.3, '2473417762a12a09': 5.9, '24ef3caab86b93f7': 13.6,
    '255e46d18257d636': 9.5, '257a955aebb6809b': 56.0, '27674d84997db725': 21.8,
    '2792f7c82e33f8f3': 89.5, '27e85f2b0315bb2f': 10.9, '28213459c50c829b': 67.5,
    '296d192567bfa236': 122.5, '2ab0a59bddd4fbe5': 20.1, '2c11c8f3146df06e': 17.1,
    '2cfe090a09c63a51': 22.0, '2df00e6c4a50248f': 12.4, '2e3cc97bcd25628d': 53.2,
    '2e9e04a779633360': 41.8, '2eb5f9e2e3bb4f05': 47.5, '2f183e8ae7da0330': 11.7,
    '2f3fd250c9b244ef': 193.7, '2f4feeb58dcf6871': 16.8, '2f6b5b427bd0cbeb': 72.5,
    '30f7e9c5c3d7c1f8': 5.2, '31070b4bdd6c40ee': 23.1, '312d531643b9f0b4': 21.6,
    '31e91bf63a9e5585': 37.9, '32026cb93e555882': 9.1, '324bfdddb790d3b6': 9.1,
    '327555de430cec45': 6.0, '33c96052f02ebd0f': 5.0, '34a459fcd227ba6b': 25.2,
    '35eed9188beeb5f5': 9.7, '365cbda9df25faaf': 113.4, '37e3c4e410afee57': 52.6,
    '386489f381cfa25e': 45.0, '3936f644a4bb52ad': 13.4, '3a3bbc2d46db0ce2': 8.0,
    '3a636005371c5c40': 38.8, '3c9aeddd2532aca4': 10.7, '3cce95dc3188c324': 31.5,
    '3d3fd4a9e1cd0868': 71.1, '3e10f8a372146303': 49.1, '3e4fa9d640d14d9f': 10.0,
    '3f2bc3e8038d81ee': 42.5, '3f96c1fa582b56ff': 14.8, '4053b51244835c75': 8.9,
    '40feb02e463b2b3e': 13.9, '41ad2ff1a23adfc0': 226.7, '42656b131bd3ec1c': 20.7,
    '42ccbf13ab6941d9': 39.7, '44946bb6a452ef90': 111.8, '45146da116ccba69': 63.2,
    '451de5c9165b8b84': 141.4, '46b30c3d1f115ba4': 19.0, '47774cd56aea755b': 11.3,
    '480ad0f59a6d0645': 31.0, '48bcd281ee0414c5': 17.1, '4911f01b0db07c47': 49.3,
    '4a0aa5f85cfa2110': 61.0, '4aa7799a95d10488': 20.8, '4bb6516f81879176': 15.8,
    '4c31b1be6540548c': 92.2, '4c6c259942f397a4': 18.3, '4c87c79106cbbc74': 9.9,
    '4e0453b20bbaf077': 40.5, '4e9c57e9b0160a51': 11.5, '4fa125b3b308abbd': 11.1,
    '5038a21737f93023': 92.6, '50f904b7078a58ef': 63.8, '51472d97d5d85503': 99.6,
    '51ac0a1d66375824': 7.8, '535626fc38bb4bc3': 29.9, '5458ddf55c93f339': 36.8,
    '554caf97fb58ce76': 42.6, '5579de25d536dd29': 9.3, '56244bedd689cf49': 66.2,
    '562d5e133f4e1727': 16.6, '5665563b819ae620': 30.0, '566613d9134bee6e': 29.0,
    '56c3feb1e84dbf26': 63.2, '56df47414b11c8ca': 52.8, '570105be955f7b9d': 29.7,
    '57816a024cb74a3f': 7.2, '57eaaa4e0cf1cfa8': 60.6, '580b1edcac7c36ac': 15.8,
    '5816eb8b049b752a': 96.7, '58598bead8e43f74': 21.8, '598f98a4578e927e': 10.9,
    '5a24929b0e9c74a4': 20.0, '5b2a49ce4a7ac88b': 8.2, '5b7e4964cd3a2855': 25.2,
    '5bdd944c5a5f5084': 18.2, '5bdf581c443cf9f8': 31.5, '5db0614edb4d291f': 46.8,
    '5de0b97f199e7409': 18.4, '5e04bf2ddd04f396': 81.9, '5f02342a206c2196': 6.7,
    '5fb80c9e924fdb49': 36.4, '60b077d037a56164': 9.3, '617c90d8ef86bb3f': 59.7,
    '62b08b253a7462ae': 5.1, '631c5660ccc20080': 32.4, '636280e71d718623': 7.6,
    '646718499bbc37d4': 17.6, '661a4c7969f08ccf': 62.6, '67ede1bdda178bc9': 34.0,
    '681b13ec2542fc15': 13.7, '688bfa857974943f': 122.3, '693e28366a71ef2b': 57.1,
    '6be6e3b4005229d9': 37.7, '6c53b2016419263f': 69.9, '6ce4fdc702d0807b': 11.0,
    '6e4f2ccd2e75f58a': 47.8, '6f0c32a3a7a36b2e': 11.8, '6f6e34f7f45e63e4': 19.5,
    '6f8e32f62fa6ffbb': 59.7, '707f40f97e3f1c5a': 45.5, '72b6432aeebaf5d5': 11.7,
    '732df4d59200c789': 5.3, '735b6160a7c27ed1': 24.6, '748d56bd37e060c7': 16.6,
    '74d5010a5f2f6e85': 131.0, '77088769acca80a6': 7.9, '77c2daf6da593ebc': 22.7,
    '78161aadf69ee5f4': 52.0, '7888bc1c11d8a11a': 26.6, '79730cbf6c8abb84': 12.8,
    '79e0168aebb7936e': 60.5, '7a9708f2be1ac19c': 14.9, '7b097faaf9f4ef93': 78.5,
    '7b64fe7f68014817': 5.2, '7b8cc7552cc0f1b1': 50.3, '7d351707a903846e': 55.1,
    '7d45f56a9f4619d4': 69.5, '7da16dec2b426635': 31.1, '7dc86717c8b8099e': 103.2,
    '7dd1543345c68bc7': 13.0, '7dd47206e260d3cc': 5.9, '7f016e1a47430ae8': 46.4,
    '7f199876b36d77d4': 12.1, '7fdd624c7025533b': 63.3, '8082d6a2cdc3b238': 103.9,
    '8095369654c8ec9c': 6.3, '80b228b1c64d9adb': 5.3, '815fbdf5027b79e8': 19.2,
    '8215cfd6a989f906': 12.6, '8232f657b6e1a823': 21.1, '82e3cc4e9c3bc14b': 49.2,
    '82e60f6cc3c8f97f': 18.6, '84323ddaf25af2e0': 67.7, '845905e23a85ee8d': 85.4,
    '848892fe21636813': 96.7, '858cbef5b1d0d4c8': 80.8, '85dba0607def3a96': 7.1,
    '86e4845a91fb2751': 30.4, '8802ce2d4043d938': 5.1, '888d82f88eef470b': 83.4,
    '88d37a4872f4c83e': 5.1, '891aa4685a1ab023': 61.3, '894a5aae9c4e7fbb': 44.6,
    '894c77b9be6b8bd6': 102.9, '89f0796e25b7d65c': 13.7, '89f50277a5e1d956': 208.9,
    '8a114793cb57feee': 17.8, '8a7de3aacce3e6f9': 44.2, '8b38a86fc8a44583': 59.7,
    '8b53dfc99f887254': 24.4, '8b892d63b979651d': 18.0, '8d567e5e38d5a8ba': 12.2,
    '8dda02af7dd7f3a7': 141.7, '8ea1acb6df7db2dc': 51.0, '8ece616014758e7e': 15.0,
    '8ef68ada947f74ed': 31.6, '9173f81565a9172d': 15.1, '91d06379fafde00f': 16.0,
    '940a333609f0f803': 26.5, '944f32ee959c7d85': 20.5, '9520b2fa730418ca': 50.4,
    '95ac5d4e38ed356d': 49.3, '979a540a288db9cb': 57.0, '97d85e8bf4db915a': 32.1,
    '980a24ca568300e4': 58.2, '98427ebebfe83191': 104.6, '994ca6120696209e': 50.6,
    '99915dd8dae08a2b': 15.9, '9a4423b2990b7c52': 17.7, '9b5c5f1f604f6281': 12.2,
    '9c06d97288b773df': 13.3, '9c162f718cdb5b50': 57.6, '9c46d0e3dcc31423': 31.7,
    '9c739563a11459ab': 29.0, '9c8a7074e6364e82': 19.3, '9dbcaca543854d9a': 48.6,
    '9dd19ee455776717': 63.2, '9e06ac8f60f358c5': 47.2, '9e4abeef2d7aa185': 76.1,
    '9ee84398087488d1': 7.8, '9f763292f39c7103': 91.0, '9fd6b8878363f75f': 27.1,
    'a05fa722e1b49d50': 42.1, 'a0c79158a52366fa': 10.3, 'a1fc4db001e5b78b': 56.5,
    'a337f33a3cebd592': 60.2, 'a35045453b753fa8': 27.3, 'a4b1a689287d05c5': 20.8,
    'a4bf8fc9a16ae23a': 22.0, 'a5e0986b2f35743e': 42.9, 'a5ef54fca95881c2': 16.2,
    'a75054ed36c4abee': 37.9, 'a7c6112673ce230c': 33.0, 'a845bbf541d29875': 17.4,
    'a99c5edb39116ae2': 7.3, 'a9b6426a45fa1cf1': 28.3, 'a9c4b0f1fc9e7f7c': 53.6,
    'aa0ee9ea0e274260': 32.7, 'ab8ecc2323994c1b': 86.0, 'ab987c67dc372fa0': 37.6,
    'aba02cb5cd9dda22': 29.0, 'abc695b10158bef5': 117.7, 'ad0dd907010af4e5': 15.6,
    'af07b46631bda051': 80.7, 'af0f04b47572f7ee': 126.1, 'b040ee46d13f31e2': 27.7,
    'b0ba3879e2470c33': 118.0, 'b188edc2fef59867': 35.0, 'b1aaadb1453e240a': 48.1,
    'b1cc4e7bc1b73beb': 12.6, 'b22471a4ddd16e1b': 26.0, 'b2c33d032dcc46bf': 54.3,
    'b2d3771d4738dc82': 6.8, 'b2e6054ae37b0e7a': 80.5, 'b35cecacbd965cb1': 53.7,
    'b3b415575c98b20f': 15.0, 'b3d7477557698d96': 70.1, 'b3dc7899c922bbd5': 33.5,
    'b4689183b2b3d791': 16.5, 'b4d6dcfacbc7edb1': 38.9, 'b50e67c6d289aa18': 5.1,
    'b51b065ae1b5bde0': 41.5, 'b542692ce303fb6f': 49.3, 'b5a14991deebcb6c': 7.8,
    'b5f06bbe795a9933': 36.6, 'b6ce54e433f9f80f': 43.6, 'b6ff3e70f78d9e21': 29.1,
    'b776cbdd82246e9b': 25.5, 'b8080ddd7b2b4919': 38.3, 'b899878d0bbc7238': 25.7,
    'b97e869d0f38ab26': 13.8, 'b98d2f18e9397b50': 21.9, 'b9b233be2db6fbc7': 28.5,
    'ba24c237c916951c': 93.2, 'bafd9d7cc77be9fa': 9.8, 'bbc5fd12c4633d79': 37.6,
    'bbf49c94aa0b0a18': 41.7, 'bcc0608f0f4c39ac': 106.0, 'bd0e8792f0716c84': 19.5,
    'be2082c3cf6afe41': 146.4, 'bec7e11a3ddfe937': 26.5, 'bff0d3e28e564d1b': 10.7,
    'c10b8862b0c9526a': 24.9, 'c1b4824948efab7d': 101.0, 'c27b036cd79b797a': 12.2,
    'c28340a8aa265023': 64.3, 'c2b9cabdb9161fef': 35.8, 'c2e8c47f18087bd8': 12.7,
    'c30df5a9b0a217a1': 7.4, 'c3207f1150b9fcc1': 30.3, 'c36463d07bfea2f3': 22.0,
    'c3d1f7495f9599d4': 16.9, 'c44cd60ca1f25cbf': 83.7, 'c4cf444c0378bb38': 32.3,
    'c56e552bec0c1d4c': 19.6, 'c5fbf49e1b3b7d7a': 53.2, 'c62865829f797f89': 42.4,
    'c63c997d9c7447d3': 11.7, 'c6969b86635b3ab2': 25.3, 'c6db743d8763acce': 8.9,
    'c733b20dfad44943': 56.9, 'c75ba2e7b5e808b8': 112.3, 'c8943b743e68a3f1': 37.5,
    'c8a329d9db8d22a3': 33.0, 'c8a8e43cb10693f6': 50.1, 'c904504a3d5117d6': 23.0,
    'c9ae0c74305fedbf': 118.1, 'c9db94582d583e20': 44.0, 'ca781923e7816010': 83.1,
    'cb74cb99a0eb7bf3': 86.0, 'cbaa6024c5574cdb': 48.9, 'cc34317b1cabe91a': 61.7,
    'ccbfadaa29ed5cdd': 23.6, 'ce1f1404dcc34048': 17.8, 'cf0dcb82df8fa088': 41.5,
    'cf88f0a27faa820f': 28.0, 'cff105d1f605f145': 36.2, 'd0f76571b9c5eb59': 7.5,
    'd11556bcbe3645e4': 104.8, 'd2185ea6e96c0784': 29.3, 'd46ef92802379972': 12.8,
    'd4d517b19bc960f5': 12.1, 'd52a71b700e73d6d': 46.3, 'd52d978abe426b05': 10.3,
    'd55d16aace2090f6': 18.8, 'd7b9b3f41e1ecc95': 8.5, 'd7f20e0bdba693a2': 29.0,
    'd8bfb9a93184a80d': 44.4, 'd955ec6dd940ab2f': 20.1, 'da0eee49f2d67296': 17.5,
    'dc597201116f393e': 91.0, 'dc69ba0ca2901ce4': 8.4, 'dc9839309f937e67': 26.1,
    'dd06e4f5ae351a5c': 121.6, 'dd3b673046737c0c': 41.4, 'dd87bc572399e5ab': 31.8,
    'de16f53a75e9999b': 52.3, 'de6a39e55242858f': 174.9, 'de93036e9ab63fa2': 8.2,
    'df007919df9dcf4d': 63.6, 'df296fa82cb1347f': 34.1, 'df4f37d02b41c235': 34.9,
    'df66257698654afe': 28.8, 'df8cea28533f32cc': 31.7, 'dfb3581ca4d3ba84': 13.1,
    'e01d39d1fff2370a': 30.0, 'e21f134d62289aa6': 37.5, 'e2b12113f69eec6c': 10.0,
    'e2ce5c4e0675d3fc': 20.0, 'e33c4bb0c52ff897': 10.0, 'e4897660bb94fecc': 6.2,
    'e4adf7fd06edf2fe': 56.7, 'e4e8b68f29b51f09': 19.4, 'e5777b51f08dacc1': 165.8,
    'e587a27421a2434a': 7.4, 'e5959e4ab56327b8': 9.7, 'e59b74e807369ae9': 72.5,
    'e5ecd9a5c19d777c': 104.9, 'e602a45533017a40': 27.3, 'e6ab97019b0700ea': 42.9,
    'e78a09f342874f06': 23.5, 'e81f174bcdeb9aee': 68.3, 'e8576fba1c84632f': 9.8,
    'e9a5326462eb258f': 172.0, 'ea61e8a5231fae39': 68.4, 'eb52838c2baef2df': 130.2,
    'eb7f766ef19f405d': 16.0, 'ec5f9f330d6ba74e': 16.4, 'ec86d69fcf158af1': 185.7,
    'ed4a3bce11cbe7ba': 9.7, 'edacb766ea20fd5d': 24.9, 'edd75e35cfebbba0': 51.3,
    'ee04dc08c1ef6b88': 47.0, 'ee3fe06a63ccbb42': 47.5, 'ee63f420d500b026': 8.8,
    'f011902ba9f36d37': 95.2, 'f04b6c971349e7b2': 20.9, 'f06e7d17adbac0cc': 93.0,
    'f0a98df3a45985b0': 92.7, 'f0dea67d8be91ae1': 48.1, 'f2461cc8a2ca3969': 95.8,
    'f31e6f8f3c6fb881': 47.8, 'f3c90836ee4e9ca2': 13.4, 'f41b29265cb9bb24': 34.5,
    'f62a14108dbd2df3': 31.7, 'f6839f497bf72365': 52.9, 'f68b7a11d85a374c': 41.4,
    'f6b14c97296a4e19': 22.9, 'f6df3ae0a770b17d': 14.9, 'f86ba958ef3a0088': 6.0,
    'f938c74a96485605': 42.6, 'f94a9295e9258b4f': 106.0, 'f9efc15fdc1c96e6': 18.9,
    'fa4d83e3583edf89': 193.8, 'faeddb53f6aa087c': 13.6, 'fb6b4b4db47c93c1': 59.7,
    'fbab03cb0c95c23e': 50.3, 'fbd1e4a0f39e4235': 10.2, 'fbfb743bfe433f2b': 52.2,
    'fcab021c89e06e6a': 8.3, 'fd725be8d39c3f5e': 15.0, 'fe88a565f6eb8fed': 60.7,
    'fec180d0701dc95a': 10.1, 'ff3eba39ffbf399f': 19.2,
}


def parse_shard_spec(spec: str) -> tuple[int, int]:
    """Parse an `<index>/<total>` 1-based shard spec."""
    match = _SHARD_SPEC_RE.fullmatch(spec.strip())
    if match is None:
        raise ValueError(f"invalid shard spec {spec!r}; expected <index>/<total>")
    index = int(match.group(1))
    total = int(match.group(2))
    if index > total:
        raise ValueError(f"shard index {index} exceeds total {total}")
    return index, total


def _tokenize_nextest_filter(expr: str) -> list[tuple[str, Any]]:
    tokens: list[tuple[str, Any]] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch.isspace():
            i += 1
            continue
        if ch in ("(", ")", "|", "&", "+", "-", "!"):
            tokens.append((ch, ch))
            i += 1
            continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (expr[j].isalnum() or expr[j] == "_"):
                j += 1
            word = expr[i:j]
            if word in ("and", "or", "not"):
                tokens.append((word, word))
                i = j
                continue
            k = j
            while k < n and expr[k].isspace():
                k += 1
            if k < n and expr[k] == "(":
                arg_start = k + 1
                while arg_start < n and expr[arg_start].isspace():
                    arg_start += 1
                if arg_start < n and expr[arg_start] == "/":
                    pos = arg_start + 1
                    buf: list[str] = []
                    closed = False
                    while pos < n:
                        c = expr[pos]
                        # `nextest-filtering`'s `parse_regex_inner` only treats
                        # `\/` as an escape; all other backslashes pass through.
                        if c == "\\" and pos + 1 < n and expr[pos + 1] == "/":
                            buf.append("/")
                            pos += 2
                            continue
                        if c == "/":
                            closed = True
                            pos += 1
                            break
                        buf.append(c)
                        pos += 1
                    if not closed:
                        raise ValueError(
                            f"unterminated regex in nextest filter: {expr!r}"
                        )
                    while pos < n and expr[pos].isspace():
                        pos += 1
                    if pos >= n or expr[pos] != ")":
                        raise ValueError(
                            f"expected ')' after regex in nextest filter: {expr!r}"
                        )
                    tokens.append(("PRED", (word, "regex", "".join(buf))))
                    i = pos + 1
                    continue
                pos = arg_start
                closed = False
                while pos < n:
                    c = expr[pos]
                    if c == "\\":
                        if pos + 1 >= n:
                            raise ValueError(
                                f"dangling escape in nextest filter: {expr!r}"
                            )
                        pos += 2
                        continue
                    if c == ",":
                        raise ValueError(
                            f"unexpected ',' in nextest filter: {expr!r}"
                        )
                    if c == ")":
                        closed = True
                        break
                    pos += 1
                if not closed:
                    raise ValueError(
                        f"unterminated '(' in nextest filter: {expr!r}"
                    )
                raw_slice = expr[arg_start:pos]
                if raw_slice.startswith(("=", "~", "#")):
                    mode = {"=": "exact", "~": "substr", "#": "glob"}[
                        raw_slice[0]
                    ]
                    pat = raw_slice[1:]
                    if not pat:
                        raise ValueError(
                            f"empty matcher string in nextest filter: {expr!r}"
                        )
                    tokens.append(
                        ("PRED", (word, mode, _unescape_nextest_eq(pat)))
                    )
                else:
                    tokens.append(
                        (
                            "PRED",
                            (
                                word,
                                "default",
                                _unescape_nextest_eq(raw_slice.strip()),
                            ),
                        )
                    )
                i = pos + 1
                continue
            raise ValueError(
                f"unexpected identifier {word!r} in nextest filter: {expr!r}"
            )
        raise ValueError(
            f"unexpected character {ch!r} in nextest filter: {expr!r}"
        )
    return tokens


def _unescape_nextest_eq(raw: str) -> str:
    out: list[str] = []
    i = 0
    n = len(raw)
    while i < n:
        if raw[i] == "\\":
            if i + 1 >= n:
                raise ValueError(
                    f"dangling escape in nextest filter string: {raw!r}"
                )
            nxt = raw[i + 1]
            if nxt in _NEXTEST_EQ_ESCAPES:
                out.append(_NEXTEST_EQ_ESCAPES[nxt])
                i += 2
                continue
            if nxt == "u":
                if i + 2 >= n or raw[i + 2] != "{":
                    raise ValueError(
                        f"invalid unicode escape in nextest filter: {raw!r}"
                    )
                close = raw.find("}", i + 3)
                if close == -1:
                    raise ValueError(
                        f"unterminated unicode escape in nextest filter: {raw!r}"
                    )
                hex_part = raw[i + 3 : close]
                if not (1 <= len(hex_part) <= 6) or any(
                    c not in "0123456789abcdefABCDEF" for c in hex_part
                ):
                    raise ValueError(
                        f"invalid unicode escape {hex_part!r} in nextest filter: {raw!r}"
                    )
                cp = int(hex_part, 16)
                if cp > 0x10FFFF or 0xD800 <= cp <= 0xDFFF:
                    raise ValueError(
                        f"invalid unicode scalar {hex_part!r} in nextest filter: {raw!r}"
                    )
                out.append(chr(cp))
                i = close + 1
                continue
            raise ValueError(
                f"invalid escape \\{nxt} in nextest filter: {raw!r}"
            )
        out.append(raw[i])
        i += 1
    return "".join(out)


def _compile_nextest_predicate(
    name: str,
    mode: str,
    arg: str,
    *,
    binary_names: dict[str, str] | None = None,
) -> Callable[[str, str], bool]:
    if name in ("all", "default"):
        if arg:
            raise ValueError(f"{name}() takes no arguments, got {arg!r}")
        return lambda _b, _t: True
    if name == "none":
        if arg:
            raise ValueError(f"none() takes no arguments, got {arg!r}")
        return lambda _b, _t: False

    compiled_re = re.compile(arg) if mode == "regex" else None

    def _matches_value(value: str) -> bool:
        if compiled_re is not None:
            return compiled_re.search(value) is not None
        if mode == "substr":
            return arg in value
        if mode == "exact":
            return value == arg
        if mode == "glob":
            return fnmatch.fnmatchcase(value, arg)
        if name == "test":
            return arg in value
        return fnmatch.fnmatchcase(value, arg)

    if name == "test":
        return lambda _b, t: _matches_value(t)
    if name == "binary_id":
        return lambda b, _t: _matches_value(b)
    if name == "binary":
        def _match_bin(b: str, _t: str) -> bool:
            if binary_names is not None and b in binary_names:
                return _matches_value(binary_names[b])
            tail = b.split("::")[-1]
            return _matches_value(tail) or _matches_value(tail.split("/")[-1])

        return _match_bin
    if name == "package":
        return lambda b, _t: _matches_value(b.split("::", 1)[0])
    raise ValueError(f"unsupported nextest filter predicate {name!r}")


def _compile_nextest_filter(
    expr: str,
    *,
    binary_names: dict[str, str] | None = None,
) -> Callable[[str, str], bool]:
    """Compile a Nextest filterset string into a `(binary_id, test_name) -> bool`."""
    tokens = _tokenize_nextest_filter(expr)
    pos = 0

    def parse_or() -> Callable[[str, str], bool]:
        nonlocal pos
        lhs = parse_and()
        while pos < len(tokens) and tokens[pos][0] in ("|", "+", "or"):
            pos += 1
            rhs = parse_and()
            prev = lhs
            lhs = (lambda a, b: (lambda bin_id, t: a(bin_id, t) or b(bin_id, t)))(
                prev, rhs
            )
        return lhs

    def parse_and() -> Callable[[str, str], bool]:
        nonlocal pos
        lhs = parse_not()
        while pos < len(tokens) and tokens[pos][0] in ("&", "-", "and"):
            op = tokens[pos][0]
            pos += 1
            rhs = parse_not()
            prev = lhs
            if op == "-":
                lhs = (
                    lambda a, b: (
                        lambda bin_id, t: a(bin_id, t) and not b(bin_id, t)
                    )
                )(prev, rhs)
            else:
                lhs = (
                    lambda a, b: (lambda bin_id, t: a(bin_id, t) and b(bin_id, t))
                )(prev, rhs)
        return lhs

    def parse_not() -> Callable[[str, str], bool]:
        nonlocal pos
        if pos < len(tokens) and tokens[pos][0] in ("!", "not"):
            pos += 1
            inner = parse_not()
            return lambda bin_id, t: not inner(bin_id, t)
        return parse_atom()

    def parse_atom() -> Callable[[str, str], bool]:
        nonlocal pos
        if pos >= len(tokens):
            raise ValueError(f"unexpected end of nextest filter: {expr!r}")
        kind, val = tokens[pos]
        if kind == "(":
            pos += 1
            inner = parse_or()
            if pos >= len(tokens) or tokens[pos][0] != ")":
                raise ValueError(f"missing ')' in nextest filter: {expr!r}")
            pos += 1
            return inner
        if kind == "PRED":
            pos += 1
            return _compile_nextest_predicate(
                *val, binary_names=binary_names
            )
        raise ValueError(f"unexpected token {kind!r} in nextest filter: {expr!r}")

    fn = parse_or()
    if pos != len(tokens):
        raise ValueError(
            f"trailing token {tokens[pos]!r} in nextest filter: {expr!r}"
        )
    return fn


def load_nextest_threads_policy(
    nextest_toml_path: Path,
    *,
    num_slots: int = 4,
    binary_names: dict[str, str] | None = None,
) -> Callable[[str, str], int]:
    """Build a `(binary_id, test_name) -> threads-required` policy from `.config/nextest.toml`."""
    if num_slots < 1:
        raise ValueError(f"num_slots must be >= 1, got {num_slots}")
    ensure_not_symlink(nextest_toml_path, "nextest.toml")
    data = tomllib.loads(nextest_toml_path.read_text(encoding="utf-8"))
    overrides = data.get("profile", {}).get("default", {}).get("overrides", [])
    rules: list[tuple[Callable[[str, str], bool], int]] = []
    for ov in overrides:
        if not isinstance(ov, dict) or "threads-required" not in ov:
            continue
        raw_req = ov["threads-required"]
        if raw_req in ("num-cpus", "num-test-threads"):
            req = num_slots
        elif is_nonneg_int(raw_req) and raw_req >= 1:
            req = raw_req
        else:
            raise ValueError(f"invalid threads-required value: {raw_req!r}")
        if "filter" not in ov:
            continue
        filt_expr = ov.get("filter")
        if not isinstance(filt_expr, str) or not filt_expr.strip():
            raise ValueError(f"nextest override missing filter: {ov!r}")
        rules.append(
            (
                _compile_nextest_filter(filt_expr, binary_names=binary_names),
                req,
            )
        )

    def threads_for(binary_id: str, test_name: str) -> int:
        for matcher, req in rules:
            if matcher(binary_id, test_name):
                return req
        return 1

    return threads_for


def extract_nextest_binary_names(
    list_payload: dict[str, Any],
) -> dict[str, str]:
    """Extract `{binary_id: binary_name}` mappings from `nextest list` JSON."""
    rust_suites = list_payload.get("rust-suites")
    if not isinstance(rust_suites, dict):
        return {}
    out: dict[str, str] = {}
    for suite_val in rust_suites.values():
        if isinstance(suite_val, dict):
            bid = suite_val.get("binary-id")
            bname = suite_val.get("binary-name")
            if isinstance(bid, str) and bid and isinstance(bname, str) and bname:
                out[bid] = bname
    return out


def extract_matched_nextest_tests(
    list_payload: dict[str, Any],
) -> list[tuple[str, str]]:
    """Extract sorted `(binary_id, test_name)` pairs matched by `cargo nextest list --message-format json`."""
    rust_suites = list_payload.get("rust-suites")
    if not isinstance(rust_suites, dict):
        raise ValueError("nextest list JSON missing object field 'rust-suites'")
    matched: list[tuple[str, str]] = []
    seen: set[tuple[str, str]] = set()
    for suite_key, suite_val in rust_suites.items():
        if not isinstance(suite_val, dict):
            raise ValueError(
                f"nextest list rust-suites[{suite_key!r}] must be an object"
            )
        bin_id = suite_val.get("binary-id")
        if not isinstance(bin_id, str) or not bin_id:
            raise ValueError(
                f"nextest list suite {suite_key!r} missing non-empty binary-id"
            )
        testcases = suite_val.get("testcases")
        if not isinstance(testcases, dict):
            raise ValueError(
                f"nextest list suite {suite_key!r} missing testcases object"
            )
        for test_name, meta in testcases.items():
            if not isinstance(meta, dict):
                raise ValueError(
                    f"nextest testcase {bin_id}::{test_name} metadata must be an object"
                )
            fm = meta.get("filter-match")
            if isinstance(fm, dict) and fm.get("status") == "matches":
                pair = (bin_id, test_name)
                if pair in seen:
                    raise ValueError(
                        f"duplicate matched testcase in nextest list: {pair!r}"
                    )
                seen.add(pair)
                matched.append(pair)
    if not matched:
        raise ValueError("nextest list JSON matched zero tests")
    matched.sort()
    return matched


def ws_test_weight(binary_id: str, test_name: str) -> float:
    """Return estimated duration in seconds for `(binary_id, test_name)`."""
    digest = hashlib.sha256(
        f"{binary_id}\0{test_name}".encode("utf-8")
    ).hexdigest()[:16]
    exact = _WS_TEST_WEIGHTS_SEC.get(digest)
    if exact is not None:
        return exact
    return _WS_BIN_DEFAULT_WEIGHT_SEC.get(binary_id, _WS_DEFAULT_TEST_WEIGHT_SEC)


def _simulate_shard_wall_sec(
    items: Sequence[tuple[float, int, tuple[str, str]]],
    *,
    num_slots: int = 4,
) -> float:
    """Simulate lexicographic greedy `num_slots` execution wall time."""
    if not items:
        return 0.0
    pending = sorted(items, key=lambda x: x[2])
    running: list[tuple[float, int]] = []
    free = num_slots
    now = 0.0
    while pending or running:
        progressed = True
        while progressed:
            progressed = False
            for idx, (dur, req, _key) in enumerate(pending):
                capped = min(req, num_slots)
                if capped <= free:
                    running.append((now + dur, capped))
                    free -= capped
                    pending.pop(idx)
                    progressed = True
                    break
        if running:
            running.sort()
            now, freed = running.pop(0)
            free += freed
            while running and running[0][0] == now:
                _, freed2 = running.pop(0)
                free += freed2
    return now


def partition_ws_tests(
    tests: Sequence[tuple[str, str]],
    *,
    num_shards: int,
    threads_fn: Callable[[str, str], int],
    weight_fn: Callable[[str, str], float] = ws_test_weight,
    num_slots: int = 4,
) -> list[list[tuple[str, str]]]:
    """Partition `tests` deterministically across `num_shards` slots with 100% parity."""
    if num_shards < 1:
        raise ValueError(f"num_shards must be >= 1, got {num_shards}")
    if num_slots < 1:
        raise ValueError(f"num_slots must be >= 1, got {num_slots}")
    unique_tests = sorted(set(tests))
    if len(unique_tests) != len(tests):
        raise ValueError("partition_ws_tests received duplicate (binary_id, test_name) entries")
    if num_shards == 1:
        return [unique_tests]

    items = [
        (
            max(float(weight_fn(b, t)), 0.001),
            max(1, int(threads_fn(b, t))),
            (b, t),
        )
        for b, t in unique_tests
    ]

    bins: list[list[tuple[float, int, tuple[str, str]]]] = [
        [] for _ in range(num_shards)
    ]
    heavy_t2 = sorted(
        (x for x in items if x[1] >= 2), key=lambda x: (-x[0], x[2])
    )
    light_t1 = sorted(
        (x for x in items if x[1] < 2), key=lambda x: (-x[0], x[2])
    )

    heap: list[tuple[float, int, int]] = [(0.0, 0, i) for i in range(num_shards)]
    heapq.heapify(heap)
    for item in heavy_t2:
        load, cnt, idx = heapq.heappop(heap)
        bins[idx].append(item)
        heapq.heappush(
            heap, (load + item[0] * min(item[1], num_slots), cnt + 1, idx)
        )

    heap = [
        (
            sum(x[0] * min(x[1], num_slots) for x in bins[i]),
            len(bins[i]),
            i,
        )
        for i in range(num_shards)
    ]
    heapq.heapify(heap)
    for item in light_t1:
        load, cnt, idx = heapq.heappop(heap)
        bins[idx].append(item)
        heapq.heappush(
            heap, (load + item[0] * min(item[1], num_slots), cnt + 1, idx)
        )

    # Polish late-alphabet tail stacking while preserving slot parity.
    if len(unique_tests) >= num_shards:
        walls = [_simulate_shard_wall_sec(b, num_slots=num_slots) for b in bins]
        for _ in range(40):
            hi = max(range(num_shards), key=lambda i: (walls[i], -i))
            lo = min(range(num_shards), key=lambda i: (walls[i], i))
            if hi == lo:
                break
            hi_cur = walls[hi]
            cand_hi = sorted(bins[hi], key=lambda x: -x[0])[:10]
            if not cand_hi:
                break
            max_hi_key = cand_hi[0][2]
            cand_lo = sorted(
                (x for x in bins[lo] if x[2] < max_hi_key),
                key=lambda x: (-x[0], x[2]),
            )[:25]
            best: tuple[float, Any, Any, float, float] | None = None
            for a in cand_hi:
                for b_item in cand_lo:
                    if a[1] != b_item[1] or abs(a[0] - b_item[0]) > 20.0:
                        continue
                    new_hi = [x for x in bins[hi] if x[2] != a[2]] + [b_item]
                    new_lo = [x for x in bins[lo] if x[2] != b_item[2]] + [a]
                    wh = _simulate_shard_wall_sec(new_hi, num_slots=num_slots)
                    wl = _simulate_shard_wall_sec(new_lo, num_slots=num_slots)
                    new_max = max(wh, wl)
                    if new_max < hi_cur - 0.5:
                        gain = hi_cur - new_max
                        if best is None or gain > best[0]:
                            best = (gain, a, b_item, wh, wl)
            if best is None:
                break
            _, a, b_item, wh, wl = best
            bins[hi] = [x for x in bins[hi] if x[2] != a[2]] + [b_item]
            bins[lo] = [x for x in bins[lo] if x[2] != b_item[2]] + [a]
            walls[hi], walls[lo] = wh, wl

    result = [sorted(x[2] for x in shard_items) for shard_items in bins]
    assigned = [pair for shard_list in result for pair in shard_list]
    if len(assigned) != len(unique_tests) or set(assigned) != set(unique_tests):
        raise RuntimeError("ws-partition internal invariant violated: shard union mismatch")
    return result


def _nextest_atom(kind: str, value: str) -> str:
    if not value:
        return f"{kind}(/^$/)"
    if _SAFE_NEXTEST_EXACT_RE.fullmatch(value):
        return f"{kind}(={value})"
    encoded: list[str] = []
    for ch in value:
        if ch in _NEXTEST_EQ_ENCODE_MAP:
            encoded.append(_NEXTEST_EQ_ENCODE_MAP[ch])
        elif ch.isspace() or ord(ch) < 0x20 or 0x7F <= ord(ch) <= 0x9F:
            encoded.append(f"\\u{{{ord(ch):x}}}")
        else:
            encoded.append(ch)
    return f"{kind}(={''.join(encoded)})"


def _join_bin_group(bin_atom: str, test_atoms: Sequence[str]) -> str:
    if len(test_atoms) > 1:
        return f"({bin_atom} & ({' | '.join(test_atoms)}))"
    return f"({bin_atom} & {test_atoms[0]})"


def format_nextest_filter_chunks(
    shard_tests: Sequence[tuple[str, str]],
    *,
    max_arg_bytes: int = 32768,
) -> list[str]:
    """Serialize `(binary_id, test_name)` pairs into bounded Nextest `-E` filter chunks."""
    if max_arg_bytes < 512:
        raise ValueError(f"max_arg_bytes must be >= 512, got {max_arg_bytes}")
    if not shard_tests:
        return ["none()"]

    by_bin: dict[str, list[str]] = {}
    for bin_id, test_name in sorted(shard_tests):
        by_bin.setdefault(bin_id, []).append(test_name)

    group_clauses: list[str] = []
    for bin_id, test_names in by_bin.items():
        bin_atom = _nextest_atom("binary_id", bin_id)
        test_atoms = [_nextest_atom("test", name) for name in test_names]
        batch: list[str] = []
        for t_atom in test_atoms:
            single_clause = _join_bin_group(bin_atom, [t_atom])
            if len(single_clause.encode("utf-8")) > max_arg_bytes:
                raise ValueError(
                    f"single test clause exceeds max_arg_bytes={max_arg_bytes}: {bin_id}"
                )
            cand_atoms = [*batch, t_atom]
            cand_clause = _join_bin_group(bin_atom, cand_atoms)
            if batch and len(cand_clause.encode("utf-8")) > max_arg_bytes:
                group_clauses.append(_join_bin_group(bin_atom, batch))
                batch = [t_atom]
            else:
                batch = cand_atoms
        if batch:
            group_clauses.append(_join_bin_group(bin_atom, batch))

    chunks: list[str] = []
    cur_groups: list[str] = []
    for grp in group_clauses:
        cand_groups = [*cur_groups, grp]
        joined = " | ".join(cand_groups)
        if cur_groups and len(joined.encode("utf-8")) > max_arg_bytes:
            chunks.append(" | ".join(cur_groups))
            cur_groups = [grp]
        else:
            cur_groups = cand_groups
    if cur_groups:
        chunks.append(" | ".join(cur_groups))
    return chunks


def _run_ws_partition_cli(args: argparse.Namespace) -> int:
    shard_index, shard_total = parse_shard_spec(args.shard)
    list_payload = load_strict_json_object(args.nextest_list, "nextest list JSON")
    matched = extract_matched_nextest_tests(list_payload)
    binary_names = extract_nextest_binary_names(list_payload)
    threads_fn = load_nextest_threads_policy(
        args.nextest_toml, num_slots=args.slots, binary_names=binary_names
    )
    shards = partition_ws_tests(
        matched,
        num_shards=shard_total,
        threads_fn=threads_fn,
        num_slots=args.slots,
    )
    if args.format == "json":
        payload = {
            "num_shards": shard_total,
            "total_tests": len(matched),
            "shards": [
                {
                    "index": idx + 1,
                    "tests": [[b, t] for b, t in shard],
                    "filter_chunks": format_nextest_filter_chunks(
                        shard, max_arg_bytes=args.max_arg_bytes
                    ),
                }
                for idx, shard in enumerate(shards)
            ],
        }
        print(json.dumps(payload))
        return 0
    for chunk in format_nextest_filter_chunks(
        shards[shard_index - 1], max_arg_bytes=args.max_arg_bytes
    ):
        print(chunk)
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Anneal CI library utilities.")
    sub = parser.add_subparsers(dest="cmd", required=True)
    p_part = sub.add_parser(
        "ws-partition",
        help="Compute duration-balanced Nextest filterset chunks for one ws-test shard.",
    )
    p_part.add_argument("--nextest-list", type=Path, required=True)
    p_part.add_argument("--nextest-toml", type=Path, required=True)
    p_part.add_argument("--shard", required=True)
    p_part.add_argument("--slots", type=int, default=4)
    p_part.add_argument("--max-arg-bytes", type=int, default=32768)
    p_part.add_argument(
        "--format", choices=("filter", "json"), default="filter"
    )
    args = parser.parse_args(argv)
    if args.cmd == "ws-partition":
        return _run_ws_partition_cli(args)
    return 2


if __name__ == "__main__":
    sys.exit(main())
