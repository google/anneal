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

# Measured empirical CI test-duration weights (seconds). All current
# `anneal-audit-tests::{target_audit,boundary_audit}` tests carry per-test
# entries below, so their binary defaults reflect the full empirical mean for
# newly added audit tests rather than only `< 5s` outliers.
_WS_BIN_DEFAULT_WEIGHT_SEC: dict[str, float] = {
    'anneal-audit': 0.07,
    'anneal-audit-tests::boundary_audit': 24.48,
    'anneal-audit-tests::target_audit': 37.2,
    'anneal-audit-tests::target_session': 25.92,
    'anneal-differential-tests': 0.06,
    'anneal-differential-tests::lean_dag_cache_ir_synth_and_wp_trace_edges': 0.57,
    'anneal-differential-tests::lean_move_reinit_cfg_and_hash_edges': 0.2,
    'anneal-differential-tests::lean_prebuilt_overlay_and_sysroot_edges': 0.6,
    'anneal-differential-tests::lean_session_group_eval_and_wp_edges': 0.55,
    'anneal-differential-tests::mir_eval_cargo_home_and_rustup_edges': 0.1,
    'anneal-differential-tests::miri_parse_sysroot_and_fuzz_batch_edges': 0.12,
    'anneal-differential-tests::rustc_session_batch_and_staging_edges': 0.03,
    'anneal-itree-diff::bin/itree-diff': 0.92,
    'anneal-itree-diff::cache_root_path_norm_and_engine_dispatch_edges': 0.57,
    'anneal-itree-diff::itree_differential': 0.11,
    'anneal-itree-diff::lean_sysroot_digest_and_olean_cache_edges': 0.08,
    'anneal-itree-diff::lean_trace_parsing_and_session_capture_edges': 0.04,
    'anneal-itree-diff::profile_v2_canaries': 61.0,
    'anneal-itree-diff::rustc_runner_probe_sysroot_and_exec_edges': 0.02,
    'anneal-itree-diff::shrink_dedup_telemetry': 0.69,
    'anneal-rustc-capture-tests::compiler_session': 0.04,
    'anneal-rustc-capture-tests::ffi_export_entry': 1.11,
    'anneal-rustc-capture-tests::pass_order_sentinel': 1.91,
    'anneal-rustc-capture-tests::phase0_tripwires': 1.35,
    'anneal-rustc-capture-tests::schema_v5_golden': 0.4,
    'anneal-rustc-capture-tests::stdlib_capture': 0.57,
    'anneal-rustc-capture-tests::typed_capture': 1.43,
    'anneal-tcb-verify': 0.04,
    'anneal-testkit': 0.03,
    'cargo-anneal': 0.05,
    'cargo-anneal-tests::aipcc_e2e': 89.48,
    'cargo-anneal-tests::cli': 0.14,
    'cargo-anneal-tests::harness': 0.09,
    'cargo-anneal-tests::inspect': 0.15,
    'cargo-anneal-tests::ndjson_comparator_e2e': 1.54,
    'cargo-anneal-tests::profile_v2_e2e': 0.87,
    'cargo-anneal-tests::sandbox_escape': 0.7,
    'cargo-anneal-tests::suite': 0.68,
    'cargo-anneal-tests::support_regressions': 0.27,
    'cargo-anneal-tests::support_signals': 0.77,
}

_WS_TEST_WEIGHTS_SEC: dict[str, float] = {
    '009e5ffaf3d9f967': 7.5, '01b6f144462fdda5': 39.3, '0206d0aed30ba4f3': 157.3,
    '031a89320d30fd3a': 5.8, '0330fe4144db200c': 7.0, '03b899c460562044': 14.2,
    '04a9d93bf43ccff4': 6.7, '05a0129f0106f86c': 10.8, '05cc60fe533203a1': 43.1,
    '078c7f6fd910999e': 50.4, '07d61e528c67a139': 23.6, '081207a9dfeb6357': 33.5,
    '081fba60ba51a617': 21.1, '09589fdf56e75f97': 55.5, '09a5a0e4d2e4e41c': 35.5,
    '09cb2e655d7eaa00': 24.6, '09dd6f13b837d007': 88.5, '0a19768bf8094747': 63.1,
    '0c1e5574a5214a2d': 45.7, '0c5fba68eac9763c': 44.9, '0d3a3caca79a6824': 20.5,
    '0d5ba736756730aa': 8.7, '0d88bfc7f3f127e2': 30.6, '0dcd0103f122d076': 31.5,
    '0ee5cafdb096c0b3': 27.4, '0ef023213782e064': 44.2, '0f5d2090f2a966ff': 21.5,
    '0fd8378d8ea32415': 6.1, '113f305f59042264': 27.7, '12068ed35f311af9': 28.9,
    '13e534dea639080a': 57.3, '14f644aca6398cbd': 108.8, '152802fd09a5deda': 23.3,
    '164328ee986b87a2': 26.8, '17d6e33d4fe7fc8c': 49.2, '17fe834159a96cfa': 20.0,
    '1843ea8f0ba7a62e': 103.0, '1910d31b2612397d': 37.0, '192a652a16139c13': 35.1,
    '19da986dee578256': 198.5, '1a01a0149f83fb1e': 20.2, '1b9bb4b4559ed8be': 48.3,
    '1d49c3f94335d8cd': 110.4, '1ee1a5ccdf377e30': 5.5, '2040cb448769168c': 38.2,
    '20b6e50dcb9136c3': 118.6, '21b76e2cac895873': 46.9, '221f05b479f0e445': 30.7,
    '22ca76d6160c0729': 3.6, '2473417762a12a09': 4.9, '24ef3caab86b93f7': 16.2,
    '255e46d18257d636': 9.1, '257a955aebb6809b': 46.9, '27674d84997db725': 13.2,
    '2792f7c82e33f8f3': 93.2, '27e85f2b0315bb2f': 9.8, '28213459c50c829b': 98.6,
    '296d192567bfa236': 76.0, '2a1c919b993168ec': 0.3, '2ab0a59bddd4fbe5': 20.2,
    '2b0c5cafb8c83718': 0.3, '2c11c8f3146df06e': 50.0, '2cfe090a09c63a51': 21.0,
    '2df00e6c4a50248f': 14.0, '2e3cc97bcd25628d': 67.5, '2e9e04a779633360': 56.4,
    '2eb5f9e2e3bb4f05': 56.8, '2f311aa94e049ca0': 28.4, '2f3fd250c9b244ef': 122.7,
    '2f4feeb58dcf6871': 12.8, '2f6b5b427bd0cbeb': 61.6, '30a8515f860e7c64': 0.1,
    '31070b4bdd6c40ee': 27.1, '312d531643b9f0b4': 22.1, '31446c8c40f75061': 0.1,
    '31e91bf63a9e5585': 35.1, '32026cb93e555882': 10.5, '324bfdddb790d3b6': 6.4,
    '327555de430cec45': 7.0, '33c96052f02ebd0f': 5.3, '34a459fcd227ba6b': 29.6,
    '35eed9188beeb5f5': 9.9, '365cbda9df25faaf': 119.1, '37e3c4e410afee57': 46.7,
    '386489f381cfa25e': 39.3, '38f4645fea220c1e': 0.1, '3936f644a4bb52ad': 15.9,
    '3a3bbc2d46db0ce2': 6.8, '3a636005371c5c40': 34.6, '3c9aeddd2532aca4': 14.0,
    '3cc2b4173ca8e551': 4.0, '3cce95dc3188c324': 61.0, '3d3fd4a9e1cd0868': 62.1,
    '3e10f8a372146303': 57.9, '3e4fa9d640d14d9f': 8.0, '3f2bc3e8038d81ee': 58.1,
    '3f96c1fa582b56ff': 14.6, '4053b51244835c75': 8.8, '40feb02e463b2b3e': 13.1,
    '41a06749f31e149d': 1.5, '41ad2ff1a23adfc0': 205.4, '42656b131bd3ec1c': 21.9,
    '42ccbf13ab6941d9': 35.9, '44946bb6a452ef90': 107.8, '45146da116ccba69': 32.7,
    '451de5c9165b8b84': 142.2, '45978d79ceefe003': 0.1, '46b30c3d1f115ba4': 18.9,
    '47774cd56aea755b': 17.5, '480ad0f59a6d0645': 25.6, '48bcd281ee0414c5': 16.4,
    '4911f01b0db07c47': 79.3, '4a0aa5f85cfa2110': 50.3, '4aa7799a95d10488': 21.0,
    '4bb6516f81879176': 16.9, '4c31b1be6540548c': 74.4, '4c6c259942f397a4': 13.4,
    '4c87c79106cbbc74': 7.6, '4e0453b20bbaf077': 31.4, '4e9c57e9b0160a51': 7.9,
    '4fa125b3b308abbd': 40.2, '5038a21737f93023': 63.9, '50893b8926d54dfd': 0.3,
    '50bd9ee953358453': 0.1, '50f904b7078a58ef': 58.8, '51472d97d5d85503': 84.6,
    '51ac0a1d66375824': 6.3, '535626fc38bb4bc3': 30.3, '5458ddf55c93f339': 55.2,
    '554caf97fb58ce76': 32.5, '5579de25d536dd29': 9.2, '5619447a1a98dbd3': 4.4,
    '56244bedd689cf49': 58.6, '562d5e133f4e1727': 15.3, '5665563b819ae620': 29.8,
    '566613d9134bee6e': 28.3, '56c3feb1e84dbf26': 67.3, '56df47414b11c8ca': 40.3,
    '570105be955f7b9d': 22.1, '5779af9d20228f1b': 1.1, '57eaaa4e0cf1cfa8': 54.9,
    '580b1edcac7c36ac': 17.0, '5816eb8b049b752a': 68.4, '582cde6c02a82ae3': 0.2,
    '58598bead8e43f74': 18.5, '598f98a4578e927e': 9.6, '5a24929b0e9c74a4': 19.3,
    '5b2a49ce4a7ac88b': 6.4, '5b7e4964cd3a2855': 28.6, '5bdd944c5a5f5084': 18.4,
    '5bdf581c443cf9f8': 28.4, '5c115304b6b17db0': 5.3, '5c8059094cae61c6': 0.1,
    '5db0614edb4d291f': 44.9, '5de0b97f199e7409': 20.7, '5e04bf2ddd04f396': 88.2,
    '5fb80c9e924fdb49': 34.1, '60b077d037a56164': 7.5, '617c90d8ef86bb3f': 56.8,
    '631c5660ccc20080': 36.5, '63e6e51248b0e63b': 6.2, '646718499bbc37d4': 13.7,
    '65d0a60b692edc0d': 0.1, '661a4c7969f08ccf': 52.1, '67ede1bdda178bc9': 24.1,
    '681b13ec2542fc15': 13.1, '688bfa857974943f': 105.4, '693e28366a71ef2b': 55.0,
    '6be6e3b4005229d9': 52.8, '6c53b2016419263f': 49.8, '6ce4fdc702d0807b': 17.0,
    '6e4f2ccd2e75f58a': 54.0, '6f0c32a3a7a36b2e': 12.7, '6f6e34f7f45e63e4': 16.3,
    '6f8e32f62fa6ffbb': 44.4, '707f40f97e3f1c5a': 40.2, '72b6432aeebaf5d5': 11.6,
    '72f914e0f4aefad3': 0.6, '732df4d59200c789': 5.4, '735b6160a7c27ed1': 24.9,
    '748d56bd37e060c7': 16.6, '74d5010a5f2f6e85': 122.4, '77088769acca80a6': 6.8,
    '77c2daf6da593ebc': 19.3, '78161aadf69ee5f4': 46.3, '7888bc1c11d8a11a': 19.6,
    '79730cbf6c8abb84': 11.7, '79e0168aebb7936e': 56.9, '7a9708f2be1ac19c': 12.8,
    '7b097faaf9f4ef93': 70.8, '7b64fe7f68014817': 5.2, '7b8cc7552cc0f1b1': 54.0,
    '7cbc396b08671abb': 0.1, '7d351707a903846e': 49.5, '7d45f56a9f4619d4': 77.1,
    '7da16dec2b426635': 45.0, '7dc86717c8b8099e': 89.3, '7dd1543345c68bc7': 11.0,
    '7dd47206e260d3cc': 8.3, '7e8c27c5b882e1d9': 0.4, '7ebae118f3cd305b': 0.2,
    '7f016e1a47430ae8': 43.2, '7f199876b36d77d4': 9.5, '7fdd624c7025533b': 75.0,
    '8082d6a2cdc3b238': 89.2, '8095369654c8ec9c': 6.2, '815fbdf5027b79e8': 21.7,
    '81c07464ffe1fc67': 0.1, '8215cfd6a989f906': 12.3, '8232f657b6e1a823': 24.7,
    '82e3cc4e9c3bc14b': 88.7, '82e60f6cc3c8f97f': 28.1, '832aea4a63141255': 0.3,
    '83cd408d6d9c0a40': 0.1, '84323ddaf25af2e0': 51.1, '845905e23a85ee8d': 61.7,
    '848892fe21636813': 110.4, '858cbef5b1d0d4c8': 71.2, '85938200e4091a59': 0.1,
    '85dba0607def3a96': 6.9, '86e4845a91fb2751': 31.1, '888d82f88eef470b': 82.6,
    '891aa4685a1ab023': 62.1, '894a5aae9c4e7fbb': 50.4, '894c77b9be6b8bd6': 119.5,
    '89f0796e25b7d65c': 16.8, '89f50277a5e1d956': 222.6, '8a114793cb57feee': 13.4,
    '8a428d5332a50457': 0.1, '8a7de3aacce3e6f9': 50.1, '8a87d28b416769e1': 1.2,
    '8a882ded78595277': 0.1, '8b38a86fc8a44583': 43.6, '8b53dfc99f887254': 29.2,
    '8b892d63b979651d': 46.3, '8d567e5e38d5a8ba': 14.7, '8dda02af7dd7f3a7': 135.5,
    '8ea1acb6df7db2dc': 55.3, '8ece616014758e7e': 15.3, '8ef68ada947f74ed': 24.1,
    '8f40a383e0991aa6': 0.1, '8fd75927d53d39ac': 0.1, '9173f81565a9172d': 15.4,
    '91d06379fafde00f': 12.3, '940a333609f0f803': 19.5, '944f32ee959c7d85': 23.9,
    '9520b2fa730418ca': 47.6, '95ac5d4e38ed356d': 45.8, '979a540a288db9cb': 43.6,
    '97d85e8bf4db915a': 36.8, '980a24ca568300e4': 51.6, '98427ebebfe83191': 99.4,
    '994ca6120696209e': 38.0, '99915dd8dae08a2b': 17.1, '9a4423b2990b7c52': 22.4,
    '9b5c5f1f604f6281': 18.1, '9c06d97288b773df': 8.8, '9c162f718cdb5b50': 56.6,
    '9c46d0e3dcc31423': 29.4, '9c739563a11459ab': 23.9, '9c8a7074e6364e82': 27.3,
    '9dbcaca543854d9a': 46.2, '9dd19ee455776717': 67.9, '9e06ac8f60f358c5': 53.4,
    '9e4abeef2d7aa185': 82.1, '9ee84398087488d1': 5.2, '9f763292f39c7103': 73.4,
    '9fd6b8878363f75f': 36.8, '9ff623202b86274c': 0.1, 'a05fa722e1b49d50': 41.3,
    'a0c79158a52366fa': 9.5, 'a1fc4db001e5b78b': 51.5, 'a337f33a3cebd592': 50.2,
    'a35045453b753fa8': 24.6, 'a4b1a689287d05c5': 31.9, 'a4bf8fc9a16ae23a': 26.2,
    'a5e0986b2f35743e': 39.1, 'a5ef54fca95881c2': 13.1, 'a75054ed36c4abee': 40.9,
    'a7c6112673ce230c': 41.3, 'a845bbf541d29875': 13.4, 'a99c5edb39116ae2': 7.2,
    'a9b6426a45fa1cf1': 26.4, 'a9c4b0f1fc9e7f7c': 49.2, 'aa0ee9ea0e274260': 39.9,
    'ab8ecc2323994c1b': 90.3, 'ab987c67dc372fa0': 33.9, 'aba02cb5cd9dda22': 27.4,
    'abc695b10158bef5': 106.5, 'ad0dd907010af4e5': 22.1, 'af07b46631bda051': 92.7,
    'af0f04b47572f7ee': 99.4, 'b040ee46d13f31e2': 27.4, 'b0ba3879e2470c33': 83.9,
    'b188edc2fef59867': 28.2, 'b1aaadb1453e240a': 28.5, 'b1cc4e7bc1b73beb': 12.1,
    'b22471a4ddd16e1b': 24.7, 'b2c33d032dcc46bf': 45.7, 'b2d3771d4738dc82': 9.1,
    'b2e6054ae37b0e7a': 61.6, 'b35cecacbd965cb1': 47.7, 'b3b415575c98b20f': 13.1,
    'b3d7477557698d96': 55.2, 'b3dc7899c922bbd5': 29.0, 'b442a31db9fe0d80': 4.8,
    'b4689183b2b3d791': 14.2, 'b4d6dcfacbc7edb1': 25.2, 'b50e67c6d289aa18': 5.5,
    'b51b065ae1b5bde0': 43.1, 'b542692ce303fb6f': 40.9, 'b5a14991deebcb6c': 6.6,
    'b5f06bbe795a9933': 25.0, 'b6ce54e433f9f80f': 46.7, 'b6ff3e70f78d9e21': 27.4,
    'b776cbdd82246e9b': 23.4, 'b8080ddd7b2b4919': 37.2, 'b899878d0bbc7238': 29.7,
    'b97e869d0f38ab26': 15.2, 'b98d2f18e9397b50': 22.7, 'b9b233be2db6fbc7': 32.7,
    'ba24c237c916951c': 81.1, 'bafd9d7cc77be9fa': 8.4, 'bbc5fd12c4633d79': 39.5,
    'bbf49c94aa0b0a18': 45.9, 'bcc0608f0f4c39ac': 109.3, 'bd0e8792f0716c84': 22.2,
    'bd82c6490a3bcf89': 0.3, 'be2082c3cf6afe41': 210.6, 'bec7e11a3ddfe937': 25.0,
    'bff0d3e28e564d1b': 9.6, 'c00af5d26df66aa5': 5.1, 'c10b8862b0c9526a': 27.9,
    'c1b4824948efab7d': 83.8, 'c27b036cd79b797a': 16.5, 'c28340a8aa265023': 51.6,
    'c2b9cabdb9161fef': 46.6, 'c2e8c47f18087bd8': 14.5, 'c30df5a9b0a217a1': 8.1,
    'c3207f1150b9fcc1': 27.3, 'c36463d07bfea2f3': 20.4, 'c3d1f7495f9599d4': 8.8,
    'c44cd60ca1f25cbf': 109.2, 'c4cf444c0378bb38': 29.6, 'c56e552bec0c1d4c': 19.3,
    'c5fbf49e1b3b7d7a': 41.4, 'c62865829f797f89': 38.8, 'c63c997d9c7447d3': 12.5,
    'c6969b86635b3ab2': 23.3, 'c6db743d8763acce': 7.8, 'c733b20dfad44943': 67.4,
    'c75ba2e7b5e808b8': 82.0, 'c8943b743e68a3f1': 38.7, 'c8a329d9db8d22a3': 32.0,
    'c8a8e43cb10693f6': 46.5, 'c904504a3d5117d6': 17.5, 'c9ae0c74305fedbf': 113.4,
    'c9db94582d583e20': 43.9, 'ca781923e7816010': 92.0, 'cb74cb99a0eb7bf3': 80.2,
    'cbaa6024c5574cdb': 35.0, 'cc34317b1cabe91a': 50.2, 'ccbfadaa29ed5cdd': 27.5,
    'ce1f1404dcc34048': 17.2, 'cf0dcb82df8fa088': 31.2, 'cf88f0a27faa820f': 26.5,
    'cff105d1f605f145': 40.9, 'd0f76571b9c5eb59': 6.7, 'd11556bcbe3645e4': 94.7,
    'd2185ea6e96c0784': 32.7, 'd46ef92802379972': 9.1, 'd4d517b19bc960f5': 10.1,
    'd52a71b700e73d6d': 38.5, 'd52d978abe426b05': 14.9, 'd55d16aace2090f6': 19.7,
    'd64adc3623788e17': 1.0, 'd6b65ca3ab31f13f': 11.6, 'd741f04f7f7762ac': 0.1,
    'd7b9b3f41e1ecc95': 8.2, 'd7f20e0bdba693a2': 31.0, 'd8bfb9a93184a80d': 33.2,
    'd8fbea4765e29d3d': 3.4, 'd955ec6dd940ab2f': 19.4, 'da0eee49f2d67296': 12.4,
    'dc597201116f393e': 59.1, 'dc69ba0ca2901ce4': 8.3, 'dc9839309f937e67': 41.8,
    'dd06e4f5ae351a5c': 141.6, 'dd3b673046737c0c': 41.0, 'dd87bc572399e5ab': 37.2,
    'de16f53a75e9999b': 53.1, 'de6a39e55242858f': 172.7, 'de93036e9ab63fa2': 8.5,
    'df007919df9dcf4d': 48.3, 'df296fa82cb1347f': 42.1, 'df4f37d02b41c235': 34.9,
    'df66257698654afe': 35.9, 'df8cea28533f32cc': 38.0, 'dfb3581ca4d3ba84': 22.5,
    'e01d39d1fff2370a': 24.2, 'e0430ecfeac839ca': 2.8, 'e21f134d62289aa6': 45.0,
    'e25c1f70de8976d7': 0.1, 'e2b12113f69eec6c': 10.9, 'e2ce5c4e0675d3fc': 24.1,
    'e33c4bb0c52ff897': 9.9, 'e49f12030048dcaf': 2.0, 'e4adf7fd06edf2fe': 54.2,
    'e4e8b68f29b51f09': 14.3, 'e5777b51f08dacc1': 168.9, 'e587a27421a2434a': 10.4,
    'e5959e4ab56327b8': 12.3, 'e59b74e807369ae9': 63.9, 'e5ecd9a5c19d777c': 116.2,
    'e602a45533017a40': 28.2, 'e6ab97019b0700ea': 42.1, 'e78a09f342874f06': 27.9,
    'e81f174bcdeb9aee': 60.5, 'e8576fba1c84632f': 8.9, 'e88cd1bee9a8187b': 0.1,
    'e8d58e079c604978': 3.4, 'e9a5326462eb258f': 202.9, 'ea61e8a5231fae39': 77.3,
    'eb52838c2baef2df': 98.3, 'eb7f766ef19f405d': 37.6, 'ec5f9f330d6ba74e': 13.9,
    'ec86d69fcf158af1': 154.0, 'ed4a3bce11cbe7ba': 12.7, 'edacb766ea20fd5d': 26.3,
    'edd75e35cfebbba0': 52.7, 'ee04dc08c1ef6b88': 46.3, 'ee3fe06a63ccbb42': 46.3,
    'ee63f420d500b026': 6.9, 'f011902ba9f36d37': 76.2, 'f04b6c971349e7b2': 16.3,
    'f06e7d17adbac0cc': 77.4, 'f0a98df3a45985b0': 73.5, 'f0dea67d8be91ae1': 33.3,
    'f2461cc8a2ca3969': 132.6, 'f31e6f8f3c6fb881': 58.6, 'f3c90836ee4e9ca2': 12.5,
    'f41b29265cb9bb24': 32.0, 'f62a14108dbd2df3': 42.6, 'f6839f497bf72365': 56.8,
    'f68b7a11d85a374c': 36.0, 'f69afbf7bd7630c2': 5.4, 'f6b14c97296a4e19': 20.7,
    'f6df3ae0a770b17d': 12.1, 'f86ba958ef3a0088': 8.5, 'f938c74a96485605': 37.5,
    'f94a9295e9258b4f': 125.9, 'f9efc15fdc1c96e6': 20.7, 'fa4d83e3583edf89': 184.8,
    'faeddb53f6aa087c': 12.3, 'fb43cee2d95264c2': 80.4, 'fb6b4b4db47c93c1': 56.0,
    'fbab03cb0c95c23e': 90.0, 'fbd1e4a0f39e4235': 9.4, 'fbfb743bfe433f2b': 55.8,
    'fcab021c89e06e6a': 8.0, 'fd725be8d39c3f5e': 12.5, 'fe88a565f6eb8fed': 58.9,
    'fec180d0701dc95a': 12.4, 'ff3eba39ffbf399f': 16.0,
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
