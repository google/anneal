# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Post-mortem timeout localizer and Rust-to-Lean attribution engine."""

from __future__ import annotations

import contextlib
import json
import math
import os
from pathlib import Path
import re
import stat
import time
from typing import Any

from .client import mask_lean_comments, path_to_uri
from .discovery import discover_workspace, validate_no_symlink_target
from .workspace import (
    WorkspaceWorker,
    _SCOPE_BOUND_RE,
    _cdiag,
    _has_fatal,
    _logical_lines,
    _scan_decls_text,
)

SCHEMA_VERSION = "anneal-diagnosis/v1"
MAX_TEXT_ARTIFACT_BYTES = 16 * 1024 * 1024
MAX_PROBE_BUDGET_S = 86400.0

_IMPORT_ERR_RE = re.compile(
    r"unknown module prefix|object file .* does not exist", re.DOTALL
)
_MEM_ERR_RE = re.compile(
    r"excessive memory consumption|out of memory|cannot allocate memory|bad_alloc|failed to allocate",
    re.IGNORECASE,
)


def _clip_goal_excerpt(raw: str, limit: int = 1200) -> str:
    return raw if len(raw) <= limit else raw[-limit:]
_SETOPT_OPEN_IN_RE = re.compile(r"^\s*(?:set_option|open)\b.*\bin\s*$")
_HEADER_PRELUDE_RE = re.compile(r"^(?:module|prelude)\b")
_IMPORT_LINE_RE = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s")

_TIMEOUT_DETAIL_SECS_RE = re.compile(
    r"^sandboxed child exceeded wall-clock timeout of (\d+(?:\.\d+)?)s"
)
_CTL_CHAR_RE = re.compile(
    r"[\x00-\x1f\x7f-\x9f\u00ad\u061c\u180e\u200b-\u200f\u2028-\u202e"
    r"\u2060-\u2064\u2066-\u206f\ufeff\ufff9-\ufffb\U000e0000-\U000e007f]"
)


def _sanitize_display(val: Any) -> str:
    clean = str(val).encode("utf-8", errors="replace").decode("utf-8")
    return _CTL_CHAR_RE.sub(" ", clean)

_SIDECAR_NDJSON_KEYS = (
    "ndjson_total",
    "sysroot_consts",
    "init_primitives",
    "target_consts",
    "export_proof",
    "export_expected",
    "sysroot_pins",
    "rust_compare",
    "nanoda",
    "con_ron",
    "paranoid_quorum",
)
_SIDECAR_REPLAY_KEYS = (
    "audit",
    "export",
)


def _read_regular_bytes_strict(
    path: Path,
    *,
    root: Path | None = None,
    max_bytes: int = MAX_TEXT_ARTIFACT_BYTES,
) -> tuple[bytes | None, str | None]:
    """Read a bounded regular file while rejecting symlinks on dirs or leaf."""
    try:
        if root is not None:
            rel = Path(os.path.relpath(path, root))
            if rel.parts and rel.parts[0] == "..":
                return None, "outside artifacts root"
            cur = root
            for comp in rel.parts[:-1]:
                cur = cur / comp
                try:
                    pst = os.lstat(cur)
                except FileNotFoundError:
                    return None, f"missing parent {comp}"
                if stat.S_ISLNK(pst.st_mode):
                    return None, f"symlinked parent dir {comp}"
                if not stat.S_ISDIR(pst.st_mode):
                    return None, f"parent {comp} not a directory"
            rr, rp = os.path.realpath(root), os.path.realpath(path)
            if os.path.commonpath([rr, rp]) != rr:
                return None, "realpath escapes artifacts root"
        lst = os.lstat(path)
    except FileNotFoundError:
        return None, "missing"
    except OSError as exc:
        return None, f"lstat failed ({type(exc).__name__})"
    if stat.S_ISLNK(lst.st_mode):
        return None, "symlink rejected"
    flags = (
        os.O_RDONLY
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
    )
    try:
        fd = os.open(path, flags)
    except FileNotFoundError:
        return None, "missing"
    except OSError as exc:
        return None, f"open failed ({type(exc).__name__})"
    try:
        fst = os.fstat(fd)
        if not stat.S_ISREG(fst.st_mode):
            return None, "not a regular file"
        if fst.st_size > max_bytes:
            return None, f"size {fst.st_size} exceeds cap ({max_bytes} bytes)"
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 1 << 20)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                return None, f"file grew past cap ({max_bytes} bytes)"
            chunks.append(chunk)
        return b"".join(chunks), None
    except OSError as exc:
        return None, f"read failed ({type(exc).__name__})"
    finally:
        with contextlib.suppress(OSError):
            os.close(fd)


def _read_regular_json(
    path: Path,
    *,
    root: Path | None = None,
    max_bytes: int = MAX_TEXT_ARTIFACT_BYTES,
) -> tuple[Any | None, str | None]:
    raw, err = _read_regular_bytes_strict(
        path, root=root, max_bytes=max_bytes
    )
    if raw is None:
        return None, err
    try:
        return json.loads(raw), None
    except (ValueError, RecursionError, UnicodeDecodeError, TypeError) as exc:
        return None, f"{type(exc).__name__}"


def _load_json_candidates(
    explicit: Path | None,
    artifacts_dir: Path | None,
    artifact_names: tuple[str, ...],
    *,
    kind: str,
) -> dict[str, Any] | None:
    if explicit is not None:
        doc, err = _read_regular_json(
            explicit, root=None, max_bytes=MAX_TEXT_ARTIFACT_BYTES
        )
        if err is not None:
            raise ValueError(f"Cannot load {kind} `{explicit}`: {err}.")
        if not isinstance(doc, dict):
            raise ValueError(
                f"Cannot load {kind} `{explicit}`: expected JSON object."
            )
        return doc
    if artifacts_dir is not None:
        for name in artifact_names:
            doc, _ = _read_regular_json(
                artifacts_dir / name,
                root=artifacts_dir,
                max_bytes=MAX_TEXT_ARTIFACT_BYTES,
            )
            if isinstance(doc, dict):
                return doc
    return None


def load_receipt(
    receipt_path: Path | None, artifacts_dir: Path | None
) -> dict[str, Any] | None:
    """Load Receipt v3 JSON from explicit path or artifacts directory."""
    return _load_json_candidates(
        receipt_path,
        artifacts_dir,
        ("receipt.json", "result.json"),
        kind="receipt",
    )


def load_timing_sidecar(
    sidecar_path: Path | None, artifacts_dir: Path | None
) -> dict[str, Any] | None:
    """Load `TimingSidecar` JSON from explicit path or artifacts dir."""
    return _load_json_candidates(
        sidecar_path,
        artifacts_dir,
        ("timing-sidecar.json", "timing_sidecar.json"),
        kind="timing sidecar",
    )


def _is_nonneg_num(val: Any) -> bool:
    return (
        not isinstance(val, bool)
        and isinstance(val, (int, float))
        and math.isfinite(val)
        and val >= 0
    )


def _is_pos_num(val: Any) -> bool:
    return _is_nonneg_num(val) and val > 0


def _safe_nonneg_float(
    val: Any, default: float = 0.0, *, cap: float = MAX_PROBE_BUDGET_S
) -> float:
    if isinstance(val, bool):
        return default
    if isinstance(val, (int, float)):
        fval = float(val)
    elif isinstance(val, str):
        try:
            fval = float(val.strip())
        except ValueError:
            return default
    else:
        return default
    if not math.isfinite(fval) or fval < 0.0:
        return default
    return min(cap, fval)


def _receipt_is_timeout(rc: dict[str, Any] | None) -> bool:
    if not isinstance(rc, dict):
        return False
    if rc.get("phase") == "sandbox-timeout":
        return True
    detail = str(rc.get("detail") or "")
    return (
        rc.get("status") == "tool_failed"
        and rc.get("phase")
        in (None, "audit", "proof", "toolchain", "sandbox-timeout")
        and detail.startswith("sandboxed child exceeded wall-clock timeout")
    )


def _extract_sidecar_phases(
    timing_sidecar: dict[str, Any] | None,
) -> tuple[bool, bool, dict[str, Any] | None]:
    """Return `(has_ndjson, has_replay, timing_ms)` from a `TimingSidecar`."""
    if not isinstance(timing_sidecar, dict):
        return False, False, None
    phases = timing_sidecar.get("phases_ms")
    if not isinstance(phases, dict) or not _is_nonneg_num(
        phases.get("elaborate")
    ):
        return False, False, None

    has_ndjson = any(_is_pos_num(phases.get(k)) for k in _SIDECAR_NDJSON_KEYS)
    has_replay = any(_is_pos_num(phases.get(k)) for k in _SIDECAR_REPLAY_KEYS)
    if not has_ndjson and not has_replay:
        return False, False, None

    replay_ms = sum(
        int(phases[k])
        for k in _SIDECAR_REPLAY_KEYS
        if _is_pos_num(phases.get(k))
    )
    ndjson_ms = (
        int(phases["ndjson_total"])
        if _is_pos_num(phases.get("ndjson_total"))
        else sum(
            int(phases[k])
            for k in _SIDECAR_NDJSON_KEYS
            if k != "ndjson_total" and _is_pos_num(phases.get(k))
        )
    )
    norm_tm: dict[str, Any] = {"lean_elab_ms": int(phases["elaborate"])}
    if replay_ms > 0:
        norm_tm["lean_replay_ms"] = replay_ms
    if ndjson_ms > 0:
        norm_tm["ndjson_audit_ms"] = ndjson_ms
    if _is_pos_num(timing_sidecar.get("total_ms")):
        norm_tm["total_ms"] = int(timing_sidecar["total_ms"])
    return has_ndjson, has_replay, norm_tm


def route_receipt_timeout(
    rc: dict[str, Any] | None,
    timing_sidecar: dict[str, Any] | None = None,
) -> dict[str, Any] | None:
    """Skip `lean --server` only on post-kernel NDJSON audit timeouts.

    Default pinned `cargo anneal verify` runs compile authored proofs with
    `-Ddebug.skipKernelTC=true` and defer kernel checking to stage `[6/6]`
    `lean_replay`, so `lean_replay` timeouts must still run LSP probing (with
    kernel checking enabled) to localize kernel-bound authored proof stalls.
    """
    is_timeout_rc = _receipt_is_timeout(rc)
    is_failed_sidecar = (
        rc is None
        and isinstance(timing_sidecar, dict)
        and timing_sidecar.get("status") == "tool_failed"
    )
    if not is_timeout_rc and not is_failed_sidecar:
        return None
    has_ndjson, _has_replay, norm_tm = _extract_sidecar_phases(timing_sidecar)
    if not has_ndjson or norm_tm is None:
        return None
    confirmed_timeout = is_timeout_rc or (
        isinstance(timing_sidecar, dict)
        and (
            timing_sidecar.get("phase") == "sandbox-timeout"
            or _is_pos_num(timing_sidecar.get("child_timeout_secs"))
            or bool(
                _TIMEOUT_DETAIL_SECS_RE.match(
                    str(timing_sidecar.get("detail") or "")
                )
            )
        )
    )
    return {
        "status": (
            "timeout_in_replay_or_audit"
            if confirmed_timeout
            else "failed_in_replay_or_audit"
        ),
        "timeout_subphase": "ndjson_audit",
        "timing_ms": norm_tm,
    }


def _last_import_line(text: str) -> int:
    last = 0
    for idx, ln in enumerate(_logical_lines(mask_lean_comments(text)), 1):
        stripped = ln.strip()
        if not stripped or _HEADER_PRELUDE_RE.match(stripped):
            continue
        if _IMPORT_LINE_RE.match(ln):
            last = idx
            continue
        break
    return last


def _scan_attr_balance(text: str, pos: int, depth: int) -> tuple[int, int]:
    """Advance across `[...]` attribute tokens; return `(new_depth, end_idx)`."""
    i, n = pos, len(text)
    while i < n:
        ch = text[i]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth = max(0, depth - 1)
            if depth == 0:
                return 0, i + 1
        i += 1
    return depth, n


def _resolve_decl_line_with_lookahead(
    clean_lines: list[str], start_line: int
) -> int:
    line = start_line
    steps = 0
    attr_depth = 0
    while 1 <= line <= len(clean_lines) and steps < 64:
        text = clean_lines[line - 1]
        pos = 0
        if attr_depth == 0:
            stripped = text.strip()
            if not stripped or _SETOPT_OPEN_IN_RE.match(text):
                line += 1
                steps += 1
                continue
            if not stripped.startswith("@["):
                break
        while True:
            if attr_depth == 0:
                rest = text[pos:].lstrip()
                if not rest:
                    line += 1
                    steps += 1
                    break
                if not rest.startswith("@["):
                    return line
                pos = text.find("@[", pos) + 1
            attr_depth, pos = _scan_attr_balance(text, pos, attr_depth)
            if attr_depth > 0:
                line += 1
                steps += 1
                break
    return line


def _has_import_error(errs: list[dict[str, Any]]) -> bool:
    return any(_IMPORT_ERR_RE.search(d["message"]) for d in errs)


def _enclosing_decl(
    text: str, line_no: int, *, masked_lines: list[str] | None = None
) -> dict[str, Any] | None:
    mlines = (
        _logical_lines(mask_lean_comments(text))
        if masked_lines is None
        else masked_lines
    )
    decls = _scan_decls_text(text)
    n = len(mlines)
    for idx, d in enumerate(decls):
        start = max(1, min(int(d["line"]), n)) if n else 1
        raw_stop = decls[idx + 1]["line"] - 1 if idx + 1 < len(decls) else n
        stop = min(raw_stop, n)
        end = start
        for ln in range(start + 1, stop + 1):
            if _SCOPE_BOUND_RE.match(mlines[ln - 1]):
                break
            if mlines[ln - 1].strip():
                end = ln
        if start <= line_no <= (min(end, n) if n else 1):
            return d
    return None


def _validated_opt_secs(val: float, name: str) -> float:
    if isinstance(val, bool) or not math.isfinite(val) or val < 0.0:
        raise ValueError(f"`{name}` must be a finite non-negative number.")
    return float(val)


def diagnose_progress(
    *,
    file: str | Path | None = None,
    artifacts_dir: str | Path | None = None,
    receipt: str | Path | None = None,
    timing_sidecar: str | Path | None = None,
    explicit_lean: str | Path | None = None,
    explicit_lake: str | Path | None = None,
    extra_lean_path: list[Path] | None = None,
    extra_lean_src_path: list[Path] | None = None,
    caller_home: str | Path | None = None,
    budget: float = 0.0,
    stall_window: float = 0.0,
    range_stall_age: float = 0.0,
    memory_mb: int = 4096,
    sandbox: bool = True,
) -> dict[str, Any]:
    """Run `[6/6]` routing, bounded LSP stall localization, and attribution."""
    budget_v = _validated_opt_secs(budget, "budget")
    win_v = _validated_opt_secs(stall_window, "stall_window")
    age_v = _validated_opt_secs(range_stall_age, "range_stall_age")
    mem_mb = max(256, int(memory_mb))

    ch_lex = (
        Path(os.path.abspath(str(Path(caller_home).expanduser())))
        if caller_home
        else None
    )
    ch_res = ch_lex.resolve() if ch_lex is not None else None
    if artifacts_dir is not None and str(artifacts_dir) == "":
        raise ValueError("Explicit `--artifacts` path must not be empty.")
    if file is not None and str(file) == "":
        raise ValueError("Explicit Lean target path must not be empty.")
    art = (
        validate_no_symlink_target(artifacts_dir, home=ch_lex, kind="artifacts")
        if artifacts_dir is not None
        else None
    )
    if art is not None:
        if not art.exists():
            raise FileNotFoundError(
                f"`--artifacts` directory does not exist: `{art}`."
            )
        if not art.is_dir():
            raise NotADirectoryError(
                f"`--artifacts` is not a directory: `{art}`."
            )
    if file is None:
        if art is None:
            raise ValueError("Pass `<file>` or `--artifacts <dir>`.")
        proof_cand = art / "authored" / "Proof.lean"
        if not proof_cand.is_file():
            raise FileNotFoundError(
                f"Cannot locate `authored/Proof.lean` inside `{art}`."
            )
        file = proof_cand
    proof = validate_no_symlink_target(file, home=ch_lex, kind="Lean target")
    if proof.suffix != ".lean":
        raise ValueError(f"Expected a `.lean` target file, got `{proof}`.")
    raw_bytes, raw_err = _read_regular_bytes_strict(
        proof, max_bytes=MAX_TEXT_ARTIFACT_BYTES
    )
    if raw_bytes is None:
        raise FileNotFoundError(f"Cannot read `{proof}` ({raw_err}).")
    text = raw_bytes.decode("utf-8", errors="replace")
    lines = _logical_lines(text)
    clean_lines = _logical_lines(mask_lean_comments(text))

    if receipt is not None:
        if str(receipt) == "":
            raise ValueError("Explicit `--receipt` path must not be empty.")
        rc_path = validate_no_symlink_target(
            receipt, home=ch_lex, kind="receipt"
        )
    else:
        rc_path = None
    if timing_sidecar is not None:
        if str(timing_sidecar) == "":
            raise ValueError(
                "Explicit `--timing-sidecar` path must not be empty."
            )
        ts_path = validate_no_symlink_target(
            timing_sidecar, home=ch_lex, kind="timing sidecar"
        )
    else:
        ts_path = None
    rc = load_receipt(rc_path, art)
    ts = load_timing_sidecar(ts_path, art)
    routed = route_receipt_timeout(rc, timing_sidecar=ts)

    if routed is not None:
        elab_ms = routed["timing_ms"].get("lean_elab_ms")
        elab_note = (
            f" (`lean_elab_ms={elab_ms}ms`)"
            if _is_nonneg_num(elab_ms)
            else ""
        )
        summary_lead = (
            "Timed out in `[6/6]` sub-phase"
            if routed["status"] == "timeout_in_replay_or_audit"
            else "Recorded `tool_failed` in `[6/6]` sub-phase"
        )
        out: dict[str, Any] = {
            "schema": SCHEMA_VERSION,
            "source_receipt_status": (
                (rc or {}).get("status") or (ts or {}).get("status")
            ),
            "source_receipt_phase": (rc or {}).get("phase"),
            "localization": {
                **routed,
                "probe_elapsed_ms": 0,
                "probe_budget_ms": 0,
                "stall_detector_trigger": None,
                "sandboxed": False,
                "file": str(proof),
            },
            "rust_attribution": {
                "scope": "unavailable",
                "attribution_via": "replay_or_audit_timeout",
                "items": [],
            },
            "remediation": {
                "summary": (
                    f"{summary_lead} `{routed['timeout_subphase']}` after "
                    f"elaboration succeeded{elab_note}; skipped LSP "
                    "re-elaboration."
                ),
                "suggested_lemmas": [],
                "skill_command": "cargo anneal skill proof-scaling",
            },
        }
        out["text"] = _render_human_summary(out)
        return out

    ts_phases = (ts or {}).get("phases_ms") if isinstance(ts, dict) else {}
    ts_phases = ts_phases if isinstance(ts_phases, dict) else {}
    _has_ndjson, sidecar_has_replay, sidecar_tm = _extract_sidecar_phases(ts)
    prior_replay_tm = (
        sidecar_tm
        if (
            sidecar_has_replay
            and sidecar_tm is not None
            and (
                _receipt_is_timeout(rc)
                or (isinstance(ts, dict) and ts.get("status") == "tool_failed")
            )
        )
        else None
    )
    detail_to_m = _TIMEOUT_DETAIL_SECS_RE.match(
        str((rc or {}).get("detail") or "")
    )
    child_timeout_s = _safe_nonneg_float(
        detail_to_m.group(1) if detail_to_m else None
    )
    elab_ms = _safe_nonneg_float(
        ts_phases.get("elaborate"), cap=MAX_PROBE_BUDGET_S * 1000.0
    )
    lean_elab_s = elab_ms / 1000.0
    probe_budget_s = (
        min(MAX_PROBE_BUDGET_S, budget_v)
        if budget_v > 0
        else min(MAX_PROBE_BUDGET_S, max(60.0, child_timeout_s, 2.0 * lean_elab_s))
    )

    win_s = win_v if win_v > 0 else 0.5 * probe_budget_s
    age_s = age_v if age_v > 0 else max(win_s, 0.75 * probe_budget_s)
    imp_line = _last_import_line(text)

    ctx = discover_workspace(
        proof,
        artifacts_dir=art,
        extra_lean_path=extra_lean_path,
        extra_lean_src_path=extra_lean_src_path,
        explicit_lean=Path(explicit_lean) if explicit_lean else None,
        explicit_lake=Path(explicit_lake) if explicit_lake else None,
        require_lean=True,
        home=ch_lex,
    )
    worker = WorkspaceWorker(
        ctx, sandbox=sandbox, memory_mb=mem_mb, caller_home=ch_res
    )
    picked: int | None = None
    last_ranges: list[tuple[int, int]] | None = None
    first_seen: dict[int, float] = {}
    status = "no_progress_observed"
    trigger: str | None = None
    plain_goal_excerpt: str | None = None
    max_quiet = 0.0
    max_age = 0.0
    t_open = time.monotonic()
    try:
        uri = worker.open_document(proof, text)
        last_change_t = time.monotonic()
        seen_prog = False
        while True:
            alive, prog, dg_list = worker.wait_progress(uri, timeout_s=0.05)
            now = time.monotonic()
            elapsed = now - t_open
            ranges: list[tuple[int, int]] | None = None
            fatal = False
            if prog is not None:
                seen_prog = True
                raw_proc = prog[1]
                fatal = _has_fatal(raw_proc)
                ranges = [
                    (
                        int(p["range"]["start"]["line"]) + 1,
                        int(p["range"]["end"]["line"]) + 1,
                    )
                    for p in raw_proc
                    if isinstance(p, dict)
                    and "range" in p
                    and p.get("kind", 1) != 2
                ]
                if ranges != last_ranges:
                    last_ranges = ranges
                    last_change_t = now
                starts = {r[0] for r in ranges if r[0] > imp_line}
                for st_line in list(first_seen):
                    if st_line not in starts:
                        del first_seen[st_line]
                for st_line in starts:
                    first_seen.setdefault(st_line, now)

            w_err = (
                worker.worker_error(uri)
                if hasattr(worker, "worker_error")
                else None
            )
            if not alive or w_err is not None:
                status = "server_died"
                trigger = (
                    "server_exited" if not alive else "worker_error"
                )
                break

            if fatal:
                rem = max(0.0, probe_budget_s - elapsed)
                if hasattr(worker, "wait_diagnostics"):
                    drained = worker.wait_diagnostics(
                        uri, timeout_s=min(0.5, max(0.05, rem))
                    )
                    dg_list = drained or dg_list
                cur_errs = [
                    d
                    for d in (_cdiag(x, lines) for x in (dg_list or []))
                    if d["severity"] == "error"
                ]
                if _has_import_error(cur_errs):
                    status, trigger = (
                        "stalled_in_imports",
                        "import_error_fast_fail",
                    )
                else:
                    status, trigger = "server_died", "fatal_progress"
                break

            cur_errs = [
                d
                for d in (_cdiag(x, lines) for x in (dg_list or []))
                if d["severity"] == "error"
            ]
            past_imp = bool(ranges) and min(r[0] for r in ranges) > imp_line
            if (
                not past_imp
                and not (seen_prog and ranges == [])
                and _has_import_error(cur_errs)
            ):
                status, trigger = "stalled_in_imports", "import_error_fast_fail"
                break
            if seen_prog and ranges == []:
                rem = max(0.0, probe_budget_s - elapsed)
                if hasattr(worker, "wait_diagnostics"):
                    drained = worker.wait_diagnostics(
                        uri, timeout_s=min(2.0, max(0.25, rem))
                    )
                    dg_list = drained
                elif dg_list is None:
                    d_end = time.monotonic() + min(0.25, rem)
                    while time.monotonic() < d_end:
                        alive2, _p2, dg2 = worker.wait_progress(
                            uri, timeout_s=0.05
                        )
                        if dg2 is not None:
                            dg_list = dg2
                            break
                        if not alive2:
                            break
                w_err2 = (
                    worker.worker_error(uri)
                    if hasattr(worker, "worker_error")
                    else None
                )
                lsp_alive = (
                    worker.lsp.is_alive()
                    if hasattr(worker, "lsp") and hasattr(worker.lsp, "is_alive")
                    else alive
                )
                if not lsp_alive or w_err2 is not None:
                    status = "server_died"
                    trigger = (
                        "server_exited" if not lsp_alive else "worker_error"
                    )
                    break
                cur_errs = [
                    d
                    for d in (_cdiag(x, lines) for x in (dg_list or []))
                    if d["severity"] == "error"
                ]
                if _has_import_error(cur_errs):
                    status, trigger = (
                        "stalled_in_imports",
                        "import_error_fast_fail",
                    )
                else:
                    status = (
                        "completed_with_errors"
                        if cur_errs
                        else "completed_within_budget"
                    )
                break

            quiet = now - last_change_t
            if past_imp:
                max_quiet = max(max_quiet, quiet)
            for t0 in first_seen.values():
                max_age = max(max_age, now - t0)
            aged = sorted(
                s for s, t0 in first_seen.items() if now - t0 >= age_s
            )
            if past_imp and aged:
                status, trigger, picked = (
                    "stalled_localized",
                    "per_range_age",
                    aged[0],
                )
                break
            if past_imp and quiet >= win_s:
                status, trigger = "stalled_localized", "global_quiescence"
                picked = min(r[0] for r in ranges if r[0] > imp_line)  # type: ignore[union-attr]
                break
            if elapsed >= probe_budget_s:
                trigger = "budget_expired"
                if ranges and not past_imp:
                    status = "stalled_in_imports"
                elif ranges:
                    status = "budget_expired"
                    picked = min(r[0] for r in ranges if r[0] > imp_line)
                else:
                    status = "no_progress_observed"
                break

        probe_ms = round((time.monotonic() - t_open) * 1000)
        raw_diags = list(worker.diags(uri))
        all_diags = [_cdiag(d, lines) for d in raw_diags]
        early_diags = (
            [d for d in all_diags if d["severity"] == "error"]
            + [d for d in all_diags if d["severity"] != "error"]
        )[:10]

        loc: dict[str, Any] = {
            "status": status,
            "timeout_subphase": None,
            "probe_elapsed_ms": probe_ms,
            "probe_budget_ms": round(probe_budget_s * 1000),
            "stall_detector_trigger": trigger,
            "sandboxed": worker.sandboxed,
            "file": str(proof),
            "max_quiescence_s": round(max_quiet, 3),
            "max_range_age_s": round(max_age, 3),
        }
        if prior_replay_tm is not None:
            loc["prior_timeout_subphase"] = "lean_replay"
            loc["timing_ms"] = prior_replay_tm
        resolved_line = 1
        lean_decl: str | None = None
        err_attr_line: int | None = None
        attr_excerpt: str | None = None
        if picked is not None:
            rng = next(
                (r for r in (last_ranges or []) if r[0] == picked),
                (picked, picked),
            )
            resolved_line = _resolve_decl_line_with_lookahead(
                clean_lines, picked
            )
            enc = _enclosing_decl(text, resolved_line, masked_lines=clean_lines)
            lean_decl = (enc or {}).get("name")
            loc.update(
                {
                    "lean_decl": lean_decl,
                    "range": {"start_line": rng[0], "end_line": rng[1]},
                    "resolved_decl_line": resolved_line,
                }
            )
            with contextlib.suppress(Exception):
                pg = worker.lsp.request(
                    "$/lean/plainGoal",
                    {
                        "textDocument": {"uri": uri},
                        "position": {
                            "line": max(0, resolved_line - 1),
                            "character": 0,
                        },
                    },
                    0.3,
                )
                if isinstance(pg, dict) and pg.get("rendered"):
                    full_goal = _clip_goal_excerpt(str(pg["rendered"]), 65536)
                    attr_excerpt = full_goal
                    plain_goal_excerpt = _clip_goal_excerpt(full_goal)
        elif status == "completed_with_errors":
            raw_err, cd_err = next(
                (
                    (raw_d, cd_d)
                    for raw_d, cd_d in zip(raw_diags, all_diags)
                    if cd_d.get("severity") == "error"
                ),
                (None, None),
            )
            if cd_err is not None:
                raw_err_line = int(cd_err["line"])
                err_attr_line = raw_err_line
                if 1 <= raw_err_line <= len(clean_lines):
                    err_ln_txt = clean_lines[raw_err_line - 1]
                    if err_ln_txt.strip().startswith("@[") or (
                        _SETOPT_OPEN_IN_RE.match(err_ln_txt)
                    ):
                        err_attr_line = _resolve_decl_line_with_lookahead(
                            clean_lines, raw_err_line
                        )
                enc = _enclosing_decl(
                    text, err_attr_line, masked_lines=clean_lines
                )
                if enc is not None:
                    loc["lean_decl"] = enc["name"]
                    loc["resolved_decl_line"] = enc["line"]
                raw_msg = cd_err["message"]
                err_msg = _clip_goal_excerpt(raw_msg, 65536)
                # Lean often anchors `"unsolved goals"` at `by`, where
                # `$/lean/plainGoal` returns the pre-tactic opening goal rather
                # than the remaining subgoal embedded in `cd_err["message"]`.
                prefer_msg_goal = "unsolved goals" in raw_msg.lower() and any(
                    tok in err_msg
                    for tok in (
                        "FrameState",
                        "blockIdx",
                        "evalStep",
                        "evalCall",
                        "⊢",
                        "|-",
                    )
                )
                if prefer_msg_goal:
                    attr_excerpt = err_msg
                    plain_goal_excerpt = _clip_goal_excerpt(err_msg)
                else:
                    raw_pos = (
                        (raw_err.get("range") or {}).get("start") or {}
                        if raw_err is not None
                        else {}
                    )
                    pg_ln0 = int(
                        raw_pos.get("line", max(0, raw_err_line - 1))
                    )
                    pg_ch0 = int(raw_pos.get("character", 0))
                    with contextlib.suppress(Exception):
                        pg = worker.lsp.request(
                            "$/lean/plainGoal",
                            {
                                "textDocument": {"uri": uri},
                                "position": {
                                    "line": pg_ln0,
                                    "character": pg_ch0,
                                },
                            },
                            1.5,
                        )
                        if isinstance(pg, dict) and pg.get("rendered"):
                            full_goal = _clip_goal_excerpt(
                                str(pg["rendered"]), 65536
                            )
                            attr_excerpt = full_goal
                            plain_goal_excerpt = _clip_goal_excerpt(full_goal)
                    if plain_goal_excerpt is None and any(
                        tok in err_msg
                        for tok in (
                            "FrameState",
                            "blockIdx",
                            "evalStep",
                            "evalCall",
                        )
                    ):
                        attr_excerpt = err_msg
                        plain_goal_excerpt = _clip_goal_excerpt(err_msg)
        loc["plain_goal_excerpt"] = plain_goal_excerpt
        loc["early_diagnostics"] = early_diags
    finally:
        worker.close()

    attr_line = (
        resolved_line
        if picked is not None
        else (err_attr_line if err_attr_line is not None else None)
    )
    from .attribution import attribute_proof_location

    if attr_line is None:
        rust_attr: dict[str, Any] = {
            "scope": "unavailable",
            "attribution_via": "no_stall_range",
            "items": [],
        }
    else:
        try:
            rust_attr = attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof,
                proof_text=text,
                target_line=attr_line,
                excerpt=attr_excerpt,
            )
        except Exception as exc:  # pragma: no cover - defensive error fence
            rust_attr = {
                "scope": "unavailable",
                "attribution_via": "attribution_error",
                "span_map_status": "error",
                "span_map_note": f"{type(exc).__name__}: {exc}",
                "items": [],
            }
    summary = _build_remediation_summary(loc, rust_attr)
    out = {
        "schema": SCHEMA_VERSION,
        "source_receipt_status": (
            (rc or {}).get("status")
            or ((ts or {}).get("status") if isinstance(ts, dict) else None)
        ),
        "source_receipt_phase": (rc or {}).get("phase"),
        "localization": loc,
        "rust_attribution": rust_attr,
        "remediation": {
            "summary": summary,
            "suggested_lemmas": [
                "Anneal.MirWp.Execution",
                "Anneal.MirWp.Scalars",
            ],
            "skill_command": "cargo anneal skill proof-scaling",
        },
    }
    out["text"] = _render_human_summary(out)
    return out


def _build_remediation_summary(
    loc: dict[str, Any], rust_attr: dict[str, Any]
) -> str:
    st = loc.get("status")
    if (
        st == "completed_within_budget"
        and loc.get("prior_timeout_subphase") == "lean_replay"
    ):
        tm = loc.get("timing_ms") or {}
        notes = []
        if _is_nonneg_num(tm.get("lean_elab_ms")):
            notes.append(f"`lean_elab_ms={tm['lean_elab_ms']}ms`")
        if _is_pos_num(tm.get("lean_replay_ms")):
            notes.append(f"`lean_replay_ms={tm['lean_replay_ms']}ms`")
        note_s = f" ({', '.join(notes)})" if notes else ""
        return (
            "LSP re-elaboration with kernel checking finished within budget "
            f"after `[6/6]` `lean_replay` failure{note_s}."
        )
    if st == "stalled_localized":
        decl = _sanitize_display(loc.get("lean_decl") or "<unknown>")
        ln = loc.get("resolved_decl_line")
        scope = _sanitize_display(rust_attr.get("scope"))
        items = rust_attr.get("items") or []
        head = (
            _sanitize_display(items[0].get("canonical_item_path"))
            if items and items[0].get("canonical_item_path") is not None
            else None
        )
        extra = f" -> Rust scope `{scope}`" + (f" (`{head}`)" if head else "")
        return f"Elaboration stalled in `{decl}` (L{ln}){extra}."
    if st == "completed_with_errors":
        errs = [
            d
            for d in loc.get("early_diagnostics") or []
            if d.get("severity") == "error"
        ]
        msg = (
            errs[0]["message"]
            if errs
            else "LSP diagnostics contained errors"
        )
        if _MEM_ERR_RE.search(msg):
            return (
                f"Lean server completed with memory error (`{msg[:120]}`); "
                "pass `--memory-mb <MB>`."
            )
        return f"Lean server completed with error(s): {msg[:160]}"
    if st == "stalled_in_imports":
        return (
            "Lean LSP stalled or failed while resolving imports; "
            "verify `--artifacts <dir>` includes `lean-lib/` or pass "
            "`--lean-path <dir>`."
        )
    if st == "server_died":
        trig = loc.get("stall_detector_trigger") or "server_exited"
        return (
            f"Lean LSP file worker exited or crashed (`{trig}`); "
            "check `early_diagnostics` or `--memory-mb <MB>`."
        )
    if st == "budget_expired":
        return (
            "Probe budget expired while elaboration was still advancing; "
            "rerun with `--budget <SECS>`."
        )
    return f"Diagnose finished with status `{st}`."


def _fmt_span_coord(val: Any) -> str:
    if isinstance(val, int) and not isinstance(val, bool) and val >= 0:
        return str(val)
    return "?"


def _render_human_summary(doc: dict[str, Any]) -> str:
    loc = doc["localization"]
    ra = doc["rust_attribution"]
    lines = [
        f"Anneal Diagnose ({_sanitize_display(doc['schema'])}): "
        f"status={_sanitize_display(loc['status'])} "
        f"trigger={_sanitize_display(loc.get('stall_detector_trigger'))} "
        f"({_sanitize_display(loc.get('probe_elapsed_ms', 0))} ms)"
    ]
    if loc.get("lean_decl"):
        rng = loc.get("range")
        range_txt = (
            f", active range {_sanitize_display(rng.get('start_line'))}-"
            f"{_sanitize_display(rng.get('end_line'))}"
            if isinstance(rng, dict)
            and rng.get("start_line") is not None
            and rng.get("end_line") is not None
            else ""
        )
        lines.append(
            f"  Lean Decl  : {_sanitize_display(loc['lean_decl'])} "
            f"(L{_sanitize_display(loc.get('resolved_decl_line'))}"
            f"{range_txt})"
        )
    if ra.get("items"):
        lines.append(
            f"  Rust Scope : {_sanitize_display(ra['scope'])} "
            f"via {_sanitize_display(ra['attribution_via'])} "
            f"(span_map={_sanitize_display(ra.get('span_map_status'))})"
        )
        for it in ra["items"][:5]:
            sp = it.get("rust_span")
            sp_txt = ""
            if isinstance(sp, dict):
                cs = sp.get("callsite")
                if isinstance(cs, dict):
                    sp_txt = (
                        f" at {_sanitize_display(cs.get('file'))}:"
                        f"{_fmt_span_coord(cs.get('lo_line'))}:"
                        f"{_fmt_span_coord(cs.get('lo_col'))} "
                        f"(macro {_sanitize_display(sp.get('file'))}:"
                        f"{_fmt_span_coord(sp.get('lo_line'))})"
                    )
                else:
                    sp_txt = (
                        f" at {_sanitize_display(sp.get('file'))}:"
                        f"{_fmt_span_coord(sp.get('lo_line'))}:"
                        f"{_fmt_span_coord(sp.get('lo_col'))}"
                    )
            item_p = _sanitize_display(it.get("canonical_item_path"))
            lines.append(
                f"    - [{_sanitize_display(it.get('body_index'))}] "
                f"{item_p}{sp_txt}"
            )
    lines.append(
        f"  Summary    : {_sanitize_display(doc['remediation']['summary'])}"
    )
    return "\n".join(lines)
