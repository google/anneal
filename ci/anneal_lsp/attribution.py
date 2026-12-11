# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Rust-to-Lean slice, caller, and source-span attribution engine."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
from typing import Any

from .client import mask_lean_comments
from .diagnose import (
    MAX_TEXT_ARTIFACT_BYTES,
    _read_regular_bytes_strict,
    _read_regular_json,
)
from .workspace import _SCOPE_BOUND_RE, _logical_lines, _scan_decls_text

MAX_CAPTURE_JSON_BYTES = 64 * 1024 * 1024
MAX_ALIAS_DEPTH = 4
MAX_CALLSITE_DEPTH = 32
BOUNDED_SLICE_MAX = 10
BASE_BODIES_EXPR = "Captured.program.bodies"

_WS_RE = re.compile(r"\s*")
_OP_RE = re.compile(r"(?:\.|[ \t]*\|>\s*\.)(drop|take|map)\b[ \t]*")
_INT_TOK_RE = re.compile(r"(\d+)\b")
_FN_IDENT_RE = re.compile(r"[A-Za-z_\u0370-\u03ff][\w'.!?\u0370-\u03ff]*")

_DIRECT_BODY_RES = (
    re.compile(r"(?<![\w.'])Captured\.body_(\d+)\b"),
    re.compile(r"(?<![\w.'])Captured\.program\.bodies\[(\d+)\]"),
    re.compile(r"\bentryProgForBody\s+[\w.]+\s+(\d+)\b"),
)
_SHARD_BODY_RE = re.compile(r"(?<![\w.'])Captured\.Shard_(\d+)\.body_(\d+)\b")
_MIR_DEF_ID_FIELD_RE = re.compile(r"\bdefId\s*:=")
_MIR_DEF_ID_IDENT_RE = re.compile(r"\bdefId(?![\w'!?])")
_MIR_BLOCK_IDX_FIELD_RE = re.compile(r"\bblockIdx\s*:=")
_MIR_STMT_IDX_FIELD_RE = re.compile(r"\bstmtIdx\s*:=")
_MIR_FRAMESTATE_MK_RE = re.compile(r"\bFrameState\.mk(?![\w'!?])")
_MIR_SYSROOT_BODY_RE = re.compile(r"\bsysrootNumBody\b")
_MIR_SYSROOT_FIELD_RE = re.compile(r"\bsysrootOp\?\s*:=")
_MIR_SYSROOT_IDENT_RE = re.compile(r"\bsysrootOp\?(?![\w'!?])")
_NONE_CTOR_RE = re.compile(r"(?:Option\.|\.)?none")
_FIELD_CONT_RE = re.compile(r"\s*(?:,|\}|[A-Za-z_][\w'?]*\s*:=)")
_WITH_KW_RE = re.compile(r"(?<![\w'.!?])\bwith\b(?![\w'!?])")
_ARG_DELIMS = frozenset(",)]}")
_MIR_TERM_FN_RE = re.compile(
    r"\b(?:evalTerminator|evalCallTerminator|evalCall|evalCallVia|evalReturnToCaller)(?:V2)?\b"
)
_SPEC_REF_RE = re.compile(r"(?<![\w.'])Spec\.([A-Za-z_][\w']*)")


def _safe_body_int(tok: str) -> int | None:
    if len(tok) > 18 or not (tok.isascii() and tok.isdigit()):
        return None
    return int(tok)

def _compose_slice(
    sl: tuple[int, int], op: str, k: int = 0
) -> tuple[int, int]:
    offset, length = sl
    if op == "drop":
        return (offset + k, max(0, length - k))
    if op == "take":
        return (offset, min(length, k))
    return (offset, length)


def _balanced_paren(text: str, start: int) -> int | None:
    depth = 0
    for idx in range(start, len(text)):
        ch = text[idx]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return idx + 1
    return None


class _SliceParser:
    """Parse `Captured.program.bodies` / aligned `Spec.*` slice expressions."""

    def __init__(self, text: str, bases: dict[str, tuple[int, int]]) -> None:
        self.t = text
        self.bases = sorted(bases.items(), key=lambda kv: -len(kv[0]))

    def _base_at(self, idx: int) -> tuple[int, tuple[int, int], str] | None:
        t = self.t
        if idx > 0 and (t[idx - 1].isalnum() or t[idx - 1] in "_'."):
            return None
        for name, sl in self.bases:
            if t.startswith(name, idx):
                end = idx + len(name)
                if end < len(t) and (t[end].isalnum() or t[end] in "_'["):
                    continue
                return end, sl, name
        return None

    def _ops(
        self, idx: int, sl: tuple[int, int]
    ) -> tuple[int, tuple[int, int], int]:
        t = self.t
        nops = 0
        while True:
            if t.startswith("..", idx):
                return idx, sl, nops
            m = _OP_RE.match(t, idx)
            if m is None:
                return idx, sl, nops
            op, arg_pos = m.group(1), m.end()
            if op in ("drop", "take"):
                mi = _INT_TOK_RE.match(t, arg_pos)
                if mi is None:
                    return idx, sl, nops
                k_val = _safe_body_int(mi.group(1))
                if k_val is None:
                    return idx, sl, nops
                sl = _compose_slice(sl, op, k_val)
                idx = mi.end()
            else:
                if arg_pos < len(t) and t[arg_pos] == "(":
                    close = _balanced_paren(t, arg_pos)
                    if close is None:
                        return idx, sl, nops
                    idx = close
                else:
                    mf = _FN_IDENT_RE.match(t, arg_pos)
                    if mf is None:
                        return idx, sl, nops
                    idx = mf.end()
                sl = _compose_slice(sl, "map")
            nops += 1

    def parse(
        self, idx: int, depth: int = 0
    ) -> tuple[int, tuple[int, int], int, str] | None:
        t = self.t
        if depth > 16 or idx >= len(t):
            return None
        if t[idx] == "(":
            k = _WS_RE.match(t, idx + 1).end()
            inner = self.parse(k, depth + 1)
            if inner is None:
                return None
            end, sl, nops, bname = inner
            end = _WS_RE.match(t, end).end()
            if end >= len(t) or t[end] != ")":
                return None
            end2, sl2, n2 = self._ops(end + 1, sl)
            return end2, sl2, nops + n2, bname
        base = self._base_at(idx)
        if base is None:
            return None
        end, sl, bname = base
        end2, sl2, nops = self._ops(end, sl)
        return end2, sl2, nops, bname

    def all_maximal(self) -> list[dict[str, Any]]:
        hits: list[tuple[int, int, tuple[int, int], int, str]] = []
        for idx, ch in enumerate(self.t):
            if ch == "(" or self._base_at(idx) is not None:
                parsed = self.parse(idx)
                if parsed is not None:
                    hits.append(
                        (idx, parsed[0], parsed[1], parsed[2], parsed[3])
                    )
        hits.sort(key=lambda h: (h[0], -h[1]))
        out: list[dict[str, Any]] = []
        last_end = -1
        for start, end, sl, nops, bname in hits:
            if end <= last_end:
                continue
            out.append(
                {
                    "start": start,
                    "end": end,
                    "slice": (sl[0], sl[0] + sl[1]),
                    "nops": nops,
                    "base": bname,
                    "text": self.t[start:end],
                }
            )
            last_end = end
        return out


def _decl_ranges(proof_text: str, masked_lines: list[str]) -> list[dict[str, Any]]:
    decls = _scan_decls_text(proof_text)
    n = len(masked_lines)
    out: list[dict[str, Any]] = []
    for idx, d in enumerate(decls):
        start = max(1, min(int(d["line"]), n)) if n else 1
        raw_stop = decls[idx + 1]["line"] - 1 if idx + 1 < len(decls) else n
        stop = min(raw_stop, n)
        end = start
        for ln in range(start + 1, stop + 1):
            if _SCOPE_BOUND_RE.match(masked_lines[ln - 1]):
                break
            if masked_lines[ln - 1].strip():
                end = ln
        out.append({**d, "start": start, "end": min(end, n) if n else 1})
    return out


def _aligned_spec_bases(
    spec_text: str | None, identities: list[str]
) -> dict[str, tuple[int, int]]:
    if not spec_text or not identities:
        return {}
    masked = mask_lean_comments(spec_text)
    bases: dict[str, tuple[int, int]] = {}
    for m in re.finditer(r"def\s+(\w+)\s*:\s*List\s+\w+\s*:=\s*\[", masked):
        depth, pos = 1, m.end()
        while pos < len(masked) and depth:
            depth += {"[": 1, "]": -1}.get(masked[pos], 0)
            pos += 1
        seg = spec_text[m.end() : pos - 1]
        items = [x for x in re.split(r",\s*\n", seg) if x.strip()]
        ids = []
        for it in items:
            strs = re.findall(r'"((?:[^"\\]|\\.)*)"', it)
            ids.append(strs[0] if len(strs) == 1 else None)
        if ids == identities:
            bases[f"Spec.{m.group(1)}"] = (0, len(identities))
    return bases


def _build_alias_table(
    decls: list[dict[str, Any]],
    masked_lines: list[str],
    bases0: dict[str, tuple[int, int]],
) -> dict[str, tuple[int, int]]:
    table = dict(bases0)
    rhs: dict[str, str] = {}
    for d in decls:
        if d["kind"] not in ("def", "abbrev"):
            continue
        text = "\n".join(masked_lines[d["start"] - 1 : d["end"]])
        m = re.search(r":=", text)
        if m:
            rhs[d["name"]] = text[m.end() :].strip()
    for _ in range(MAX_ALIAS_DEPTH):
        changed = False
        snap = dict(table)
        for name, expr in rhs.items():
            if name in table:
                continue
            parsed = _SliceParser(expr, snap).parse(0)
            if parsed is not None and parsed[0] == len(expr):
                table[name] = parsed[1]
                changed = True
        if not changed:
            break
    return table


def _scan_lean_arg(text: str, pos: int) -> tuple[str, int, bool]:
    """Scan one Lean term/arg (tracking nested `()`, `[]`, `{}`)."""
    n = len(text)
    while pos < n and text[pos].isspace():
        pos += 1
    if pos >= n or text[pos] in _ARG_DELIMS:
        return ("", pos, False)
    start = pos
    pairs = {"(": ")", "[": "]", "{": "}"}
    stack: list[str] = []
    while pos < n:
        ch = text[pos]
        if not stack and (ch.isspace() or ch in _ARG_DELIMS):
            break
        if ch in pairs:
            stack.append(pairs[ch])
        elif ch in ")]}":
            if not stack or ch != stack[-1]:
                return (text[start:pos], pos, False)
            stack.pop()
        pos += 1
    return (text[start:pos], pos, not stack)


def _unwrap_parens(tok: str) -> str:
    s = tok.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        paired = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    paired = False
                    break
        if not paired or depth != 0:
            break
        s = s[1:-1].strip()
    return s


def _is_explicit_none_arg(tok: str, is_complete: bool) -> bool:
    if not is_complete or not tok:
        return False
    return bool(_NONE_CTOR_RE.fullmatch(_unwrap_parens(tok)))


def _parse_nonneg_int(tok: str, is_complete: bool) -> int | None:
    if not is_complete or not tok:
        return None
    s = _unwrap_parens(tok)
    if not s or not (s.isascii() and s.isdigit()):
        return None
    try:
        return int(s)
    except ValueError:
        return None


def _enclosing_brace_bounds(text: str, pos: int) -> tuple[int, int] | None:
    depth = 0
    open_idx: int | None = None
    for i in range(pos - 1, -1, -1):
        ch = text[i]
        if ch == "}":
            depth += 1
        elif ch == "{":
            if depth == 0:
                open_idx = i
                break
            depth -= 1
    if open_idx is None:
        return None
    depth = 0
    for j in range(open_idx, len(text)):
        ch = text[j]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return (open_idx, j + 1)
    return (open_idx, -1)


def _extract_record_around(text: str, pos: int) -> tuple[str, bool]:
    """Return the enclosing `{ ... }` record slice around `pos` and closed flag."""
    anchor = pos
    while True:
        bounds = _enclosing_brace_bounds(text, anchor)
        if bounds is None:
            return (text[anchor:], False)
        open_idx, close_idx = bounds
        if close_idx == -1:
            return (text[open_idx:], False)
        tail = text[close_idx:].lstrip()
        if _WITH_KW_RE.match(tail):
            # `{ <record> with ... }`: step up to the outer update record.
            anchor = open_idx
            continue
        return (text[open_idx:close_idx], True)


def _mask_top_level_record(rec: str) -> str:
    """Mask nested brackets inside an enclosing `{ ... }` Lean record."""
    if not rec.startswith("{"):
        return rec
    out = list(rec)
    depth = 0
    for i in range(1, len(rec)):
        ch = rec[i]
        if ch in "([{":
            depth += 1
            out[i] = " "
        elif ch in ")]}":
            if depth > 0:
                depth -= 1
                out[i] = " "
        elif depth > 0:
            out[i] = " "
    return "".join(out)


def _is_structure_update(masked_rec: str) -> bool:
    """Return True if `masked_rec` uses `{ base with ... }` update syntax."""
    return masked_rec.startswith("{") and bool(_WITH_KW_RE.search(masked_rec))


def _extract_record_nat_field(
    rec: str, masked_rec: str, field_rx: re.Pattern[str]
) -> tuple[bool, int | None]:
    m = field_rx.search(masked_rec)
    if m is None:
        return (False, None)
    tok, next_pos, complete = _scan_lean_arg(rec, m.end())
    if not complete or not _FIELD_CONT_RE.match(rec, next_pos):
        return (True, None)
    return (True, _parse_nonneg_int(tok, complete))


def _record_has_explicit_none(
    rec: str, masked_rec: str, is_closed: bool, is_update: bool
) -> bool:
    if not rec.startswith("{"):
        return False
    fm = _MIR_SYSROOT_FIELD_RE.search(masked_rec)
    if fm is None:
        if _MIR_SYSROOT_IDENT_RE.search(masked_rec):
            # Fail closed on Lean 4 field punning (`{ ..., sysrootOp? }`).
            return False
        # Structure literals default `sysrootOp?` to `none` only when the full
        # `{ ... }` fits and no `{ base with ... }` inheritance is present.
        return is_closed and not is_update
    tok, next_pos, complete = _scan_lean_arg(rec, fm.end())
    return _is_explicit_none_arg(tok, complete) and bool(
        _FIELD_CONT_RE.match(rec, next_pos)
    )


def _valid_positional_tail(rest: str) -> bool:
    if not rest:
        return False
    if rest[0] in _ARG_DELIMS:
        return True
    if not rest[0].isspace():
        return False
    stripped = rest.lstrip()
    if not stripped or stripped.startswith("."):
        return False
    if stripped.startswith("|") and not stripped.startswith("|-"):
        return False
    return True


def _positional_has_explicit_none(excerpt: str, after_stmt_idx: int) -> bool:
    tok4, after_locals, locals_ok = _scan_lean_arg(excerpt, after_stmt_idx)
    if not locals_ok or tok4[:1] in "+-*/|":
        return False
    tok5, after_sys, complete5 = _scan_lean_arg(excerpt, after_locals)
    if not _is_explicit_none_arg(tok5, complete5):
        return False
    return _valid_positional_tail(excerpt[after_sys:])


def _extract_mir_site(excerpt: str | None) -> dict[str, Any] | None:
    if not excerpt:
        return None
    has_term_token = bool(_MIR_TERM_FN_RE.search(excerpt))
    has_sysroot_body = bool(_MIR_SYSROOT_BODY_RE.search(excerpt))
    m_rec = _MIR_BLOCK_IDX_FIELD_RE.search(excerpt)
    m_mk = _MIR_FRAMESTATE_MK_RE.search(excerpt)
    if m_rec is not None and (m_mk is None or m_rec.start() <= m_mk.start()):
        rec, is_closed = _extract_record_around(excerpt, m_rec.start())
        masked_rec = _mask_top_level_record(rec)
        is_update = _is_structure_update(masked_rec)
        _, blk_idx = _extract_record_nat_field(
            rec, masked_rec, _MIR_BLOCK_IDX_FIELD_RE
        )
        if blk_idx is None:
            return None
        has_def, def_id = _extract_record_nat_field(
            rec, masked_rec, _MIR_DEF_ID_FIELD_RE
        )
        has_def_or_pun = has_def or bool(
            _MIR_DEF_ID_IDENT_RE.search(masked_rec)
        )
        _, stmt_idx = _extract_record_nat_field(
            rec, masked_rec, _MIR_STMT_IDX_FIELD_RE
        )
        stmt_unknown = stmt_idx is None
        return {
            "def_id": def_id,
            "is_def_id_unknown": def_id is None
            and (
                has_def_or_pun
                or is_update
                or not is_closed
                or not rec.startswith("{")
            ),
            "block_idx": blk_idx,
            "stmt_idx": None if stmt_unknown else stmt_idx,
            "has_term_token": has_term_token,
            "is_stmt_idx_unknown": stmt_unknown,
            "is_sysroot_op": has_sysroot_body
            or not _record_has_explicit_none(
                rec, masked_rec, is_closed, is_update
            ),
        }
    if m_mk is not None:
        a1, p1, c1 = _scan_lean_arg(excerpt, m_mk.end())
        a2, p2, c2 = _scan_lean_arg(excerpt, p1)
        a3, p3, c3 = _scan_lean_arg(excerpt, p2)
        def_id = _parse_nonneg_int(a1, c1)
        blk_idx = _parse_nonneg_int(a2, c2)
        stmt_idx = _parse_nonneg_int(a3, c3)
        if blk_idx is None:
            return None
        stmt_unknown = stmt_idx is None
        return {
            "def_id": def_id,
            "is_def_id_unknown": def_id is None,
            "block_idx": blk_idx,
            "stmt_idx": None if stmt_unknown else stmt_idx,
            "has_term_token": has_term_token,
            "is_stmt_idx_unknown": stmt_unknown,
            "is_sysroot_op": has_sysroot_body
            or not _positional_has_explicit_none(excerpt, p3),
        }
    return None


def _scope_of_cardinality(count: int) -> str:
    if count == 1:
        return "exact_rust_fn"
    if 2 <= count <= BOUNDED_SLICE_MAX:
        return "bounded_shard_slice"
    return "coarse_slice"


def _normalize_span_sidecar(raw_doc: dict[str, Any]) -> dict[str, Any] | None:
    """Accept both `bodies` dict and list-indexed sidecar variants."""
    bodies = raw_doc.get("bodies")
    if isinstance(bodies, dict):
        return raw_doc
    if isinstance(bodies, list):
        mapped: dict[str, Any] = {}
        for item in bodies:
            if not isinstance(item, dict):
                return None
            key = item.get("canonical_item_path") or item.get("identity")
            if not isinstance(key, str) or not key or key in mapped:
                return None
            mapped[key] = item
        return {**raw_doc, "bodies": mapped}
    return None


def read_capture_spans_sidecar(
    sidecar_path: Path, capture_sha256: str, artifacts_root: Path
) -> tuple[dict[str, str], dict[str, Any] | None]:
    """Read optional forward-looking `capture_spans_v1.json` safely."""
    raw, err = _read_regular_bytes_strict(
        sidecar_path, root=artifacts_root, max_bytes=MAX_TEXT_ARTIFACT_BYTES
    )
    if raw is None:
        status = "missing" if err == "missing" else "invalid_sidecar"
        return {
            "span_map_status": status,
            "span_map_note": err or "unavailable",
        }, None
    try:
        doc = json.loads(raw)
    except (ValueError, RecursionError, UnicodeDecodeError, TypeError) as exc:
        return {
            "span_map_status": "invalid_sidecar",
            "span_map_note": f"JSON parse error ({type(exc).__name__})",
        }, None
    if not isinstance(doc, dict):
        return {
            "span_map_status": "invalid_sidecar",
            "span_map_note": f"non-object JSON ({type(doc).__name__})",
        }, None
    norm = _normalize_span_sidecar(doc)
    if not isinstance(doc.get("capture_sha256"), str) or norm is None:
        return {
            "span_map_status": "invalid_sidecar",
            "span_map_note": "missing or mistyped capture_sha256/bodies keys",
        }, None
    if doc["capture_sha256"] != capture_sha256:
        return {
            "span_map_status": "stale_digest",
            "span_map_note": "capture_sha256 mismatch with capture.json",
        }, None
    return {"span_map_status": "loaded", "span_map_note": "loaded"}, norm


def _valid_span_pos(val: Any) -> int | None:
    return (
        val
        if isinstance(val, int) and not isinstance(val, bool) and val >= 0
        else None
    )


def _format_span(sp: Any) -> dict[str, Any] | None:
    chain: list[dict[str, Any]] = []
    cur = sp
    for _ in range(MAX_CALLSITE_DEPTH):
        if not isinstance(cur, dict) or not isinstance(cur.get("file"), str):
            break
        chain.append(
            {
                "origin": cur.get("origin"),
                "file": cur.get("file"),
                "lo_line": _valid_span_pos(cur.get("lo_line")),
                "lo_col": _valid_span_pos(cur.get("lo_col")),
                "callsite": None,
            }
        )
        cur = cur.get("callsite")
    if not chain:
        return None
    for idx in range(len(chain) - 2, -1, -1):
        chain[idx]["callsite"] = chain[idx + 1]
    return chain[0]


def _block_stmt_counts(body_obj: Any) -> dict[int, int]:
    if not isinstance(body_obj, dict):
        return {}
    raw_blocks = body_obj.get("blocks")
    if not isinstance(raw_blocks, list):
        raw_blocks = body_obj.get("basic_blocks")
    if not isinstance(raw_blocks, list):
        return {}
    counts: dict[int, int] = {}
    for idx, blk in enumerate(raw_blocks):
        if isinstance(blk, dict) and isinstance(blk.get("statements"), list):
            counts[idx] = len(blk["statements"])
    return counts


def _stmt_count_for_block(
    blk: dict[str, Any],
    bidx: int,
    block_stmt_counts: dict[int, int] | None,
) -> int | None:
    if block_stmt_counts is not None and bidx in block_stmt_counts:
        return block_stmt_counts[bidx]
    sc_cnt = blk.get("stmt_count")
    if isinstance(sc_cnt, int) and not isinstance(sc_cnt, bool) and sc_cnt >= 0:
        return sc_cnt
    return None


def _walk_back_local_stmt(
    stmts: dict[str, Any], sidx: int, fn_span: Any
) -> tuple[Any, str, bool]:
    """Find highest canonical local statement strictly below `sidx`."""
    sp: Any = None
    res = "fallback_to_fn_span"
    best_prev = -1
    has_later_key = False
    sidx_digits = len(str(sidx))
    for key, cand in stmts.items():
        if not isinstance(key, str) or not (key.isascii() and key.isdigit()):
            continue
        if key != "0" and key.startswith("0"):
            continue
        if len(key) > 4000:
            if len(key) > sidx_digits:
                has_later_key = True
            continue
        try:
            k_int = int(key)
        except ValueError:
            continue
        if k_int > sidx:
            has_later_key = True
        if (
            best_prev < k_int < sidx
            and isinstance(cand, dict)
            and cand.get("origin") == "local"
        ):
            best_prev = k_int
            sp = cand
            res = f"dummy_walk_back_to_stmt_{k_int}"
    if sp is None:
        sp = fn_span
    return sp, res, has_later_key


def _resolve_body_span(
    sidecar_doc: dict[str, Any],
    canonical_item_path: str,
    mir_site: dict[str, Any] | None,
    block_stmt_counts: dict[int, int] | None = None,
) -> tuple[dict[str, Any] | None, str]:
    bodies = sidecar_doc.get("bodies")
    if not isinstance(bodies, dict):
        return None, "malformed_bodies"
    ent = bodies.get(canonical_item_path)
    if not isinstance(ent, dict):
        return (
            None,
            "body_not_in_span_map" if ent is None else "malformed_body_entry",
        )
    fn_span = ent.get("fn_span")
    if not mir_site:
        return _format_span(fn_span), "fn_span"
    bidx = int(mir_site["block_idx"])
    blocks = ent.get("blocks")
    blk = blocks.get(str(bidx)) if isinstance(blocks, dict) else None
    if not isinstance(blk, dict):
        return _format_span(fn_span), "fn_span(block_absent)"
    stmts = blk.get("stmts") if isinstance(blk.get("stmts"), dict) else {}
    stmt_count = _stmt_count_for_block(blk, bidx, block_stmt_counts)
    has_term_token = bool(mir_site.get("has_term_token"))
    raw_sidx = mir_site.get("stmt_idx")
    if mir_site.get("is_stmt_idx_unknown"):
        if not has_term_token:
            return _format_span(fn_span), "fn_span(unknown_stmt_idx)"
        sp = blk.get("terminator")
        res = "terminator"
    else:
        at_term = raw_sidx is None
        if not at_term and stmt_count is not None:
            sidx = int(raw_sidx)
            if sidx == stmt_count:
                at_term = True
            elif sidx > stmt_count:
                return _format_span(fn_span), "fn_span(stmt_out_of_bounds)"
        elif not at_term and has_term_token:
            # No statement count is available; honor terminator token fallback.
            at_term = True
        if at_term:
            sp = blk.get("terminator")
            res = "terminator"
        else:
            sidx = int(raw_sidx)
            sp = stmts.get(str(sidx))
            res = "stmt"
            is_dummy = isinstance(sp, dict) and sp.get("origin") == "dummy"
            if not isinstance(sp, dict) or is_dummy:
                sp, res, has_later = _walk_back_local_stmt(
                    stmts, sidx, fn_span
                )
                if stmt_count is None and not is_dummy and not has_later:
                    return (
                        _format_span(fn_span),
                        "fn_span(unknown_stmt_count)",
                    )
    if not isinstance(sp, dict):
        sp, res = fn_span, f"{res}->fn_span(malformed)"
    return _format_span(sp), res


def attribute_proof_location(
    *,
    artifacts_dir: Path | None,
    proof_path: Path,
    proof_text: str,
    target_line: int,
    excerpt: str | None = None,
) -> dict[str, Any]:
    """Map a stalled Lean line via slice aliases, callers, and spans to Rust."""
    if artifacts_dir is None:
        return {
            "scope": "unavailable",
            "attribution_via": "no_artifacts",
            "items": [],
        }

    cap_path = artifacts_dir / "capture" / "capture.json"
    cap_bytes, cap_err = _read_regular_bytes_strict(
        cap_path, root=artifacts_dir, max_bytes=MAX_CAPTURE_JSON_BYTES
    )
    if cap_bytes is None:
        return {
            "scope": "unavailable",
            "attribution_via": "missing_capture",
            "span_map_status": "missing",
            "span_map_note": cap_err,
            "items": [],
        }
    try:
        cap_json = json.loads(cap_bytes)
    except (ValueError, RecursionError, UnicodeDecodeError, TypeError) as exc:
        return {
            "scope": "unavailable",
            "attribution_via": "invalid_capture",
            "span_map_note": str(exc),
            "items": [],
        }
    if (
        not isinstance(cap_json, dict)
        or not isinstance(cap_json.get("program"), dict)
        or (
            cap_json["program"].get("bodies") is not None
            and not isinstance(cap_json["program"].get("bodies"), list)
        )
    ):
        return {
            "scope": "unavailable",
            "attribution_via": "invalid_capture",
            "items": [],
        }

    capture_sha = hashlib.sha256(cap_bytes).hexdigest()
    bodies = cap_json["program"].get("bodies") or []
    identities = [
        b.get("identity", "") if isinstance(b, dict) else "" for b in bodies
    ]
    selected_raw = cap_json.get("selected") or []
    selected_by_idx = (
        {
            s["body_index"]: s
            for s in selected_raw
            if isinstance(s, dict)
            and isinstance(s.get("body_index"), int)
            and not isinstance(s.get("body_index"), bool)
        }
        if isinstance(selected_raw, list)
        else {}
    )

    shard_map: dict[tuple[int, int], int] = {}
    shards_doc, _ = _read_regular_json(
        artifacts_dir / "capture" / "capture_shards.json",
        root=artifacts_dir,
        max_bytes=MAX_CAPTURE_JSON_BYTES,
    )
    raw_shards = shards_doc.get("shards") if isinstance(shards_doc, dict) else None
    if isinstance(raw_shards, list):
        for sh in raw_shards:
            if not isinstance(sh, dict):
                continue
            s_idx = sh.get("shard_idx")
            rng = sh.get("global_def_id_range")
            sh_ids = sh.get("identities")
            if (
                isinstance(s_idx, int)
                and not isinstance(s_idx, bool)
                and isinstance(rng, list)
                and rng
                and isinstance(rng[0], int)
                and not isinstance(rng[0], bool)
                and isinstance(sh_ids, list)
            ):
                lo = rng[0]
                for local_idx in range(len(sh_ids)):
                    shard_map[(s_idx, local_idx)] = lo + local_idx

    masked_lines = _logical_lines(mask_lean_comments(proof_text))
    decls = _decl_ranges(proof_text, masked_lines)

    spec_root = artifacts_dir
    spec_path = artifacts_dir / "authored" / "Spec.lean"
    if not spec_path.is_file():
        spec_root = proof_path.parent
        spec_path = proof_path.parent / "Spec.lean"
    spec_raw, _ = _read_regular_bytes_strict(
        spec_path, root=spec_root, max_bytes=MAX_TEXT_ARTIFACT_BYTES
    )
    spec_text = (
        spec_raw.decode("utf-8", errors="replace")
        if spec_raw is not None
        else None
    )
    spec_bases = _aligned_spec_bases(spec_text, identities)
    aliases = _build_alias_table(
        decls,
        masked_lines,
        {BASE_BODIES_EXPR: (0, len(bodies)), **spec_bases},
    )

    # Pre-pass per declaration.
    pre_attr: list[dict[str, Any]] = []
    decl_texts = [
        "\n".join(masked_lines[d["start"] - 1 : d["end"]]) for d in decls
    ]
    for d, text in zip(decls, decl_texts):
        idx_set: set[int] = set()
        for rx in _DIRECT_BODY_RES:
            for raw_i in rx.findall(text):
                parsed_i = _safe_body_int(raw_i)
                if parsed_i is not None:
                    idx_set.add(parsed_i)
        for s_s, k_s in _SHARD_BODY_RE.findall(text):
            si, ki = _safe_body_int(s_s), _safe_body_int(k_s)
            if si is None or ki is None:
                continue
            mapped = shard_map.get((si, ki))
            if mapped is not None:
                idx_set.add(mapped)
        idx_set = {i for i in idx_set if 0 <= i < len(bodies)}
        slices = _SliceParser(text, aliases).all_maximal()
        spec_refs = sorted(set(_SPEC_REF_RE.findall(text)))

        rec: dict[str, Any] = {
            "decl": d["name"],
            "start": d["start"],
            "end": d["end"],
            "spec_refs": spec_refs,
            "bare_base_slice": False,
        }
        slice_indices = {
            i
            for s in slices
            for i in range(max(0, s["slice"][0]), min(len(bodies), s["slice"][1]))
        }
        if idx_set:
            extra = slice_indices - idx_set
            if extra:
                combined = sorted(idx_set | extra)
                wide = len(combined) > BOUNDED_SLICE_MAX
                rec.update(
                    scope=_scope_of_cardinality(len(combined)),
                    items=combined,
                    via=(
                        "direct_and_wide_slice"
                        if wide
                        else "direct_and_bounded_slice"
                    ),
                )
            else:
                rec.update(
                    scope=_scope_of_cardinality(len(idx_set)),
                    items=sorted(idx_set),
                    via=(
                        "direct_body_ref"
                        if len(idx_set) == 1
                        else "direct_body_refs"
                    ),
                )
        elif slices:
            nonempty = [s for s in slices if s["slice"][1] > s["slice"][0]]
            if nonempty and slice_indices:
                ordered = sorted(slice_indices)
                rec.update(
                    scope=_scope_of_cardinality(len(ordered)),
                    items=ordered,
                    via="slice_expr",
                    bare_base_slice=all(
                        s["nops"] == 0 and s["base"] == BASE_BODIES_EXPR
                        for s in nonempty
                    ),
                )
            else:
                rec.update(scope="unit_wide", items=[], via="empty_slice_expr")
        elif spec_refs:
            rec.update(scope="spec_lemma", items=[], via="spec_ref")
        else:
            rec.update(scope="unit_wide", items=[], via="fallback")
        pre_attr.append(rec)

    # Reverse caller map and sequential two-step narrowing/inheritance.
    callers: dict[int, list[int]] = {}
    for idx, r in enumerate(pre_attr):
        nm = r["decl"]
        if nm == "<anonymous>":
            callers[idx] = []
            continue
        pats = [
            re.compile(
                r"(?<![\w'])(?:[A-Za-z_][\w']*\.)*"
                + re.escape(nm)
                + r"(?![\w'!?])"
            )
        ]
        leaf = nm.rsplit(".", 1)[-1] if "." in nm else nm
        if "." in nm:
            pats.append(
                re.compile(r"(?<![\w'.])" + re.escape(leaf) + r"(?![\w'!?])")
            )
        callers[idx] = [
            j
            for j, txt in enumerate(decl_texts)
            if j != idx and leaf in txt and any(p.search(txt) for p in pats)
        ]

    fine_scopes = ("exact_rust_fn", "bounded_shard_slice")
    step_a: list[tuple[str, list[int], str, list[str], list[str]]] = [
        (r["scope"], list(r["items"]), r["via"], list(r["spec_refs"]), [])
        for r in pre_attr
    ]
    for idx, r in enumerate(pre_attr):
        if r["scope"] != "coarse_slice" or r["decl"] == "verify":
            continue
        if not (r["via"] == "slice_expr" and r["bare_base_slice"]):
            continue
        cs = callers[idx]
        fine_callers = [
            j for j in cs if pre_attr[j]["scope"] in fine_scopes
        ]
        union = sorted(
            {x for j in fine_callers for x in pre_attr[j]["items"]}
        )
        if (
            cs
            and len(fine_callers) == len(cs)
            and 1 <= len(union) <= BOUNDED_SLICE_MAX
        ):
            step_a[idx] = (
                _scope_of_cardinality(len(union)),
                union,
                "caller_narrowed",
                r["spec_refs"],
                [],
            )
        else:
            dep_src = fine_callers or callers[idx]
            deps = [pre_attr[j]["decl"] for j in dep_src[:10]]
            if len(dep_src) > 10:
                deps.append(f"+{len(dep_src) - 10} more")
            step_a[idx] = (
                step_a[idx][0],
                step_a[idx][1],
                step_a[idx][2],
                step_a[idx][3],
                deps,
            )

    post: list[tuple[str, list[int], str, list[str], list[str]]] = list(step_a)
    for idx, r in enumerate(pre_attr):
        if r["scope"] != "unit_wide":
            continue
        cs = callers[idx]
        union = sorted({x for j in cs for x in step_a[j][1]})
        if (
            cs
            and all(step_a[j][0] in fine_scopes for j in cs)
            and 1 <= len(union) <= BOUNDED_SLICE_MAX
        ):
            post[idx] = (
                _scope_of_cardinality(len(union)),
                union,
                "caller_inherited",
                r["spec_refs"],
                [],
            )
        elif cs and all(step_a[j][0] == "spec_lemma" for j in cs):
            inherited_specs = sorted(
                {sp for j in cs for sp in step_a[j][3]}
            )
            post[idx] = (
                "spec_lemma",
                [],
                "spec_inherited",
                inherited_specs,
                [],
            )
        elif cs:
            deps = [pre_attr[j]["decl"] for j in cs[:10]]
            if len(cs) > 10:
                deps.append(f"+{len(cs) - 10} more")
            post[idx] = (
                post[idx][0],
                post[idx][1],
                post[idx][2],
                post[idx][3],
                deps,
            )

    match_idx = next(
        (
            i
            for i, r in enumerate(pre_attr)
            if r["start"] <= target_line <= r["end"]
        ),
        None,
    )
    if match_idx is None:
        return {
            "scope": "unit_wide",
            "attribution_via": "outside_decl",
            "span_map_status": "skipped",
            "body_indices": [],
            "items": [],
            "spec_refs": [],
            "dependent_theorems": [],
        }

    scope, body_indices, via, spec_refs, deps = post[match_idx]
    sidecar_meta, sidecar_doc = read_capture_spans_sidecar(
        artifacts_dir / "capture" / "capture_spans_v1.json",
        capture_sha,
        artifacts_dir,
    )
    mir_site = _extract_mir_site(excerpt)
    multi_body = len(body_indices) > 1
    resolved_items: list[dict[str, Any]] = []
    for bi in body_indices[:BOUNDED_SLICE_MAX]:
        sel = selected_by_idx.get(bi, {})
        ident = identities[bi] if 0 <= bi < len(identities) else None
        entry: dict[str, Any] = {
            "body_index": bi,
            "canonical_item_path": ident,
            "path": sel.get("path"),
            "def_id": sel.get("def_id"),
        }
        if sidecar_doc is not None and isinstance(ident, str):
            site_for_item: dict[str, Any] | None = mir_site
            mismatch_reason: str | None = None
            if mir_site is not None:
                if mir_site.get("is_sysroot_op"):
                    site_for_item = None
                    mismatch_reason = "fn_span(sysroot_op)"
                elif mir_site.get("def_id") is not None:
                    if mir_site["def_id"] != bi:
                        site_for_item = None
                        mismatch_reason = "fn_span(frame_def_id_mismatch)"
                elif multi_body or mir_site.get("is_def_id_unknown"):
                    site_for_item = None
                    mismatch_reason = "fn_span(ambiguous_body_for_mir_site)"
            body_obj = bodies[bi] if 0 <= bi < len(bodies) else None
            sp, span_res = _resolve_body_span(
                sidecar_doc,
                ident,
                site_for_item,
                block_stmt_counts=_block_stmt_counts(body_obj),
            )
            if mismatch_reason is not None and span_res == "fn_span":
                span_res = mismatch_reason
            if sp is not None:
                entry["rust_span"] = sp
            entry["span_resolution"] = span_res
        resolved_items.append(entry)

    return {
        "scope": scope,
        "attribution_via": via,
        "span_map_status": sidecar_meta["span_map_status"],
        "span_map_note": sidecar_meta["span_map_note"],
        "body_indices": body_indices,
        "items": resolved_items,
        "spec_refs": spec_refs,
        "dependent_theorems": deps,
    }
