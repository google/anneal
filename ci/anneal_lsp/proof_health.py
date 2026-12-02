# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Lightweight static proof-health linter for Lean 4 proofs and theory files.

Scans Lean source files directly in pure Python without launching a Lean
daemon, reusing `mask_lean_comments` from `anneal_lsp.client` so comments and
string literals never trigger false positives. Emits standalone
`anneal-proof-health/v1` JSON reports with deterministic finding order.
"""

from __future__ import annotations

from bisect import bisect_right
import contextlib
from dataclasses import dataclass
import os
from pathlib import Path
import re
import stat
import time
from typing import Any, Iterator

from .client import mask_lean_comments
from .discovery import validate_no_symlink_target

SCHEMA = "anneal-proof-health/v1"
PROFILER_MIN_THRESHOLD, V2_STEP_THRESHOLD = 50, 4
_SKIP_DIRS = frozenset({".git", ".lake", "target", "vendor", "__pycache__"})
_MAX_FILE_BYTES = 16 * 1024 * 1024
_MAX_DISPLAY_NS_DEPTH, _MAX_DISPLAY_NS_CHARS, _MAX_DISPLAY_SEG_CHARS = 16, 160, 48

# Head keyword of a simp-family call up to optional `?`/`!`; options (`(...)`,
# `+opt`/`-opt`, `only`) before `[` advance in `_match_simp_open_bracket`, and
# leading `+-` lookbehind ensures `-dsimp` / `+simp` options never match.
_SIMP_KW_RE = re.compile(r"(?<![\w'.+-])(dsimp|simp_all|simp_arith|simpa|simp)\b[?!]*")
_OPT_WORD_RE, _ONLY_WORD_RE = re.compile(r"[A-Za-z_]\w*"), re.compile(r"only\b")
_WS_SPAN_RE = re.compile(r"[ \t\r\n]+")
# Single backtracking-free dotted token scanner checked in Python per symbol.
_DOTTED_TOK_RE = re.compile(r"[^\W\d][\w'.]*")
_RAW_BITWISE_SYMS = frozenset({"bitwiseAndBits", "bitwiseOrBits", "bitwiseNatRec"})
_UNFOLD_RE, _AT_WORD_RE = re.compile(r"(?<![\w'.])unfold\b([^;\n<:]*)"), re.compile(r"\bat\b")
_PROFILER_RE = re.compile(r"\bset_option\s+trace\.profiler\.threshold\s+(\d+)\b")
_DERIVING_WORD_RE = re.compile(r"(?<![\w'.])deriving\b")
_DERIV_CONT_RE = re.compile(r"(?:,|\b(?:deriving|instance|for))$")
_INSTANCE_WORD_RE = re.compile(r"\binstance\b")
_FOR_HEAD_RE = re.compile(r"for\b")
_FOR_SPLIT_RE = re.compile(r"\bfor\b")
_BEQ_RE, _DECEQ_RE = re.compile(r"\bBEq\b"), re.compile(r"\bDecidableEq\b")
_IDENT_RE = re.compile(r"[^\W\d][\w'.]*")
_WS_RE = re.compile(r"[ \t]+")
_MOD_WORD_RE = re.compile(
    r"(?:private|protected|public|noncomputable|partial|unsafe|nonrec|local|scoped|meta)(?=[ \t])"
)
_OPEN_SET_RE = re.compile(r"(?:set_option|open)(?=[ \t])")
_DECL_OR_SCOPE_RE = re.compile(
    r"(namespace|section|mutual|end|structure|inductive|class|def|abbrev|opaque|"
    r"theorem|lemma|instance|example|axiom)\b"
    r"(?:[ \t]+((?:«[^»\n]+»|[^\W\d][^\s.:({[\n]*)"
    r"(?:\.(?:«[^»\n]+»|[^\s.:({[\n]+))*))?"
)
_PROJ_CHAIN_RE = re.compile(
    r"(?<![\w'.])([a-z_][A-Za-z0-9_']*(?:\.(?:[a-z_][A-Za-z0-9_']*|\d+)){3,})(?![\w'.])"
)
_TRY_RW_RE = re.compile(r"\b(try|repeat)\s+(?:\(\s*)?rw\b")
_MAX_REC_RE = re.compile(r"\bset_option\s+maxRecDepth(?:\s+(\d+))?\b")
_V2_STEP_RE = re.compile(r"\bapply\s+execOutcomeStateV2_step\b")
_DSIMP_ONLY_RE = re.compile(r"\bdsimp\s+only\b")
_NEWLINE_RE = re.compile("\n")
_BRACKET_RE = re.compile(r"[\[\]]")
_PAREN_RE = re.compile(r"[()]")
_TYPE_DECL_KWS = frozenset({"structure", "inductive", "class", "def", "abbrev", "opaque"})
_SCOPE_KWS = frozenset({"namespace", "section", "mutual", "end"})
_LINE_PREFIXES = (
    "namespace", "section", "mutual", "end", "deriving", "structure",
    "inductive", "class", "def", "abbrev", "opaque", "theorem", "lemma",
    "instance", "example", "axiom", "private", "protected", "public",
    "noncomputable", "partial", "unsafe", "nonrec", "local", "scoped",
    "meta", "set_option", "open", "@[",
)


@dataclass(frozen=True)
class HealthFinding:
    """Single static proof-health finding on one Lean source line."""

    file: str; line: int; severity: str; rule: str
    subrule: str; symbol: str; message: str; hint: str

    def sort_key(self) -> tuple[str, int, str, str, str, str]:
        return (self.file, self.line, self.rule, self.subrule, self.symbol, self.message)

    def to_dict(self) -> dict[str, Any]:
        return {
            "file": self.file, "line": self.line, "severity": self.severity,
            "rule": self.rule, "subrule": self.subrule, "symbol": self.symbol,
            "message": self.message, "hint": self.hint,
        }


def _read_regular_text(path: Path) -> str:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(path, flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"Expected a regular Lean file: {path}")
        if st.st_size > _MAX_FILE_BYTES:
            raise ValueError(f"Lean file exceeds {_MAX_FILE_BYTES} B: {path}")
        with os.fdopen(fd, "rb") as fh:
            fd = -1
            raw = fh.read(_MAX_FILE_BYTES + 1)
        if len(raw) > _MAX_FILE_BYTES:
            raise ValueError(f"Lean file exceeds {_MAX_FILE_BYTES} B: {path}")
        return raw.decode("utf-8", errors="replace")
    finally:
        if fd >= 0:
            with contextlib.suppress(OSError):
                os.close(fd)


def _pair_delims(text: str, rx: re.Pattern[str], open_ch: str) -> dict[int, int]:
    """Map each matched delimiter index in `text` to its closing index."""
    stack: list[int] = []
    pairs: dict[int, int] = {}
    for m in rx.finditer(text):
        pos = m.start()
        if m.group(0) == open_ch:
            stack.append(pos)
        elif stack:
            pairs[stack.pop()] = pos
    return pairs


def _match_simp_open_bracket(
    masked: str, pos: int, n: int, paren_pairs: dict[int, int],
) -> int | None:
    """Step past `simp` options (`(...)`, `+/-opt`, `only`) to `[` in `O(1)` skips."""
    saw_only = False
    while pos < n:
        has_ws = False
        if wm := _WS_SPAN_RE.match(masked, pos):
            pos, has_ws = wm.end(), True
        if pos >= n:
            return None
        ch = masked[pos]
        if not saw_only and ch == "(" and (close_p := paren_pairs.get(pos)) is not None:
            pos = close_p + 1
        elif not saw_only and has_ws and ch in "+-" and (om := _OPT_WORD_RE.match(masked, pos + 1)):
            pos = om.end()
        elif not saw_only and has_ws and (om := _ONLY_WORD_RE.match(masked, pos)):
            saw_only, pos = True, om.end()
        elif ch == "[":
            return pos
        else:
            return None
    return None


def _iter_bracket_tactics(masked: str) -> Iterator[tuple[str, int, int]]:
    """Yield non-redundant `(tactic, body_start, body_end)` spans for `simp` lists."""
    if "[" not in masked:
        return
    n = len(masked)
    pairs = _pair_delims(masked, _BRACKET_RE, "[")
    paren_pairs = _pair_delims(masked, _PAREN_RE, "(") if "(" in masked else {}
    spans: list[tuple[int, int, str]] = []
    for m in _SIMP_KW_RE.finditer(masked):
        if (open_b := _match_simp_open_bracket(masked, m.end(), n, paren_pairs)) is not None:
            spans.append((open_b + 1, pairs.get(open_b, n), m.group(1)))
    spans.sort(key=lambda item: (item[0], -item[1]))
    max_end_by_tac: dict[str, int] = {}
    for b_start, b_end, tac in spans:
        # Sorted by `(b_start, -b_end)`, so `b_end <= prev_end` is nested.
        if b_end <= max_end_by_tac.get(tac, -1):
            continue
        max_end_by_tac[tac] = b_end
        yield tac, b_start, b_end


def _is_erased_simp_arg(body: str, pos: int) -> bool:
    """Return True when the lemma at `pos` is preceded by Lean's `-` erasure."""
    k = pos - 1
    while k >= 0 and body[k] in " \t\r\n":
        k -= 1
    if k < 0 or body[k] != "-":
        return False
    # Lean's `<-sym` is a reverse rewrite, not erasure (`-sym` / `- sym`).
    return k == 0 or body[k - 1] != "<"


def _find_in_tok(line: str, pos: int) -> int | None:
    n, idx = len(line), pos
    while (idx := line.find("in", idx)) >= 0:
        if idx > pos and line[idx - 1] in " \t" and (idx + 2 == n or line[idx + 2] in " \t"):
            return idx + 2
        idx += 1
    return None


def _skip_attr(line: str, pos: int) -> int | None:
    if not line.startswith("@[", pos):
        return None
    depth, i, n = 1, pos + 2, len(line)
    while i < n and depth > 0:
        ch = line[i]
        depth += (ch == "[") - (ch == "]")
        i += 1
    return i if depth == 0 else None


def _parse_decl_or_scope(line: str) -> tuple[bool, str, str, int, int] | None:
    """Scan Lean prefix modifiers linearly, returning `(is_priv, kw, name, s, e)`."""
    pos, n, is_private = 0, len(line), False
    while pos < n:
        if m := _WS_RE.match(line, pos):
            pos = m.end()
        elif (attr_end := _skip_attr(line, pos)) is not None:
            pos = attr_end
        elif m := _MOD_WORD_RE.match(line, pos):
            if m.group(0) == "private":
                is_private = True
            pos = m.end()
        elif m := _OPEN_SET_RE.match(line, pos):
            if (nxt := _find_in_tok(line, m.end())) is None:
                break
            is_private = False
            pos = nxt
        else:
            break
    dm = _DECL_OR_SCOPE_RE.match(line, pos)
    if not dm:
        return None
    return is_private, dm.group(1), dm.group(2) or "", dm.start(2), dm.end(2)


def _add(
    out: list[HealthFinding], fstr: str, ln: int, sev: str,
    rule: str, sub: str, sym: str, msg: str, hint: str,
) -> None:
    out.append(HealthFinding(fstr, ln, sev, rule, sub, sym, msg, hint))


def _is_tok_start(text: str, pos: int) -> bool:
    return pos == 0 or not ((ch := text[pos - 1]) in "._'" or ch.isalnum())


def _is_mir_body(sym: str) -> str | None:
    if (idx := sym.rfind("Captured.body_")) >= 0 and (idx == 0 or sym[idx - 1] == "."):
        dig = sym[idx + 14:]
        if dig and dig.isascii() and dig.isdigit():
            return "captured_body"
    if (sym.startswith("Mir.") or ".Mir." in sym) and sym.endswith(".body") and ".." not in sym:
        return "mir_body"
    return None


def _check_simp_and_unfold(
    fstr: str, masked: str, starts: list[int], adv: bool,
    out: list[HealthFinding],
) -> None:
    if "simp" in masked:
        for tac, b_start, b_end in _iter_bracket_tactics(masked):
            body = masked[b_start:b_end]
            check_dsimp = tac == "dsimp" and (
                "Mir" in body or "Captured.body_" in body or "bitwise" in body
            )
            if (check_dsimp or "wpMirExecSym" in body
                    or "Sequence.length" in body or ".eq_def" in body):
                for tm in _DOTTED_TOK_RE.finditer(body):
                    if not _is_tok_start(body, tm.start()) or _is_erased_simp_arg(body, tm.start()):
                        continue
                    sym, ln = tm.group(0), bisect_right(starts, b_start + tm.start())
                    sub = ("wpMirExecSym" if (sym == "wpMirExecSym"
                                              or sym.endswith(".wpMirExecSym"))
                           else "Sequence.length" if (sym == "Sequence.length"
                                                      or sym.endswith(".Sequence.length"))
                           else "eq_def" if sym.endswith(".eq_def") else "")
                    if sub:
                        _add(out, fstr, ln, "error", "dsimp_forbidden_sym", sub, sym,
                             f"`{tac}` unfolds `{sym}`, risking kernel blowup.",
                             f"Rewrite with an equation lemma instead of `{tac}` on `{sym}`.")
                    elif check_dsimp and (mb_sub := _is_mir_body(sym)):
                        _add(out, fstr, ln, "error", "dsimp_mir_body_unfold", mb_sub, sym,
                             f"`dsimp` unfolds captured MIR body `{sym}` inline.",
                             f"Use symbolic-execution helpers instead of unfolding `{sym}`.")
                    elif check_dsimp and (leaf := sym.rsplit(".", 1)[-1]) in _RAW_BITWISE_SYMS:
                        _add(out, fstr, ln, "error", "raw_bitwise_unfold", leaf, sym,
                             f"`dsimp` unfolds low-level bitwise helper `{sym}`.",
                             "Use bit-extensional lemmas in `Anneal.NatBitwise`/`BitVec`.")
            if adv and "." in body:
                for pm in _PROJ_CHAIN_RE.finditer(body):
                    _add(out, fstr, bisect_right(starts, b_start + pm.start()), "advisory",
                         "simp_deep_projection_chain", "projection_chain", pm.group(1),
                         f"`{tac}` simplifies deep projection chain `{pm.group(1)}`.",
                         "Bind intermediate projections or use accessor lemmas.")
    if "unfold" in masked and "bitwise" in masked:
        for m in _UNFOLD_RE.finditer(masked):
            seg = m.group(1)
            target = seg[: at_m.start()] if (at_m := _AT_WORD_RE.search(seg)) else seg
            if "bitwise" not in target:
                continue
            for tm in _DOTTED_TOK_RE.finditer(target):
                if not _is_tok_start(target, tm.start()):
                    continue
                sym = tm.group(0)
                if (leaf := sym.rsplit(".", 1)[-1]) in _RAW_BITWISE_SYMS:
                    _add(out, fstr, bisect_right(starts, m.start(1) + tm.start()), "error",
                         "raw_bitwise_unfold", leaf, sym,
                         f"`unfold` expands low-level bitwise helper `{sym}`.",
                         f"Use bit-extensional lemmas instead of unfolding `{sym}`.")


def _split_qual_name(raw_name: str) -> tuple[str, ...]:
    """Split a dotted Lean identifier without breaking inside `«...»`."""
    if "." not in raw_name:
        return (raw_name,)
    if "«" not in raw_name:
        return tuple(raw_name.split("."))
    parts, start, in_g = [], 0, False
    for idx, ch in enumerate(raw_name):
        if ch == "«":
            in_g = True
        elif ch == "»":
            in_g = False
        elif ch == "." and not in_g:
            parts.append(raw_name[start:idx])
            start = idx + 1
    parts.append(raw_name[start:])
    return tuple(parts)


def _pop_scope_end(
    scope: list[tuple[str, int]], ns_nodes: list[tuple[int, str, int, int]],
    cur_ns: int, raw_name: str,
) -> int:
    """Close matching namespace or section frames for `end [name]` in `O(parts)`."""
    if not scope:
        return cur_ns
    parts = _split_qual_name(raw_name) if raw_name else ()
    if parts and scope[-1][0] == "ns":
        tmp, matched = cur_ns, True
        for seg in reversed(parts):
            if tmp == 0 or ns_nodes[tmp][1] != seg:
                matched = False
                break
            tmp = ns_nodes[tmp][0]
        rem = len(parts) if matched else 0
        if matched:
            avail = 0
            for kind, cnt in reversed(scope):
                if kind != "ns":
                    break
                avail += cnt
                if avail >= rem:
                    break
            matched = avail >= rem
        if matched:
            while rem > 0:
                _, cnt = scope[-1]
                step = min(cnt, rem)
                if step == cnt:
                    scope.pop()
                else:
                    scope[-1] = ("ns", cnt - step)
                for _ in range(step):
                    cur_ns = ns_nodes[cur_ns][0]
                rem -= step
            return cur_ns
    _, drop = scope.pop()
    for _ in range(drop):
        cur_ns = ns_nodes[cur_ns][0]
    return cur_ns


def _check_deriving_and_private(
    fstr: str, norm: str, masked: str, out: list[HealthFinding],
) -> None:
    has_priv, has_deriv = "private" in masked, "deriving" in masked
    if not has_priv and not has_deriv:
        return
    raw_lines, masked_lines = norm.split("\n"), masked.split("\n")
    # Persistent parent-pointer trie: keying by `(ns_id, leaf)` keeps time and
    # retained memory O(1) per declaration even at extreme namespace depth.
    ns_nodes: list[tuple[int, str, int, int]] = [(-1, "", 0, 0)]
    ns_children: dict[tuple[int, str], int] = {}
    scope: list[tuple[str, int]] = []
    cur_ns = 0

    def _push_seg(ns_id: int, seg: str) -> int:
        key = (ns_id, seg)
        if (child := ns_children.get(key)) is None:
            _, _, p_depth, p_chars = ns_nodes[ns_id]
            child = len(ns_nodes)
            ns_nodes.append((ns_id, seg, p_depth + 1, p_chars + len(seg) + (p_depth > 0)))
            ns_children[key] = child
        return child

    def _resolve_key(
        base_ns: int, raw_name: str, *, create: bool = True,
    ) -> tuple[int, str] | None:
        if "." not in raw_name:
            return base_ns, raw_name
        parts = _split_qual_name(raw_name)
        ns_id = base_ns
        for seg in parts[:-1]:
            if create:
                ns_id = _push_seg(ns_id, seg)
            elif (ns_id := ns_children.get((ns_id, seg))) is None:
                return None
        return ns_id, parts[-1]

    def _format_fq(ns_id: int, leaf: str) -> str:
        if ns_id == 0:
            return leaf
        _, _, depth, total_chars = ns_nodes[ns_id]
        if depth <= _MAX_DISPLAY_NS_DEPTH and total_chars <= _MAX_DISPLAY_NS_CHARS:
            segs, node = [leaf], ns_id
            while node > 0:
                node, seg, _, _ = ns_nodes[node]
                segs.append(seg)
            segs.reverse()
            return ".".join(segs)
        # Bound rendered prefix work and width to O(1) for hostile deep nests.
        segs_rev: list[str] = []
        node, used = ns_id, 0
        while node > 0 and len(segs_rev) < 8:
            parent, seg, _, _ = ns_nodes[node]
            clip = (seg if len(seg) <= _MAX_DISPLAY_SEG_CHARS
                    else f"{seg[:_MAX_DISPLAY_SEG_CHARS]}...")
            if segs_rev and used + len(clip) + 1 > _MAX_DISPLAY_NS_CHARS:
                break
            segs_rev.append(clip)
            used += len(clip) + (1 if segs_rev else 0)
            node = parent
        segs_rev.reverse()
        prefix = ".".join(segs_rev)
        return f"...({depth} ns).{prefix}.{leaf}" if prefix else f"...({depth} ns).{leaf}"

    seen_priv: dict[tuple[int, str], int] = {}
    derived: dict[tuple[int, str], set[str]] = {}
    last_type, i, n = "", 0, len(masked_lines)
    while i < n:
        ln, s = masked_lines[i], masked_lines[i].lstrip()
        if not s or (not s.startswith(_LINE_PREFIXES) and not (has_deriv and "deriving" in s)):
            i += 1
            continue
        raw_ln = raw_lines[i] if i < len(raw_lines) else ln
        parsed = _parse_decl_or_scope(ln)
        if parsed is not None:
            is_private, kw, _, n_start, n_end = parsed
            raw_name = raw_ln[n_start:n_end] if n_start >= 0 else ""
            if kw in _SCOPE_KWS:
                if kw == "namespace" and raw_name:
                    parts = _split_qual_name(raw_name)
                    for seg in parts:
                        cur_ns = _push_seg(cur_ns, seg)
                    scope.append(("ns", len(parts)))
                elif kw in ("section", "mutual"):
                    scope.append((kw[:3], 0))
                elif kw == "end":
                    cur_ns = _pop_scope_end(scope, ns_nodes, cur_ns, raw_name)
                last_type = ""
            elif kw in _TYPE_DECL_KWS:
                last_type = raw_name
            else:
                last_type = ""
                if is_private and has_priv and kw in ("theorem", "lemma") and raw_name:
                    priv_key = _resolve_key(cur_ns, raw_name)
                    assert priv_key is not None
                    if priv_key in seen_priv:
                        fq = _format_fq(*priv_key)
                        _add(
                            out, fstr, i + 1, "error", "duplicate_private_lemma", "", fq,
                            f"Duplicate private lemma/theorem `{fq}` "
                            f"(first at line {seen_priv[priv_key]}).",
                            "Rename or remove the duplicate private declaration in this namespace.",
                        )
                    else:
                        seen_priv[priv_key] = i + 1
        if has_deriv and (dm := _DERIVING_WORD_RE.search(ln)):
            # Continue across blank/comment lines, commas, or a following `for`
            # clause without re-concatenating or splitting on adjacent commands.
            start_ln, chunks, j = i + 1, [ln[dm.start():]], i + 1
            last_chunk = chunks[0].rstrip()
            has_instance = bool(_INSTANCE_WORD_RE.search(last_chunk))
            seen_for = bool(_FOR_SPLIT_RE.search(last_chunk))
            while j < n:
                k = j
                while k < n and not masked_lines[k].strip():
                    k += 1
                if k >= n:
                    break
                nxt_s = masked_lines[k].lstrip()
                if (_DERIV_CONT_RE.search(last_chunk)
                        or nxt_s.startswith(",")
                        or (has_instance and not seen_for and _FOR_HEAD_RE.match(nxt_s))):
                    chunks.append(masked_lines[k])
                    last_chunk = masked_lines[k].rstrip()
                    if _INSTANCE_WORD_RE.search(last_chunk):
                        has_instance = True
                    if _FOR_SPLIT_RE.search(last_chunk):
                        seen_for = True
                    j = k + 1
                else:
                    break
            parts = _FOR_SPLIT_RE.split(" ".join(chunks), maxsplit=1)
            head, tail = parts[0], (parts[1] if len(parts) > 1 else "")
            got = {c for c, rx in (("BEq", _BEQ_RE), ("DecidableEq", _DECEQ_RE)) if rx.search(head)}
            targets: list[tuple[int, str] | None] = []
            for sym in _IDENT_RE.findall(tail):
                rk = _resolve_key(0, sym, create=False) if ("." in sym and cur_ns != 0) else None
                targets.append(rk if (rk is not None and rk in derived)
                               else _resolve_key(cur_ns, sym))
            if has_instance or seen_for:
                last_type = ""
            elif not targets:
                targets = [_resolve_key(cur_ns, last_type) if last_type else None]
            for sym_key in targets if got else ():
                prev = derived.setdefault(sym_key, set()) if sym_key is not None else set()
                if len(prev) < 2 and len(prev | got) == 2:
                    fq = _format_fq(*sym_key) if sym_key is not None else "BEq,DecidableEq"
                    _add(out, fstr, start_ln, "error", "redundant_beq_decidable_eq", "", fq,
                         "Declaration derives both `BEq` and `DecidableEq`.",
                         "Derive only `DecidableEq` (or only `BEq` if sufficient).")
                prev |= got
            i = j
            continue
        i += 1


def _check_v2_advisories(
    fstr: str, masked: str, starts: list[int], out: list[HealthFinding],
) -> None:
    if "execOutcomeStateV2_step" not in masked or not (steps := list(_V2_STEP_RE.finditer(masked))):
        return
    if len(steps) >= V2_STEP_THRESHOLD:
        _add(out, fstr, bisect_right(starts, steps[0].start()), "advisory",
             "raw_eval_step_v2_chain", "", "execOutcomeStateV2_step",
             f"File has {len(steps)} `apply execOutcomeStateV2_step` calls "
             f"(threshold: {V2_STEP_THRESHOLD}).",
             "Prefer `Anneal.MirSymExec.V2` / `MemAndSwitch` symbolic stepping.")
    if "dsimp" not in masked:
        return
    n, seen_lns, scanned_until = len(masked), set(), -1
    paren_pairs = _pair_delims(masked, _PAREN_RE, "(") if "(" in masked else {}
    for sm in steps:
        pos = sm.end()
        while pos < n and masked[pos] in " \t\r\n":
            pos += 1
        if pos < n and masked[pos] == "(":
            span_start = pos
            span_end = (paren_pairs[pos] + 1) if pos in paren_pairs else n
        else:
            ln_idx = bisect_right(starts, sm.start())
            span_start, span_end = sm.end(), (starts[ln_idx + 2] if ln_idx + 2 < len(starts) else n)
        if span_end <= scanned_until:
            continue
        scanned_until = span_end
        for dm in _DSIMP_ONLY_RE.finditer(masked[span_start:span_end]):
            if (ln := bisect_right(starts, span_start + dm.start())) not in seen_lns:
                seen_lns.add(ln)
                _add(out, fstr, ln, "advisory", "dsimp_in_v2_step",
                     "", "dsimp only",
                     "`dsimp only` inside `apply execOutcomeStateV2_step` inflates proof terms.",
                     "Replace inline `dsimp only` stepping with `Anneal.MirSymExec.V2` lemmas.")


def scan_lean_text(
    text: str, file_label: str = "<memory>", *, include_advisories: bool = False,
) -> list[HealthFinding]:
    """Scan Lean 4 source text and return deterministically sorted findings."""
    norm = text.replace("\r\n", "\n").replace("\r", "\n")
    masked = mask_lean_comments(norm)
    starts, out = [0] + [m.end() for m in _NEWLINE_RE.finditer(masked)], []
    _check_simp_and_unfold(file_label, masked, starts, include_advisories, out)
    if "trace.profiler.threshold" in masked:
        for pm in _PROFILER_RE.finditer(masked):
            digits = pm.group(1).lstrip("0") or "0"
            if len(digits) <= 2 and (val := int(digits)) < PROFILER_MIN_THRESHOLD:
                _add(out, file_label, bisect_right(starts, pm.start()), "error",
                     "low_profiler_threshold", "", "trace.profiler.threshold",
                     f"`trace.profiler.threshold {val}` is below {PROFILER_MIN_THRESHOLD}.",
                     f"Raise threshold to >= {PROFILER_MIN_THRESHOLD} or remove tracing.")
    _check_deriving_and_private(file_label, norm, masked, out)
    if include_advisories:
        if "rw" in masked and ("try" in masked or "repeat" in masked):
            for tm in _TRY_RW_RE.finditer(masked):
                kw = tm.group(1)
                _add(out, file_label, bisect_right(starts, tm.start()), "advisory",
                     "try_rw_hyp_before_target", f"{kw}_rw", f"{kw} rw",
                     f"Speculative `{kw} rw` can hide dead rewrites or slow elaboration.",
                     "Replace speculative rewriting with explicit targeted `rw [...]` steps.")
        if "maxRecDepth" in masked:
            for mm in _MAX_REC_RE.finditer(masked):
                _add(out, file_label, bisect_right(starts, mm.start()), "advisory",
                     "max_rec_depth_bump", "", "maxRecDepth",
                     "`set_option maxRecDepth` overrides the default recursion limit.",
                     "Use structural or chunked lemmas to pass under default `maxRecDepth`.")
        _check_v2_advisories(file_label, masked, starts, out)
    return sorted(set(out), key=HealthFinding.sort_key)


def _collect_lean_files(target: Path) -> list[Path]:
    if target.is_file():
        if target.suffix != ".lean":
            raise ValueError(f"Expected a `.lean` source file: {target}")
        return [target]
    if not target.is_dir():
        raise FileNotFoundError(f"Lean target not found: {target}")
    out: list[Path] = []
    for cur, subdirs, files in os.walk(target, followlinks=False):
        subdirs[:] = [
            s for s in sorted(subdirs)
            if s not in _SKIP_DIRS and not (Path(cur) / s).is_symlink()
        ]
        out.extend(
            fp for fn in sorted(files)
            if fn.endswith(".lean") and not (fp := Path(cur) / fn).is_symlink()
        )
    return out


def scan_path(
    target: str | Path, *, include_advisories: bool = False,
    strict: bool = False, home: Path | None = None,
) -> dict[str, Any]:
    """Scan a `.lean` file or directory into a proof-health report."""
    resolved = validate_no_symlink_target(target, home=home, kind="Lean target")
    files = _collect_lean_files(resolved)
    # Findings name files relative to the scan root so reports are identical
    # across checkouts; `target` alone records where the scan ran.
    root = resolved if resolved.is_dir() else resolved.parent
    all_findings: list[HealthFinding] = []
    t0_all, max_ms = time.perf_counter(), 0.0
    for fp in files:
        t0 = time.perf_counter()
        all_findings.extend(
            scan_lean_text(_read_regular_text(fp), fp.relative_to(root).as_posix(),
                           include_advisories=include_advisories)
        )
        max_ms = max(max_ms, (time.perf_counter() - t0) * 1000.0)
    elapsed_ms = (time.perf_counter() - t0_all) * 1000.0
    all_findings.sort(key=HealthFinding.sort_key)
    err_cnt = sum(1 for f in all_findings if f.severity == "error")
    adv_cnt = sum(1 for f in all_findings if f.severity == "advisory")
    return {
        "schema": SCHEMA, "target": str(resolved), "files_scanned": len(files),
        "strict": strict, "advisories_enabled": include_advisories,
        "ok": err_cnt == 0 and (len(files) > 0 or not strict),
        "error_count": err_cnt, "advisory_count": adv_cnt,
        "findings": [f.to_dict() for f in all_findings],
        # Grouping wall-clock numbers keeps all other fields reproducible.
        "timing": {
            "elapsed_ms": round(elapsed_ms, 3),
            "mean_ms_per_file": round((elapsed_ms / len(files)) if files else 0.0, 3),
            "max_ms": round(max_ms, 3),
        },
    }


def format_health_report(report: dict[str, Any]) -> str:
    """Format an `anneal-proof-health/v1` report as human-readable text."""
    timing = report["timing"]
    lines = [
        f"ProofHealth ({report['schema']}): {report['target']} "
        f"({report['files_scanned']} files, {timing['elapsed_ms']:.2f} ms, "
        f"mean {timing['mean_ms_per_file']:.2f} ms/file)",
        f"Errors: {report['error_count']} | Advisories: {report['advisory_count']}",
    ]
    for f in report["findings"]:
        tag = f"{f['rule']}/{f['subrule']}" if f["subrule"] else f["rule"]
        sym = f" `{f['symbol']}`" if f["symbol"] else ""
        lines.append(f"  {f['file']}:{f['line']}: [{f['severity']}] {tag}{sym}: {f['message']}")
        lines.append(f"    hint: {f['hint']}")
    return "\n".join(lines)
