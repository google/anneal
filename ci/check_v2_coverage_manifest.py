#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Validate additive per-entry Profile v2 correspondence coverage fragments.

Reads `tests/corpora/v2_coverage/<Cluster>/<op>.json` and enforces:
- Closed fragment schema (`schema_version == 1`, valid cluster, filename == op,
  closed key set, globally unique `op` IDs, valid `status` in `CORRESPONDED_V2`
  / `UNBRIDGED_V2`).
- Every `CORRESPONDED_V2` fragment names a `correspondence_theorem` that
  resolves to a Profile v2 correspondence `theorem` declaration under
  `correspondence/Anneal/MirCorrespondence/ProfileV2*.lean` (or
  `MirCorrespondenceProof.lean`) whose statement matches its
  `correspondence_scope` (`canary_witness` vs universal `op_general`).
- Every `UNBRIDGED_V2` fragment carries a public `google/anneal` tracking issue
  URL (`https://github.com/google/anneal/issues/<N>`).
- Optional `litmus_fixture_id` (populated only when an op-specific Tier B
  fixture exists) must resolve to an existing Tier B sidecar under
  `tests/corpora/miri_ub/fixtures/` when that directory is present.
- Under `--check-monotonic <base_ref>`: fails closed on invalid `base_ref`,
  unreadable/corrupt base fragments, `CORRESPONDED_V2` -> `UNBRIDGED_V2`
  regressions, and silent fragment deletion/substitution unless waived.
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any


SCHEMA_VERSION = 1
VALID_CLUSTERS = frozenset({
    "PlacesV2",
    "CoreDispatchV2",
    "RvaluesV2",
    "AssignV2",
    "CallsTermV2",
    "EvalStep",
})
VALID_STATUSES = frozenset({"CORRESPONDED_V2", "UNBRIDGED_V2"})
VALID_SCOPES = frozenset({"canary_witness", "op_general"})
ALLOWED_KEYS = frozenset({
    "schema_version",
    "cluster",
    "op",
    "status",
    "correspondence_theorem",
    "correspondence_scope",
    "issue",
    "litmus_fixture_id",
    "notes",
})
OP_ID_RE = re.compile(r"^[a-z][a-z0-9_]*$")
ISSUE_URL_RE = re.compile(r"^https://github\.com/google/anneal/issues/[1-9][0-9]*$")
REL_V2_DIR = Path("tests/corpora/v2_coverage")
REL_TIER_B_FIXTURES_DIR = Path("tests/corpora/miri_ub/fixtures")
REL_CORRESPONDENCE_DIR = Path("correspondence")

_NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
_SECTION_OPEN_RE = re.compile(
    r"^\s*(?:noncomputable\s+)?section(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$"
)
_MUTUAL_OPEN_RE = re.compile(r"^\s*mutual\s*$")
_SCOPE_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$")
_THEOREM_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+)?"
    r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'?!.]*)(?=[\s:({\[⦃]|$)"
)
_TOP_LEVEL_BOUNDARY_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|"
    r"partial|scoped|local)\s+)*"
    r"(?:namespace|section|mutual|end|theorem|lemma|def|abbrev|structure|"
    r"inductive|class|instance|axiom|opaque|example|attribute|open|variable|"
    r"universe|import|public|#[A-Za-z_])(?:\b|$)"
)
_UNIVERSAL_HEAD_RE = re.compile(
    r"^\s*(?:SafetyRefinementV2On|BiFaultEquivV2On)\b"
)
_UNIVERSAL_ASSUMPTION_RE = re.compile(
    r"\b(?:SafetyRefinementV2(?:On|Bundle)?|BiFaultEquivV2(?:On|Bundle)?)\b"
)
_VACUOUS_HYP_RE = re.compile(r"\bFalse\b")
_NEGATION_HEAD_RE = re.compile(r"^\s*(?:¬|Not\b)")
_WF_V2_HEAD_RE = re.compile(r"^\s*WellFormedV2\b")
_REF_WF_V2_HEAD_RE = re.compile(r"^\s*RefWellFormedV2\b")
_BEH_V2_HEAD_RE = re.compile(r"^\s*BehaviorV2\b")
_REF_BEH_V2_HEAD_RE = re.compile(r"^\s*RefBehaviorV2\b")
_REACHES_UB_V2_HEAD_RE = re.compile(r"^\s*ReachesResultV2\b.*\.undefined\b")
_REF_REACHES_UB_V2_HEAD_RE = re.compile(r"^\s*RefReachesOutcomeV2\b.*\.ub\b")
_REF_REACHES_UB_V2_RE = re.compile(r"\bRefReachesOutcomeV2\b.*\.ub\b")
_OPEN_BRACKETS = "({[⦃⟨"
_CLOSE_BRACKETS = ")}]⦄⟩"
# Explicit code-reviewed allowlist of universal `op_general` theorems. Empty in
# Wave 0 (all live fragments are `canary_witness`); promoting any op to
# `op_general` requires adding its reviewed universal theorem name here so a
# finite/single-program domain with a neutral name cannot claim `op_general`.
OP_GENERAL_THEOREM_ALLOWLIST: frozenset[str] = frozenset()


def _is_v2_correspondence_lean_file(corr_dir: Path, path: Path) -> bool:
    """Return True iff `path` is a Profile v2 correspondence module."""
    try:
        rel = path.relative_to(corr_dir).as_posix()
    except ValueError:
        return False
    if rel == "Anneal/MirCorrespondenceProof.lean":
        return True
    return (
        rel.startswith("Anneal/MirCorrespondence/ProfileV2")
        and rel.endswith(".lean")
    )


def _skip_lean_literal(text: str, i: int) -> int:
    """If `text[i]` starts a Lean string or char literal, return index after."""
    n = len(text)
    ch = text[i]
    if ch == '"':
        j = i + 1
        while j < n:
            if text[j] == "\\" and j + 1 < n:
                j += 2
                continue
            if text[j] == '"':
                return j + 1
            j += 1
        return n
    if ch == "'" and i + 2 < n:
        prev_ch = text[i - 1] if i > 0 else " "
        if not (prev_ch.isalnum() or prev_ch in "_'"):
            nxt = text[i + 1]
            if nxt == "\\" and i + 3 < n and text[i + 3] == "'":
                return i + 4
            if nxt != "\n" and nxt != "'" and text[i + 2] == "'":
                return i + 3
    return i


def _unwrap_outer_parens(expr: str) -> str:
    """Unwrap matching outer parentheses `( ... )` repeatedly."""
    cur = expr.strip()
    while cur.startswith("(") and cur.endswith(")"):
        depth = 0
        wraps_all = True
        i = 0
        m = len(cur)
        while i < m:
            nxt_i = _skip_lean_literal(cur, i)
            if nxt_i != i:
                i = nxt_i
                continue
            ch = cur[i]
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS and depth > 0:
                depth -= 1
                if depth == 0 and i < m - 1:
                    wraps_all = False
                    break
            i += 1
        if wraps_all and depth == 0:
            cur = cur[1:-1].strip()
        else:
            break
    return cur


def _strip_leading_quantifier(expr: str, sym: str, kw: str) -> tuple[str, str] | None:
    """Strip one leading `sym`/`kw` binder up to its depth-0 comma."""
    if expr.startswith(sym):
        start = len(sym)
    elif (
        expr.startswith(kw)
        and len(expr) > len(kw)
        and expr[len(kw)] in " \t\n({[⦃⟨"
    ):
        start = len(kw)
    else:
        return None
    depth = 0
    i = start
    m = len(expr)
    while i < m:
        nxt_i = _skip_lean_literal(expr, i)
        if nxt_i != i:
            i = nxt_i
            continue
        ch = expr[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS and depth > 0:
            depth -= 1
        elif ch == "," and depth == 0:
            return expr[:i], expr[i + 1 :].strip()
        i += 1
    return None


def _has_top_level_disjunction(expr: str) -> bool:
    """Return True iff `expr` contains a depth-0 `∨` or `\\/` operator."""
    depth = 0
    i = 0
    m = len(expr)
    while i < m:
        nxt_i = _skip_lean_literal(expr, i)
        if nxt_i != i:
            i = nxt_i
            continue
        ch = expr[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS and depth > 0:
            depth -= 1
        elif depth == 0:
            if ch == "∨" or (ch == "\\" and i + 1 < m and expr[i + 1] == "/"):
                return True
        i += 1
    return False


_CONTROL_FLOW_KEYWORDS = (
    "if",
    "then",
    "else",
    "match",
    "let",
    "fun",
    "have",
    "show",
    "by",
    "do",
)
_QUANTIFIER_KEYWORDS = ("forall", "Exists")


def _ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'?!"


def _matches_word_at(text: str, idx: int, words: tuple[str, ...]) -> bool:
    """Return True iff any keyword in `words` starts at `idx` on a word boundary."""
    if idx > 0 and _ident_char(text[idx - 1]):
        return False
    m = len(text)
    for w in words:
        end = idx + len(w)
        if text.startswith(w, idx) and (end == m or not _ident_char(text[end])):
            return True
    return False


def _has_top_level_control_flow(expr: str) -> bool:
    """Return True iff `expr` has depth-0 control-flow/binder keywords."""
    depth = 0
    i = 0
    m = len(expr)
    while i < m:
        nxt_i = _skip_lean_literal(expr, i)
        if nxt_i != i:
            i = nxt_i
            continue
        ch = expr[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS and depth > 0:
            depth -= 1
        elif depth == 0:
            if ch == "λ" or _matches_word_at(expr, i, _CONTROL_FLOW_KEYWORDS):
                return True
        i += 1
    return False


def _split_top_level_conjuncts(expr: str) -> list[str]:
    """Split `expr` into unwrapped top-level conjuncts on depth-0 `∧` / `/\\`.

    Stops splitting once an unparenthesized depth-0 quantifier (`∀`/`forall`/
    `∃`/`Exists`) or looser control-flow/binder keyword (`if`/`then`/`else`/
    `match`/`let`/`fun`/`λ`/etc.) begins, because Lean 4 binds those looser
    than `∧` without parentheses.
    """
    cur = _unwrap_outer_parens(expr)
    parts: list[str] = []
    depth = 0
    seg_start = 0
    i = 0
    m = len(cur)
    while i < m:
        nxt_i = _skip_lean_literal(cur, i)
        if nxt_i != i:
            i = nxt_i
            continue
        ch = cur[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS and depth > 0:
            depth -= 1
        elif depth == 0:
            if (
                ch in ("∀", "∃", "λ")
                or _matches_word_at(cur, i, _QUANTIFIER_KEYWORDS)
                or _matches_word_at(cur, i, _CONTROL_FLOW_KEYWORDS)
            ):
                break
            if ch == "∧":
                parts.append(cur[seg_start:i].strip())
                seg_start = i + 1
            elif ch == "/" and i + 1 < m and cur[i + 1] == "\\":
                parts.append(cur[seg_start:i].strip())
                seg_start = i + 2
                i += 1
        i += 1
    parts.append(cur[seg_start:].strip())
    if len(parts) == 1:
        return [parts[0]] if parts[0] else []
    flat: list[str] = []
    for part in parts:
        if not part:
            continue
        unwrapped = _unwrap_outer_parens(part)
        if unwrapped != part:
            flat.extend(_split_top_level_conjuncts(unwrapped))
        else:
            flat.append(part)
    return flat


def _has_top_level_relational_or_implication(expr: str) -> bool:
    """Return True iff `expr` has depth-0 `↔`/`<->`/`=`/`≠`/`!=`/`→`/`->`."""
    depth = 0
    i = 0
    m = len(expr)
    while i < m:
        nxt_i = _skip_lean_literal(expr, i)
        if nxt_i != i:
            i = nxt_i
            continue
        ch = expr[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS and depth > 0:
            depth -= 1
        elif depth == 0:
            if ch in ("↔", "≠", "→", "="):
                return True
            if ch == "<" and expr[i : i + 3] == "<->":
                return True
            if ch == "-" and i + 1 < m and expr[i + 1] == ">":
                return True
            if ch == "!" and i + 1 < m and expr[i + 1] == "=":
                return True
        i += 1
    return False


def _split_theorem_prefix_and_conclusion(header: str) -> tuple[str, str]:
    """Split a theorem header into `(binders_and_antecedents, conclusion)`."""
    n = len(header)
    depth = 0
    colon_idx: int | None = None
    i = 0
    while i < n:
        nxt_i = _skip_lean_literal(header, i)
        if nxt_i != i:
            i = nxt_i
            continue
        ch = header[i]
        if ch in _OPEN_BRACKETS:
            depth += 1
        elif ch in _CLOSE_BRACKETS and depth > 0:
            depth -= 1
        elif ch == ":" and depth == 0:
            nxt = header[i + 1] if i + 1 < n else ""
            prev = header[i - 1] if i > 0 else ""
            if nxt not in ("=", ":") and prev != ":":
                colon_idx = i
                break
        i += 1
    if colon_idx is None:
        return header, ""

    prefix_parts = [header[:colon_idx]]
    ty = header[colon_idx + 1 :].strip()
    while ty:
        unwrapped = _unwrap_outer_parens(ty)
        if unwrapped != ty:
            ty = unwrapped
            continue
        quant = _strip_leading_quantifier(ty, "∀", "forall")
        if quant is not None:
            q_binders, ty = quant
            prefix_parts.append(q_binders)
            continue
        # Never peel depth-0 `→`/`->` past a leading existential quantifier
        # (`∃` / `Exists`), since `∃ P, P → Q` is trivially provable.
        if _strip_leading_quantifier(ty, "∃", "Exists") is not None:
            break
        # Strip one leading top-level implication antecedent (`→` / `->`) only
        # if no depth-0 conjunction, disjunction, biconditional, or equality
        # precedes it (so `A ∧ ∀ x, B → C` is never split at `→`).
        depth = 0
        first_arrow_end: int | None = None
        i = 0
        m = len(ty)
        while i < m:
            nxt_i = _skip_lean_literal(ty, i)
            if nxt_i != i:
                i = nxt_i
                continue
            ch = ty[i]
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS and depth > 0:
                depth -= 1
            elif depth == 0:
                if (
                    ch in ("∧", "∨", "↔", "=", "≠", "λ")
                    or _matches_word_at(ty, i, _CONTROL_FLOW_KEYWORDS)
                    or (ch == "/" and i + 1 < m and ty[i + 1] == "\\")
                    or (ch == "\\" and i + 1 < m and ty[i + 1] == "/")
                    or (ch == "<" and ty[i : i + 3] == "<->")
                    or (ch == "!" and i + 1 < m and ty[i + 1] == "=")
                ):
                    break
                if ch == "→":
                    first_arrow_end = i + 1
                    break
                if ch == "-" and i + 1 < m and ty[i + 1] == ">":
                    first_arrow_end = i + 2
                    break
            i += 1
        if first_arrow_end is not None:
            prefix_parts.append(ty[:first_arrow_end])
            ty = ty[first_arrow_end:].strip()
            continue
        break
    return " ".join(prefix_parts), ty


def _extract_theorem_conclusion(header: str) -> str:
    """Return the theorem conclusion after top-level binders and antecedents."""
    _, conclusion = _split_theorem_prefix_and_conclusion(header)
    return conclusion


def _validate_theorem_scope(
    thm_name: str,
    header: str,
    scope: str,
    *,
    op_general_allowlist: frozenset[str] = OP_GENERAL_THEOREM_ALLOWLIST,
) -> str | None:
    """Verify theorem statement matches Profile v2 correspondence & scope."""
    prefix, conclusion = _split_theorem_prefix_and_conclusion(header)
    if not conclusion:
        return (
            f"correspondence_theorem {thm_name!r} has no parseable Profile v2 "
            "correspondence conclusion"
        )
    if _UNIVERSAL_ASSUMPTION_RE.search(prefix) or _VACUOUS_HYP_RE.search(
        prefix
    ):
        return (
            f"correspondence_theorem {thm_name!r} assumes a correspondence "
            "or vacuous hypothesis in its binders or antecedents"
        )
    has_universal = (
        not _has_top_level_disjunction(conclusion)
        and not _has_top_level_relational_or_implication(conclusion)
        and not _has_top_level_control_flow(conclusion)
        and bool(_UNIVERSAL_HEAD_RE.match(conclusion))
    )
    has_lockstep = False
    if not _has_top_level_disjunction(conclusion) and not _has_top_level_control_flow(
        conclusion
    ):
        raw_conjs = _split_top_level_conjuncts(conclusion)
        # Reject the entire lockstep conclusion if any depth-0 `→`/`↔`/`∨`/`=`
        # or control-flow keyword appears outside a trailing unparenthesized
        # `∀`/`∃` binder introduced after a depth-0 `∧` (Lean 4 binds `↔`/`→`/
        # `∨`/`if`/`match`/`let` looser than `∧`).
        has_loose_op = False
        for c_idx, raw_c in enumerate(raw_conjs):
            if _has_top_level_control_flow(raw_c):
                has_loose_op = True
                break
            is_trailing_quant = c_idx > 0 and (
                _strip_leading_quantifier(raw_c, "∀", "forall") is not None
                or _strip_leading_quantifier(raw_c, "∃", "Exists") is not None
            )
            if not is_trailing_quant and (
                _has_top_level_disjunction(raw_c)
                or _has_top_level_relational_or_implication(raw_c)
            ):
                has_loose_op = True
                break
        if has_loose_op:
            raw_conjs = []
        pos_wf = False
        pos_ref_wf = False
        pos_beh = False
        pos_ref_beh = False
        pos_reaches_ub = False
        pos_ref_reaches_ub = False
        neg_ref_reaches_ub = False
        for conj in raw_conjs:
            body = _unwrap_outer_parens(conj)
            has_forall = False
            quant_binders: list[str] = []
            while True:
                unwrapped = _unwrap_outer_parens(body)
                if unwrapped != body:
                    body = unwrapped
                    continue
                fa = _strip_leading_quantifier(body, "∀", "forall")
                if fa is not None:
                    has_forall = True
                    q_b, body = fa
                    quant_binders.append(q_b)
                    continue
                ex = _strip_leading_quantifier(body, "∃", "Exists")
                if ex is not None:
                    q_b, body = ex
                    quant_binders.append(q_b)
                    continue
                break
            if _has_top_level_control_flow(body):
                continue
            if _NEGATION_HEAD_RE.match(body):
                if not _VACUOUS_HYP_RE.search(" ".join(quant_binders)):
                    if _REF_REACHES_UB_V2_RE.search(body):
                        neg_ref_reaches_ub = True
                continue
            if (
                has_forall
                or _has_top_level_disjunction(body)
                or _has_top_level_relational_or_implication(body)
            ):
                continue
            if _WF_V2_HEAD_RE.match(body):
                pos_wf = True
            if _REF_WF_V2_HEAD_RE.match(body):
                pos_ref_wf = True
            if _BEH_V2_HEAD_RE.match(body):
                pos_beh = True
            if _REF_BEH_V2_HEAD_RE.match(body):
                pos_ref_beh = True
            if _REACHES_UB_V2_HEAD_RE.match(body):
                pos_reaches_ub = True
            if _REF_REACHES_UB_V2_HEAD_RE.match(body):
                pos_ref_reaches_ub = True
        has_pos_lockstep = pos_wf and pos_ref_wf and pos_beh and pos_ref_beh
        has_neg_ub_lockstep = (
            pos_reaches_ub
            and pos_ref_reaches_ub
            and not pos_ref_wf
            and not neg_ref_reaches_ub
        )
        has_lockstep = has_pos_lockstep or has_neg_ub_lockstep
    if not (has_universal or has_lockstep):
        return (
            f"correspondence_theorem {thm_name!r} does not state a Profile v2 "
            "correspondence judgment (SafetyRefinementV2On, BiFaultEquivV2On, "
            "or polarity-matched V2 lockstep)"
        )
    if scope == "op_general":
        if not has_universal:
            return (
                f"correspondence_theorem {thm_name!r} cannot claim op_general "
                "(requires universal SafetyRefinementV2On or BiFaultEquivV2On)"
            )
        if thm_name not in op_general_allowlist:
            return (
                f"correspondence_theorem {thm_name!r} is not in "
                "OP_GENERAL_THEOREM_ALLOWLIST and cannot claim op_general"
            )
    return None


def _collect_theorem_header(lines: list[str], start_idx: int) -> str:
    """Collect a full theorem header stopping only at depth-0 `:=`/`where`."""
    header_parts: list[str] = []
    depth = 0
    for offset, h_line in enumerate(lines[start_idx:]):
        if offset > 0 and depth == 0 and _TOP_LEVEL_BOUNDARY_RE.match(h_line):
            break
        m = len(h_line)
        i = 0
        found_split = False
        while i < m:
            nxt_i = _skip_lean_literal(h_line, i)
            if nxt_i != i:
                i = nxt_i
                continue
            ch = h_line[i]
            if ch in _OPEN_BRACKETS:
                depth += 1
            elif ch in _CLOSE_BRACKETS and depth > 0:
                depth -= 1
            elif depth == 0:
                if ch == ":" and i + 1 < m and h_line[i + 1] == "=":
                    header_parts.append(h_line[:i])
                    found_split = True
                    break
                if h_line[i : i + 5] == "where":
                    prev_ok = i == 0 or not (
                        h_line[i - 1].isalnum() or h_line[i - 1] in "_'"
                    )
                    nxt_ok = i + 5 == m or not (
                        h_line[i + 5].isalnum() or h_line[i + 5] in "_'"
                    )
                    if prev_ok and nxt_ok:
                        header_parts.append(h_line[:i])
                        found_split = True
                        break
            i += 1
        if found_split:
            break
        header_parts.append(h_line)
    return " ".join(header_parts)


def _strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == "'" and i + 2 < n:
            # Skip Lean character literals (e.g. `'\"'`, `'\\''`, `'a'`) without
            # treating apostrophes in identifiers like `s'` as char literals.
            prev_ch = text[i - 1] if i > 0 else " "
            if not (prev_ch.isalnum() or prev_ch in "_'"):
                if nxt == "\\" and i + 3 < n and text[i + 3] == "'":
                    out.append(text[i : i + 4])
                    i += 4
                    continue
                if nxt != "\n" and nxt != "'" and text[i + 2] == "'":
                    out.append(text[i : i + 3])
                    i += 3
                    continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def collect_correspondence_theorems(
    anneal_root: Path,
) -> dict[str, str] | None:
    """Collect Profile v2 correspondence theorems and their type headers."""
    corr_dir = anneal_root / REL_CORRESPONDENCE_DIR
    if not corr_dir.is_dir() or corr_dir.is_symlink():
        return None
    theorems: dict[str, str] = {}
    for path in sorted(corr_dir.rglob("*.lean")):
        if path.is_symlink() or not path.is_file():
            continue
        if not _is_v2_correspondence_lean_file(corr_dir, path):
            continue
        stripped = _strip_lean_comments(path.read_text(encoding="utf-8"))
        # Stack of `(kind, parts)` where `kind` is "namespace", "section", or
        # "mutual". Only "namespace" frames contribute to qualified names so
        # `mutual ... end` and `section ... end` never strip an enclosing
        # namespace.
        scope_stack: list[tuple[str, list[str]]] = []
        lines = stripped.splitlines()
        for idx, line in enumerate(lines):
            m_open = _NS_OPEN_RE.match(line)
            if m_open:
                scope_stack.append(("namespace", m_open.group(1).split(".")))
                continue
            m_sec = _SECTION_OPEN_RE.match(line)
            if m_sec:
                sec_name = m_sec.group(1)
                scope_stack.append(
                    ("section", sec_name.split(".") if sec_name else [])
                )
                continue
            if _MUTUAL_OPEN_RE.match(line):
                scope_stack.append(("mutual", []))
                continue
            m_end = _SCOPE_END_RE.match(line)
            if m_end:
                end_name = m_end.group(1)
                if scope_stack:
                    if end_name is None:
                        # Bare `end` closes anonymous `mutual`/`section` scopes
                        # (or the innermost unnamed frame).
                        if scope_stack[-1][0] in ("mutual", "section") and not scope_stack[-1][1]:
                            scope_stack.pop()
                    else:
                        end_parts = end_name.split(".")
                        if scope_stack[-1][1] == end_parts:
                            scope_stack.pop()
                continue
            m_thm = _THEOREM_DECL_RE.match(line)
            if m_thm:
                decl_name = m_thm.group(1)
                prefix = [
                    seg
                    for kind, parts in scope_stack
                    if kind == "namespace"
                    for seg in parts
                ]
                full_name = ".".join(prefix + [decl_name]) if prefix else decl_name
                theorems[full_name] = _collect_theorem_header(lines, idx)
    return theorems


def _default_anneal_root() -> Path:
    return Path(__file__).resolve().parent.parent


def load_v2_coverage_fragments(
    anneal_root: Path,
    *,
    op_general_allowlist: frozenset[str] = OP_GENERAL_THEOREM_ALLOWLIST,
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Load and validate all additive `v2_coverage/<Cluster>/<op>.json` files."""
    v2_dir = anneal_root / REL_V2_DIR
    errors: list[str] = []
    fragments: dict[str, dict[str, Any]] = {}

    if v2_dir.is_symlink() or not v2_dir.is_dir():
        return {}, [f"missing or symlinked V2Coverage directory: {v2_dir}"]

    tier_b_dir = anneal_root / REL_TIER_B_FIXTURES_DIR
    known_fixture_ids: set[str] | None = None
    if tier_b_dir.is_dir() and not tier_b_dir.is_symlink():
        known_fixture_ids = {
            p.stem for p in tier_b_dir.glob("*.json") if not p.is_symlink()
        }
    known_theorems = collect_correspondence_theorems(anneal_root)

    json_files: list[Path] = []
    for entry in sorted(v2_dir.iterdir()):
        if entry.is_symlink():
            errors.append(f"{entry.name}: symlinks are forbidden in V2Coverage")
            continue
        if entry.is_file():
            if entry.name != "README.md":
                errors.append(
                    f"{entry.name}: unexpected top-level file in V2Coverage"
                )
            continue
        if not entry.is_dir():
            errors.append(f"{entry.name}: unexpected non-directory entry")
            continue
        if entry.name not in VALID_CLUSTERS:
            errors.append(
                f"{entry.name}: unknown cluster {entry.name!r} "
                f"(expected one of {sorted(VALID_CLUSTERS)})"
            )
            continue
        for child in sorted(entry.iterdir()):
            rel = child.relative_to(v2_dir)
            if child.is_symlink():
                errors.append(
                    f"{rel.as_posix()}: symlinks are forbidden in V2Coverage"
                )
                continue
            if not child.is_file() or child.suffix != ".json":
                errors.append(
                    f"{rel.as_posix()}: expected <Cluster>/<op>.json layout"
                )
                continue
            json_files.append(child)

    if not json_files and not errors:
        return {}, [f"no V2Coverage fragment files found under {v2_dir}"]

    for path in json_files:
        rel = path.relative_to(v2_dir)
        cluster_dir, filename = rel.parts
        stem = path.stem
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except Exception as exc:
            errors.append(f"{rel.as_posix()}: invalid JSON: {exc}")
            continue
        if not isinstance(data, dict):
            errors.append(f"{rel.as_posix()}: top-level value must be an object")
            continue
        unknown_keys = sorted(set(data.keys()) - ALLOWED_KEYS)
        if unknown_keys:
            errors.append(
                f"{rel.as_posix()}: unexpected schema keys {unknown_keys}"
            )
            continue
        sv = data.get("schema_version")
        if isinstance(sv, bool) or sv != SCHEMA_VERSION:
            errors.append(
                f"{rel.as_posix()}: expected schema_version={SCHEMA_VERSION}, "
                f"got {sv!r}"
            )
            continue
        cluster = data.get("cluster")
        if cluster != cluster_dir:
            errors.append(
                f"{rel.as_posix()}: cluster {cluster!r} does not match "
                f"directory {cluster_dir!r}"
            )
        op = data.get("op")
        if not isinstance(op, str) or not OP_ID_RE.fullmatch(op):
            errors.append(f"{rel.as_posix()}: invalid op id {op!r}")
            continue
        if op != stem:
            errors.append(
                f"{rel.as_posix()}: op id {op!r} must match filename {filename!r}"
            )
        if op in fragments:
            errors.append(f"{rel.as_posix()}: duplicate op id {op!r}")
            continue
        status = data.get("status")
        if status not in VALID_STATUSES:
            errors.append(f"{rel.as_posix()}: invalid status {status!r}")
            continue
        if "litmus_fixture_id" in data and data["litmus_fixture_id"] is not None:
            litmus_id = data["litmus_fixture_id"]
            if not isinstance(litmus_id, str) or not litmus_id.strip():
                errors.append(
                    f"{rel.as_posix()}: litmus_fixture_id must be a non-empty "
                    "string when present"
                )
            elif known_fixture_ids is None:
                errors.append(
                    f"{rel.as_posix()}: missing or symlinked "
                    f"{REL_TIER_B_FIXTURES_DIR.as_posix()}/ required to "
                    f"validate litmus_fixture_id {litmus_id!r}"
                )
            elif litmus_id not in known_fixture_ids:
                errors.append(
                    f"{rel.as_posix()}: litmus_fixture_id {litmus_id!r} not found "
                    f"under {REL_TIER_B_FIXTURES_DIR.as_posix()}"
                )
        notes = data.get("notes")
        if notes is not None and not isinstance(notes, str):
            errors.append(f"{rel.as_posix()}: notes must be a string")
        if status == "CORRESPONDED_V2":
            scope = data.get("correspondence_scope")
            if scope not in VALID_SCOPES:
                errors.append(
                    f"{rel.as_posix()}: CORRESPONDED_V2 requires "
                    f"correspondence_scope in {sorted(VALID_SCOPES)}, "
                    f"got {scope!r}"
                )
            thm = data.get("correspondence_theorem")
            if not isinstance(thm, str) or not thm.strip():
                errors.append(
                    f"{rel.as_posix()}: CORRESPONDED_V2 requires non-empty "
                    "correspondence_theorem"
                )
            elif known_theorems is None:
                errors.append(
                    f"{rel.as_posix()}: missing or symlinked "
                    f"{REL_CORRESPONDENCE_DIR.as_posix()}/ required to "
                    f"validate correspondence_theorem {thm!r}"
                )
            elif thm not in known_theorems:
                errors.append(
                    f"{rel.as_posix()}: correspondence_theorem {thm!r} not found "
                    "in Profile v2 correspondence modules under "
                    f"{REL_CORRESPONDENCE_DIR.as_posix()}/Anneal/"
                )
            elif scope in VALID_SCOPES:
                scope_err = _validate_theorem_scope(
                    thm,
                    known_theorems[thm],
                    scope,
                    op_general_allowlist=op_general_allowlist,
                )
                if scope_err is not None:
                    errors.append(f"{rel.as_posix()}: {scope_err}")
            if "issue" in data:
                issue = data.get("issue")
                if not isinstance(issue, str) or not ISSUE_URL_RE.fullmatch(issue):
                    errors.append(
                        f"{rel.as_posix()}: invalid optional issue URL {issue!r}"
                    )
        else:
            if "correspondence_theorem" in data:
                errors.append(
                    f"{rel.as_posix()}: UNBRIDGED_V2 must not set "
                    "correspondence_theorem"
                )
            if "correspondence_scope" in data:
                errors.append(
                    f"{rel.as_posix()}: UNBRIDGED_V2 must not set "
                    "correspondence_scope"
                )
            issue = data.get("issue")
            if not isinstance(issue, str) or not ISSUE_URL_RE.fullmatch(issue):
                errors.append(
                    f"{rel.as_posix()}: UNBRIDGED_V2 requires public issue URL "
                    f"matching {ISSUE_URL_RE.pattern}, got {issue!r}"
                )
        fragments[op] = data

    return fragments, errors


def _load_base_fragments_from_git(
    anneal_root: Path, base_ref: str
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Load `v2_coverage/<Cluster>/<op>.json` entries at `base_ref`."""
    if not base_ref or not base_ref.strip() or base_ref.strip().startswith("-"):
        return {}, [f"monotonic: invalid base_ref {base_ref!r}"]
    top_res = subprocess.run(
        ["git", "-C", str(anneal_root), "rev-parse", "--show-toplevel"],
        capture_output=True,
        text=True,
        check=False,
    )
    if top_res.returncode != 0:
        return {}, [f"monotonic: not inside a git repo: {anneal_root}"]
    repo_root = Path(top_res.stdout.strip()).resolve()
    try:
        rel_v2 = (anneal_root.resolve() / REL_V2_DIR).relative_to(repo_root).as_posix()
    except ValueError:
        return {}, [
            f"monotonic: {REL_V2_DIR.as_posix()} is outside git repo {repo_root}"
        ]
    verify_res = subprocess.run(
        [
            "git",
            "-C",
            str(repo_root),
            "rev-parse",
            "--verify",
            "--quiet",
            f"{base_ref}^{{commit}}",
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    if verify_res.returncode != 0:
        return {}, [f"monotonic: invalid base_ref {base_ref!r}"]
    base_sha = verify_res.stdout.strip()
    if not re.fullmatch(r"[0-9a-f]{40}(?:[0-9a-f]{24})?", base_sha):
        return {}, [f"monotonic: unexpected resolved commit SHA {base_sha!r} for {base_ref!r}"]
    ls_res = subprocess.run(
        [
            "git",
            "-C",
            str(repo_root),
            "ls-tree",
            "-r",
            "--name-only",
            base_sha,
            "--",
            rel_v2,
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    if ls_res.returncode != 0:
        return {}, [f"monotonic: git ls-tree failed for {base_ref!r} ({base_sha})"]
    base_frags: dict[str, dict[str, Any]] = {}
    base_errors: list[str] = []
    for rel_path in ls_res.stdout.splitlines():
        if not rel_path.endswith(".json"):
            continue
        show_res = subprocess.run(
            ["git", "-C", str(repo_root), "show", f"{base_sha}:{rel_path}"],
            capture_output=True,
            text=True,
            check=False,
        )
        if show_res.returncode != 0:
            base_errors.append(
                f"monotonic: git show failed for {base_ref}:{rel_path}"
            )
            continue
        try:
            obj = json.loads(show_res.stdout)
        except json.JSONDecodeError as exc:
            base_errors.append(
                f"monotonic: invalid JSON in base {base_ref}:{rel_path}: {exc}"
            )
            continue
        if not isinstance(obj, dict) or not isinstance(obj.get("op"), str) or not obj["op"]:
            base_errors.append(
                f"monotonic: missing string op in base {base_ref}:{rel_path}"
            )
            continue
        base_frags[obj["op"]] = obj
    return base_frags, base_errors


def check_v2_coverage_monotonic(
    anneal_root: Path,
    base_ref: str,
    *,
    id_waivers: tuple[str, ...] = (),
    status_waivers: tuple[str, ...] = (),
) -> list[str]:
    """Fail closed on deleted fragments or `CORRESPONDED_V2` downgrades."""
    cur_frags, errors = load_v2_coverage_fragments(anneal_root)
    if errors:
        return errors
    base_frags, base_errors = _load_base_fragments_from_git(anneal_root, base_ref)
    if base_errors:
        return base_errors
    id_waiver_set = set(id_waivers)
    status_waiver_set = set(status_waivers)
    for op, base_entry in sorted(base_frags.items()):
        if op not in cur_frags:
            if op not in id_waiver_set:
                errors.append(
                    f"monotonic-ids: V2Coverage fragment {op!r} removed vs "
                    f"{base_ref} without waiver"
                )
            continue
        if (
            base_entry.get("status") == "CORRESPONDED_V2"
            and cur_frags[op].get("status") != "CORRESPONDED_V2"
            and op not in status_waiver_set
        ):
            errors.append(
                f"monotonic-status: V2Coverage fragment {op!r} regressed from "
                f"CORRESPONDED_V2 to {cur_frags[op].get('status')!r} vs "
                f"{base_ref} without waiver"
            )
        if (
            base_entry.get("correspondence_scope") == "op_general"
            and cur_frags[op].get("correspondence_scope") != "op_general"
            and op not in status_waiver_set
        ):
            errors.append(
                f"monotonic-scope: V2Coverage fragment {op!r} regressed from "
                f"op_general to {cur_frags[op].get('correspondence_scope')!r} "
                f"vs {base_ref} without waiver"
            )
    return errors


def summarize_fragments(fragments: dict[str, dict[str, Any]]) -> dict[str, Any]:
    """Compute per-cluster, per-scope, and total status counts."""
    status_counts: Counter[str] = Counter()
    scope_counts: Counter[str] = Counter()
    by_cluster: dict[str, dict[str, int]] = {}
    for entry in fragments.values():
        st = str(entry["status"])
        cl = str(entry["cluster"])
        status_counts[st] += 1
        if st == "CORRESPONDED_V2":
            scope_counts[str(entry.get("correspondence_scope", "unknown"))] += 1
        bucket = by_cluster.setdefault(
            cl, {"CORRESPONDED_V2": 0, "UNBRIDGED_V2": 0}
        )
        bucket[st] += 1
    return {
        "schema_version": SCHEMA_VERSION,
        "total": len(fragments),
        "corresponded_v2": status_counts["CORRESPONDED_V2"],
        "corresponded_v2_by_scope": {
            "canary_witness": scope_counts["canary_witness"],
            "op_general": scope_counts["op_general"],
        },
        "unbridged_v2": status_counts["UNBRIDGED_V2"],
        "by_cluster": dict(sorted(by_cluster.items())),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate additive Profile v2 correspondence coverage fragments."
    )
    parser.add_argument(
        "--anneal-root",
        type=Path,
        default=_default_anneal_root(),
        help="Path to the anneal repository root.",
    )
    parser.add_argument(
        "--check-monotonic",
        metavar="BASE_REF",
        default=None,
        help="Reject deleted fragment IDs or CORRESPONDED_V2 regressions vs BASE_REF.",
    )
    parser.add_argument(
        "--allow-id-waiver",
        action="append",
        default=[],
        help="Fragment op ID waived from deletion check.",
    )
    parser.add_argument(
        "--allow-status-waiver",
        action="append",
        default=[],
        help="Fragment op ID waived from CORRESPONDED_V2 regression check.",
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional path to write the JSON summary report.",
    )
    args = parser.parse_args(argv)
    root = Path(os.path.abspath(args.anneal_root))

    fragments, errors = load_v2_coverage_fragments(root)
    if not errors and args.check_monotonic is not None:
        errors.extend(
            check_v2_coverage_monotonic(
                root,
                args.check_monotonic,
                id_waivers=tuple(args.allow_id_waiver),
                status_waivers=tuple(args.allow_status_waiver),
            )
        )
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    summary = summarize_fragments(fragments)
    print(
        f"V2Coverage OK: {summary['total']} fragments "
        f"({summary['corresponded_v2']} CORRESPONDED_V2, "
        f"{summary['unbridged_v2']} UNBRIDGED_V2)"
    )
    if args.json_out is not None:
        out_path = Path(os.path.abspath(args.json_out))
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(
            json.dumps(summary, indent=2) + "\n", encoding="utf-8"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
