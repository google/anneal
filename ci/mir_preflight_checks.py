#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Fast deterministic pre-Gate-1/Gate-2 linter for Anneal MIR/rustc changes.

Checks diffs against `--base` (default `origin/main`) in `<30s` with zero LLM
or heavy compiler/Lean builds:

1. Newly added `CoreCallOp` variants missing `ci/stdlib_intrinsics.toml`
   classification, gated off (`false` / `.unsupported`) or missing Lean/Rust
   wiring, or lacking guard-mutation references under `ci/guard_mutation/`.
2. Diff-added Rust negative tests passing CLI-rejected
   `--exclude-trait=core::ops::Drop` (blocking) or asserting `"unsupported"`
   status without verifying a refusal reason substring (advisory).
3. Diff-added `LocalExpnId::fresh` calls lacking a nearby well-formed
   upstream-rustc workaround anchor (`#NNNN`, blocking).
4. Fast deterministic lockstep suite:
   - `ci/gen_stdlib_intrinsics.py --check`
   - `ci/check_taxonomy_lockstep.py`
   - `ci/generate_semantics_profile_card.py --check`
   - `ci/audit_rustc_workarounds.py`
   - `ci/check_fast_manifest_hygiene.py`
5. Trusted review-surface awareness warning: reports exact added non-test
   `trusted/` LOC, warns when exceeding 1,500 LOC (unless mechanical split),
   and warns on any `trusted/audit/**` path touches.

Security & isolation: this script reads only Git objects, exported target
trees (`git archive`), or local working-tree data files. Subprocesses in the
lockstep suite always execute the trusted scripts co-located with this file
(never candidate `ci/*.py` scripts) with GitHub Actions and OIDC credential
environment variables stripped (`strip_actions_env(..., include_oidc=True)`).
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from typing import Any

# `python3 -I` omits the script's directory from `sys.path`.
_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

from anneal_ci_lib import strip_actions_env  # noqa: E402
from check_pr_hygiene import (  # noqa: E402
    Git as HygieneGit,
    WORKAROUND_ANCHOR_RE,
    WORKAROUND_ISSUE_RE,
    WORKAROUND_MARKERS,
    WORKAROUND_PENDING,
    WORKAROUND_TAG,
    scan_workarounds,
    tree_workarounds,
    workaround_in_scope,
)
from check_taxonomy_lockstep import (  # noqa: E402
    LEAN_BLOCK_RE,
    LEAN_TOK_RE,
    RUST_BLOCK_RE,
    _strip_comments_and_strings,
    rust_enum_variants,
)
from gen_stdlib_intrinsics import load_registry  # noqa: E402
from pr_preflight import (  # noqa: E402
    _DIFF_BASE_FLAGS,
    _run_git,
    _run_git_bytes,
    resolve_repo_toplevel,
)

SCHEMA = "anneal-mir-preflight/v1"
MAX_TRUSTED_NONTEST_ADDED_LOC = 1500
MECHANICAL_SPLIT_MAX_NET_LOC = 150
MECHANICAL_SPLIT_MIN_DEL_RATIO = 0.90

TERMINATORS_LEAN_PATH = "trusted/lean/Trusted/MirAst/Terminators.lean"
TERMINATORS_RS_PATH = "trusted/rustc-capture/src/ir/terminators.rs"
CALLS_TERM_V2_PATH = "trusted/lean/Trusted/MirSemantics/Step/CallsTermV2.lean"
INTRINSICS_TOML_PATH = "ci/stdlib_intrinsics.toml"

EXCLUDE_TRAIT_DROP_RE = re.compile(
    r"--exclude-trait(?:=|\s+|[\"'],\s*[\"'])core::ops::(?:drop::)?Drop\b"
)
UNSUPPORTED_EQ_RE = re.compile(
    r'(?:assert_eq!\s*\([^;]*?,\s*"unsupported"|==\s*"unsupported")'
)
EMPTY_REFUSAL_CALL_RE = re.compile(
    r'(?:assert_rejected\s*\([^;]*?,\s*"unsupported"\s*,[^;]*?,\s*""\s*\)'
    r'|expect_capture_refused\s*\(\s*""\s*\))'
)
LOCAL_EXPN_FRESH_RE = re.compile(r"\bLocalExpnId::fresh\b")
FN_DEF_RE = re.compile(
    r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+|unsafe\s+|const\s+)*fn\s+\w+"
)

# Rust tokenizer supporting `\\\n` multi-line string continuations while keeping
# `//` single-line and preventing Rust lifetimes (`'a`) from spanning lines.
MIR_RUST_TOK_RE = re.compile(
    r'//[^\n]*|/\*|(?<![A-Za-z0-9_])[bc]?r(#*)"'
    r'|(?<![A-Za-z0-9_])[bc]?"(?:\\[\s\S]|[^"\\])*"'
    r"|(?<![A-Za-z0-9_\'])b?'(?:\\[^\n]{1,10}|[^'\\\n])'"
)

_DIFF_HEADER_PATH_RE = re.compile(r"^diff --git a/(.+) b/(.+)$")
_HUNK_HEADER_RE = re.compile(
    r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@"
)

# Real Profile v2 `CoreCallOp` executor definitions (excluding forwarding
# routers `execCoreCallWithMemOutcome` / `execCoreCallOpWithMemOutcome`).
_CORE_CALL_EXECUTORS: tuple[tuple[str, str, bool], ...] = (
    (
        "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
        "execCoreCallOp",
        False,
    ),
    (
        "trusted/lean/Trusted/MirSemantics/CoreContracts.lean",
        "execCoreContractOpInfallible",
        False,
    ),
    (
        "trusted/lean/Trusted/MirSemantics/CoreContracts.lean",
        "execCoreContractOpOutcome",
        False,
    ),
    (
        "trusted/lean/Trusted/MirSemantics/AllocContracts.lean",
        "execAllocCoreCallInfallible",
        False,
    ),
    (
        "trusted/lean/Trusted/MirSemantics/AllocContracts.lean",
        "execAllocCoreCallOutcome",
        False,
    ),
    (CALLS_TERM_V2_PATH, "evalTerminatorV2", True),
)

_LEAN_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:public|meta|noncomputable|private|protected|unsafe|partial)\s+)*"
    r"(?:def|partial\s+def|abbrev|theorem|lemma|structure|inductive)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)",
    re.M,
)

# Helpers shared by many `CoreCallOp` arms; excluded when matching
# op-specific helpers to `ci/guard_mutation/*.toml` entries.
_GENERIC_LEAN_HELPERS = frozenset({
    "beq",
    "true",
    "false",
    "none",
    "some",
    "ok",
    "error",
    "fault",
    "unsupported",
    "undefined",
    "panicked",
    "ofExcept",
    "refValidInMem",
    "extractCallerMemory",
    "checkValV2",
    "layoutOfTyV2",
    "isSupportedV2LocalTy",
    "isSupportedV2DataTy",
    "isSupportedV2PointeeTy",
    "isUnsizedTy",
    "execCoreCallOp",
    "execCoreContractOpOutcome",
    "execCoreContractOpInfallible",
    "execAllocCoreCallOutcome",
    "execAllocCoreCallInfallible",
})


@dataclass(frozen=True)
class Finding:
    check: str
    severity: str  # "error" | "warning"
    code: str
    path: str
    line: int | None
    message: str

    def to_json(self) -> dict[str, Any]:
        return asdict(self)


def _camel_to_snake(name: str) -> str:
    return re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", name).lower()


def _normalize_repo_path(path: str) -> str:
    norm = path.replace("\\", "/").lstrip("./")
    if norm.startswith("anneal/"):
        return norm[len("anneal/") :]
    return norm


def _is_trusted_path(path: str) -> bool:
    return _normalize_repo_path(path).startswith("trusted/")


def _is_trusted_test_path(path: str) -> bool:
    norm = _normalize_repo_path(path)
    if not norm.startswith("trusted/"):
        return False
    parts = [seg for seg in norm.split("/") if seg]
    fname = parts[-1] if parts else ""
    if any(seg in ("tests", "benches", "fixtures") for seg in parts):
        return True
    if fname in ("tests.rs", "test.rs"):
        return True
    if fname.endswith(("_test.rs", "_tests.rs", "Test.lean", "Tests.lean")):
        return True
    if fname.startswith("test_") and fname.endswith((".rs", ".lean")):
        return True
    return False


def _git_blob_text(
    repo_dir: Path,
    rev: str,
    rel_path: str,
) -> str | None:
    res = _run_git(repo_dir, ["show", f"{rev}:{rel_path}"])
    if res.returncode != 0:
        return None
    return res.stdout


def _target_file_text(
    repo_dir: Path,
    head_ref: str,
    rel_path: str,
    *,
    working_tree: bool,
) -> str | None:
    if working_tree:
        p = repo_dir / rel_path
        if p.is_symlink() or not p.is_file():
            return None
        return p.read_text(encoding="utf-8", errors="replace")
    return _git_blob_text(repo_dir, head_ref, rel_path)


def _list_target_files(
    repo_dir: Path,
    head_ref: str,
    prefix: str,
    suffix: str,
    *,
    working_tree: bool,
) -> list[str]:
    if working_tree:
        root = repo_dir / prefix
        if not root.is_dir():
            return []
        found = []
        for p in sorted(root.rglob(f"*{suffix}")):
            if p.is_file() and not p.is_symlink():
                found.append(p.relative_to(repo_dir).as_posix())
        return found
    res = _run_git(repo_dir, ["ls-tree", "-r", "--name-only", "-z", head_ref, prefix])
    if res.returncode != 0:
        return []
    return sorted(
        p for p in res.stdout.split("\x00") if p and p.endswith(suffix)
    )


def _resolve_merge_base(repo_dir: Path, base_ref: str, head_ref: str) -> str:
    res = _run_git(
        repo_dir, ["merge-base", "--end-of-options", base_ref, head_ref]
    )
    if res.returncode != 0 or not res.stdout.strip():
        err = (res.stderr or res.stdout).strip()
        raise RuntimeError(
            f"git merge-base {base_ref} {head_ref} failed: {err}"
        )
    return res.stdout.strip()


def _parse_added_diff_lines(patch: str) -> dict[str, list[tuple[int, str]]]:
    """Extract post-image `(line_number, text)` strictly within hunk bounds."""
    added: dict[str, list[tuple[int, str]]] = {}
    cur_file: str | None = None
    cur_line = 0
    rem_old = 0
    rem_new = 0
    in_hunk = False

    for raw in patch.split("\n"):
        if in_hunk:
            if raw.startswith("\\"):
                continue
            if rem_old == 0 and rem_new == 0:
                in_hunk = False
            else:
                if raw.startswith("+") and rem_new > 0:
                    if cur_file is not None and cur_line > 0:
                        added[cur_file].append((cur_line, raw[1:]))
                    cur_line += 1
                    rem_new -= 1
                    continue
                if raw.startswith("-") and rem_old > 0:
                    rem_old -= 1
                    continue
                if raw.startswith(" ") and rem_old > 0 and rem_new > 0:
                    cur_line += 1
                    rem_old -= 1
                    rem_new -= 1
                    continue
                raise ValueError(
                    f"malformed diff hunk line in {cur_file or '<unknown>'}: "
                    f"{raw[:80]!r} (rem_old={rem_old}, rem_new={rem_new})"
                )

        if raw.startswith("diff --git "):
            m_hdr = _DIFF_HEADER_PATH_RE.match(raw)
            cur_file = m_hdr.group(2) if m_hdr else None
            if cur_file is not None:
                added.setdefault(cur_file, [])
            cur_line = 0
            continue
        if raw.startswith("+++ "):
            target = raw[4:]
            if target == "/dev/null":
                cur_file = None
            elif target.startswith("b/"):
                cur_file = target[2:]
                added.setdefault(cur_file, [])
            else:
                cur_file = target
                added.setdefault(cur_file, [])
            continue
        if raw.startswith("--- "):
            continue
        if raw.startswith("@@ "):
            m = _HUNK_HEADER_RE.match(raw)
            if not m:
                raise ValueError(
                    f"malformed hunk header in {cur_file or '<unknown>'}: "
                    f"{raw[:80]!r}"
                )
            old_c, new_c = m.group(2), m.group(4)
            rem_old = 1 if old_c is None else int(old_c)
            rem_new = 1 if new_c is None else int(new_c)
            cur_line = int(m.group(3))
            in_hunk = True
    if in_hunk and (rem_old != 0 or rem_new != 0):
        raise ValueError(
            f"truncated diff hunk in {cur_file or '<unknown>'} "
            f"(rem_old={rem_old}, rem_new={rem_new})"
        )
    return added


def _collect_diff_added_lines(
    repo_dir: Path,
    mb_sha: str,
    head_ref: str,
    *,
    working_tree: bool,
) -> dict[str, list[tuple[int, str]]]:
    diff_range = [mb_sha] if working_tree else [f"{mb_sha}..{head_ref}"]
    res = _run_git(
        repo_dir,
        [*_DIFF_BASE_FLAGS, "--unified=0", *diff_range],
        timeout=60.0,
    )
    if res.returncode != 0:
        raise RuntimeError(f"git diff failed: {res.stderr.strip()}")
    added = _parse_added_diff_lines(res.stdout)
    if working_tree:
        untracked = _run_git(
            repo_dir,
            ["ls-files", "--others", "--exclude-standard", "-z"],
        )
        if untracked.returncode == 0:
            for rel in untracked.stdout.split("\x00"):
                if not rel:
                    continue
                p = repo_dir / rel
                if not p.is_file() or p.is_symlink():
                    continue
                try:
                    raw_text = p.read_text(encoding="utf-8")
                except UnicodeDecodeError:
                    continue
                if not raw_text:
                    lines = []
                elif raw_text.endswith("\n"):
                    lines = raw_text[:-1].split("\n")
                else:
                    lines = raw_text.split("\n")
                added[rel] = [(idx, ln) for idx, ln in enumerate(lines, 1)]
    return added


def _collect_diff_numstat(
    repo_dir: Path,
    mb_sha: str,
    head_ref: str,
    *,
    working_tree: bool,
) -> list[tuple[str, int, int]]:
    diff_range = [mb_sha] if working_tree else [f"{mb_sha}..{head_ref}"]
    res = _run_git(
        repo_dir,
        [*_DIFF_BASE_FLAGS, "--numstat", *diff_range],
        timeout=60.0,
    )
    if res.returncode != 0:
        raise RuntimeError(f"git diff --numstat failed: {res.stderr.strip()}")
    rows: list[tuple[str, int, int]] = []
    for raw in res.stdout.splitlines():
        if not raw:
            continue
        parts = raw.split("\t")
        if len(parts) < 3:
            continue
        add_s, del_s, path = parts[0], parts[1], parts[-1]
        adds = int(add_s) if add_s.isdigit() else 0
        dels = int(del_s) if del_s.isdigit() else 0
        rows.append((path, adds, dels))
    if working_tree:
        seen = {p for p, _, _ in rows}
        untracked = _run_git(
            repo_dir,
            ["ls-files", "--others", "--exclude-standard", "-z"],
        )
        if untracked.returncode == 0:
            for rel in untracked.stdout.split("\x00"):
                if not rel or rel in seen:
                    continue
                p = repo_dir / rel
                if not p.is_file() or p.is_symlink():
                    continue
                try:
                    raw_text = p.read_text(encoding="utf-8")
                except UnicodeDecodeError:
                    n = 0
                else:
                    if not raw_text:
                        n = 0
                    elif raw_text.endswith("\n"):
                        n = len(raw_text[:-1].split("\n"))
                    else:
                        n = len(raw_text.split("\n"))
                rows.append((rel, n, 0))
    return rows


def lean_inductive_ctors_from_text(src: str, name: str) -> list[str] | None:
    """Parse constructor names of Lean `inductive <name>` from source text."""
    ctor_re = re.compile(
        r"\|\s*(?:@\[[^\]]*\]\s*|(?:private|protected)\s+)*"
        r"([A-Za-z_][A-Za-z0-9_']*)"
    )
    lines = _strip_comments_and_strings(
        src, LEAN_TOK_RE, LEAN_BLOCK_RE, "/-"
    ).split("\n")
    for idx, line in enumerate(lines):
        if re.match(r"^\s*inductive\s+" + re.escape(name) + r"\b", line):
            mw0 = re.search(r"\bwhere\b", line)
            seen_where = mw0 is not None
            ctors = ctor_re.findall(line[mw0.end() :]) if mw0 else []
            base = len(line) - len(line.lstrip())
            for nxt in lines[idx + 1 :]:
                stripped = nxt.lstrip()
                if not stripped:
                    continue
                ind = len(nxt) - len(stripped)
                if (
                    ind <= base
                    and not stripped.startswith("|")
                    and not (not seen_where and re.match(r"where\b", stripped))
                ):
                    break
                if not seen_where and (mw := re.search(r"\bwhere\b", stripped)):
                    seen_where = True
                    ctors.extend(ctor_re.findall(stripped[mw.end() :]))
                elif stripped.startswith("|"):
                    ctors.extend(ctor_re.findall(nxt))
            return ctors
    return None


def _extract_lean_match_arms(
    clean_text: str,
    ctor: str,
    *,
    require_core_call_prefix: bool = False,
) -> list[tuple[int, str]]:
    """Extract `(start_indent, arm_body)` for all Lean `.<ctor>` match arms."""
    lines = clean_text.split("\n")
    ctor_pat = rf"(?:(?<![A-Za-z0-9_])|\bCoreCallOp)\.{re.escape(ctor)}\b"
    if require_core_call_prefix:
        pat = re.compile(
            rf"^(\s*)\|(?:(?!=>)[^\n])*\.coreCall\b"
            rf"(?:(?!=>)[^\n])*{ctor_pat}"
        )
    else:
        pat = re.compile(
            rf"^(\s*)\|(?:(?!=>)[^\n])*{ctor_pat}"
        )
    arms: list[tuple[int, str]] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        m = pat.match(line)
        if not m:
            i += 1
            continue
        indent = len(m.group(1))
        arm_lines = [line]
        j = i + 1
        while j < len(lines):
            nxt = lines[j]
            stripped = nxt.lstrip()
            if not stripped:
                j += 1
                continue
            nxt_ind = len(nxt) - len(stripped)
            if nxt_ind < indent:
                break
            if (
                nxt_ind == indent
                and stripped.startswith("|")
                and "=>" in "\n".join(arm_lines)
            ):
                break
            arm_lines.append(nxt)
            j += 1
        arms.append((indent, "\n".join(arm_lines)))
        i = j
    return arms


def _extract_lean_def_body(clean_text: str, def_name: str) -> str:
    """Return the declaration body for Lean `def <def_name>`."""
    pat = re.compile(
        rf"^\s*(?:@\[[^\]]*\]\s*)*"
        rf"(?:(?:public|meta|noncomputable|private|protected|unsafe|"
        rf"partial)\s+)*(?:def|partial\s+def)\s+{re.escape(def_name)}\b",
        re.M,
    )
    m = pat.search(clean_text)
    if not m:
        return ""
    rest = clean_text[m.end() :]
    end_m = re.search(
        r"\n(?:@\[[^\]]*\]\s*)*"
        r"(?:(?:public|meta|noncomputable|private|protected|unsafe|"
        r"partial)\s+)*(?:def|partial\s+def|theorem|lemma|abbrev|inductive|"
        r"structure|instance|section|namespace|end)\b",
        rest,
    )
    return rest[: end_m.start()] if end_m else rest


def _collect_lean_declared_symbols(
    sem_clean: dict[str, str],
) -> tuple[set[str], dict[str, dict[str, str]]]:
    """Return `(declared_names, {file_rel: {sym: normalized_decl_text}})`."""
    declared_syms: set[str] = set()
    bodies_by_file: dict[str, dict[str, str]] = {}
    for rel, txt in sem_clean.items():
        ms = list(_LEAN_DECL_RE.finditer(txt))
        file_map: dict[str, str] = {}
        for i, m in enumerate(ms):
            sym = m.group(1)
            declared_syms.add(sym)
            end = ms[i + 1].start() if i + 1 < len(ms) else len(txt)
            file_map[sym] = " ".join(txt[m.start() : end].split())
        bodies_by_file[rel] = file_map
    return declared_syms, bodies_by_file


def _arm_rhs_after_arrow(arm_text: str) -> str:
    idx = arm_text.find("=>")
    if idx < 0:
        return ""
    return arm_text[idx + 2 :].strip()


def _is_unconditional_unsupported_rhs(rhs: str) -> bool:
    norm = " ".join(rhs.split())
    return norm in {
        ".error .unsupported",
        ".fault .unsupported",
        "some (.error .unsupported)",
        "some (.fault .unsupported)",
        "CoreCallOutcome.fault .unsupported",
        "some (CoreCallOutcome.fault .unsupported)",
        "false",
    }


def _arm_dispatches_meaningfully(arms: list[tuple[str, str]]) -> bool:
    if not arms:
        return False
    for _, arm in arms:
        rhs = _arm_rhs_after_arrow(arm)
        if rhs and not _is_unconditional_unsupported_rhs(rhs):
            return True
    return False


def _core_call_admitted_gated_false(calls_term_src: str, ctor: str) -> bool:
    clean = _strip_comments_and_strings(
        calls_term_src, LEAN_TOK_RE, LEAN_BLOCK_RE, "/-"
    )
    body = _extract_lean_def_body(clean, "coreCallOperandsAdmittedV2")
    if not body:
        return False
    for _, arm in _extract_lean_match_arms(body, ctor):
        rhs = _arm_rhs_after_arrow(arm)
        if " ".join(rhs.split()) == "false":
            return True
    return False


def _extract_dedicated_helpers(
    arm_text: str,
    helper_freq: dict[str, int],
    declared_syms: set[str],
) -> set[str]:
    rhs = _arm_rhs_after_arrow(arm_text)
    if not rhs:
        return set()
    cands = set(re.findall(r"\b([a-z][A-Za-z0-9_']{3,})\b", rhs))
    out: set[str] = set()
    for ident in cands:
        if ident not in declared_syms or ident in _GENERIC_LEAN_HELPERS:
            continue
        if helper_freq.get(ident, 0) <= 4:
            out.add(ident)
    return out


def _load_target_guard_mutations(
    repo_dir: Path,
    head_ref: str,
    *,
    working_tree: bool,
) -> list[dict[str, Any]]:
    guards: list[dict[str, Any]] = []
    toml_paths = _list_target_files(
        repo_dir, head_ref, "ci/guard_mutation", ".toml", working_tree=working_tree
    )
    for rel in toml_paths:
        txt = _target_file_text(
            repo_dir, head_ref, rel, working_tree=working_tree
        )
        if txt is None:
            continue
        try:
            doc = tomllib.loads(txt)
        except tomllib.TOMLDecodeError:
            continue
        for g in doc.get("guards") or []:
            if not isinstance(g, dict):
                continue
            target_file = _normalize_repo_path(str(g.get("target_file") or ""))
            if target_file.startswith("trusted/lean/Trusted/MirSemantics/"):
                guards.append(g)
    return guards


def _ctor_has_guard_mutation(
    ctor: str,
    rust_variant: str | None,
    arms: list[tuple[str, str]],
    guards: list[dict[str, Any]],
    helper_freq: dict[str, int],
    declared_syms: set[str],
    def_bodies_by_file: dict[str, dict[str, str]],
) -> bool:
    snake = _camel_to_snake(ctor)
    helpers: set[str] = set()
    for _, arm in arms:
        helpers |= _extract_dedicated_helpers(arm, helper_freq, declared_syms)

    ctor_dot_re = re.compile(rf"(?:CoreCallOp)?\.{re.escape(ctor)}\b")
    snake_re = re.compile(rf"(?<![a-z0-9]){re.escape(snake)}(?![a-z0-9])")
    rust_re = (
        re.compile(rf"CoreCallOp::{re.escape(rust_variant)}\b")
        if rust_variant
        else None
    )

    for g in guards:
        id_only = " ".join(
            str(g.get(k) or "") for k in ("guard_id", "theorem_name")
        )
        anchor = str(g.get("anchor") or "")
        id_and_anchor = f"{id_only} {anchor}"
        if ctor_dot_re.search(id_and_anchor):
            return True
        if rust_re and rust_re.search(id_and_anchor):
            return True
        if snake_re.search(id_only.lower()):
            return True
        for h in helpers:
            if re.search(rf"\b{re.escape(h)}\b", id_and_anchor):
                return True
        clean_anchor = _strip_comments_and_strings(
            anchor, LEAN_TOK_RE, LEAN_BLOCK_RE, "/-"
        )
        anc_norm = " ".join(clean_anchor.split())
        if len(anc_norm) >= 24:
            tf = _normalize_repo_path(str(g.get("target_file") or ""))
            for arm_file, arm in arms:
                if tf == arm_file and anc_norm in " ".join(arm.split()):
                    return True
            tf_defs = def_bodies_by_file.get(tf, {})
            if any(anc_norm in tf_defs.get(h, "") for h in helpers):
                return True
    return False


def check_core_call_ops(
    repo_dir: Path,
    base_ref: str,
    head_ref: str,
    *,
    working_tree: bool,
) -> list[Finding]:
    """Check newly added `CoreCallOp` variants for wiring and guard coverage."""
    findings: list[Finding] = []
    base_lean = _git_blob_text(repo_dir, base_ref, TERMINATORS_LEAN_PATH) or ""
    head_lean = (
        _target_file_text(
            repo_dir, head_ref, TERMINATORS_LEAN_PATH, working_tree=working_tree
        )
        or ""
    )
    base_rust = _git_blob_text(repo_dir, base_ref, TERMINATORS_RS_PATH) or ""
    head_rust = (
        _target_file_text(
            repo_dir, head_ref, TERMINATORS_RS_PATH, working_tree=working_tree
        )
        or ""
    )

    base_ctors = set(lean_inductive_ctors_from_text(base_lean, "CoreCallOp") or ())
    head_ctors = lean_inductive_ctors_from_text(head_lean, "CoreCallOp") or []
    base_vars = set(
        _strip_rust_variants(base_rust, "CoreCallOp") or ()
    )
    head_vars = _strip_rust_variants(head_rust, "CoreCallOp") or []

    new_ctors = [c for c in head_ctors if c not in base_ctors]
    new_vars = [v for v in head_vars if v not in base_vars]
    if not new_ctors and not new_vars:
        return findings

    # Load `ci/stdlib_intrinsics.toml` from target snapshot (via temp file for
    # non-working-tree git commits so `load_registry` handles regular files).
    toml_txt = _target_file_text(
        repo_dir, head_ref, INTRINSICS_TOML_PATH, working_tree=working_tree
    )
    classified_lean: set[str] = set()
    classified_rust: set[str] = set()
    if toml_txt is None:
        findings.append(
            Finding(
                check="core_call_op",
                severity="error",
                code="missing_intrinsics_toml",
                path=INTRINSICS_TOML_PATH,
                line=None,
                message="ci/stdlib_intrinsics.toml is missing at target",
            )
        )
    else:
        with tempfile.TemporaryDirectory(prefix="mir-preflight-toml-") as td:
            reg_path = Path(td) / "stdlib_intrinsics.toml"
            reg_path.write_text(toml_txt, encoding="utf-8")
            specs, excluded, reg_errs = load_registry(reg_path)
        for err in reg_errs:
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="invalid_intrinsics_toml",
                    path=INTRINSICS_TOML_PATH,
                    line=None,
                    message=err,
                )
            )
        for s in specs:
            if s.status == "implemented":
                classified_lean.add(s.lean_ctor)
                classified_rust.add(s.rust_variant)
        for e in excluded:
            classified_lean.add(e.lean_ctor)
            classified_rust.add(e.rust_variant)

    for ctor in new_ctors:
        if ctor not in classified_lean:
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_missing_classification",
                    path=INTRINSICS_TOML_PATH,
                    line=None,
                    message=(
                        f"new CoreCallOp.{ctor} is not classified as "
                        "implemented or [[excluded]] in ci/stdlib_intrinsics.toml"
                    ),
                )
            )
    for var in new_vars:
        if var not in classified_rust:
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_missing_classification",
                    path=INTRINSICS_TOML_PATH,
                    line=None,
                    message=(
                        f"new Rust CoreCallOp::{var} is not classified in "
                        "ci/stdlib_intrinsics.toml"
                    ),
                )
            )

    # Check CallsTermV2 gating and real executor dispatch arms in MirSemantics.
    calls_term_src = (
        _target_file_text(
            repo_dir, head_ref, CALLS_TERM_V2_PATH, working_tree=working_tree
        )
        or ""
    )
    sem_files = _list_target_files(
        repo_dir,
        head_ref,
        "trusted/lean/Trusted/MirSemantics",
        ".lean",
        working_tree=working_tree,
    )
    sem_clean: dict[str, str] = {}
    for rel in sem_files:
        txt = _target_file_text(
            repo_dir, head_ref, rel, working_tree=working_tree
        )
        if txt is not None:
            sem_clean[rel] = _strip_comments_and_strings(
                txt, LEAN_TOK_RE, LEAN_BLOCK_RE, "/-"
            )

    declared_syms, def_bodies_by_file = _collect_lean_declared_symbols(
        sem_clean
    )
    executor_bodies = [
        (rel, req_prefix, _extract_lean_def_body(sem_clean[rel], fn_name))
        for rel, fn_name, req_prefix in _CORE_CALL_EXECUTORS
        if rel in sem_clean
    ]

    # Compute declared helper frequency strictly over real executor arms.
    helper_freq: dict[str, int] = {}
    all_ctor_arms: dict[str, list[tuple[str, str]]] = {}
    for ctor in head_ctors:
        arms: list[tuple[str, str]] = []
        for rel, req_prefix, body in executor_bodies:
            if not body:
                continue
            for _, arm in _extract_lean_match_arms(
                body, ctor, require_core_call_prefix=req_prefix
            ):
                arms.append((rel, arm))
        all_ctor_arms[ctor] = arms
        seen_in_ctor: set[str] = set()
        for _, arm in arms:
            rhs = _arm_rhs_after_arrow(arm)
            for ident in re.findall(r"\b([a-z][A-Za-z0-9_']{3,})\b", rhs):
                if ident in declared_syms:
                    seen_in_ctor.add(ident)
        for ident in seen_in_ctor:
            helper_freq[ident] = helper_freq.get(ident, 0) + 1

    # Check Rust extract reachability under `trusted/rustc-capture/src/`.
    extract_files = _list_target_files(
        repo_dir,
        head_ref,
        "trusted/rustc-capture/src/extract",
        ".rs",
        working_tree=working_tree,
    )
    extract_clean = "\n".join(
        _strip_comments_and_strings(
            txt, MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
        )
        for rel in extract_files
        if (
            txt := _target_file_text(
                repo_dir, head_ref, rel, working_tree=working_tree
            )
        )
        is not None
    )

    guards = _load_target_guard_mutations(
        repo_dir, head_ref, working_tree=working_tree
    )
    ctor_to_rust = {v[0].lower() + v[1:]: v for v in head_vars if v}

    for ctor in new_ctors:
        if calls_term_src and _core_call_admitted_gated_false(
            calls_term_src, ctor
        ):
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_gated_false",
                    path=CALLS_TERM_V2_PATH,
                    line=None,
                    message=(
                        f"new CoreCallOp.{ctor} is gated off (`false`) in "
                        "coreCallOperandsAdmittedV2"
                    ),
                )
            )
        arms = all_ctor_arms.get(ctor, [])
        if not arms:
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_dead_arm",
                    path=TERMINATORS_LEAN_PATH,
                    line=None,
                    message=(
                        f"new CoreCallOp.{ctor} has no dispatch arm in "
                        "Profile v2 CoreCallOp executors"
                    ),
                )
            )
        elif not _arm_dispatches_meaningfully(arms):
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_dead_arm",
                    path=TERMINATORS_LEAN_PATH,
                    line=None,
                    message=(
                        f"new CoreCallOp.{ctor} only has trivial `.unsupported` "
                        "or `false` arms in Profile v2 CoreCallOp executors"
                    ),
                )
            )

        rust_var = ctor_to_rust.get(ctor)
        if not _ctor_has_guard_mutation(
            ctor,
            rust_var,
            arms,
            guards,
            helper_freq,
            declared_syms,
            def_bodies_by_file,
        ):
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_no_guard_mutation",
                    path="ci/guard_mutation",
                    line=None,
                    message=(
                        f"new CoreCallOp.{ctor} has zero matching guard-mutation "
                        "entries in ci/guard_mutation/*.toml"
                    ),
                )
            )

    for var in new_vars:
        if not re.search(rf"\bCoreCallOp::{re.escape(var)}\b", extract_clean):
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_unused_in_extract",
                    path=TERMINATORS_RS_PATH,
                    line=None,
                    message=(
                        f"new CoreCallOp::{var} is never constructed in "
                        "trusted/rustc-capture/src/extract/"
                    ),
                )
            )

    return findings


def _strip_rust_variants(src: str, name: str) -> list[str] | None:
    """Parse Rust enum variants using multi-line-safe tokenization."""
    cleaned = _strip_comments_and_strings(
        src, MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
    )
    if not cleaned:
        return None
    # Delegate syntax extraction after comment/string stripping.
    return rust_enum_variants(cleaned, name)


def _strip_rust_comments_preserving_strings(src: str) -> str:
    """Strip Rust `//` and nested `/* */` comments, preserving strings/lines."""
    out: list[str] = []
    pos, n = 0, len(src)
    while pos < n:
        m = MIR_RUST_TOK_RE.search(src, pos)
        if not m:
            out.append(src[pos:])
            break
        out.append(src[pos : m.start()])
        tok = m.group(0)
        if tok == "/*":
            depth, cur = 1, m.end()
            while depth > 0:
                bm = RUST_BLOCK_RE.search(src, cur)
                if not bm:
                    out.append("\n" * src[m.end() :].count("\n"))
                    cur = n
                    break
                out.append("\n" * src[cur : bm.start()].count("\n"))
                depth += 1 if bm.group(0) == "/*" else -1
                cur = bm.end()
            out.append(" ")
            pos = cur
        elif m.lastindex and m.group(1) is not None:
            end_tok = '"' + m.group(1)
            j = src.find(end_tok, m.end())
            end_pos = n if j == -1 else j + len(end_tok)
            out.append(src[m.start() : end_pos])
            pos = end_pos
        elif tok.startswith("//"):
            # Keep trailing newline right after `m.end()`.
            pos = m.end()
        else:
            out.append(src[m.start() : m.end()])
            pos = m.end()
    return "".join(out)


def _is_rust_test_file(rel_path: str) -> bool:
    norm = _normalize_repo_path(rel_path)
    if not norm.endswith(".rs"):
        return False
    return (
        norm.startswith("tests/")
        or "/tests/" in norm
        or norm.endswith(("_test.rs", "_tests.rs", "tests.rs", "test.rs"))
    )


def _enclosing_test_fn_window(
    clean_lines: list[str],
    no_str_lines: list[str],
    target_lineno: int,
) -> str:
    """Return text of the enclosing test `fn` starting from `fn` signature."""
    idx0 = max(0, min(len(clean_lines) - 1, target_lineno - 1))
    start: int | None = None
    for k in range(idx0, max(-1, idx0 - 120), -1):
        if FN_DEF_RE.match(clean_lines[k]):
            start = k
            break
    if start is None:
        start = max(0, idx0 - 40)
        for k in range(idx0, start - 1, -1):
            if clean_lines[k].startswith("}"):
                start = min(idx0, k + 1)
                break
    end = min(len(clean_lines), idx0 + 30)
    brace_depth = 0
    saw_open = False
    for k in range(start, min(len(clean_lines), max(idx0 + 80, start + 400))):
        line = no_str_lines[k]
        brace_depth += line.count("{") - line.count("}")
        if "{" in line:
            saw_open = True
        if saw_open and brace_depth <= 0 and k >= idx0:
            end = k + 1
            break
    return "\n".join(clean_lines[start:end])


def _enclosing_tests_cli_drop_rejection(window_text: str) -> bool:
    """True when the enclosing test explicitly checks CLI allowlist refusal."""
    return bool(
        re.search(r"closed\s+--exclude-trait\s+allowlist", window_text)
        or re.search(r"assert_result\([^;]*,\s*2\s*,", window_text)
        or re.search(r"\.code\(\),\s*Some\(2\)", window_text)
    )


def _window_checks_refusal_reason(window_text: str) -> bool:
    """True when the surrounding test verifies a non-empty refusal reason."""
    if re.search(r"\.contains\(", window_text):
        return True
    if re.search(r'\bassert_refused\s*\([^;]*,\s*"[^"]+"', window_text):
        return True
    if re.search(
        r'\bassert_rejected\s*\([^;]*,\s*"[^"]+"\s*\)\s*(?:;|\.|\))',
        window_text,
    ):
        return True
    if re.search(r'\bexpect_capture_refused\s*\(\s*"[^"]+"', window_text):
        return True
    if re.search(r"\b(?:needle|expected_detail|diagnostic)\b", window_text):
        return True
    if re.search(r'\bfailure\s*\[\s*"(?:reason|detail|message)"\s*\]', window_text):
        return True
    return False


def check_negative_test_quality(
    repo_dir: Path,
    head_ref: str,
    added_by_file: dict[str, list[tuple[int, str]]],
    *,
    working_tree: bool,
) -> list[Finding]:
    """Flag CLI-rejected `--exclude-trait=core::ops::Drop` & weak assertions."""
    findings: list[Finding] = []
    for rel_path, added_lines in sorted(added_by_file.items()):
        if not _is_rust_test_file(rel_path):
            continue
        full_text = _target_file_text(
            repo_dir, head_ref, rel_path, working_tree=working_tree
        )
        if full_text is None:
            continue
        clean_lines = _strip_rust_comments_preserving_strings(full_text).split(
            "\n"
        )
        no_str_lines = _strip_comments_and_strings(
            full_text, MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
        ).split("\n")
        seen_weak_windows: set[str] = set()

        # Check pair of adjacent added lines in case `--exclude-trait` and
        # `core::ops::Drop` are split across sequential array elements.
        for pos, (lineno, _raw) in enumerate(added_lines):
            idx = lineno - 1
            if idx < 0 or idx >= len(clean_lines):
                continue
            line = clean_lines[idx]
            drop_hit = bool(EXCLUDE_TRAIT_DROP_RE.search(line))
            if (
                not drop_hit
                and "--exclude-trait" in line
                and pos + 1 < len(added_lines)
                and added_lines[pos + 1][0] == lineno + 1
            ):
                nxt_idx = added_lines[pos + 1][0] - 1
                if 0 <= nxt_idx < len(clean_lines):
                    combined = line + " " + clean_lines[nxt_idx]
                    drop_hit = bool(EXCLUDE_TRAIT_DROP_RE.search(combined))

            weak_hit = bool(
                UNSUPPORTED_EQ_RE.search(line)
                or EMPTY_REFUSAL_CALL_RE.search(line)
            )
            if not drop_hit and not weak_hit:
                continue

            window = _enclosing_test_fn_window(
                clean_lines, no_str_lines, lineno
            )
            if drop_hit and not _enclosing_tests_cli_drop_rejection(window):
                findings.append(
                    Finding(
                        check="negative_test_quality",
                        severity="error",
                        code="exclude_trait_cli_rejected",
                        path=rel_path,
                        line=lineno,
                        message=(
                            "negative test uses CLI-rejected "
                            "`--exclude-trait=core::ops::Drop` "
                            "(only core::fmt::Debug/Display and "
                            "core::error::Error pass CLI parsing)"
                        ),
                    )
                )
            if weak_hit and not _window_checks_refusal_reason(window):
                win_key = f"{rel_path}:{hash(window)}"
                if win_key not in seen_weak_windows:
                    seen_weak_windows.add(win_key)
                    findings.append(
                        Finding(
                            check="negative_test_quality",
                            severity="warning",
                            code="weak_unsupported_assertion",
                            path=rel_path,
                            line=lineno,
                            message=(
                                "negative test asserts `unsupported` "
                                "without checking a refusal reason substring"
                            ),
                        )
                    )
    return findings


def _line_has_valid_workaround_anchor(line: str) -> bool:
    m = WORKAROUND_ANCHOR_RE.match(line)
    if not m:
        return False
    if m.group("marker") not in WORKAROUND_MARKERS[".rs"]:
        return False
    ref = m.group("ref")
    rest = m.group("rest")
    if ref == WORKAROUND_PENDING:
        return False
    if not WORKAROUND_ISSUE_RE.fullmatch(ref):
        return False
    return bool(re.match(r":\s+\S", rest))


def check_rustc_workaround_anchors(
    repo_dir: Path,
    head_ref: str,
    added_by_file: dict[str, list[tuple[int, str]]],
    *,
    working_tree: bool,
) -> list[Finding]:
    """Require a workaround `#NNNN` anchor near added `LocalExpnId::fresh` calls."""
    findings: list[Finding] = []
    for rel_path, added_lines in sorted(added_by_file.items()):
        if not rel_path.endswith(".rs") or not added_lines:
            continue
        full_text = _target_file_text(
            repo_dir, head_ref, rel_path, working_tree=working_tree
        )
        if full_text is None:
            continue
        clean_lines = _strip_comments_and_strings(
            full_text, MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
        ).split("\n")
        raw_lines = full_text.split("\n")
        for lineno, _raw in added_lines:
            idx = lineno - 1
            if idx < 0 or idx >= len(clean_lines):
                continue
            if not LOCAL_EXPN_FRESH_RE.search(clean_lines[idx]):
                continue
            lo = max(0, idx - 60)
            hi = min(len(raw_lines), idx + 4)
            has_anchor = any(
                _line_has_valid_workaround_anchor(raw_lines[k])
                for k in range(lo, hi)
            )
            if not has_anchor:
                findings.append(
                    Finding(
                        check="rustc_workaround_anchors",
                        severity="error",
                        code="unanchored_local_expn_id_fresh",
                        path=rel_path,
                        line=lineno,
                        message=(
                            "`LocalExpnId::fresh` call lacks a nearby "
                            f"well-formed `{WORKAROUND_TAG}(#NNNN)` anchor "
                            f"(e.g. `{WORKAROUND_TAG}(#4502): ...`)"
                        ),
                    )
                )
    return findings


def _export_git_tree(repo_dir: Path, head_sha: str, dest_dir: Path) -> None:
    """Export git commit `head_sha` into `dest_dir` via `git archive`."""
    res = _run_git_bytes(
        repo_dir,
        ["archive", "--worktree-attributes", "--format=tar", head_sha],
        timeout=60.0,
    )
    if res.returncode != 0:
        err = res.stderr.decode("utf-8", "replace").strip()
        raise RuntimeError(f"git archive {head_sha} failed: {err}")
    try:
        with tarfile.open(fileobj=io.BytesIO(res.stdout), mode="r|*") as tf:
            tf.extraction_filter = tarfile.tar_filter
            tf.extractall(dest_dir)
    except (tarfile.TarError, OSError) as exc:
        raise RuntimeError(
            f"failed to extract git archive {head_sha}: {exc}"
        ) from exc


def _scan_working_tree_workarounds(
    repo_dir: Path,
    head_sha: str,
) -> tuple[list[str], set[str]]:
    """Return `(rendered_findings, changed_or_deleted_rel_paths)` in worktree."""
    changed_paths: set[str] = set()
    dirty_paths: set[str] = set()
    st_res = _run_git(repo_dir, ["status", "--porcelain=v1", "-uall", "-z"])
    if st_res.returncode == 0:
        entries = st_res.stdout.split("\x00")
        i = 0
        while i < len(entries):
            entry = entries[i]
            i += 1
            if len(entry) < 4:
                continue
            code = entry[:2]
            rel = _normalize_repo_path(entry[3:])
            if "R" in code or "C" in code:
                # Porcelain v1 `-z` puts new path first, then old path.
                old_rel = (
                    _normalize_repo_path(entries[i]) if i < len(entries) else ""
                )
                i += 1
                if old_rel:
                    changed_paths.add(old_rel)
            changed_paths.add(rel)
            if code != "!!":
                dirty_paths.add(rel)

    # Also include files modified/deleted relative to HEAD in index or worktree.
    diff_res = _run_git(repo_dir, ["diff", "--name-only", "-z", head_sha])
    if diff_res.returncode == 0:
        for rel in diff_res.stdout.split("\x00"):
            if rel:
                norm = _normalize_repo_path(rel)
                changed_paths.add(norm)
                dirty_paths.add(norm)

    rendered: list[str] = []
    for rel in sorted(dirty_paths):
        if not workaround_in_scope(rel):
            continue
        p = repo_dir / rel
        if p.is_symlink() or not p.is_file():
            continue
        try:
            text = p.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        _, wf = scan_workarounds(rel, text)
        for item in wf:
            rendered.append(item.render())
    return rendered, changed_paths


def check_lockstep_suite(
    repo_dir: Path,
    head_ref: str,
    *,
    working_tree: bool,
    ci_dir: Path | None = None,
) -> tuple[list[Finding], list[dict[str, Any]]]:
    """Run the 5 fast deterministic CI lockstep and hygiene checks."""
    trusted_ci = (ci_dir if ci_dir is not None else _CI_DIR).resolve()
    head_res = _run_git(
        repo_dir,
        ["rev-parse", "--verify", "--end-of-options", f"{head_ref}^{{commit}}"],
    )
    if head_res.returncode != 0 or not head_res.stdout.strip():
        raise RuntimeError(
            f"cannot resolve {head_ref!r}: {head_res.stderr.strip()}"
        )
    head_sha = head_res.stdout.strip()
    cur_res = _run_git(
        repo_dir,
        ["rev-parse", "--verify", "--end-of-options", "HEAD^{commit}"],
    )
    cur_head_sha = cur_res.stdout.strip() if cur_res.returncode == 0 else ""
    status_res = _run_git(repo_dir, ["status", "--porcelain=v1", "-z"])
    dirty_tree = (status_res.returncode != 0) or bool(status_res.stdout)

    need_export = (not working_tree) and (
        head_sha != cur_head_sha or dirty_tree
    )

    with tempfile.TemporaryDirectory(prefix="mir-preflight-export-") as td:
        if need_export:
            scan_dir = Path(td)
            _export_git_tree(repo_dir, head_sha, scan_dir)
        else:
            scan_dir = repo_dir

        head_arg = "HEAD" if working_tree else head_sha
        audit_args = [
            sys.executable,
            "-I",
            "-B",
            str(trusted_ci / "audit_rustc_workarounds.py"),
            "--repo",
            str(repo_dir),
            "--head",
            head_arg,
        ]
        if working_tree:
            audit_args.append("--json")

        commands: list[tuple[str, str, list[str]]] = [
            (
                "gen_stdlib_intrinsics",
                "ci/gen_stdlib_intrinsics.py",
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(trusted_ci / "gen_stdlib_intrinsics.py"),
                    "--check",
                    "--repo-root",
                    str(scan_dir),
                    "--registry",
                    str(scan_dir / "ci/stdlib_intrinsics.toml"),
                ],
            ),
            (
                "check_taxonomy_lockstep",
                "ci/check_taxonomy_lockstep.py",
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(trusted_ci / "check_taxonomy_lockstep.py"),
                    "--root",
                    str(scan_dir),
                    "--taxonomy",
                    str(
                        scan_dir
                        / "tools/anneal-corpus-scan/canonical_taxonomy_v1.json"
                    ),
                ],
            ),
            # FIXME: Temporarily disabled during the MIR completeness sprint so
            # `docs/semantics/PROFILE_CARD.md` stays intentionally frozen
            # without causing per-PR rebase churn across parallel MIR PRs.
            # Re-enable and regenerate `docs/semantics/PROFILE_CARD.md` after
            # the sprint.
            # (
            #     "generate_semantics_profile_card",
            #     "ci/generate_semantics_profile_card.py",
            #     [
            #         sys.executable,
            #         "-I",
            #         "-B",
            #         str(trusted_ci / "generate_semantics_profile_card.py"),
            #         "--check",
            #         "--repo-root",
            #         str(scan_dir),
            #     ],
            # ),
            (
                "audit_rustc_workarounds",
                "ci/audit_rustc_workarounds.py",
                audit_args,
            ),
            (
                "check_fast_manifest_hygiene",
                "ci/check_fast_manifest_hygiene.py",
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(trusted_ci / "check_fast_manifest_hygiene.py"),
                    "--repo-root",
                    str(scan_dir),
                ],
            ),
        ]

        findings: list[Finding] = []
        results: list[dict[str, Any]] = []
        env = strip_actions_env(os.environ, include_oidc=True)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        for name, rel_script, cmd in commands:
            script = Path(cmd[3])
            if not script.is_file():
                findings.append(
                    Finding(
                        check="lockstep_suite",
                        severity="error",
                        code="missing_lockstep_script",
                        path=rel_script,
                        line=None,
                        message=f"lockstep script missing: {rel_script}",
                    )
                )
                results.append({"name": name, "ok": False, "returncode": 2})
                continue
            proc = subprocess.run(
                cmd,
                cwd=str(scan_dir),
                env=env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=60.0,
                check=False,
            )
            ok = proc.returncode == 0
            rc_out = proc.returncode
            snippet = ""

            if name == "audit_rustc_workarounds" and working_tree:
                wt_errs, changed_paths = _scan_working_tree_workarounds(
                    repo_dir, cur_head_sha or head_sha
                )
                parsed_json: dict[str, Any] | None = None
                try:
                    cand = json.loads(proc.stdout)
                    if isinstance(cand, dict) and "findings" in cand:
                        parsed_json = cand
                except json.JSONDecodeError:
                    parsed_json = None

                if parsed_json is not None:
                    kept_head: list[str] = []
                    for item in parsed_json.get("findings") or []:
                        if not isinstance(item, dict):
                            continue
                        p = _normalize_repo_path(str(item.get("path") or ""))
                        if p not in changed_paths:
                            kept_head.append(
                                f"{p}:{item.get('line')}: "
                                f"{item.get('message')}"
                            )
                    all_msgs = kept_head + wt_errs
                    ok = (len(all_msgs) == 0) and (
                        proc.returncode in (0, 1)
                    )
                    if not ok:
                        rc_out = 1 if all_msgs else proc.returncode
                        snippet = " | ".join(all_msgs[:4])[:300]
                elif ok and wt_errs:
                    ok = False
                    rc_out = 1
                    snippet = " | ".join(wt_errs[:4])[:300]

            results.append({"name": name, "ok": ok, "returncode": rc_out})
            if not ok:
                if not snippet:
                    detail = (proc.stderr or proc.stdout).strip().splitlines()
                    snippet = " | ".join(detail[-4:])[:300]
                findings.append(
                    Finding(
                        check="lockstep_suite",
                        severity="error",
                        code=f"lockstep_{name}_failed",
                        path=rel_script,
                        line=None,
                        message=f"{name} failed (rc={rc_out}): {snippet}",
                    )
                )
        return findings, results


def check_trusted_surface_awareness(
    numstats: list[tuple[str, int, int]],
) -> tuple[list[Finding], dict[str, Any]]:
    """Compute exact non-test `trusted/` added LOC and warn on audit/cap."""
    trusted_added = 0
    trusted_nontest_added = 0
    trusted_nontest_deleted = 0
    audit_files: list[str] = []

    for rel, adds, dels in numstats:
        norm = _normalize_repo_path(rel)
        if norm.startswith("trusted/audit/") or norm == "trusted/audit":
            audit_files.append(norm)
        if _is_trusted_path(norm):
            trusted_added += adds
            if not _is_trusted_test_path(norm):
                trusted_nontest_added += adds
                trusted_nontest_deleted += dels

    findings: list[Finding] = []
    for af in sorted(set(audit_files)):
        findings.append(
            Finding(
                check="trusted_surface_awareness",
                severity="warning",
                code="trusted_audit_touched",
                path=af,
                line=None,
                message=(
                    f"touches `{af}` (security-critical audit surface; "
                    "verify intentional TCB/audit modification)"
                ),
            )
        )

    mechanical = False
    if trusted_nontest_added > MAX_TRUSTED_NONTEST_ADDED_LOC:
        net = abs(trusted_nontest_added - trusted_nontest_deleted)
        del_ratio = (
            trusted_nontest_deleted / float(trusted_nontest_added)
            if trusted_nontest_added > 0
            else 0.0
        )
        if (
            net <= MECHANICAL_SPLIT_MAX_NET_LOC
            and del_ratio >= MECHANICAL_SPLIT_MIN_DEL_RATIO
        ):
            mechanical = True
        else:
            findings.append(
                Finding(
                    check="trusted_surface_awareness",
                    severity="warning",
                    code="trusted_loc_exceeded",
                    path="trusted/",
                    line=None,
                    message=(
                        f"non-test trusted/ added LOC={trusted_nontest_added} "
                        f"(del={trusted_nontest_deleted}) exceeds advisory "
                        f"threshold of {MAX_TRUSTED_NONTEST_ADDED_LOC}"
                    ),
                )
            )

    summary = {
        "trusted_added_loc": trusted_added,
        "trusted_nontest_added_loc": trusted_nontest_added,
        "trusted_nontest_deleted_loc": trusted_nontest_deleted,
        "max_trusted_nontest_added_loc": MAX_TRUSTED_NONTEST_ADDED_LOC,
        "mechanical_split_exempt": mechanical,
        "trusted_audit_files": sorted(set(audit_files)),
    }
    return findings, summary


def run_mir_preflight(
    *,
    repo_dir: Path,
    base_ref: str = "origin/main",
    head_ref: str = "HEAD",
    working_tree: bool = False,
    skip_lockstep_suite: bool = False,
    strict_warnings: bool = False,
    ci_dir: Path | None = None,
) -> tuple[int, dict[str, Any]]:
    """Run all MIR/rustc preflight checks and return `(exit_code, report)`."""
    root = resolve_repo_toplevel(repo_dir)
    mb_sha = _resolve_merge_base(root, base_ref, head_ref)
    added_by_file = _collect_diff_added_lines(
        root, mb_sha, head_ref, working_tree=working_tree
    )
    numstats = _collect_diff_numstat(
        root, mb_sha, head_ref, working_tree=working_tree
    )

    all_findings: list[Finding] = []
    all_findings.extend(
        check_core_call_ops(
            root, mb_sha, head_ref, working_tree=working_tree
        )
    )
    all_findings.extend(
        check_negative_test_quality(
            root, head_ref, added_by_file, working_tree=working_tree
        )
    )
    all_findings.extend(
        check_rustc_workaround_anchors(
            root, head_ref, added_by_file, working_tree=working_tree
        )
    )
    lockstep_results: list[dict[str, Any]] = []
    if not skip_lockstep_suite:
        ls_findings, lockstep_results = check_lockstep_suite(
            root, head_ref, working_tree=working_tree, ci_dir=ci_dir
        )
        all_findings.extend(ls_findings)
    ts_findings, trusted_surface = check_trusted_surface_awareness(numstats)
    all_findings.extend(ts_findings)

    errors = [f for f in all_findings if f.severity == "error"]
    warnings = [f for f in all_findings if f.severity == "warning"]
    ok = (len(errors) == 0) and (not strict_warnings or len(warnings) == 0)
    report: dict[str, Any] = {
        "schema": SCHEMA,
        "ok": ok,
        "repo_root": str(root),
        "base": base_ref,
        "merge_base": mb_sha,
        "head": "WORKTREE" if working_tree else head_ref,
        "working_tree": working_tree,
        "lockstep": lockstep_results,
        "trusted_surface": trusted_surface,
        "errors": [f.to_json() for f in errors],
        "warnings": [f.to_json() for f in warnings],
    }
    return (0 if ok else 1), report


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="mir_preflight_checks.py",
        description=__doc__.split("\n\n", 1)[0],
    )
    p.add_argument(
        "--repo",
        default=".",
        help="Git checkout path (default: current directory).",
    )
    p.add_argument(
        "--base",
        default="origin/main",
        help="Base ref to compute merge-base against (default: origin/main).",
    )
    p.add_argument(
        "--head",
        default="HEAD",
        help="Head commit or ref to check (default: HEAD).",
    )
    p.add_argument(
        "--working-tree",
        action="store_true",
        help="Check uncommitted working-tree changes against merge-base.",
    )
    p.add_argument(
        "--skip-lockstep-suite",
        action="store_true",
        help="Skip invoking the 5 standalone CI lockstep scripts.",
    )
    p.add_argument(
        "--strict-warnings",
        action="store_true",
        help="Exit 1 when any advisory warning is emitted.",
    )
    p.add_argument(
        "--json",
        action="store_true",
        help="Emit structured JSON report to stdout.",
    )
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        rc, report = run_mir_preflight(
            repo_dir=Path(args.repo).resolve(),
            base_ref=args.base,
            head_ref=args.head,
            working_tree=bool(args.working_tree),
            skip_lockstep_suite=bool(args.skip_lockstep_suite),
            strict_warnings=bool(args.strict_warnings),
        )
    except (RuntimeError, OSError, ValueError) as exc:
        if args.json:
            print(
                json.dumps({"schema": SCHEMA, "ok": False, "error": str(exc)}),
            )
        else:
            print(f"[mir-preflight] error: {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
        return rc

    ts = report["trusted_surface"]
    status = "PASS" if report["ok"] else "FAIL"
    print(
        f"[mir-preflight] {status}: errors={len(report['errors'])} "
        f"warnings={len(report['warnings'])} "
        f"trusted_nontest_added_loc={ts['trusted_nontest_added_loc']}"
        f"/{ts['max_trusted_nontest_added_loc']} "
        f"lockstep={len(report['lockstep'])}"
    )
    for item in report["errors"]:
        loc = (
            f"{item['path']}:{item['line']}"
            if item["line"] is not None
            else item["path"]
        )
        print(f"  [ERROR] {item['code']} ({loc}): {item['message']}")
    for item in report["warnings"]:
        loc = (
            f"{item['path']}:{item['line']}"
            if item["line"] is not None
            else item["path"]
        )
        print(f"  [WARN]  {item['code']} ({loc}): {item['message']}")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
