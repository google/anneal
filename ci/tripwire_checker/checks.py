# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Tree, Phase-0 diff, Phase-1 cleanup, and test-binding policy checks."""

from __future__ import annotations

import ast
from collections import Counter
from dataclasses import dataclass
import datetime
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import posixpath
import re
import shlex
import subprocess
import sys
import tomllib
import unittest

from tripwire_checker.parsers import (
    MUTABLE_END_MARKER, MUTABLE_START_MARKER, cfg_disallows_ci,
    extract_mutable_fence_helpers, find_matching_delimiter, find_rust_attributes,
    find_rust_item_end, normalize_rust_attr, parse_comment_tripwires,
    parse_rust_tripwires, scan_rust_tokens,
)
from tripwire_checker.repo_view import (
    BUG_ID_RE, DATE_RE, PHASE0_TEST_FILE_RE,
    PUBLIC_ISSUE_URL_RE, REGRESSION_TEST_RE, TRIPWIRES_REL, TRUSTED_DIR_REL,
    VALID_BUG_STATUSES, FilesystemRepoView, GitRevRepoView, PolicyReport,
    RepoView, TripwireEntry, git_changed_files, is_lean_mir_semantics_rel,
)


_REFUSAL_SIGNALS = (
    "unsupported", "Unsupported", "CaptureRefused", "FaultKind",
    ".fault", "is_err()", "unwrap_err()", "expect_err(", "status.code()", "returncode",
)
_FN_QUALIFIERS_RE = re.compile(
    r'^(?:\s*(?:pub(?:\s*\([^()]*\))?|default|const|async|unsafe|extern(?:\s*"[^"]*")?))*\s*$'
)


def _collect_expr_store_del_names(node: ast.AST | None) -> set[str]:
    """Collect `Name` bindings with Store/Del ctx in `node` without entering defs."""
    if node is None:
        return set()
    names: set[str] = set()
    stack: list[ast.AST] = [node]
    while stack:
        cur = stack.pop()
        if isinstance(
            cur,
            (
                ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda,
                ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
            ),
        ):
            continue
        if isinstance(cur, ast.Name) and isinstance(cur.ctx, (ast.Store, ast.Del)):
            names.add(cur.id)
        elif isinstance(cur, (ast.MatchAs, ast.MatchStar)) and isinstance(cur.name, str):
            names.add(cur.name)
        elif isinstance(cur, ast.MatchMapping) and isinstance(cur.rest, str):
            names.add(cur.rest)
        stack.extend(ast.iter_child_nodes(cur))
    return names


def _iter_assigned_or_deleted_names(stmt: ast.stmt) -> set[str]:
    """Return simple variable/definition names bound or deleted directly by `stmt`."""
    names: set[str] = set()
    if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
        names.add(stmt.name)
        return names
    if isinstance(stmt, (ast.Import, ast.ImportFrom)):
        for alias in stmt.names:
            names.add(alias.asname or alias.name.split(".", 1)[0])
        return names
    if isinstance(stmt, (ast.Global, ast.Nonlocal)):
        names.update(stmt.names)
        return names
    if isinstance(stmt, (ast.For, ast.AsyncFor)):
        names.update(_collect_expr_store_del_names(stmt.target))
        names.update(_collect_expr_store_del_names(stmt.iter))
        return names
    if isinstance(stmt, (ast.With, ast.AsyncWith)):
        for item in stmt.items:
            names.update(_collect_expr_store_del_names(item.context_expr))
            names.update(_collect_expr_store_del_names(item.optional_vars))
        return names
    if isinstance(stmt, (ast.If, ast.While)):
        return _collect_expr_store_del_names(stmt.test)
    if isinstance(stmt, ast.Match):
        names.update(_collect_expr_store_del_names(stmt.subject))
        for case in stmt.cases:
            names.update(_collect_expr_store_del_names(case.pattern))
            names.update(_collect_expr_store_del_names(case.guard))
        return names
    try_types = (ast.Try, getattr(ast, "TryStar", ast.Try))
    if isinstance(stmt, try_types):
        for handler in stmt.handlers:
            if isinstance(handler.name, str):
                names.add(handler.name)
        return names
    return _collect_expr_store_del_names(stmt)


def _iter_scope_stmts(stmts: list[ast.stmt]):
    """Yield statements at the current lexical scope without entering defs."""
    try_types = (ast.Try, getattr(ast, "TryStar", ast.Try))
    for stmt in stmts:
        yield stmt
        if not isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            for sub in (
                getattr(stmt, "body", None),
                getattr(stmt, "orelse", None),
                getattr(stmt, "finalbody", None),
            ):
                if isinstance(sub, list):
                    yield from _iter_scope_stmts(sub)
        if isinstance(stmt, try_types):
            for handler in stmt.handlers:
                yield from _iter_scope_stmts(handler.body)
        if isinstance(stmt, ast.Match):
            for case in stmt.cases:
                yield from _iter_scope_stmts(case.body)


_SHELL_ASSIGN_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*\+?=")
_SHELL_ARRAY_EXP_RE = re.compile(r"^\$\{([A-Za-z_][A-Za-z0-9_]*)\[@\]\}$")
_SHELL_VAR_REF_RE = re.compile(
    r"^\$(?:\{([A-Za-z_][A-Za-z0-9_]*)\}|([A-Za-z_][A-Za-z0-9_]*))$"
)
_SHELL_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_HOSTILE_ENV_RE = re.compile(
    r"^(?:CARGO_|NEXTEST_|PYTHON|PATH\+?=?|RUSTC|RUSTFLAGS|RUSTDOC|RUST_TEST_"
    r"|RUSTUP_|LD_|DYLD_|BASH_FUNC_|BASH_ENV\+?=?|ENV\+?=?|CDPATH\+?=?|GLOBIGNORE\+?="
    r"|PROMPT_COMMAND\+?=?|SHELLOPTS\+?=?|BASHOPTS\+?=?)"
)
_ALLOWED_ARM_EXPORTS = frozenset({
    "ANNEAL_CI_STRICT", "RUST_LOG", "RUST_BACKTRACE", "CARGO_TERM_COLOR",
})
_ALLOWED_CMD_PREFIX_ENV = _ALLOWED_ARM_EXPORTS
_ALLOWED_PYTHON_BIN_RE = re.compile(
    r"^(?:python(?:3(?:\.[0-9]+)?)?"
    r"|/(?:usr/bin|usr/local/bin|opt/anneal-nix/[A-Za-z0-9_.-]+/bin)/python(?:3(?:\.[0-9]+)?)?)$"
)
_PYTHON_BIN_RE = re.compile(r"^python(?:3(?:\.[0-9]+)?)?$")
_NEXTEST_BOOL_FLAGS = frozenset({
    "--workspace", "--all", "--locked", "--offline", "--frozen",
    "--no-fail-fast", "--no-capture", "--verbose", "-v",
    "--all-targets", "--all-features",
})
_NEXTEST_VAL_FLAGS = frozenset({
    "--failure-output", "--status-level", "--final-status-level",
    "--partition", "--profile", "-P", "--test-threads", "-j", "--jobs",
    "--config", "--target-dir", "--manifest-path", "--color",
    "--retries", "--max-fail",
})
_PY_BOOL_FLAGS = frozenset("IBEsSuv")
_UNITTEST_BOOL_FLAGS = frozenset({
    "-v", "--verbose", "-f", "--failfast", "-b", "--buffer",
    "-c", "--catch", "--locals",
})
_WRAPPER_CMDS = frozenset({"builtin", "command", "time"})
_FUNC_DEF_RE = re.compile(
    r"^\s*(?:function\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:\(\s*\))?\s*\{"
)


def _glob_match_segs(
    pat_segs: list[str], path_segs: list[str], *, subtree: bool = False
) -> bool:
    """Match normalized POSIX glob segments against path segments."""
    memo: dict[tuple[int, int], bool] = {}

    def _dp(pi: int, si: int) -> bool:
        key = (pi, si)
        if key in memo:
            return memo[key]
        if pi == len(pat_segs):
            res = subtree or si == len(path_segs)
        elif si == len(path_segs):
            if subtree:
                res = "__pycache__" not in pat_segs[pi:]
            else:
                res = all(seg == "**" for seg in pat_segs[pi:])
        elif pat_segs[pi] == "**":
            res = _dp(pi + 1, si) or _dp(pi, si + 1)
        else:
            pat = pat_segs[pi].replace("[^", "[!")
            res = fnmatch.fnmatchcase(path_segs[si], pat) and _dp(pi + 1, si + 1)
        memo[key] = res
        return res

    return _dp(0, 0)


def _exclude_masks_target(
    ex: str, prefix_segs: list[str], target_segs: list[str] | None
) -> bool:
    """Return True if an exclude glob may mask `prefix_segs` or `target_segs`."""
    raw = ex.strip()
    if not raw or raw.startswith(("/", "!")) or any(ch in raw for ch in ("{", "}", "\\")):
        return True
    while raw.startswith("./"):
        raw = raw[2:]
    pat_segs = [s for s in raw.rstrip("/").split("/") if s and s != "."]
    if not pat_segs or ".." in pat_segs:
        return True
    if _glob_match_segs(pat_segs, prefix_segs, subtree=True):
        return True
    if target_segs is None:
        return False
    return any(
        _glob_match_segs(pat_segs, target_segs[:k])
        for k in range(1, len(target_segs) + 1)
    )


def _glob_covers_path(
    job: dict[str, object], target_dir: str, *, target_file: str | None = None
) -> bool:
    """Return True if `job.inputs` has a glob covering `target_dir` without excluding it."""
    prefix_segs = [
        p for p in posixpath.normpath(target_dir).strip("/").split("/") if p and p != "."
    ]
    if not prefix_segs or ".." in prefix_segs:
        return False
    target_segs = (
        [s for s in posixpath.normpath(target_file).strip("/").split("/") if s and s != "."]
        if target_file
        else None
    )
    covering = {"**"} | {
        "/".join(prefix_segs[:i]) + "/**" for i in range(1, len(prefix_segs) + 1)
    }
    for inp in job.get("inputs", []):
        if not isinstance(inp, dict) or inp.get("kind") != "glob":
            continue
        inc = inp.get("include", [])
        exc = inp.get("exclude", [])
        if (
            isinstance(inc, list)
            and isinstance(exc, list)
            and any(g in inc for g in covering)
            and not any(
                _exclude_masks_target(str(ex), prefix_segs, target_segs) for ex in exc
            )
        ):
            return True
    return False


_HEREDOC_DELIM_WORD_RE = re.compile(
    r"""^(?:([A-Za-z_][A-Za-z0-9_-]*)|'([A-Za-z_][A-Za-z0-9_-]*)'|"([A-Za-z_][A-Za-z0-9_-]*)")$"""
)


def _is_heredoc_redir_pos(line: str, pos: int) -> bool:
    """Return True if `<<` at `pos` begins at a valid shell redirection position."""
    if pos == 0:
        return True
    prev = line[pos - 1]
    if prev in " \t;&|()":
        return True
    if prev.isdigit():
        k = pos - 1
        while k > 0 and line[k - 1].isdigit():
            k -= 1
        return k == 0 or line[k - 1] in " \t;&|()"
    return False


def _parse_heredoc_delim(
    line: str, pos: int
) -> tuple[str | None, bool, int, bool]:
    """Parse a strict plain or quoted identifier heredoc delimiter at `<<`."""
    if not _is_heredoc_redir_pos(line, pos):
        return None, False, pos, False
    j = pos + 2
    strip_tabs = False
    if j < len(line) and line[j] == "-":
        strip_tabs = True
        j += 1
    while j < len(line) and line[j] in " \t":
        j += 1
    if j >= len(line) or line[j] in ";&|<>()#":
        return None, strip_tabs, j, False
    start_w = j
    while j < len(line) and line[j] not in " \t;&|<>#)":
        j += 1
    word = line[start_w:j]
    m = _HEREDOC_DELIM_WORD_RE.fullmatch(word)
    if m is None:
        return None, strip_tabs, j, False
    delim = m.group(1) or m.group(2) or m.group(3)
    return delim, strip_tabs, j, True


def _scan_shell_line(line: str) -> tuple[str, list[tuple[str, bool]]]:
    """Strip unquoted `#` comments and collect heredoc delimiters outside `((...))`."""
    heredocs: list[tuple[str, bool]] = []
    in_sq = False
    in_dq = False
    esc = False
    arith = 0
    i = 0
    while i < len(line):
        ch = line[i]
        if esc:
            esc = False
        elif ch == "\\" and not in_sq:
            esc = True
        elif ch == "'" and not in_dq:
            in_sq = not in_sq
        elif ch == '"' and not in_sq:
            in_dq = not in_dq
        elif not in_sq and not in_dq:
            if ch == "#" and (i == 0 or line[i - 1] in " \t;|&()<>"):
                return line[:i], heredocs
            if line[i : i + 2] == "((":
                arith += 1
                i += 2
                continue
            if arith > 0 and line[i : i + 2] == "))":
                arith -= 1
                i += 2
                continue
            if line[i : i + 3] == "<<<":
                i += 3
                continue
            if arith == 0 and line[i : i + 2] == "<<":
                delim, strip_tabs, end_j, ok_hd = _parse_heredoc_delim(line, i)
                if ok_hd and delim is not None:
                    heredocs.append((delim, strip_tabs))
                    i = end_j
                    continue
        i += 1
    return line, heredocs


def _has_forbidden_shell_control_chars(sh_text: str) -> bool:
    """Return True if `sh_text` contains control or non-LF line-break chars."""
    return any(
        (ord(ch) < 32 and ch not in ("\t", "\n"))
        or ord(ch) == 127
        or ch in ("\x85", "\u2028", "\u2029")
        for ch in sh_text
    )


def _read_raw_utf8_exact(view: RepoView, rel_path: str) -> str | None:
    """Read UTF-8 bytes without universal-newline conversion (preserving CR)."""
    if not view.is_regular_file(rel_path)[0]:
        return None
    if isinstance(view, FilesystemRepoView):
        try:
            return (view.repo_root / rel_path).read_bytes().decode("utf-8")
        except (OSError, UnicodeDecodeError):
            return None
    if isinstance(view, GitRevRepoView):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        res = subprocess.run(
            ["git", "-C", str(view.repo_root), "show", "--end-of-options", f"{view.rev}:{rel_path}"],
            capture_output=True,
            env=env,
        )
        if res.returncode != 0:
            return None
        try:
            return res.stdout.decode("utf-8")
        except UnicodeDecodeError:
            return None
    return view.read_text(rel_path)


def _iter_non_heredoc_lines(sh_text: str):
    """Yield shell lines outside heredoc bodies using `_scan_shell_script_lines`."""
    scanned = _scan_shell_script_lines(sh_text)
    if scanned is not None:
        for _raw, code, top_code, start_top, end_top, _s, _e in scanned:
            if not start_top and not end_top and not top_code.strip():
                continue
            yield code
        return
    pending: list[tuple[str, bool]] = []
    for line in sh_text.split("\n"):
        if pending:
            delim, strip_tabs = pending[0]
            candidate = line.lstrip("\t") if strip_tabs else line
            if candidate == delim:
                pending.pop(0)
            continue
        yield line
        _, heredocs = _scan_shell_line(line)
        pending.extend(heredocs)


def _scan_shell_script_lines(
    sh_text: str,
) -> list[tuple[str, str, str, bool, bool, int, int]] | None:
    """Scan shell lines tracking continuations, quotes, `$()`/backticks, and heredocs.

    Joins unquoted/double-quoted/substitution backslash-newline continuations
    before emitting logical lines (outside single quotes and heredoc bodies),
    matching POSIX shell line continuation rules. Returns a list of
    `(raw_line, code_no_comment, top_code, start_top, end_top, start_idx,
    end_idx)` tuples where `top_code` has the exact same length as
    `code_no_comment` with every character inside quotes, command
    substitutions, arithmetic expansions, backticks, heredoc headers, or
    backslash escapes replaced by a space. Returns `None` if any continuation,
    quote, command substitution, backtick, or heredoc is unterminated at EOF.
    """
    if _has_forbidden_shell_control_chars(sh_text):
        return None
    pending_heredocs: list[tuple[str, bool]] = []
    stack: list[str] = []
    cmdsub_parens: list[int] = []
    arith_parens: list[int] = []
    bracket_depths: list[int] = []
    out: list[tuple[str, str, str, bool, bool, int, int]] = []

    acc_raw: list[str] = []
    acc_code: list[str] = []
    acc_top: list[str] = []
    acc_start_top: bool | None = None
    acc_start_idx = 0
    continuing = False
    open_multiline_kind: str | None = None

    for raw_idx, raw_line in enumerate(sh_text.split("\n")):
        if not continuing and pending_heredocs:
            delim, strip_tabs = pending_heredocs[0]
            cand = raw_line.lstrip("\t") if strip_tabs else raw_line
            if cand == delim:
                pending_heredocs.pop(0)
            continue

        if acc_start_top is None:
            acc_start_top = not stack
            acc_start_idx = raw_idx
        top_chars: list[str] = []
        code_end = len(raw_line)
        line_continued = False
        last_sq_open_idx = -1
        i = 0

        while i < len(raw_line):
            ch = raw_line[i]
            ctx = stack[-1] if stack else "top"
            if ctx == "sq":
                if ch == "'":
                    stack.pop()
                top_chars.append(" ")
                i += 1
            elif ctx == "ansisq":
                if ch == "\\" and i + 1 < len(raw_line):
                    top_chars.extend((" ", " "))
                    i += 2
                    continue
                if ch == "'":
                    stack.pop()
                top_chars.append(" ")
                i += 1
            elif ctx == "bt":
                if ch == "\\" and i == len(raw_line) - 1:
                    code_end = i
                    line_continued = True
                    break
                if ch == "\\" and i + 1 < len(raw_line):
                    top_chars.extend((" ", " "))
                    i += 2
                    continue
                if ch == "`":
                    stack.pop()
                top_chars.append(" ")
                i += 1
            elif ctx == "arith":
                if ch == "\\" and i == len(raw_line) - 1:
                    code_end = i
                    line_continued = True
                    break
                if ch in ("#", "'", '"', "`", ";"):
                    return None
                if ch == "(":
                    arith_parens[-1] += 1
                    top_chars.append(" ")
                    i += 1
                elif raw_line[i : i + 2] == "))" and arith_parens[-1] == 0:
                    arith_parens.pop()
                    stack.pop()
                    top_chars.extend((" ", " "))
                    i += 2
                elif ch == ")":
                    if arith_parens[-1] == 0:
                        return None
                    arith_parens[-1] -= 1
                    top_chars.append(" ")
                    i += 1
                else:
                    top_chars.append(" ")
                    i += 1
            elif ctx == "legacy_arith":
                if ch == "\\" and i == len(raw_line) - 1:
                    code_end = i
                    line_continued = True
                    break
                if ch in ("#", "'", '"', "`", ";"):
                    return None
                if ch == "[":
                    bracket_depths[-1] += 1
                elif ch == "]":
                    bracket_depths[-1] -= 1
                    if bracket_depths[-1] == 0:
                        bracket_depths.pop()
                        stack.pop()
                top_chars.append(" ")
                i += 1
            elif ctx == "param":
                if ch == "\\" and i == len(raw_line) - 1:
                    code_end = i
                    line_continued = True
                    break
                if ch == "\\" and i + 1 < len(raw_line):
                    top_chars.extend((" ", " "))
                    i += 2
                    continue
                if raw_line[i : i + 2] == "$'":
                    stack.append("ansisq")
                    top_chars.extend((" ", " "))
                    i += 2
                    continue
                if ch == "'":
                    if not stack:
                        last_sq_open_idx = i
                    stack.append("sq")
                    top_chars.append(" ")
                    i += 1
                elif ch == '"':
                    stack.append("dq")
                    top_chars.append(" ")
                    i += 1
                elif ch == "`":
                    stack.append("bt")
                    top_chars.append(" ")
                    i += 1
                elif raw_line[i : i + 3] == "$((":
                    stack.append("arith")
                    arith_parens.append(0)
                    top_chars.extend((" ", " ", " "))
                    i += 3
                elif raw_line[i : i + 2] == "$(":
                    stack.append("cmdsub")
                    cmdsub_parens.append(1)
                    top_chars.extend((" ", " "))
                    i += 2
                elif raw_line[i : i + 2] == "${":
                    stack.append("param")
                    top_chars.extend((" ", " "))
                    i += 2
                elif raw_line[i : i + 2] == "$[":
                    stack.append("legacy_arith")
                    bracket_depths.append(1)
                    top_chars.extend((" ", " "))
                    i += 2
                elif ch == "}":
                    stack.pop()
                    top_chars.append(" ")
                    i += 1
                else:
                    top_chars.append(" ")
                    i += 1
            elif ctx == "dq":
                if ch == "\\" and i == len(raw_line) - 1:
                    code_end = i
                    line_continued = True
                    break
                if (
                    ch == "\\"
                    and i + 1 < len(raw_line)
                    and raw_line[i + 1] in ("\\", '"', "$", "`")
                ):
                    top_chars.extend((" ", " "))
                    i += 2
                    continue
                if ch == '"':
                    stack.pop()
                    top_chars.append(" ")
                    i += 1
                elif raw_line[i : i + 3] == "$((":
                    stack.append("arith")
                    arith_parens.append(0)
                    top_chars.extend((" ", " ", " "))
                    i += 3
                elif raw_line[i : i + 2] == "$(":
                    stack.append("cmdsub")
                    cmdsub_parens.append(1)
                    top_chars.extend((" ", " "))
                    i += 2
                elif raw_line[i : i + 2] == "${":
                    stack.append("param")
                    top_chars.extend((" ", " "))
                    i += 2
                elif raw_line[i : i + 2] == "$[":
                    stack.append("legacy_arith")
                    bracket_depths.append(1)
                    top_chars.extend((" ", " "))
                    i += 2
                elif ch == "`":
                    stack.append("bt")
                    top_chars.append(" ")
                    i += 1
                else:
                    top_chars.append(" ")
                    i += 1
            else:
                if ch == "\\" and i == len(raw_line) - 1:
                    code_end = i
                    line_continued = True
                    break
                if ch == "\\" and i + 1 < len(raw_line):
                    top_chars.extend((" ", " "))
                    i += 2
                    continue
                if raw_line[i : i + 2] == "$'":
                    stack.append("ansisq")
                    top_chars.extend((" ", " "))
                    i += 2
                    continue
                if ch == "'":
                    if not stack:
                        last_sq_open_idx = i
                    stack.append("sq")
                    top_chars.append(" ")
                    i += 1
                elif ch == '"':
                    stack.append("dq")
                    top_chars.append(" ")
                    i += 1
                elif ch == "`":
                    stack.append("bt")
                    top_chars.append(" ")
                    i += 1
                elif raw_line[i : i + 3] == "$((":
                    stack.append("arith")
                    arith_parens.append(0)
                    top_chars.extend((" ", " ", " "))
                    i += 3
                elif raw_line[i : i + 2] == "((":
                    stack.append("arith")
                    arith_parens.append(0)
                    top_chars.extend((" ", " "))
                    i += 2
                elif raw_line[i : i + 2] == "$(":
                    stack.append("cmdsub")
                    cmdsub_parens.append(1)
                    top_chars.extend((" ", " "))
                    i += 2
                elif raw_line[i : i + 2] == "${":
                    stack.append("param")
                    top_chars.extend((" ", " "))
                    i += 2
                elif raw_line[i : i + 2] == "$[":
                    stack.append("legacy_arith")
                    bracket_depths.append(1)
                    top_chars.extend((" ", " "))
                    i += 2
                elif ch == "#":
                    prev_ch = (
                        raw_line[i - 1]
                        if i > 0
                        else (acc_code[-1][-1] if continuing and acc_code and acc_code[-1] else None)
                    )
                    if prev_ch in (None, " ", "\t", ";", "|", "&"):
                        code_end = i
                        break
                    if prev_ch in ("(", ")", "<", ">", "}", "'", '"', "`"):
                        return None
                    top_chars.append(ch if ctx == "top" else " ")
                    i += 1
                else:
                    if ctx == "cmdsub":
                        if ch == "(":
                            cmdsub_parens[-1] += 1
                        elif ch == ")":
                            cmdsub_parens[-1] -= 1
                            if cmdsub_parens[-1] == 0:
                                cmdsub_parens.pop()
                                stack.pop()
                    if raw_line[i : i + 3] == "<<<":
                        top_chars.extend((" ", " ", " "))
                        i += 3
                        continue
                    if raw_line[i : i + 2] == "<<":
                        delim, strip_tabs, end_j, ok_hd = _parse_heredoc_delim(raw_line, i)
                        if not ok_hd or delim is None:
                            return None
                        pending_heredocs.append((delim, strip_tabs))
                        top_chars.extend([" "] * (end_j - i))
                        i = end_j
                        continue
                    top_chars.append(ch if ctx == "top" else " ")
                    i += 1

        piece_code = raw_line[:code_end]
        acc_raw.append(piece_code if line_continued else raw_line)
        acc_code.append(piece_code)
        acc_top.append("".join(top_chars))
        if line_continued:
            continuing = True
            continue

        joined_raw = "".join(acc_raw)
        joined_code = "".join(acc_code)
        joined_top = "".join(acc_top)

        # Enforce strict single-shape multi-line boundaries:
        # - Plain `'...'` must open as a standalone trailing `'` after
        #   whitespace on a non-empty command line and close on a line
        #   containing only `'`.
        # - Heredoc-bearing `$()` must close on the very next non-heredoc line
        #   with `)` or `)"`.
        if open_multiline_kind == "sq" and not stack:
            if joined_raw.strip() != "'":
                return None
            open_multiline_kind = None
        elif open_multiline_kind == "heredoc_cmdsub":
            if stack or joined_raw.strip() not in (")", ')"'):
                return None
            open_multiline_kind = None
        elif stack:
            if stack == ["sq"]:
                if open_multiline_kind == "sq":
                    if "'" in joined_raw:
                        return None
                elif open_multiline_kind is None:
                    if (
                        not acc_start_top
                        or last_sq_open_idx <= 0
                        or raw_line[last_sq_open_idx - 1] not in (" ", "\t")
                        or not raw_line[:last_sq_open_idx].strip()
                        or raw_line[last_sq_open_idx + 1 :].strip() != ""
                    ):
                        return None
                    open_multiline_kind = "sq"
            elif stack in (["cmdsub"], ["dq", "cmdsub"]) and pending_heredocs:
                open_multiline_kind = "heredoc_cmdsub"
            else:
                return None

        out.append((
            joined_raw,
            joined_code,
            joined_top,
            bool(acc_start_top),
            not stack,
            acc_start_idx,
            raw_idx + 1,
        ))
        acc_raw.clear()
        acc_code.clear()
        acc_top.clear()
        acc_start_top = None
        continuing = False

    if continuing or stack or pending_heredocs:
        return None
    return out


def _shlex_tokens(text: str, *, punct: str = "") -> list[str] | None:
    """Tokenize a shell line with `shlex`, returning None on syntax error."""
    code = _scan_shell_line(text)[0]
    try:
        lex = shlex.shlex(code, posix=True, punctuation_chars=punct)
        lex.whitespace_split = True
        lex.commenters = ""
        return list(lex)
    except ValueError:
        return None


def _join_shell_continuations(lines) -> list[str]:
    """Join lines ending in an unescaped trailing backslash."""
    out: list[str] = []
    buf: list[str] = []
    for line in lines:
        s = line.rstrip("\r")
        code = _scan_shell_line(s)[0]
        trailing_bs = len(code) - len(code.rstrip("\\"))
        if code == s and trailing_bs % 2 == 1:
            buf.append(s[:-1])
        else:
            out.append("".join((*buf, s)))
            buf = []
    if buf:
        out.append("".join(buf))
    return out


_SHELL_PUNCT_ONLY_RE = re.compile(r"^[;&|()]+$")
_SHELL_PUNCT_SPLIT_RE = re.compile(r";;&|;;|;&|&&|\|\||\|&|\(\(|\)\)|[;&|()]")
_SHELL_ARR_LHS_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*\+?=$")
_SHELL_REDIR_OP_RE = re.compile(
    r"^(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?(?:<<<|<<-?|<>|>>|>&|<&|&>>|&>|[<>])$"
)
_SHELL_REDIR_PREFIX_RE = re.compile(
    r"^(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?(?:<<<|<<-?|<>|>>|>&|<&|&>>|&>|[<>])"
)
_SHELL_REDIR_AMP_BASE_RE = re.compile(
    r"^(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?[<>]$"
)
_SHELL_CMD_PREFIX_KWS = frozenset({
    "!", "if", "elif", "while", "until", "then", "do", "else", "{",
})
_SHELL_OPS = frozenset({
    ";", ";;", ";&", ";;&", "&&", "||", "|", "|&", "&", "(", ")", "((", "))",
})


def _cur_is_arr_lhs(cur: list[str]) -> bool:
    """Return True if `cur` is a pure array assignment prefix like `local A=`."""
    if not cur or _SHELL_ARR_LHS_RE.fullmatch(cur[-1]) is None:
        return False
    return all(
        t in ("local", "export", "declare", "typeset") or t.startswith("-")
        for t in cur[:-1]
    )


def _seg_is_array_assign(seg: list[str]) -> bool:
    """Return True if `seg` is a validated single-line `NAME=( ... )` segment."""
    if not seg or seg[-1] != ")":
        return False
    try:
        open_idx = seg.index("(")
    except ValueError:
        return False
    return _cur_is_arr_lhs(seg[:open_idx])


def _split_shell_segs(
    line: str, p_depth: int = 0
) -> tuple[list[tuple[str | None, list[str], str | None, int]], int] | None:
    """Split a shell line into operator-delimited command segments and subshell depth."""
    raw_toks = _shlex_tokens(line, punct=";&|()")
    if raw_toks is None:
        return None
    toks: list[str] = []
    for tok in raw_toks:
        if _SHELL_PUNCT_ONLY_RE.fullmatch(tok):
            toks.extend(_SHELL_PUNCT_SPLIT_RE.findall(tok))
        else:
            toks.append(tok)
    segs: list[tuple[str | None, list[str], str | None, int]] = []
    cur: list[str] = []
    prev: str | None = None
    in_db = False
    in_arith = False
    arith_p = 0
    in_arr = False
    arr_closed = False
    idx = 0
    while idx < len(toks):
        tok = toks[idx]
        idx += 1
        if in_db:
            cur.append(tok)
            if tok == "]]":
                in_db = False
            continue
        if in_arith:
            cur.append(tok)
            if tok == "((":
                arith_p += 2
            elif tok == "(":
                arith_p += 1
            elif tok == "))":
                if arith_p == 0:
                    in_arith = False
                elif arith_p >= 2:
                    arith_p -= 2
                else:
                    return None
            elif tok == ")":
                if arith_p == 0:
                    return None
                arith_p -= 1
            continue
        if in_arr:
            if tok == ")":
                cur.append(tok)
                in_arr = False
                arr_closed = True
            elif tok in _SHELL_OPS:
                return None
            else:
                cur.append(tok)
            continue
        if arr_closed:
            if tok not in _SHELL_OPS or tok in ("(", "((", "))"):
                return None
        if tok == "&" and cur and _SHELL_REDIR_AMP_BASE_RE.fullmatch(cur[-1]):
            if idx < len(toks) and toks[idx] not in _SHELL_OPS:
                cur[-1] = f"{cur[-1]}&{toks[idx]}"
                idx += 1
            else:
                cur[-1] = f"{cur[-1]}&"
            continue
        if tok == "[[" and all(t in _SHELL_CMD_PREFIX_KWS for t in cur):
            in_db = True
            cur.append(tok)
            continue
        if tok == "((" and (
            all(t in _SHELL_CMD_PREFIX_KWS for t in cur)
            or (cur and cur[-1].endswith("$"))
        ):
            in_arith = True
            arith_p = 0
            cur.append(tok)
            continue
        if tok == "(" and _cur_is_arr_lhs(cur):
            in_arr = True
            cur.append(tok)
            continue
        if tok in _SHELL_OPS:
            if tok in ("((", "))"):
                return None
            if cur:
                segs.append((prev, cur, tok, p_depth))
                cur = []
                arr_closed = False
            if tok == "(":
                p_depth += 1
            elif tok == ")":
                p_depth = max(0, p_depth - 1)
            prev = tok
        else:
            cur.append(tok)
    if in_db or in_arith or in_arr:
        return None
    if cur:
        segs.append((prev, cur, None, p_depth))
    return segs, p_depth


def _is_nonliteral_shell_head(
    head: str, *, allowed_var_heads: set[str] | None = None
) -> bool:
    """Return True if a command head contains expansion/glob/quote metacharacters."""
    if not head:
        return False
    if allowed_var_heads and head in allowed_var_heads:
        return False
    if head in ("[", "[[", "(("):
        return False
    if head.startswith("~"):
        return True
    return any(
        ch in head
        for ch in ("$", "`", "'", '"', "\\", "{", "}", "*", "?", "[", "]", "<", ">")
    )


_SHELL_OUT_REDIR_RE = re.compile(
    r"^(?:[0-9]+|\{[A-Za-z_][A-Za-z0-9_]*\})?(>>|\>\||>&|&>>|&>|<>|>)(.*)$"
)
# Allowlisted repo CI helper scripts invoked by the reviewed
# `ci/run_anneal_check.sh`. Their contents are trusted by path (protected by
# CI-owner review and `--mode phase0-diff` scope restrictions) while verified
# as regular files.
_ALLOWED_CI_PY_SCRIPTS = frozenset({
    "ci/check_minirust_pin.py",
    "ci/check_taxonomy_lockstep.py",
    "ci/check_phase0_tripwires.py",
    "ci/check_unstable_registry.py",
    "ci/check_cartridges_lock.py",
    "ci/check_verdict_locks.py",
    "ci/check_experimental_isolation.py",
    "ci/check_bundle_tree.py",
    "ci/check_mir_differential.py",
})
_ALLOWED_CI_SH_SCRIPTS = frozenset({
    "./ci/check_todo.sh",
    "./ci/check_non_stable_version.sh",
    "./ci/check_actions.sh",
    "./ci/check_job_dependencies.sh",
})


_ALLOWED_DQ_EXP_RE = re.compile(
    r"^(?:\$[A-Za-z_][A-Za-z0-9_]*"
    r"|\$\{[A-Za-z_][A-Za-z0-9_]*\}"
    r"|\$\{[A-Za-z_][A-Za-z0-9_]*\[@\]\}"
    r"|count:\$(?:SHARD_SPEC|\{SHARD_SPEC\}))$"
)
_UNSAFE_CMD_VAL_RE = re.compile(r"[\s{}$*?\[\]~`\\]")


def _line_expansions_and_quotes_safe(line: str) -> bool:
    """Reject unquoted brace/glob/tilde/`$` expansions and non-allowlisted `\"...\"` expansions."""
    code = _scan_shell_line(line)[0]
    i = 0
    n = len(code)
    in_sq = False
    in_dq = False
    sq_start = -1
    dq_start = -1
    while i < n:
        ch = code[i]
        if in_sq:
            if ch == "'":
                sq_body = code[sq_start + 1 : i]
                if any(tok in sq_body for tok in ("$(", "`", "[", "${")):
                    return False
                in_sq = False
            i += 1
            continue
        if in_dq:
            if ch == "\\" or ch == "`":
                return False
            if ch == '"':
                dq_body = code[dq_start + 1 : i]
                if "$" in dq_body and _ALLOWED_DQ_EXP_RE.fullmatch(dq_body) is None:
                    return False
                in_dq = False
            i += 1
            continue
        if ch == "'":
            in_sq = True
            sq_start = i
            i += 1
            continue
        if ch == '"':
            in_dq = True
            dq_start = i
            i += 1
            continue
        if ch in "{}$*?[]~`!\\":
            return False
        i += 1
    return not in_sq and not in_dq


def _seg_output_redirs_safe(seg: list[str]) -> bool:
    """Reject output redirections except `/dev/null` and FD dups on the test command."""
    i = 0
    while i < len(seg):
        tok = seg[i]
        i += 1
        m = _SHELL_OUT_REDIR_RE.match(tok)
        if m is None:
            continue
        op, target = m.group(1), m.group(2)
        if not target:
            if i >= len(seg):
                return False
            target = seg[i]
            i += 1
        if op == ">&":
            if target not in ("1", "2", "-"):
                return False
            continue
        if target != "/dev/null":
            return False
    return True


def _extract_cmdsubs_from_line(line: str) -> list[str] | None:
    """Extract all `$(...)` bodies; fail closed on backticks, `<(...)`, or unclosed `$(`."""
    code = _scan_shell_line(line)[0]
    out: list[str] = []
    in_sq = False
    in_dq = False
    i = 0
    n = len(code)
    while i < n:
        ch = code[i]
        if in_sq:
            if ch == "'":
                in_sq = False
            i += 1
            continue
        if ch == "\\" and i + 1 < n:
            i += 2
            continue
        if ch == "'" and not in_dq:
            in_sq = True
            i += 1
            continue
        if ch == '"':
            in_dq = not in_dq
            i += 1
            continue
        if ch == "`":
            return None
        if not in_dq and code[i : i + 2] in ("<(", ">("):
            return None
        if code[i : i + 3] == "$((":
            i += 3
            continue
        if code[i : i + 2] == "$(":
            depth = 1
            j = i + 2
            sub_sq = False
            sub_dq = False
            while j < n and depth > 0:
                c = code[j]
                if sub_sq:
                    if c == "'":
                        sub_sq = False
                    j += 1
                    continue
                if c == "\\" and j + 1 < n:
                    j += 2
                    continue
                if c == "'" and not sub_dq:
                    sub_sq = True
                elif c == '"':
                    sub_dq = not sub_dq
                elif not sub_dq:
                    if c == "(":
                        depth += 1
                    elif c == ")":
                        depth -= 1
                j += 1
            if depth != 0:
                return None
            inner = code[i + 2 : j - 1]
            out.append(inner)
            nested = _extract_cmdsubs_from_line(inner)
            if nested is None:
                return None
            out.extend(nested)
            i = j
            continue
        i += 1
    return out


def _unwrap_shell_head(seg: list[str]) -> tuple[str, list[str]]:
    """Strip leading `!`, env assignments, redirections, and wrappers."""
    if _seg_is_array_assign(seg):
        return "", []
    j = 1 if seg and seg[0] == "!" else 0
    while j < len(seg):
        if _SHELL_ASSIGN_RE.match(seg[j]):
            j += 1
        elif _SHELL_REDIR_OP_RE.fullmatch(seg[j]):
            j += 2
        elif _SHELL_REDIR_PREFIX_RE.match(seg[j]):
            j += 1
        elif seg[j] in _WRAPPER_CMDS:
            j += 1
            while j < len(seg) and seg[j].startswith("-"):
                j += 1
                if seg[j - 1] == "--":
                    break
        else:
            break
    return (seg[j], seg[j + 1 :]) if j < len(seg) else ("", [])


def _is_hostile_set_cmd(head: str, rest: list[str]) -> bool:
    """Return True if `set` enables `noexec`/`allexport` or disables `errexit`/`pipefail`."""
    if head != "set":
        return False
    for idx, tok in enumerate(rest):
        if tok.startswith("-") and not tok.startswith("--"):
            if "n" in tok[1:] or "a" in tok[1:]:
                return True
        if tok.startswith("+") and not tok.startswith("++"):
            if "e" in tok[1:] or "E" in tok[1:]:
                return True
        if (
            tok.startswith("-")
            and not tok.startswith("--")
            and tok.endswith("o")
            and idx + 1 < len(rest)
            and rest[idx + 1] in ("noexec", "allexport")
        ):
            return True
        if (
            tok.startswith("+")
            and not tok.startswith("++")
            and tok.endswith("o")
            and idx + 1 < len(rest)
            and rest[idx + 1] in ("errexit", "pipefail")
        ):
            return True
        if tok in ("noexec", "allexport"):
            return True
    return False


def _is_hostile_env_assign(tok: str) -> bool:
    """Return True if `tok` assigns an execution-affecting env var."""
    return bool(_HOSTILE_ENV_RE.match(tok))


def _seg_has_hostile_env(seg: list[str]) -> bool:
    """Return True if a command segment sets or exports an unapproved env var."""
    j = 1 if seg and seg[0] == "!" else 0
    while j < len(seg):
        if _SHELL_REDIR_OP_RE.fullmatch(seg[j]):
            j += 2
        elif _SHELL_REDIR_PREFIX_RE.match(seg[j]):
            j += 1
        else:
            break
    prefix_toks: list[str] = []
    while j < len(seg) and _SHELL_ASSIGN_RE.match(seg[j]):
        if _is_hostile_env_assign(seg[j]):
            return True
        prefix_toks.append(seg[j])
        j += 1
    if prefix_toks and j < len(seg) and not seg[j].startswith("("):
        for tok in prefix_toks:
            key, _, _ = tok.partition("=")
            if key.endswith("+") or key not in _ALLOWED_CMD_PREFIX_ENV:
                return True
    return False


def _star_arm_exits_nonzero(lines: list[str]) -> bool:
    """Return True iff a `*)` catch-all arm exits unconditionally with a nonzero status."""
    kw_depth = 0
    p_depth = 0
    last_top_exit_nonzero = False
    for line in _join_shell_continuations(lines):
        code = _scan_shell_line(line)[0].strip()
        if not code:
            continue
        parsed = _split_shell_segs(line, p_depth)
        if parsed is None:
            return False
        segs, p_depth = parsed
        for prev_op, seg, next_op, seg_pd in segs:
            while seg and seg[0] in ("fi", "done", "esac", "}"):
                kw_depth = max(0, kw_depth - 1)
                seg = seg[1:]
            while seg and seg[0] in ("then", "do", "else", "elif"):
                seg = seg[1:]
            while seg and seg[0] in ("if", "for", "while", "until", "case", "{"):
                kw_depth += 1
                seg = seg[1:]
            if not seg:
                continue
            head, rest = _unwrap_shell_head(seg)
            if (
                _is_nonliteral_shell_head(head)
                or head in ("trap", "eval", "exec", "return")
                or _is_hostile_set_cmd(head, rest)
            ):
                return False
            is_nonzero_exit = (
                head == "exit"
                and len(rest) == 1
                and rest[0].isdigit()
                and 1 <= int(rest[0]) <= 255
            )
            if head == "exit" and not is_nonzero_exit:
                return False
            if kw_depth == 0 and seg_pd == 0:
                if (
                    is_nonzero_exit
                    and prev_op not in ("||", "&&", "|", "&")
                    and next_op not in ("||", "&&", "|", "&")
                ):
                    last_top_exit_nonzero = True
                else:
                    last_top_exit_nonzero = False
    return kw_depth == 0 and p_depth == 0 and last_top_exit_nonzero


def _extract_shell_case_body(
    sh_text: str, label: str
) -> tuple[
    str | None,
    dict[str, list[str]],
    list[str],
    list[str],
    str | None,
    tuple[int, int, int, int, list[tuple[str, int, int]]] | None,
]:
    """Extract unique reachable `label)` body, helpers, pre/post-case lines, case word, and raw spans."""
    funcs: dict[str, list[str]] = {}
    pre_case: list[str] = []
    post_case: list[str] = []
    bodies: list[list[str]] = []
    body_spans_list: list[tuple[int, int, list[tuple[str, int, int]]]] = []
    scanned = _scan_shell_script_lines(sh_text)
    if scanned is None:
        return None, funcs, pre_case, post_case, None, None

    fn_name: str | None = None
    fn_depth = 0
    case_depth = 0
    case_count = 0
    case_word: str | None = None
    case_start_idx = -1
    esac_end_idx = -1
    case_matched = False
    in_other = False
    cur_arm: list[str] | None = None
    cur_arm_header_end = -1
    cur_arm_spans: list[tuple[str, int, int]] = []
    star_arm: list[str] | None = None
    star_arm_count = 0
    case_top_re = re.compile(r"^\s*case\b.*\bin\s*$")
    case_raw_re = re.compile(r"^\s*case\s+(.+?)\s+in\s*$")
    clean_end_re = re.compile(r"(?<!;);;\s*$")
    fallthrough_re = re.compile(r"(?:;;&|(?<!;);&)")
    esac_re = re.compile(r"^\s*esac\b")
    any_case_kw_re = re.compile(r"\b(?:case|esac)\b")
    line_start_case_kw_re = re.compile(r"^\s*(?:case|esac)\b")

    for line, code, top_code, start_top, end_top, s_idx, e_idx in scanned:
        if any_case_kw_re.search(top_code) and not line_start_case_kw_re.match(top_code):
            return None, funcs, pre_case, post_case, None, None
        if fn_name is not None:
            funcs[fn_name].append(line)
            fn_depth += top_code.count("{") - top_code.count("}")
            if fn_depth <= 0 and end_top:
                fn_name = None
                fn_depth = 0
            continue
        if case_depth == 0:
            if start_top:
                fm = _FUNC_DEF_RE.match(top_code)
                if fm is not None:
                    fn_name = fm.group(1)
                    funcs.setdefault(fn_name, []).append(code[fm.end() :])
                    fn_depth = top_code.count("{") - top_code.count("}")
                    if fn_depth <= 0 and end_top:
                        fn_name = None
                        fn_depth = 0
                    continue
                if case_top_re.match(top_code):
                    cm = case_raw_re.match(code)
                    if cm is None or not end_top:
                        return None, funcs, pre_case, post_case, None, None
                    case_count += 1
                    if case_count > 1:
                        return None, funcs, pre_case, post_case, None, None
                    raw_word = cm.group(1).strip()
                    if (
                        len(raw_word) >= 2
                        and raw_word[0] == '"'
                        and raw_word[-1] == '"'
                    ):
                        raw_word = raw_word[1:-1]
                    case_word = raw_word
                    case_start_idx = s_idx
                    if re.search(r"\besac\b", top_code):
                        return None, funcs, pre_case, post_case, None, None
                    case_depth = 1
                    case_matched = False
                    in_other = False
                    continue
            if any_case_kw_re.search(top_code):
                return None, funcs, pre_case, post_case, None, None
            if case_count == 0:
                pre_case.append(line)
            else:
                post_case.append(line)
            continue

        if re.search(r"\bcase\b", top_code):
            return None, funcs, pre_case, post_case, None, None
        em = esac_re.match(top_code)
        if em is not None:
            if not end_top or cur_arm is not None:
                return None, funcs, pre_case, post_case, None, None
            rest_top = top_code[em.end() :]
            if (rest_top and rest_top[0] == "=") or any_case_kw_re.search(rest_top):
                return None, funcs, pre_case, post_case, None, None
            if star_arm is not None:
                if not _star_arm_exits_nonzero(star_arm):
                    return None, funcs, pre_case, post_case, None, None
                star_arm = None
            case_depth = 0
            in_other = False
            esac_end_idx = e_idx
            trailing = code[em.end() :].strip()
            if trailing:
                post_case.append(trailing)
            continue
        if any_case_kw_re.search(top_code):
            return None, funcs, pre_case, post_case, None, None

        if cur_arm is None and not in_other:
            if not start_top or not top_code.strip():
                continue
            rparen = top_code.find(")")
            if rparen == -1:
                continue
            pat_top = top_code[:rparen]
            if ";" in pat_top or "#" in pat_top:
                return None, funcs, pre_case, post_case, None, None
            raw_pat_str = code[:rparen].strip()
            if raw_pat_str.startswith("("):
                raw_pat_str = raw_pat_str[1:].strip()
            raw_pats = [p.strip() for p in raw_pat_str.split("|")]
            if not raw_pats or any(
                raw_p != "*" and not re.fullmatch(r"[A-Za-z0-9_.-]+", raw_p)
                for raw_p in raw_pats
            ):
                return None, funcs, pre_case, post_case, None, None
            pats = raw_pats
            inline_top = top_code[rparen + 1 :].strip()
            inline_raw = code[rparen + 1 :].strip()
            if fallthrough_re.search(inline_top):
                return None, funcs, pre_case, post_case, None, None
            ends = bool(clean_end_re.search(inline_top))
            if ends:
                if not end_top:
                    return None, funcs, pre_case, post_case, None, None
                pre_top = clean_end_re.sub("", inline_top)
                if ";;" in pre_top:
                    return None, funcs, pre_case, post_case, None, None
                cmd = inline_raw[: len(pre_top.rstrip())].strip() if inline_raw else ""
                if clean_end_re.search(inline_raw):
                    cmd = clean_end_re.sub("", inline_raw).strip()
            else:
                if ";;" in inline_top:
                    return None, funcs, pre_case, post_case, None, None
                cmd = inline_raw
            if label in pats:
                if case_matched:
                    return None, funcs, pre_case, post_case, None, None
                case_matched = True
                if not end_top:
                    return None, funcs, pre_case, post_case, None, None
                if ends:
                    bodies.append([cmd] if cmd else [])
                    body_spans_list.append(
                        (s_idx, e_idx, [(cmd, s_idx, e_idx)] if cmd else [])
                    )
                else:
                    cur_arm = [cmd] if cmd else []
                    cur_arm_header_end = s_idx if cmd else e_idx
                    cur_arm_spans = [(cmd, s_idx, e_idx)] if cmd else []
            else:
                if not end_top:
                    return None, funcs, pre_case, post_case, None, None
                is_star = "*" in raw_pats
                if is_star:
                    case_matched = True
                    star_arm_count += 1
                    cand_star = [cmd] if cmd else []
                    if ends:
                        if not _star_arm_exits_nonzero(cand_star):
                            return None, funcs, pre_case, post_case, None, None
                    else:
                        star_arm = cand_star
                in_other = not ends
        elif in_other:
            if fallthrough_re.search(top_code):
                return None, funcs, pre_case, post_case, None, None
            if clean_end_re.search(top_code):
                if not end_top or ";;" in clean_end_re.sub("", top_code):
                    return None, funcs, pre_case, post_case, None, None
                if star_arm is not None:
                    pre = clean_end_re.sub("", code).strip()
                    if pre:
                        star_arm.append(pre)
                    if not _star_arm_exits_nonzero(star_arm):
                        return None, funcs, pre_case, post_case, None, None
                    star_arm = None
                in_other = False
            elif ";;" in top_code:
                return None, funcs, pre_case, post_case, None, None
            elif star_arm is not None:
                if not end_top:
                    return None, funcs, pre_case, post_case, None, None
                star_arm.append(line)
        elif fallthrough_re.search(top_code):
            return None, funcs, pre_case, post_case, None, None
        elif clean_end_re.search(top_code):
            if not end_top or ";;" in clean_end_re.sub("", top_code):
                return None, funcs, pre_case, post_case, None, None
            pre = clean_end_re.sub("", code).strip()
            if pre:
                cur_arm.append(pre)
                cur_arm_spans.append((pre, s_idx, e_idx))
                arm_close_start = e_idx
            else:
                arm_close_start = s_idx
            bodies.append(cur_arm)
            body_spans_list.append((cur_arm_header_end, arm_close_start, cur_arm_spans))
            cur_arm = None
            cur_arm_spans = []
        else:
            if not end_top or ";;" in top_code:
                return None, funcs, pre_case, post_case, None, None
            cur_arm.append(line)
            cur_arm_spans.append((line, s_idx, e_idx))

    if (
        case_depth != 0
        or cur_arm is not None
        or star_arm is not None
        or len(bodies) != 1
        or star_arm_count != 1
        or case_start_idx < 0
        or esac_end_idx < 0
    ):
        return None, funcs, pre_case, post_case, None, None
    arm_hdr_end, arm_cls_start, arm_spans = body_spans_list[0]
    pin_info = (case_start_idx, esac_end_idx, arm_hdr_end, arm_cls_start, arm_spans)
    return "\n".join(bodies[0]), funcs, pre_case, post_case, case_word, pin_info


def _script_has_indirect_write(sh_text: str, var_name: str, *, allow_append: bool = False) -> bool:
    """Return True if `sh_text` writes `var_name` via subscript, printf -v, read, mapfile, :=, or append."""
    esc = re.escape(var_name)
    parts = [
        rf"(?:^|[;\s(|&])(?:(?:export|declare(?:\s+-[a-zA-Z]+)*|local|typeset)\s+)*{esc}\s*\[[^\]]*\]\s*\+?=",
        rf"(?:^|[;\s(|&])printf\b[^;&|\n]*\s-v\s+['\"]?{esc}(?:\[[^\]]*\])?['\"]?(?=$|[\s;&|)])",
        rf"(?:^|[;\s(|&])(?:mapfile|readarray)\b[^;&|\n]*\b{esc}\b",
        rf"(?:^|[;\s(|&])read\b[^;&|\n]*\b{esc}\b",
        rf"(?:^|[;\s(|&])unset\b[^;&|\n]*\b{esc}\b",
        rf"\$\{{\s*{esc}\s*:?=",
        rf"(?:^|[;\s(|&])(?:declare|local|typeset)\b[^;&|\n]*\b{esc}\b",
    ]
    if allow_append:
        parts.append(rf"(?:^|[;\s(|&])(?:export\s+)*{esc}=(?!\()")
    else:
        parts.append(rf"(?:^|[;\s(|&])(?:(?:export|declare(?:\s+-[a-zA-Z]+)*|local|typeset)\s+)*{esc}\+=")
    indirect_re = re.compile("|".join(parts))
    for line in _join_shell_continuations(_iter_non_heredoc_lines(sh_text)):
        code = _scan_shell_line(line)[0]
        if indirect_re.search(code):
            return True
    return False


def _update_shell_ctrl_depth(
    line: str, ctrl_depth: int, *, in_sq: bool = False, in_dq: bool = False
) -> tuple[int, bool, bool]:
    """Update bash compound control-flow depth and multiline quote state across one line."""
    toks: list[str] = []
    buf: list[str] = []
    esc = False
    i = 0
    n = len(line)
    ops = frozenset({";", "&", "|", "(", ")", "{", "}"})

    def _flush() -> None:
        if buf:
            toks.append("".join(buf))
            buf.clear()

    while i < n:
        ch = line[i]
        if esc:
            esc = False
            i += 1
            continue
        if in_sq:
            if ch == "'":
                in_sq = False
            i += 1
            continue
        if in_dq:
            if ch == "\\":
                esc = True
            elif ch == '"':
                in_dq = False
            i += 1
            continue
        if ch == "\\":
            esc = True
            i += 1
            continue
        if ch == "'":
            _flush()
            in_sq = True
            i += 1
            continue
        if ch == '"':
            _flush()
            in_dq = True
            i += 1
            continue
        if ch == "#" and (i == 0 or line[i - 1] in " \t;|&()<>"):
            break
        if ch in " \t":
            _flush()
            i += 1
            continue
        if ch in ops:
            _flush()
            if ch in ("&", "|") and i + 1 < n and line[i + 1] == ch:
                toks.append(ch + ch)
                i += 2
            else:
                toks.append(ch)
                i += 1
            continue
        buf.append(ch)
        i += 1
    _flush()

    cmd_pos = True
    cmd_starters = frozenset({";", "&&", "||", "|", "&", "(", "{", "then", "do", "else", "elif", "!"})
    openers = frozenset({"if", "for", "while", "until", "case"})
    closers = frozenset({"fi", "done", "esac"})
    for tok in toks:
        if tok in cmd_starters:
            cmd_pos = True
            continue
        if cmd_pos:
            if tok in openers:
                ctrl_depth += 1
                cmd_pos = False
            elif tok in closers:
                ctrl_depth = max(0, ctrl_depth - 1)
                cmd_pos = True
            elif _SHELL_ASSIGN_RE.match(tok):
                cmd_pos = True
            else:
                cmd_pos = False
    return ctrl_depth, in_sq, in_dq


def _parse_shell_arrays(sh_text: str) -> dict[str, list[str]]:
    """Collect unconditional top-level bash arrays `NAME=(...)` / `NAME+=(...)`, failing closed."""
    arrays: dict[str, list[str]] = {}
    assigned_once: set[str] = set()
    poisoned: set[str] = set()
    lines = list(_iter_non_heredoc_lines(sh_text))
    arr_re = re.compile(
        r"^(?:(?:local|export|declare(?:\s+-[a-zA-Z]+)*)\s+)?"
        r"([A-Za-z_][A-Za-z0-9_]*)(\+?)=\((.*)$"
    )
    inline_arr_re = re.compile(r"(?:^|[;\s{(&|])([A-Za-z_][A-Za-z0-9_]*)\+?=\(")
    fn_depth = 0
    in_fn = False
    ctrl_depth = 0
    in_sq = False
    in_dq = False
    i = 0
    while i < len(lines):
        raw_ln = lines[i]
        code = _scan_shell_line(raw_ln)[0]
        stripped = code.strip()
        started_fn = False
        if not in_sq and not in_dq:
            if not in_fn and _FUNC_DEF_RE.match(code):
                started_fn = True
                in_fn = True
                fn_depth = code.count("{") - code.count("}")
                if fn_depth <= 0:
                    in_fn = False
                    fn_depth = 0
            elif in_fn:
                fn_depth += code.count("{") - code.count("}")
                if fn_depth <= 0:
                    in_fn = False
                    fn_depth = 0
        m = arr_re.match(stripped)
        if m is not None and not started_fn and not in_fn and ctrl_depth == 0 and not in_sq and not in_dq:
            name, is_append, rest = m.group(1), bool(m.group(2)), m.group(3)
            buf = [rest]
            while ")" not in rest and i + 1 < len(lines):
                i += 1
                next_code = _scan_shell_line(lines[i])[0]
                rest = next_code.strip()
                buf.append(rest)
            if name in poisoned or (not is_append and name in assigned_once):
                poisoned.add(name)
                arrays.pop(name, None)
            else:
                joined = " ".join(buf)
                close_idx = joined.rfind(")")
                trailing = joined[close_idx + 1 :].strip() if close_idx != -1 else ""
                if close_idx != -1 and not trailing:
                    elems = _shlex_tokens(joined[:close_idx])
                    if elems is None:
                        poisoned.add(name)
                        arrays.pop(name, None)
                    elif is_append:
                        arrays.setdefault(name, []).extend(elems)
                    else:
                        assigned_once.add(name)
                        arrays[name] = elems
                else:
                    poisoned.add(name)
                    arrays.pop(name, None)
        else:
            if not in_sq and not in_dq:
                for im in inline_arr_re.finditer(code):
                    name = im.group(1)
                    poisoned.add(name)
                    arrays.pop(name, None)
            if not started_fn and not in_fn:
                ctrl_depth, in_sq, in_dq = _update_shell_ctrl_depth(
                    raw_ln, ctrl_depth, in_sq=in_sq, in_dq=in_dq
                )
        i += 1
    for name in list(arrays):
        if _script_has_indirect_write(sh_text, name, allow_append=True):
            arrays.pop(name, None)
    return arrays


def _expand_shell_arrays(
    args: list[str],
    arrays: dict[str, list[str]],
    seen: frozenset[str] = frozenset(),
) -> list[str] | None:
    """Expand known `"${NAME[@]}"` tokens fail-closed without cycles."""
    out: list[str] = []
    for tok in args:
        m = _SHELL_ARRAY_EXP_RE.fullmatch(tok)
        if m is not None:
            var = m.group(1)
            if var in seen or var not in arrays:
                return None
            sub = _expand_shell_arrays(arrays[var], arrays, seen | {var})
            if sub is None:
                return None
            out.extend(sub)
        elif tok.startswith("$") and "[@]" in tok:
            return None
        else:
            out.append(tok)
    return out


def _strip_cmd_prefix(argv: list[str]) -> list[str] | None:
    """Strip allowlisted leading env assignments and optional `exec` from `argv`."""
    i = 0
    while i < len(argv) and _SHELL_ASSIGN_RE.match(argv[i]):
        key, _, val = argv[i].partition("=")
        if key.endswith("+") or key not in _ALLOWED_CMD_PREFIX_ENV:
            return None
        if not val or _UNSAFE_CMD_VAL_RE.search(val):
            return None
        if key == "ANNEAL_CI_STRICT" and val != "1":
            return None
        i += 1
    if i < len(argv) and argv[i] == "exec":
        return argv[i + 1 :]
    return argv[i:]


def _shard_matrix_complete(job: dict[str, object]) -> bool:
    """Verify `job.matrix.shard` covers every `1/N .. N/N` shard."""
    env = job.get("env")
    mat = job.get("matrix")
    if not (
        isinstance(env, dict)
        and env.get("SHARD_SPEC") == "${matrix.shard}"
        and isinstance(mat, dict)
    ):
        return False
    shards = mat.get("shard")
    if not isinstance(shards, list) or not shards:
        return False
    parsed = []
    for s in shards:
        if not isinstance(s, str):
            return False
        m = re.fullmatch(r"([1-9][0-9]*)/([1-9][0-9]*)", s)
        if m is None:
            return False
        parsed.append((int(m.group(1)), int(m.group(2))))
    totals = {n for _, n in parsed}
    if len(totals) != 1:
        return False
    total = next(iter(totals))
    return {k for k, _ in parsed} == set(range(1, total + 1))


def _script_mutates_var(sh_text: str, var_name: str) -> bool:
    """Return True if `sh_text` assigns, exports, declares, reads, or indirectly writes `var_name`."""
    if _script_has_indirect_write(sh_text, var_name):
        return True
    assign_re = re.compile(
        rf"(?:^|[;\s(|&])(?:(?:export|declare(?:\s+-[a-zA-Z]+)*|local|typeset)\s+)*"
        rf"{re.escape(var_name)}\+?="
    )
    for line in _join_shell_continuations(_iter_non_heredoc_lines(sh_text)):
        code = _scan_shell_line(line)[0]
        if assign_re.search(code):
            return True
    return False


def _is_valid_ws_test_cmd(
    argv: list[str],
    arrays: dict[str, list[str]],
    job: dict[str, object] | None = None,
    *,
    shard_spec_mutated: bool = False,
    job_env_keys: frozenset[str] = frozenset(),
) -> bool:
    """Return True if `argv` is a full workspace `cargo nextest run` invocation."""
    cmd = _strip_cmd_prefix(argv)
    if (
        cmd is None
        or len(cmd) < 4
        or cmd[0] != "cargo"
        or cmd[1:3] != ["nextest", "run"]
    ):
        return False
    safe_arrays = {k: v for k, v in arrays.items() if k not in job_env_keys}
    args = _expand_shell_arrays(cmd[3:], safe_arrays)
    if args is None:
        return False
    has_ws = False
    i = 0
    while i < len(args):
        tok = args[i]
        if tok in _NEXTEST_BOOL_FLAGS:
            if tok in ("--workspace", "--all"):
                has_ws = True
            i += 1
            continue
        flag, eq, val = tok.partition("=")
        if flag not in _NEXTEST_VAL_FLAGS:
            return False
        if eq:
            i += 1
        else:
            if i + 1 >= len(args):
                return False
            val = args[i + 1]
            i += 2
        if flag == "--manifest-path" and posixpath.normpath(val) != "Cargo.toml":
            return False
        if flag == "--config" and not re.fullmatch(
            r"profile\.dev\.package\.[A-Za-z0-9_-]+\.opt-level=(?:[0-3]|[sz])", val
        ):
            return False
        if flag == "--max-fail" and val == "0":
            return False
        if flag in ("--profile", "-P") and val not in ("default", "ci"):
            return False
        if flag == "--partition":
            if val not in ("count:${SHARD_SPEC}", "count:$SHARD_SPEC"):
                return False
            if shard_spec_mutated:
                return False
            if job is not None and not _shard_matrix_complete(job):
                return False
        elif _UNSAFE_CMD_VAL_RE.search(val):
            return False
    return has_ws


def _is_valid_ci_tests_cmd(
    argv: list[str],
    var_assigns: dict[str, set[str]],
    sh_text: str = "",
    arm_body: str = "",
    *,
    unconditional_vars: set[str] | None = None,
    job_env_keys: frozenset[str] = frozenset(),
) -> bool:
    """Return True if `argv` runs `python -m unittest discover -s ci -p test_*.py`."""
    cmd = _strip_cmd_prefix(argv)
    if cmd is None or len(cmd) < 4:
        return False
    m = _SHELL_VAR_REF_RE.fullmatch(cmd[0])
    if m is not None:
        var_name = m.group(1) or m.group(2)
        if var_name in job_env_keys:
            return False
        if unconditional_vars is not None and var_name not in unconditional_vars:
            return False
        if sh_text and _script_has_indirect_write(sh_text, var_name):
            return False
        if arm_body:
            unquoted_re = re.compile(
                rf"(?:^|[\s;|&(])\$\{{?{re.escape(var_name)}\}}?(?=$|[\s;|&)])"
            )
            for line in _join_shell_continuations(arm_body.split("\n")):
                if unquoted_re.search(_scan_shell_line(line)[0]):
                    return False
        vals = var_assigns.get(var_name, set())
        if not vals or not all(_ALLOWED_PYTHON_BIN_RE.fullmatch(v) for v in vals):
            return False
    elif not _ALLOWED_PYTHON_BIN_RE.fullmatch(cmd[0]):
        return False
    i = 1
    while i < len(cmd) and cmd[i] != "-m":
        if cmd[i] in ("-W", "-X") and i + 1 < len(cmd):
            if _UNSAFE_CMD_VAL_RE.search(cmd[i + 1]):
                return False
            i += 2
        elif (
            cmd[i].startswith("-")
            and len(cmd[i]) > 1
            and all(ch in _PY_BOOL_FLAGS for ch in cmd[i][1:])
        ):
            i += 1
        else:
            return False
    if cmd[i : i + 3] != ["-m", "unittest", "discover"]:
        return False
    i += 3
    opts: dict[str, str] = {}
    aliases = {
        "-s": "s", "--start-directory": "s",
        "-p": "p", "--pattern": "p",
        "-t": "t", "--top-level-directory": "t",
    }
    while i < len(cmd):
        tok = cmd[i]
        if tok in _UNITTEST_BOOL_FLAGS:
            i += 1
            continue
        flag, eq, val = tok.partition("=")
        if flag in aliases:
            if eq:
                i += 1
            else:
                if i + 1 >= len(cmd):
                    return False
                val = cmd[i + 1]
                i += 2
            opts[aliases[flag]] = val
        elif len(tok) > 2 and tok[:2] in ("-s", "-p", "-t"):
            opts[tok[1]] = tok[2:]
            i += 1
        else:
            return False
    return (
        "s" in opts
        and posixpath.normpath(opts["s"]) == "ci"
        and opts.get("p") == "test_*.py"
        and ("t" not in opts or posixpath.normpath(opts["t"]) == ".")
    )


def _collect_var_assignments_and_uncond(
    sh_text: str,
) -> tuple[dict[str, set[str]], set[str]]:
    """Collect scalar shell assignments and unconditionally-defined top-level vars."""
    assigns: dict[str, set[str]] = {}
    unconditional: set[str] = set()
    fn_depth = 0
    in_fn = False
    ctrl_depth = 0
    in_sq = False
    in_dq = False
    for line in _join_shell_continuations(_iter_non_heredoc_lines(sh_text)):
        code = _scan_shell_line(line)[0]
        started_fn = False
        if not in_sq and not in_dq:
            if not in_fn and _FUNC_DEF_RE.match(code):
                started_fn = True
                in_fn = True
                fn_depth = code.count("{") - code.count("}")
                if fn_depth <= 0:
                    in_fn = False
                    fn_depth = 0
            elif in_fn:
                fn_depth += code.count("{") - code.count("}")
                if fn_depth <= 0:
                    in_fn = False
                    fn_depth = 0
        toks = _shlex_tokens(code, punct=";&|()") or ()
        for tok in toks:
            if _SHELL_ASSIGN_RE.match(tok) and not tok.endswith("=("):
                key, val = tok.split("=", 1)
                if key.endswith("+"):
                    assigns.setdefault(key[:-1], set()).add("\x00APPEND")
                elif not val.startswith("("):
                    assigns.setdefault(key, set()).add(val)
        if not started_fn and not in_fn:
            if ctrl_depth == 0 and not in_sq and not in_dq:
                parsed = _split_shell_segs(code)
                if parsed is not None and parsed[1] == 0 and len(parsed[0]) == 1:
                    prev_op, seg, next_op, seg_pd = parsed[0][0]
                    if prev_op is None and next_op is None and seg_pd == 0 and seg:
                        idx = 1 if seg[0] == "export" else 0
                        if idx < len(seg) and len(seg) == idx + 1:
                            tok = seg[idx]
                            if (
                                _SHELL_ASSIGN_RE.match(tok)
                                and not tok.endswith("=(")
                            ):
                                key, val = tok.split("=", 1)
                                if not key.endswith("+") and not val.startswith("("):
                                    unconditional.add(key)
            ctrl_depth, in_sq, in_dq = _update_shell_ctrl_depth(
                line, ctrl_depth, in_sq=in_sq, in_dq=in_dq
            )
    return assigns, unconditional


def _collect_var_assignments(sh_text: str) -> dict[str, set[str]]:
    """Collect scalar shell variable assignments across non-heredoc lines."""
    return _collect_var_assignments_and_uncond(sh_text)[0]


def _check_nextest_toml(view: RepoView) -> str | None:
    """When `.config/nextest.toml` exists, reject test-filtering or wrapper overrides."""
    rel = ".config/nextest.toml"
    ok_f, err_f = view.is_regular_file(rel)
    if not ok_f:
        if err_f and "missing regular file" not in err_f:
            return err_f
        return None
    text = view.read_text(rel)
    if text is None:
        return f"unable to read {rel}"
    try:
        data = tomllib.loads(text)
    except tomllib.TOMLDecodeError as exc:
        return f"{rel}: invalid TOML: {exc}"
    if data.get("scripts"):
        return f"{rel}: top-level `scripts` wrappers forbidden"
    profiles = data.get("profile", {})
    if not isinstance(profiles, dict):
        return f"{rel}: invalid `profile` section"
    forbidden_keys = ("default-filter", "run-extra-args", "scripts", "wrapper")
    queue = ["default", "ci"]
    seen: set[str] = set()
    while queue:
        pname = queue.pop()
        if pname in seen or pname not in profiles:
            continue
        seen.add(pname)
        prof = profiles[pname]
        if not isinstance(prof, dict):
            return f"{rel}: invalid profile `{pname}`"
        for fk in forbidden_keys:
            if fk in prof:
                return f"{rel}: profile `{pname}` forbids `{fk}`"
        inherits = prof.get("inherits")
        if isinstance(inherits, str) and inherits not in seen:
            queue.append(inherits)
        overrides = prof.get("overrides", [])
        if isinstance(overrides, list):
            for ov in overrides:
                if isinstance(ov, dict):
                    for fk in forbidden_keys:
                        if fk in ov:
                            return f"{rel}: profile `{pname}` override forbids `{fk}`"
    return None


def _check_cargo_config_toml(
    view: RepoView,
    *,
    crate_member: str | None = None,
    target_file: str | None = None,
) -> str | None:
    """Reject repo-local `.cargo/config{.toml,}` runner, wrapper, alias, or env overrides."""
    dirs: list[str] = [""]
    for rel_hint in (crate_member, target_file):
        if not rel_hint:
            continue
        norm = posixpath.normpath(rel_hint).strip("/")
        parts = [p for p in norm.split("/") if p and p != "."]
        if rel_hint == target_file and parts:
            parts = parts[:-1]
        for idx in range(1, len(parts) + 1):
            d = "/".join(parts[:idx])
            if d not in dirs:
                dirs.append(d)

    candidates: list[str] = []
    for d in dirs:
        prefix = f"{d}/" if d else ""
        candidates.append(f"{prefix}.cargo/config.toml")
        candidates.append(f"{prefix}.cargo/config")

    forbidden_build_keys = ("rustc", "rustc-wrapper", "rustc-workspace-wrapper", "rustflags")
    forbidden_target_keys = ("runner", "rustflags")
    forbidden_env_exact = frozenset({
        "RUSTC", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "RUSTFLAGS",
        "RUSTDOC", "LD_PRELOAD", "LD_LIBRARY_PATH", "DYLD_INSERT_LIBRARIES", "PATH",
    })
    forbidden_env_prefixes = ("CARGO_", "NEXTEST_", "RUST_TEST_", "RUSTC_", "RUSTUP_", "LD_", "DYLD_")

    for rel in candidates:
        ok_f, err_f = view.is_regular_file(rel)
        if not ok_f:
            if err_f and "missing regular file" not in err_f:
                return err_f
            continue
        text = view.read_text(rel)
        if text is None:
            return f"unable to read {rel}"
        try:
            data = tomllib.loads(text)
        except tomllib.TOMLDecodeError as exc:
            return f"{rel}: invalid TOML: {exc}"

        alias = data.get("alias")
        if alias is not None:
            if not isinstance(alias, dict):
                return f"{rel}: invalid `alias` section"
            for name in ("nextest", "test"):
                if name in alias:
                    return f"{rel}: `[alias].{name}` override forbidden"

        build = data.get("build")
        if build is not None:
            if not isinstance(build, dict):
                return f"{rel}: invalid `build` section"
            for bk in forbidden_build_keys:
                if bk in build:
                    return f"{rel}: `[build].{bk}` override forbidden"

        target = data.get("target")
        if target is not None:
            if not isinstance(target, dict):
                return f"{rel}: invalid `target` section"
            for tname, tcfg in target.items():
                if not isinstance(tcfg, dict):
                    return f"{rel}: invalid `target.{tname}` section"
                for tk in forbidden_target_keys:
                    if tk in tcfg:
                        return f"{rel}: `[target.{tname}].{tk}` override forbidden"

        env = data.get("env")
        if env is not None:
            if not isinstance(env, dict):
                return f"{rel}: invalid `env` section"
            for key in env:
                upper = str(key).upper()
                if upper in forbidden_env_exact or upper.startswith(forbidden_env_prefixes):
                    return f"{rel}: `[env].{key}` override forbidden"

        profile = data.get("profile")
        if profile is not None:
            if not isinstance(profile, dict):
                return f"{rel}: invalid `profile` section"
            for pname, pcfg in profile.items():
                if not isinstance(pcfg, dict):
                    return f"{rel}: invalid `profile.{pname}` section"
                if pname != "dev" or set(pcfg.keys()) - {"package"}:
                    return f"{rel}: `[profile.{pname}]` override forbidden"
                pkgs = pcfg.get("package")
                if not isinstance(pkgs, dict):
                    return f"{rel}: invalid `profile.dev.package` section"
                for pkg_name, pkg_cfg in pkgs.items():
                    if not isinstance(pkg_cfg, dict) or set(pkg_cfg.keys()) != {"opt-level"}:
                        return f"{rel}: `[profile.dev.package.{pkg_name}]` override forbidden"
                    if str(pkg_cfg["opt-level"]) not in ("0", "1", "2", "3", "s", "z"):
                        return f"{rel}: invalid opt-level for `profile.dev.package.{pkg_name}`"
    return None


# Owner-reviewed SHA-256 digests of the raw preamble (all helpers, pre-case
# setup, and heredocs before top-level `case`), the pre-command and
# post-command slices of `ws-test` / `ci-tests`, and the post-case tail of
# `ci/run_anneal_check.sh`. Any non-minimal edit to those slices fails closed
# until reviewed and re-pinned here by a checker owner.
_REVIEWED_CI_RUNNER_DIGESTS: dict[str, str] = {
    "ws-test": "180318fb686792182863b9045704f4d54d24538ea6ecd2e392b7aeff27c02afe",
    "ci-tests": "b5a125a2720406b8107e96bdea86f908e3a3e6e423790e9239c07b2553827600",
}
_MINIMAL_PREAMBLE_LINES = frozenset({
    "set -e", "set -eu", "set -eo pipefail", "set -euo pipefail",
})
_ALLOWED_MINIMAL_SHEBANGS = frozenset({
    "#!/usr/bin/env bash", "#!/bin/bash", "#!/bin/sh", "#!/usr/bin/env sh",
})
_MINIMAL_PY_ASSIGN_RE = re.compile(
    r'^[A-Za-z_][A-Za-z0-9_]*=(?:"([^"]+)"|\'([^\']+)\'|([^\s\'"`$&;|()]+))$'
)


def _compute_ci_runner_pin_digest(
    *,
    label: str,
    case_word: str | None,
    preamble_raw: str,
    pre_arm_raw: str,
    post_arm_raw: str,
    post_case_raw: str,
) -> str:
    """Compute canonical SHA-256 digest for the reviewed runner slices."""
    payload = json.dumps(
        {
            "label": label,
            "case_word": case_word,
            "preamble": hashlib.sha256(preamble_raw.encode("utf-8")).hexdigest(),
            "pre_arm": hashlib.sha256(pre_arm_raw.encode("utf-8")).hexdigest(),
            "post_arm": hashlib.sha256(post_arm_raw.encode("utf-8")).hexdigest(),
            "post_case": hashlib.sha256(post_case_raw.encode("utf-8")).hexdigest(),
        },
        sort_keys=True,
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _match_ci_runner_pin_slices(
    sh_text: str,
    label: str,
    case_word: str | None,
    pin_info: tuple[int, int, int, int, list[tuple[str, int, int]]] | None,
    post_case: list[str],
    validator,
) -> tuple[str, str, str, str, list[str], str, list[str]] | None:
    """Locate the single validated command in `label` and compute its slice pin digest."""
    if pin_info is None:
        return None
    raw_lines = sh_text.split("\n")
    case_start, esac_end, arm_hdr_end, arm_cls_start, arm_spans = pin_info
    matched_spans: list[tuple[int, int, list[str]]] = []
    for ln_text, s_idx, e_idx in arm_spans:
        if not _line_expansions_and_quotes_safe(ln_text):
            continue
        if _extract_cmdsubs_from_line(ln_text) != []:
            continue
        parsed = _split_shell_segs(ln_text)
        if parsed is None or parsed[1] != 0 or len(parsed[0]) != 1:
            continue
        prev_op, seg, next_op, seg_pd = parsed[0][0]
        if prev_op is not None or next_op is not None or seg_pd != 0 or not seg or seg[0] == "!":
            continue
        if _seg_has_hostile_env(seg):
            continue
        if not _seg_output_redirs_safe(seg):
            continue
        active_sh = "\n".join(raw_lines[:case_start]) + "\n" + "\n".join(raw_lines[arm_hdr_end:s_idx])
        if validator(seg, active_sh):
            matched_spans.append((s_idx, e_idx, seg))
    if len(matched_spans) != 1:
        return None
    v_start, v_end, matched_seg = matched_spans[0]
    preamble_raw = "\n".join(raw_lines[:case_start])
    pre_arm_raw = "\n".join(raw_lines[arm_hdr_end:v_start])
    post_arm_raw = "\n".join(raw_lines[v_end:arm_cls_start])
    post_case_raw = "\n".join(raw_lines[esac_end:])
    post_case_nonempty = [ln for ln in post_case if ln.strip()]
    if post_case_nonempty:
        post_case_raw = post_case_raw + "\n" + "\n".join(post_case_nonempty)
    digest = _compute_ci_runner_pin_digest(
        label=label,
        case_word=case_word,
        preamble_raw=preamble_raw,
        pre_arm_raw=pre_arm_raw,
        post_arm_raw=post_arm_raw,
        post_case_raw=post_case_raw,
    )
    return (
        preamble_raw, pre_arm_raw, post_arm_raw, post_case_raw,
        post_case_nonempty, digest, matched_seg,
    )


def _verify_ci_runner_pin(
    sh_text: str,
    run_sh_rel: str,
    label: str,
    expected_cmd: str,
    case_word: str | None,
    pin_info: tuple[int, int, int, int, list[tuple[str, int, int]]] | None,
    post_case: list[str],
    validator,
) -> str | None:
    """Require either a minimal single-command script or the pinned reviewed slices."""
    matched = _match_ci_runner_pin_slices(
        sh_text, label, case_word, pin_info, post_case, validator
    )
    if matched is None:
        return f"{run_sh_rel}: {label} does not run `{expected_cmd}`"
    (
        preamble_raw, pre_arm_raw, post_arm_raw, post_case_raw,
        post_case_nonempty, digest, matched_seg,
    ) = matched

    def _only_comments(txt: str) -> bool:
        return all(not ln.strip() or ln.strip().startswith("#") for ln in txt.split("\n"))

    def _minimal_pre_ok(txt: str) -> bool:
        for idx, ln in enumerate(txt.split("\n")):
            s = ln.strip()
            if not s or s in _MINIMAL_PREAMBLE_LINES:
                continue
            if ln.startswith("#!") or s.startswith("#!"):
                if idx != 0 or ln not in _ALLOWED_MINIMAL_SHEBANGS:
                    return False
                continue
            if s.startswith("#"):
                continue
            return False
        return True

    minimal_pre = _minimal_pre_ok(preamble_raw)
    if (
        case_word in ("$1", "${1}")
        and minimal_pre
        and not post_case_nonempty
        and _only_comments(post_case_raw)
        and _only_comments(post_arm_raw)
    ):
        if label == "ws-test" and _only_comments(pre_arm_raw):
            return None
        if label == "ci-tests":
            non_cmt = [
                ln.strip()
                for ln in pre_arm_raw.split("\n")
                if ln.strip() and not ln.strip().startswith("#")
            ]
            if not non_cmt:
                return None
            if len(non_cmt) == 1:
                m_py = _MINIMAL_PY_ASSIGN_RE.fullmatch(non_cmt[0])
                if m_py is not None and not _is_hostile_env_assign(non_cmt[0]):
                    assign_var = non_cmt[0].split("=", 1)[0]
                    blocked_min_vars = frozenset({
                        "PATH", "HOME", "TMPDIR", "SCRATCH_ROOT",
                        "IFS", "SHELL", "ENV", "BASH_ENV", "CDPATH",
                    })
                    val = m_py.group(1) or m_py.group(2) or m_py.group(3)
                    stripped_cmd = _strip_cmd_prefix(matched_seg)
                    m_cmd_var = (
                        _SHELL_VAR_REF_RE.fullmatch(stripped_cmd[0])
                        if stripped_cmd
                        else None
                    )
                    cmd_var = (
                        (m_cmd_var.group(1) or m_cmd_var.group(2))
                        if m_cmd_var is not None
                        else None
                    )
                    if (
                        assign_var not in blocked_min_vars
                        and cmd_var == assign_var
                        and _ALLOWED_PYTHON_BIN_RE.fullmatch(val)
                    ):
                        return None

    expected = _REVIEWED_CI_RUNNER_DIGESTS.get(label)
    if digest == expected:
        return None
    return (
        f"{run_sh_rel}: {label} runner slice digest mismatch "
        f"(actual={digest}, expected={expected}); review runner changes and "
        f"run `./ci/check_phase0_tripwires.py --print-ci-runner-digests` to "
        f"update `_REVIEWED_CI_RUNNER_DIGESTS` in `ci/tripwire_checker/checks.py`"
    )


def compute_live_ci_runner_digests(
    repo_root: Path, *, rev: str | None = None
) -> tuple[dict[str, str], list[str]]:
    """Compute live `_REVIEWED_CI_RUNNER_DIGESTS` entries for `ci/run_anneal_check.sh`."""
    view: RepoView = GitRevRepoView(repo_root, rev) if rev else FilesystemRepoView(repo_root)
    ci_toml_rel, run_sh_rel = "ci/checks.toml", "ci/run_anneal_check.sh"
    ci_text = view.read_text(ci_toml_rel)
    sh_text = _read_raw_utf8_exact(view, run_sh_rel)
    if ci_text is None or sh_text is None:
        return {}, [f"unable to read {ci_toml_rel} or {run_sh_rel}"]
    if _has_forbidden_shell_control_chars(sh_text):
        return {}, [f"{run_sh_rel}: forbidden control or non-LF line-break character"]
    try:
        checks = {
            c.get("id"): c
            for c in tomllib.loads(ci_text).get("checks", [])
            if isinstance(c, dict)
        }
    except tomllib.TOMLDecodeError as exc:
        return {}, [f"{ci_toml_rel}: invalid TOML: {exc}"]

    ws_job = checks.get("anneal-ws-test")
    if not isinstance(ws_job, dict):
        return {}, [f"{ci_toml_rel}: missing anneal-ws-test job"]
    ci_job = checks.get("anneal-ci-tests")
    ws_env_keys = frozenset(str(k) for k in (ws_job.get("env") or {})) if isinstance(ws_job.get("env"), dict) else frozenset()
    ci_env_keys = (
        frozenset(str(k) for k in (ci_job.get("env") or {}))
        if isinstance(ci_job, dict) and isinstance(ci_job.get("env"), dict)
        else frozenset()
    )
    ci_arm_body = _extract_shell_case_body(sh_text, "ci-tests")[0] or ""

    def _ws_validator(cmd: list[str], active_sh: str) -> bool:
        stripped = _strip_cmd_prefix(cmd)
        if stripped is None or len(stripped) < 4 or stripped[:3] != ["cargo", "nextest", "run"]:
            return False
        return _is_valid_ws_test_cmd(
            cmd,
            _parse_shell_arrays(active_sh),
            ws_job,
            shard_spec_mutated=_script_mutates_var(active_sh, "SHARD_SPEC"),
            job_env_keys=ws_env_keys,
        )

    def _ci_validator(cmd: list[str], active_sh: str) -> bool:
        stripped = _strip_cmd_prefix(cmd)
        if stripped is None or len(stripped) < 4 or "unittest" not in stripped or "discover" not in stripped:
            return False
        assigns, uncond = _collect_var_assignments_and_uncond(active_sh)
        return _is_valid_ci_tests_cmd(
            cmd,
            assigns,
            active_sh,
            ci_arm_body,
            unconditional_vars=uncond,
            job_env_keys=ci_env_keys,
        )

    out: dict[str, str] = {}
    errors: list[str] = []
    specs = (
        ("ws-test", "cargo nextest run --workspace", _ws_validator),
        ("ci-tests", "unittest discover -s ci -p 'test_*.py'", _ci_validator),
    )
    for label, expected_cmd, validator in specs:
        arm_body, _, _, post_case, case_word, pin_info = _extract_shell_case_body(sh_text, label)
        matched = (
            _match_ci_runner_pin_slices(sh_text, label, case_word, pin_info, post_case, validator)
            if arm_body is not None
            else None
        )
        if matched is None:
            errors.append(f"{run_sh_rel}: {label} does not run `{expected_cmd}`")
        else:
            out[label] = matched[5]
    return (out, []) if not errors else ({}, errors)


def _check_ci_wiring(
    view: RepoView, *, kind: str, crate_member: str | None = None, target_file: str | None = None
) -> str | None:
    """When CI config exists in `view`, verify the target test suite runs."""
    ci_toml_rel, run_sh_rel = "ci/checks.toml", "ci/run_anneal_check.sh"
    ok_toml, err_toml = view.is_regular_file(ci_toml_rel)
    ok_sh, err_sh = view.is_regular_file(run_sh_rel)
    for ok_f, err_f in ((ok_toml, err_toml), (ok_sh, err_sh)):
        if not ok_f and err_f and "missing regular file" not in err_f:
            return err_f
    if not ok_toml and not ok_sh:
        return None
    if not ok_toml or not ok_sh:
        return err_toml if not ok_toml else err_sh
    ci_text = view.read_text(ci_toml_rel)
    sh_text = _read_raw_utf8_exact(view, run_sh_rel)
    if ci_text is None or sh_text is None:
        return f"unable to read {ci_toml_rel} or {run_sh_rel}"
    if _has_forbidden_shell_control_chars(sh_text):
        return f"{run_sh_rel}: forbidden control or non-LF line-break character"
    try:
        checks = {
            c.get("id"): c
            for c in tomllib.loads(ci_text).get("checks", [])
            if isinstance(c, dict)
        }
    except tomllib.TOMLDecodeError as exc:
        return f"{ci_toml_rel}: invalid TOML: {exc}"

    for helper_rel in (
        *_ALLOWED_CI_PY_SCRIPTS,
        *(p.removeprefix("./") for p in _ALLOWED_CI_SH_SCRIPTS),
        "ci/pack_omnibus_archive.sh",
        "ci/build_site.py",
    ):
        ok_h, err_h = view.is_regular_file(helper_rel)
        if not ok_h and err_h and "missing regular file" not in err_h:
            return err_h

    def _arm_err(label: str, expected_cmd: str, validator) -> str | None:
        arm_body, _, _, post_case, case_word, pin_info = _extract_shell_case_body(
            sh_text, label
        )
        if arm_body is None:
            return f"{run_sh_rel}: {label} does not run `{expected_cmd}`"
        return _verify_ci_runner_pin(
            sh_text, run_sh_rel, label, expected_cmd, case_word, pin_info, post_case, validator
        )

    def _job_env_safe(job_obj: dict[str, object], *, label: str) -> bool:
        env_map = job_obj.get("env")
        if env_map is None:
            return True
        if not isinstance(env_map, dict):
            return False
        blocked = frozenset({
            "HOME", "TMPDIR", "SCRATCH_ROOT", "ANNEAL_CARGO_HOME", "CARGO_TARGET_DIR",
        })
        for k, v in env_map.items():
            ks = str(k)
            if (
                not _SHELL_IDENT_RE.fullmatch(ks)
                or ks in blocked
                or _HOSTILE_ENV_RE.match(f"{ks}=")
            ):
                return False
            if label == "ci-tests":
                if ks != "ANNEAL_CI_STRICT" or str(v) != "1":
                    return False
            elif label == "ws-test":
                if ks != "SHARD_SPEC" and not ks.startswith("ANNEAL_"):
                    return False
        return True

    if kind == "rust":
        if nt_err := _check_nextest_toml(view):
            return nt_err
        if cc_err := _check_cargo_config_toml(
            view, crate_member=crate_member, target_file=target_file
        ):
            return cc_err
        job = checks.get("anneal-ws-test")
        if not isinstance(job, dict) or job.get("command") != ["./ci/run_anneal_check.sh", "ws-test"]:
            return f"{ci_toml_rel}: anneal-ws-test missing ws-test command"
        if not _job_env_safe(job, label="ws-test"):
            return f"{ci_toml_rel}: anneal-ws-test sets forbidden env override"
        crate_dir = crate_member if crate_member else "tests"
        if not _glob_covers_path(job, crate_dir, target_file=target_file):
            return f"{ci_toml_rel}: anneal-ws-test inputs omit or exclude {crate_dir}"
        ws_env_keys = (
            frozenset(str(k) for k in (job.get("env") or {}))
            if isinstance(job.get("env"), dict)
            else frozenset()
        )
        def _ws_cmd_ok(c: list[str], active_sh: str) -> bool:
            stripped = _strip_cmd_prefix(c)
            if stripped is None or len(stripped) < 4 or stripped[:3] != ["cargo", "nextest", "run"]:
                return False
            return _is_valid_ws_test_cmd(
                c,
                _parse_shell_arrays(active_sh),
                job,
                shard_spec_mutated=_script_mutates_var(active_sh, "SHARD_SPEC"),
                job_env_keys=ws_env_keys,
            )

        return _arm_err(
            "ws-test",
            "cargo nextest run --workspace",
            _ws_cmd_ok,
        )

    job = checks.get("anneal-ci-tests")
    if not isinstance(job, dict) or job.get("command") != ["./ci/run_anneal_check.sh", "ci-tests"]:
        return f"{ci_toml_rel}: anneal-ci-tests missing ci-tests command"
    if not _job_env_safe(job, label="ci-tests"):
        return f"{ci_toml_rel}: anneal-ci-tests sets forbidden env override"
    if not _glob_covers_path(job, "ci", target_file=target_file):
        return f"{ci_toml_rel}: anneal-ci-tests inputs omit or exclude ci"
    ci_env_keys = (
        frozenset(str(k) for k in (job.get("env") or {}))
        if isinstance(job.get("env"), dict)
        else frozenset()
    )
    ci_arm_body = _extract_shell_case_body(sh_text, "ci-tests")[0] or ""

    def _ci_cmd_ok(c: list[str], active_sh: str) -> bool:
        stripped = _strip_cmd_prefix(c)
        if stripped is None or len(stripped) < 4 or "unittest" not in stripped or "discover" not in stripped:
            return False
        assigns, uncond = _collect_var_assignments_and_uncond(active_sh)
        return _is_valid_ci_tests_cmd(
            c,
            assigns,
            active_sh,
            ci_arm_body,
            unconditional_vars=uncond,
            job_env_keys=ci_env_keys,
        )

    return _arm_err(
        "ci-tests",
        "unittest discover -s ci -p 'test_*.py'",
        _ci_cmd_ok,
    )


def collect_repo_tripwires(view: RepoView) -> tuple[list[TripwireEntry], list[str]]:
    """Collect and syntax-validate all tripwires across `trusted/`."""
    ok, err = view.is_regular_file(TRIPWIRES_REL)
    if not ok: return [], [err or f"missing {TRIPWIRES_REL}"]
    if (tw_text := view.read_text(TRIPWIRES_REL)) is None: return [], [f"unable to read {TRIPWIRES_REL}"]
    entries, errors = parse_rust_tripwires(tw_text, TRIPWIRES_REL)
    for rel in view.list_files(TRUSTED_DIR_REL, (".rs", ".lean")):
        ok_f, err_f = view.is_regular_file(rel)
        if not ok_f: errors.append(err_f or f"invalid trusted file {rel}")
        elif rel != TRIPWIRES_REL:
            if (txt := view.read_text(rel)) is None: errors.append(f"unable to read {rel}")
            else:
                cmt_entries, cmt_errs = parse_comment_tripwires(txt, rel)
                entries.extend(cmt_entries); errors.extend(cmt_errs)
    return entries, errors


def _validate_entry_fields(entry: TripwireEntry) -> list[str]:
    errors, src = [], f"{entry.source_path} ({entry.bug_id or 'unnamed'})"
    if not BUG_ID_RE.fullmatch(entry.bug_id): errors.append(f"{src}: invalid canonical bug_id {entry.bug_id!r}")
    if entry.is_synthetic_selftest:
        if entry.issue != "selftest": errors.append(f"{src}: selftest tripwire must set issue='selftest'")
    elif not PUBLIC_ISSUE_URL_RE.fullmatch(entry.issue):
        errors.append(f"{src}: invalid issue {entry.issue!r}; expected google/anneal or google/zerocopy URL")
    for fn, val in (
        ("owner", entry.owner),
        ("scope", entry.scope),
        ("rationale", entry.rationale),
    ):
        if not val.strip(): errors.append(f"{src}: missing or empty `{fn}`")
    if not DATE_RE.fullmatch(entry.added_date): errors.append(f"{src}: invalid added_date {entry.added_date!r}")
    else:
        try: datetime.date.fromisoformat(entry.added_date)
        except ValueError: errors.append(f"{src}: non-calendar added_date {entry.added_date!r}")
    if REGRESSION_TEST_RE.fullmatch(entry.regression_test) is None:
        errors.append(f"{src}: invalid regression_test {entry.regression_test!r}")
    return errors


def _check_cargo_test_executed(view: RepoView, rel_path: str) -> str | None:
    parts = Path(rel_path).parts
    if len(parts) < 4 or parts[0] != "tests" or parts[2] != "tests":
        return f"{rel_path}: Rust test must live under tests/<crate>/tests/"
    if (ws_text := view.read_text("Cargo.toml")) is None:
        return f"{rel_path}: missing or unreadable workspace manifest Cargo.toml"
    try:
        ws_doc = tomllib.loads(ws_text)
    except tomllib.TOMLDecodeError as exc:
        return f"Cargo.toml: invalid TOML: {exc}"
    ws = ws_doc.get("workspace", {})
    ws_profiles = ws_doc.get("profile", {})
    if isinstance(ws_profiles, dict):
        for pname in ("test", "dev"):
            pcfg = ws_profiles.get(pname)
            if isinstance(pcfg, dict):
                for key in ("debug-assertions", "overflow-checks"):
                    if pcfg.get(key) is False:
                        return f"Cargo.toml: `[profile.{pname}].{key} = false` forbidden"
                pkgs = pcfg.get("package")
                if isinstance(pkgs, dict):
                    for pkg_name, pkg_cfg in pkgs.items():
                        if isinstance(pkg_cfg, dict):
                            for key in ("debug-assertions", "overflow-checks"):
                                if pkg_cfg.get(key) is False:
                                    return (
                                        f"Cargo.toml: `[profile.{pname}.package.{pkg_name}].{key} "
                                        "= false` forbidden"
                                    )
    crate_member = f"tests/{parts[1]}"
    members = {posixpath.normpath(str(m)) for m in ws.get("members", [])}
    excluded = {posixpath.normpath(str(m)) for m in ws.get("exclude", [])}
    if crate_member not in members or crate_member in excluded:
        return f"{rel_path}: crate {crate_member} is not an active Cargo.toml workspace member"
    if ci_err := _check_ci_wiring(view, kind="rust", crate_member=crate_member, target_file=rel_path):
        return f"{rel_path}: {ci_err}"

    cargo_rel = f"tests/{parts[1]}/Cargo.toml"
    if (cargo_text := view.read_text(cargo_rel)) is None:
        return f"{rel_path}: missing crate manifest {cargo_rel}"
    try:
        data = tomllib.loads(cargo_text)
    except tomllib.TOMLDecodeError as exc:
        return f"{cargo_rel}: invalid TOML: {exc}"
    autotests = data.get("package", {}).get("autotests", True)
    sub_rel = posixpath.normpath("/".join(parts[2:]))
    is_sub_main = len(parts) == 5 and parts[4] == "main.rs"
    is_auto_layout = (len(parts) == 4) or is_sub_main
    auto_name = parts[3] if is_sub_main else (Path(parts[3]).stem if len(parts) == 4 else None)
    explicit: list[dict[str, object]] = []
    name_redirected = False
    for t in data.get("test", []):
        if not isinstance(t, dict):
            continue
        t_name = t.get("name") if isinstance(t.get("name"), str) else None
        if isinstance(t.get("path"), str):
            norm_p = posixpath.normpath(t["path"])
            if posixpath.isabs(norm_p) or norm_p == ".." or norm_p.startswith("../"):
                return f"{cargo_rel}: invalid [[test]] path {t['path']!r}"
            matches_this = norm_p == sub_rel
            if not matches_this and is_auto_layout and t_name == auto_name:
                name_redirected = True
        elif t_name is not None:
            matches_this = is_auto_layout and sub_rel in (
                f"tests/{t_name}.rs",
                f"tests/{t_name}/main.rs",
            )
        else:
            matches_this = False
        if matches_this:
            if t.get("test") is False:
                return f"{rel_path}: Cargo [[test]] test=false disables execution"
            if t.get("harness") is False:
                return f"{rel_path}: custom harness=false forbidden"
            if t.get("required-features"):
                return f"{rel_path}: required-features disables unconditional CI run"
            explicit.append(t)
    if explicit:
        return None
    if bool(autotests) and is_auto_layout and not name_redirected:
        return None
    return f"{rel_path}: Cargo test target not registered for unconditional run in {cargo_rel}"


def _enclosing_delimiters(code_ns: str, pos: int) -> list[tuple[str, int]]:
    stack: list[tuple[str, int]] = []
    match = {")": "(", "]": "[", "}": "{"}
    for i in range(pos):
        ch = code_ns[i]
        if ch in ("(", "[", "{"): stack.append((ch, i))
        elif (op := match.get(ch)) and stack and stack[-1][0] == op: stack.pop()
    return stack


def _strip_leading_attrs(hdr: str) -> str:
    s = hdr.lstrip()
    while s.startswith("#"):
        if (b := s.find("[")) == -1 or (eb := find_matching_delimiter(s, b)) is None: break
        s = s[eb + 1 :].lstrip()
    return s


def _extract_rust_test_fn(text: str, rel_path: str, fn_name: str) -> tuple[str | None, str | None]:
    scanned = scan_rust_tokens(text)
    code_ns = scanned.code_no_strings_or_comments
    attrs = find_rust_attributes(code_ns, scanned.code_no_comments)
    disallowed_items = []
    for s, e, inner, is_inner in attrs:
        if dis := cfg_disallows_ci(inner):
            if is_inner:
                return None, f"{rel_path}: inner attribute {dis} may disable CI tests"
            disallowed_items.append((s, find_rust_item_end(code_ns, e) or len(code_ns), dis))

    matches = list(re.compile(rf"\bfn\s+{re.escape(fn_name)}\s*\(").finditer(code_ns))
    if len(matches) != 1:
        return None, f"{rel_path}: {'missing test function' if not matches else 'duplicate definitions of'} `{fn_name}`"
    fn_pos = matches[0].start()
    lparen_idx = matches[0].end() - 1
    rparen_idx = find_matching_delimiter(code_ns, lparen_idx)
    if rparen_idx is None:
        return None, f"{rel_path}: unterminated signature for `{fn_name}`"
    brace_idx: int | None = None
    dp = db = 0
    for idx in range(rparen_idx + 1, len(code_ns)):
        ch = code_ns[idx]
        if ch == "(":
            dp += 1
        elif ch == ")" and dp > 0:
            dp -= 1
        elif ch == "[":
            db += 1
        elif ch == "]" and db > 0:
            db -= 1
        elif ch == "{" and dp == 0 and db == 0:
            brace_idx = idx
            break
        elif ch == ";" and dp == 0 and db == 0:
            break
    end_idx = None if brace_idx is None else find_matching_delimiter(code_ns, brace_idx)
    if brace_idx is None or end_idx is None:
        return None, f"{rel_path}: unterminated body for `{fn_name}`"

    for ds, de, dis in disallowed_items:
        if ds <= fn_pos < de:
            return None, f"{rel_path}::{fn_name}: enclosed by {dis}"
        if fn_pos <= ds <= end_idx:
            return None, f"{rel_path}::{fn_name}: body contains conditional {dis}"
    for dch, b_idx in _enclosing_delimiters(code_ns, fn_pos):
        if dch != "{":
            return None, f"{rel_path}::{fn_name}: enclosed by `{dch}` macro/expression"
        prev = max(code_ns.rfind(";", 0, b_idx), code_ns.rfind("{", 0, b_idx), code_ns.rfind("}", 0, b_idx))
        hdr = _strip_leading_attrs(code_ns[prev + 1 : b_idx].strip())
        if not re.fullmatch(r"(?:pub(?:\s*\([^)]*\))?\s+)?mod\s+[A-Za-z_][A-Za-z0-9_]*", hdr):
            return None, f"{rel_path}::{fn_name}: nested inside non-mod block or macro"

    attached: list[str] = []
    cur_start: int | None = None
    for s, e, inner, is_inner in reversed(attrs):
        if is_inner or e > fn_pos:
            continue
        if cur_start is None:
            if _FN_QUALIFIERS_RE.fullmatch(code_ns[e:fn_pos]):
                attached.append(normalize_rust_attr(inner))
                cur_start = s
        elif not code_ns[e:cur_start].strip():
            attached.append(normalize_rust_attr(inner))
            cur_start = s
    if not any(a == "test" or a.endswith("::test") for a in attached):
        return None, f"{rel_path}::{fn_name}: missing #[test] attribute"
    for a in attached:
        if re.search(r"(?:^|::)(?:ignore|should_panic)\b", a):
            return None, f"{rel_path}::{fn_name}: forbidden #[{a}] attribute"
        if dis := cfg_disallows_ci(a):
            return None, f"{rel_path}::{fn_name}: disabled by {dis}"
    return text[fn_pos : end_idx + 1], None


_ALLOWED_LIFECYCLE = frozenset({"setUp", "tearDown", "setUpClass", "tearDownClass"})
_ALLOWED_TC_ATTRS = _ALLOWED_LIFECYCLE | {"maxDiff", "longMessage"}
_TESTCASE_ATTRS = frozenset(dir(unittest.TestCase)) | {
    "__unittest_skip__",
    "__unittest_skip_why__",
    "__unittest_expecting_failure__",
}
_UNITTEST_SKIP_IMPORTS = frozenset({
    "SkipTest", "skip", "skipIf", "skipUnless", "expectedFailure",
})
_PY_EXIT_ATTRS = frozenset({
    "_exit", "raise_signal", "killpg", "abort",
    "execl", "execle", "execlp", "execlpe",
    "execv", "execve", "execvp", "execvpe",
    "spawnl", "spawnle", "spawnlp", "spawnlpe",
    "spawnv", "spawnve", "spawnvp", "spawnvpe",
    "posix_spawn", "posix_spawnp", "fork", "forkpty",
})
_PY_FFI_MODS = frozenset({"ctypes", "_ctypes", "cffi"})
_PY_FFI_CTOR_ATTRS = frozenset({
    "CDLL", "PyDLL", "WinDLL", "OleDLL", "cdll", "pydll", "windll", "oledll",
    "pythonapi", "CFUNCTYPE", "FFI", "dlopen",
})
_PY_FFI_EXIT_ATTRS = frozenset({
    "exit", "_exit", "abort", "kill", "killpg", "raise", "syscall",
    "execv", "execve", "execl", "system",
})
_UNITTEST_RUNTIME_TARGET_ATTRS = frozenset({
    "TestCase", "TestResult", "TextTestResult", "TestLoader",
    "TestSuite", "BaseTestSuite", "TextTestRunner", "TestProgram",
    "defaultTestLoader",
    "wasSuccessful", "addFailure", "addError", "addSkip", "addSuccess",
    "addExpectedFailure", "addUnexpectedSuccess", "addSubTest",
    "startTest", "stopTest", "startTestRun", "stopTestRun",
    "stop", "shouldStop", "testsRun", "failures", "expectedFailures",
    "unexpectedSuccesses", "skipped", "_tests",
    "testMethodPrefix", "getTestCaseNames", "loadTestsFromTestCase",
    "loadTestsFromModule", "loadTestsFromName", "loadTestsFromNames",
    "discover", "sortTestMethodsUsing", "suiteClass", "testNamePatterns",
    "addTest", "addTests", "countTestCases", "resultclass",
    "runTests", "parseArgs", "createTests",
    "_handleClassSetUp", "_handleModuleFixture", "_tearDownPreviousClass",
    "_tearDownPreviousModule", "_feedErrorsToResult", "_removeTestAtIndex",
    "_makeResult",
    "_Outcome", "_outcome", "_AssertContext", "_AssertRaisesContext",
    "_AssertWarnsContext", "_AssertLogsContext", "_SubTest",
    "_ExpectedFailure", "_UnexpectedSuccess", "_ShouldStop",
    "_addSkip", "_addUnexpectedSuccess",
})
_DYNAMIC_EXEC_CALLS = frozenset({
    "exec", "eval", "compile", "__import__", "import_module",
})
_PY_GETPID_ATTRS = frozenset({"getpid", "getppid", "getpgrp", "getpgid"})
_PY_MOCK_PRIVATE_PATCH_NAMES = frozenset({
    "_patch", "_patch_object", "_patch_dict", "_patch_multiple", "_patch_stopall",
})
_PY_IMPORTLIB_LOADER_ATTRS = frozenset({
    "spec_from_file_location", "module_from_spec", "exec_module",
    "load_module", "find_spec", "reload",
})
_PY_FRAME_INSPECT_ATTRS = frozenset({
    "__traceback__", "tb_frame", "f_back", "f_locals", "f_globals", "f_builtins",
    "gi_frame", "cr_frame", "ag_frame",
    "currentframe", "_current_frames", "_current_exceptions",
    "getouterframes", "getinnerframes",
    "settrace", "setprofile", "addaudithook", "resolve_name",
})
_PY_FRAME_INSPECT_NAMES = frozenset({
    "currentframe", "_current_frames", "_current_exceptions",
    "getouterframes", "getinnerframes", "resolve_name",
})
_PY_FRAME_INSPECT_MODS = frozenset({"pkgutil", "runpy", "pdb", "bdb", "faulthandler"})
_PY_FORBIDDEN_DYNAMIC_ATTRS = (
    _DYNAMIC_EXEC_CALLS
    | _PY_IMPORTLIB_LOADER_ATTRS
    | _PY_FRAME_INSPECT_ATTRS
    | frozenset({
        "getattr", "setattr", "delattr",
        "__setattr__", "__delattr__", "__getattribute__",
        "__subclasses__", "_getframe",
    })
)
_PY_DYNAMIC_SKIP_ATTRS = (
    (_TESTCASE_ATTRS - _ALLOWED_TC_ATTRS)
    | _UNITTEST_RUNTIME_TARGET_ATTRS
    | {
        "SkipTest", "SystemExit", "exit", "kill", "patch", "load_tests",
        "__dir__", "__getattr__",
    }
    | _PY_EXIT_ATTRS
    | _PY_FFI_EXIT_ATTRS
    | _PY_GETPID_ATTRS
    | _PY_MOCK_PRIVATE_PATCH_NAMES
    | _PY_FORBIDDEN_DYNAMIC_ATTRS
    | frozenset({"globals", "locals", "vars", "__builtins__"})
)
_FORBIDDEN_PY_TARGET_ATTRS = (
    (_TESTCASE_ATTRS - _ALLOWED_TC_ATTRS)
    | _UNITTEST_RUNTIME_TARGET_ATTRS
    | frozenset({
        "__bases__", "__mro__", "__subclasses__", "__class__", "__dict__",
        "__globals__", "__code__", "__closure__", "__defaults__", "__kwdefaults__",
        "__func__", "__builtins__", "__name__", "load_tests",
        "__dir__", "__getattr__",
    })
)
_NS_MUTATING_METHODS = frozenset({"pop", "clear", "update", "__delitem__", "__setitem__"})
_SIBLING_ALLOWED_EXTERNAL_IMPORTS = frozenset({"yaml"})


def _collect_pattern_bound_names(pattern: ast.pattern) -> set[str]:
    """Collect all variable names bound by a PEP 634 `match` pattern."""
    out: set[str] = set()
    for sub in ast.walk(pattern):
        if isinstance(sub, (ast.MatchAs, ast.MatchStar)) and isinstance(sub.name, str):
            out.add(sub.name)
        elif isinstance(sub, ast.MatchMapping) and isinstance(sub.rest, str):
            out.add(sub.rest)
    return out


def _tree_rebinds_dunder_name(tree: ast.AST) -> bool:
    """Return True if `tree` assigns, deletes, or rebinds `__name__` anywhere."""
    for node in ast.walk(tree):
        if isinstance(node, ast.Name) and node.id == "__name__" and isinstance(
            node.ctx, (ast.Store, ast.Del)
        ):
            return True
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and node.name == "__name__":
            return True
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            for alias in node.names:
                if (alias.asname or alias.name.split(".", 1)[0]) == "__name__":
                    return True
        if isinstance(node, ast.ExceptHandler) and node.name == "__name__":
            return True
        if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name == "__name__":
            return True
        if isinstance(node, ast.MatchMapping) and node.rest == "__name__":
            return True
    return False


def _main_guard_node_ids(tree: ast.Module) -> set[int]:
    """Return AST node ids inside top-level `if __name__ == '__main__':` unless `__name__` is rebound."""
    if _tree_rebinds_dunder_name(tree):
        return set()
    ids: set[int] = set()
    for stmt in tree.body:
        if _is_main_guard(stmt):
            ids.update(id(n) for n in ast.walk(stmt))
    return ids


def _is_main_guard(stmt: ast.stmt) -> bool:
    """Return True if `stmt` is an `if __name__ == '__main__':` guard with no else."""
    if not isinstance(stmt, ast.If) or stmt.orelse:
        return False
    test = stmt.test
    if not (isinstance(test, ast.Compare) and len(test.ops) == 1 and isinstance(test.ops[0], ast.Eq) and len(test.comparators) == 1):
        return False
    left, right = test.left, test.comparators[0]
    return (
        (isinstance(left, ast.Name) and left.id == "__name__" and isinstance(right, ast.Constant) and right.value == "__main__")
        or (isinstance(right, ast.Name) and right.id == "__name__" and isinstance(left, ast.Constant) and left.value == "__main__")
    )


def _is_forbidden_testcase_member(name: str) -> bool:
    """Return True if `name` overrides a `unittest.TestCase` or internal hook."""
    if name in _ALLOWED_TC_ATTRS:
        return False
    return name in _TESTCASE_ATTRS or name.startswith(("__", "_call", "_test"))


def _attr_chain(expr: ast.expr) -> tuple[str | None, tuple[str, ...]]:
    """Extract `(root_name, (attr1, ...))` from a nested attribute expression."""
    attrs: list[str] = []
    cur: ast.expr = expr
    while isinstance(cur, ast.Attribute):
        attrs.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name) and attrs:
        return cur.id, tuple(reversed(attrs))
    return None, ()


def _assign_targets_and_val(stmt: ast.stmt) -> tuple[list[ast.expr], ast.expr | None]:
    """Return `(targets, value)` for `Assign` and `AnnAssign` statements."""
    if isinstance(stmt, ast.Assign):
        return list(stmt.targets), stmt.value
    if isinstance(stmt, ast.AnnAssign):
        return [stmt.target], stmt.value
    return [], None


def _iter_target_exprs(stmt: ast.stmt) -> list[ast.expr]:
    """Return all assignment or deletion target expressions of `stmt`."""
    if isinstance(stmt, (ast.Assign, ast.Delete)):
        return list(stmt.targets)
    if isinstance(stmt, (ast.AnnAssign, ast.AugAssign)):
        return [stmt.target]
    return []


def _expr_refs_skip(expr: ast.expr, skip_names: set[str]) -> bool:
    """Return True if `expr` references a known skip helper or `skipTest`."""
    skip_attrs = _UNITTEST_SKIP_IMPORTS | {"skipTest"}
    for sub in ast.walk(expr):
        if isinstance(sub, ast.Name) and sub.id in skip_names:
            return True
        if isinstance(sub, ast.Attribute) and sub.attr in skip_attrs:
            return True
    return False


def _collect_sys_modules_aliases(
    tree: ast.Module,
    main_guard_nodes: set[int],
    edges: list[tuple[set[str], ast.expr]] | None = None,
) -> set[str]:
    """Collect names directly aliased to `sys.modules` outside `__main__`."""
    seeds: set[str] = set()
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.ImportFrom) and (node.module or "") == "sys":
            for alias in node.names:
                if alias.name == "modules":
                    seeds.add(alias.asname or "modules")
    return _propagate_expr_aliases_all_scopes(
        tree,
        seeds,
        main_guard_nodes,
        extra_seed_pred=lambda e: isinstance(e, ast.Attribute) and e.attr == "modules",
        edges=edges,
    )


def _collect_allowed_system_exit_nodes(tree: ast.AST) -> set[int]:
    """Return AST node ids of `SystemExit` permitted in `except` or `assertRaises`."""
    allowed: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ExceptHandler) and node.type is not None:
            if isinstance(node.type, ast.Name) and node.type.id == "SystemExit":
                allowed.add(id(node.type))
            elif isinstance(node.type, ast.Tuple):
                for elt in node.type.elts:
                    if isinstance(elt, ast.Name) and elt.id == "SystemExit":
                        allowed.add(id(elt))
        elif (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Attribute)
            and node.func.attr in ("assertRaises", "assertRaisesRegex")
            and node.args
        ):
            arg0 = node.args[0]
            if isinstance(arg0, ast.Name) and arg0.id == "SystemExit":
                allowed.add(id(arg0))
            elif isinstance(arg0, ast.Tuple):
                for elt in arg0.elts:
                    if isinstance(elt, ast.Name) and elt.id == "SystemExit":
                        allowed.add(id(elt))
    return allowed


def _target_bound_names(expr: ast.expr) -> set[str]:
    """Return bare variable names directly bound by an assignment/loop/with target."""
    if isinstance(expr, ast.Name):
        return {expr.id}
    if isinstance(expr, (ast.Tuple, ast.List)):
        out: set[str] = set()
        for elt in expr.elts:
            out.update(_target_bound_names(elt))
        return out
    if isinstance(expr, ast.Starred):
        return _target_bound_names(expr.value)
    return set()


def _expr_refs_ut_alias(expr: ast.expr, aliases: set[str]) -> bool:
    """Return True if `expr` references a `unittest` alias outside `*.mock`."""
    mock_root_ids: set[int] = set()
    for sub in ast.walk(expr):
        if isinstance(sub, ast.Attribute) and sub.attr == "mock":
            cur: ast.expr = sub.value
            while isinstance(cur, ast.Attribute):
                cur = cur.value
            if isinstance(cur, ast.Name) and cur.id in aliases:
                mock_root_ids.add(id(cur))
    return any(
        isinstance(s, ast.Name) and s.id in aliases and id(s) not in mock_root_ids
        for s in ast.walk(expr)
    )


def _propagate_unittest_aliases(
    tree: ast.Module,
    seeds: set[str],
    main_guard_nodes: set[int],
    edges: list[tuple[set[str], ast.expr]] | None = None,
) -> set[str]:
    """Propagate `unittest` aliases across assignments, unpacking, walrus, loops, match, and defaults."""
    aliases = set(seeds)
    binding_edges = edges if edges is not None else _collect_binding_edges(tree, main_guard_nodes)
    changed = True
    while changed:
        changed = False
        for bound, val in binding_edges:
            if bound <= aliases:
                continue
            if _expr_refs_ut_alias(val, aliases):
                aliases.update(bound)
                changed = True
    return aliases


def _expr_roots_in_sys_modules(
    expr: ast.expr, modules_aliases: set[str] | None = None
) -> bool:
    """Return True if `expr` traverses a `*.modules[...]` (e.g. `sys.modules[...]`) lookup."""
    mod_names = modules_aliases if modules_aliases is not None else set()
    cur: ast.expr = expr
    while True:
        if isinstance(cur, ast.Attribute):
            cur = cur.value
        elif isinstance(cur, ast.Subscript):
            if isinstance(cur.value, ast.Attribute) and cur.value.attr == "modules":
                return True
            if isinstance(cur.value, ast.Name) and cur.value.id in mod_names:
                return True
            cur = cur.value
        else:
            return False


def _is_unittest_testcase_base(base: ast.expr, ut: set[str], tc: set[str]) -> bool:
    """Return True if `base` refers to verified `unittest.TestCase`."""
    if isinstance(base, ast.Name) and base.id in tc:
        return True
    root, attrs = _attr_chain(base)
    return root in ut and attrs in (("TestCase",), ("case", "TestCase"))


def _collect_unittest_bindings(
    tree: ast.Module,
) -> tuple[set[str], set[str], set[str], set[str]]:
    """Track verified `unittest` and `TestCase` bindings, skip aliases, and watched names."""
    ut: set[str] = set()
    tc: set[str] = set()
    skips: set[str] = {"SkipTest"}
    poisoned: set[str] = set()
    seen: set[str] = set()

    def _poison(names: set[str]) -> None:
        poisoned.update(names)
        ut.difference_update(names)
        tc.difference_update(names)

    for stmt in _iter_scope_stmts(tree.body):
        if isinstance(stmt, ast.Import):
            for alias in stmt.names:
                bound = alias.asname or alias.name.split(".", 1)[0]
                is_ut_mod = (
                    alias.name == "unittest"
                    or (alias.name.startswith("unittest.") and not alias.asname)
                    or alias.name == "unittest.case"
                )
                if alias.name == "unittest" or (
                    alias.name.startswith("unittest.")
                    and not (alias.name == "unittest.mock" or alias.name.startswith("unittest.mock."))
                ):
                    seen.add(bound)
                elif alias.name.startswith("unittest.mock") and not alias.asname:
                    seen.add("unittest")
                if is_ut_mod and bound not in poisoned:
                    ut.add(bound)
                else:
                    _poison({bound})
        elif isinstance(stmt, ast.ImportFrom):
            mod = stmt.module or ""
            for alias in stmt.names:
                if alias.name == "*":
                    continue
                bound = alias.asname or alias.name
                if stmt.level == 0 and (mod == "unittest" or mod.startswith("unittest.")):
                    if not (mod == "unittest.mock" or mod.startswith("unittest.mock.") or (mod == "unittest" and alias.name == "mock")):
                        seen.add(bound)
                    if mod in ("unittest", "unittest.case") and alias.name == "TestCase":
                        if bound not in poisoned:
                            tc.add(bound)
                    elif mod == "unittest" and alias.name == "case":
                        if bound not in poisoned:
                            ut.add(bound)
                    elif mod in ("unittest", "unittest.case") and alias.name in _UNITTEST_SKIP_IMPORTS:
                        skips.add(bound)
                    else:
                        _poison({bound})
                else:
                    _poison({bound})
        elif isinstance(stmt, (ast.Assign, ast.AnnAssign)):
            targets, val = _assign_targets_and_val(stmt)
            assigned = {n.id for t in targets for n in ast.walk(t) if isinstance(n, ast.Name)}
            bound_vars: set[str] = set()
            for t in targets:
                bound_vars.update(_target_bound_names(t))
            if val is not None and _expr_refs_skip(val, skips):
                skips.update(bound_vars)
            if val is not None and _expr_roots_in_sys_modules(val):
                seen.update(bound_vars)
            if val is not None and _expr_refs_ut_alias(val, seen):
                seen.update(bound_vars)
            if val is not None and len(targets) == 1 and isinstance(targets[0], ast.Name):
                dst = targets[0].id
                root, attrs = _attr_chain(val)
                if root in seen or (isinstance(val, ast.Name) and val.id in seen):
                    seen.add(dst)
                if dst not in poisoned:
                    if (isinstance(val, ast.Name) and val.id in ut) or (
                        root in ut and attrs == ("case",)
                    ):
                        ut.add(dst)
                        seen.add(dst)
                        continue
                    if (isinstance(val, ast.Name) and val.id in tc) or (
                        root in ut and attrs in (("TestCase",), ("case", "TestCase"))
                    ):
                        tc.add(dst)
                        seen.add(dst)
                        continue
            _poison(assigned)
        else:
            _poison(_iter_assigned_or_deleted_names(stmt))
    return ut, tc, skips, seen


def _propagate_aliases(
    stmts: list[ast.stmt], seeds: set[str], *, skip_mode: bool = False
) -> set[str]:
    """Compute transitive simple-name aliases (or skip-derived bindings) in `stmts`."""
    names = set(seeds)
    changed = True
    while changed:
        changed = False
        for stmt in _iter_scope_stmts(stmts):
            targets, val = _assign_targets_and_val(stmt)
            if val is None:
                continue
            if skip_mode:
                if _expr_refs_skip(val, names):
                    new = {
                        n.id for t in targets for n in ast.walk(t) if isinstance(n, ast.Name)
                    } - names
                    if new:
                        names.update(new)
                        changed = True
            elif isinstance(val, ast.Name) and val.id in names:
                new = {t.id for t in targets if isinstance(t, ast.Name)} - names
                if new:
                    names.update(new)
                    changed = True
    return names


def _has_py_skip(node: ast.AST, skip_names: set[str] | None = None) -> bool:
    """Return True if `node` invokes or raises a unittest skip/expectedFailure construct."""
    skips = set(skip_names or {"SkipTest"})
    inner_assigns: list[ast.stmt] = [
        n for n in ast.walk(node) if isinstance(n, (ast.Assign, ast.AnnAssign))
    ]
    if inner_assigns:
        skips = _propagate_aliases(inner_assigns, skips, skip_mode=True)
    skip_attrs = {
        "skipTest", "SkipTest", "__unittest_skip__",
        "__unittest_skip_why__", "__unittest_expecting_failure__",
    }
    for sub in ast.walk(node):
        if isinstance(sub, ast.Attribute) and sub.attr in skip_attrs:
            return True
        if isinstance(sub, ast.Raise) and sub.exc is not None:
            if "SkipTest" in ast.unparse(sub.exc):
                return True
            if any(isinstance(n, ast.Name) and n.id in skips for n in ast.walk(sub.exc)):
                return True
        if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name):
            if sub.func.id in skips:
                return True
            if sub.func.id in ("getattr", "setattr", "delattr"):
                if len(sub.args) < 2 or not (
                    isinstance(sub.args[1], ast.Constant)
                    and isinstance(sub.args[1].value, str)
                ):
                    return True
                if sub.args[1].value in _PY_DYNAMIC_SKIP_ATTRS:
                    return True
    return False


def _is_safe_compile_attr(node: ast.Attribute) -> bool:
    """Return True if `node` is a benign `.compile` attribute (e.g., `re.compile`, `stage.compile`)."""
    return (
        node.attr == "compile"
        and isinstance(node.value, ast.Name)
        and node.value.id not in ("builtins", "__builtins__")
    )


def _find_forbidden_dynamic_call(node: ast.AST) -> str | None:
    """Return a description if `node` calls dynamic exec/import/setattr helpers."""
    for sub in ast.walk(node):
        if not isinstance(sub, ast.Call):
            continue
        if isinstance(sub.func, ast.Name) and sub.func.id in _DYNAMIC_EXEC_CALLS:
            return sub.func.id
        if isinstance(sub.func, ast.Attribute):
            if _is_safe_compile_attr(sub.func):
                continue
            if sub.func.attr in (
                {"__setattr__", "__delattr__", "__getattribute__"}
                | _PY_IMPORTLIB_LOADER_ATTRS
                | _DYNAMIC_EXEC_CALLS
            ):
                return sub.func.attr
    return None


def _expr_directly_aliases(
    expr: ast.expr, aliases: set[str], extra_seed_pred=None
) -> bool:
    """Return True if `expr` directly evaluates to or unpacks a name in `aliases`."""
    if extra_seed_pred is not None and extra_seed_pred(expr):
        return True
    if isinstance(expr, ast.Name):
        return expr.id in aliases
    if isinstance(expr, (ast.Tuple, ast.List, ast.Set)):
        return any(_expr_directly_aliases(e, aliases, extra_seed_pred) for e in expr.elts)
    if isinstance(expr, ast.Dict):
        return any(
            v is not None and _expr_directly_aliases(v, aliases, extra_seed_pred)
            for v in expr.values
        )
    if isinstance(expr, ast.IfExp):
        return _expr_directly_aliases(expr.body, aliases, extra_seed_pred) or _expr_directly_aliases(
            expr.orelse, aliases, extra_seed_pred
        )
    if isinstance(expr, ast.BoolOp):
        return any(_expr_directly_aliases(v, aliases, extra_seed_pred) for v in expr.values)
    if isinstance(expr, ast.Subscript):
        return _expr_directly_aliases(expr.value, aliases, extra_seed_pred)
    return False


def _collect_binding_edges(
    tree: ast.Module, main_guard_nodes: set[int]
) -> list[tuple[set[str], ast.expr]]:
    """Collect `(bound_names, rhs_expr)` edges across all scopes in one AST pass."""
    edges: list[tuple[set[str], ast.expr]] = []
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, (ast.Assign, ast.AnnAssign)):
            targets, val = _assign_targets_and_val(node)
            if val is not None:
                bound: set[str] = set()
                for t in targets:
                    bound.update(_target_bound_names(t))
                if bound:
                    edges.append((bound, val))
        elif isinstance(node, ast.NamedExpr):
            edges.append(({node.target.id}, node.value))
        elif isinstance(node, (ast.For, ast.AsyncFor)):
            bound = _target_bound_names(node.target)
            if bound:
                edges.append((bound, node.iter))
        elif isinstance(node, ast.comprehension):
            bound = _target_bound_names(node.target)
            if bound:
                edges.append((bound, node.iter))
        elif isinstance(node, (ast.With, ast.AsyncWith)):
            for item in node.items:
                if item.optional_vars is not None:
                    bound = _target_bound_names(item.optional_vars)
                    if bound:
                        edges.append((bound, item.context_expr))
        elif isinstance(node, ast.Match):
            for case in node.cases:
                bound = _collect_pattern_bound_names(case.pattern)
                if bound:
                    edges.append((bound, node.subject))
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            pos_args = list(node.args.posonlyargs) + list(node.args.args)
            for arg_obj, default in zip(
                pos_args[len(pos_args) - len(node.args.defaults) :], node.args.defaults
            ):
                edges.append(({arg_obj.arg}, default))
            for arg_obj, default in zip(node.args.kwonlyargs, node.args.kw_defaults):
                if default is not None:
                    edges.append(({arg_obj.arg}, default))
    return edges


def _propagate_expr_aliases_all_scopes(
    tree: ast.Module,
    seeds: set[str],
    main_guard_nodes: set[int],
    *,
    extra_seed_pred=None,
    edges: list[tuple[set[str], ast.expr]] | None = None,
) -> set[str]:
    """Propagate direct alias bindings across all scopes in linear pre-collected passes."""
    aliases = set(seeds)
    binding_edges = edges if edges is not None else _collect_binding_edges(tree, main_guard_nodes)
    changed = True
    while changed:
        changed = False
        for bound, val in binding_edges:
            if bound <= aliases:
                continue
            if _expr_directly_aliases(val, aliases, extra_seed_pred):
                aliases.update(bound)
                changed = True
    return aliases


def _collect_module_aliases(
    tree: ast.Module,
    target_mods: frozenset[str],
    main_guard_nodes: set[int],
    edges: list[tuple[set[str], ast.expr]] | None = None,
) -> set[str]:
    """Collect all aliases of any module in `target_mods` across all scopes."""
    seeds = set(target_mods)
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in target_mods:
                    seeds.add(alias.asname or alias.name)
    return _propagate_expr_aliases_all_scopes(tree, seeds, main_guard_nodes, edges=edges)


def _collect_vars_result_names(
    tree: ast.Module,
    main_guard_nodes: set[int],
    edges: list[tuple[set[str], ast.expr]] | None = None,
) -> set[str]:
    """Collect variables bound directly from `vars(...)` across all scopes."""
    def _is_vars_expr(expr: ast.expr) -> bool:
        if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and expr.func.id == "vars":
            return True
        if isinstance(expr, (ast.Tuple, ast.List)):
            return any(_is_vars_expr(e) for e in expr.elts)
        if isinstance(expr, ast.IfExp):
            return _is_vars_expr(expr.body) or _is_vars_expr(expr.orelse)
        if isinstance(expr, ast.BoolOp):
            return any(_is_vars_expr(v) for v in expr.values)
        return False

    return _propagate_expr_aliases_all_scopes(
        tree, set(), main_guard_nodes, extra_seed_pred=_is_vars_expr, edges=edges
    )


def _collect_imported_module_names(
    tree: ast.Module,
    main_guard_nodes: set[int],
    sys_modules_aliases: set[str] | None = None,
    edges: list[tuple[set[str], ast.expr]] | None = None,
) -> set[str]:
    """Collect module names/aliases (including `sys.modules[...]`-derived locals) across all scopes."""
    mods: set[str] = {"os", "posix", "sys", "signal", "builtins", "unittest", "operator"}
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                mods.add(alias.asname or alias.name.split(".", 1)[0])
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod in ("sys", "os", "posix", "signal", "operator", "ctypes", "_ctypes", "cffi"):
                for alias in node.names:
                    if alias.name != "*":
                        mods.add(alias.asname or alias.name)
    sm_names = sys_modules_aliases if sys_modules_aliases is not None else set()

    def _from_sys_modules(expr: ast.expr) -> bool:
        if _expr_roots_in_sys_modules(expr, sm_names):
            return True
        if (
            isinstance(expr, ast.Call)
            and isinstance(expr.func, ast.Attribute)
            and (
                (isinstance(expr.func.value, ast.Attribute) and expr.func.value.attr == "modules")
                or (isinstance(expr.func.value, ast.Name) and expr.func.value.id in sm_names)
            )
        ):
            return True
        return False

    return _propagate_expr_aliases_all_scopes(
        tree, mods, main_guard_nodes, extra_seed_pred=_from_sys_modules, edges=edges
    )


def _collect_getter_aliases(
    tree: ast.Module,
    main_guard_nodes: set[int],
    edges: list[tuple[set[str], ast.expr]] | None = None,
) -> set[str]:
    """Collect aliases of `operator.attrgetter` / `operator.methodcaller` across all scopes."""
    seeds: set[str] = {"attrgetter", "methodcaller"}
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.ImportFrom) and (node.module or "") == "operator":
            for alias in node.names:
                if alias.name in ("attrgetter", "methodcaller"):
                    seeds.add(alias.asname or alias.name)
    return _propagate_expr_aliases_all_scopes(
        tree,
        seeds,
        main_guard_nodes,
        extra_seed_pred=lambda e: isinstance(e, ast.Attribute)
        and e.attr in ("attrgetter", "methodcaller"),
        edges=edges,
    )


def _is_safe_kill_call(
    node: ast.Call, os_aliases: set[str], *, allow_liveness_probe: bool
) -> bool:
    """Return True only for 0-arg `proc.kill()` or non-import-time `kill(pid, 0)`."""
    if not isinstance(node.func, ast.Attribute) or node.func.attr != "kill":
        return True
    if not node.args and not node.keywords:
        return not (
            isinstance(node.func.value, ast.Name) and node.func.value.id in os_aliases
        )
    return (
        allow_liveness_probe
        and not node.keywords
        and len(node.args) == 2
        and isinstance(node.args[1], ast.Constant)
        and type(node.args[1].value) is int
        and node.args[1].value == 0
    )


def _classify_patch_call(
    node: ast.Call,
    patch_direct_names: set[str],
    has_mock_import: bool,
) -> str | None:
    """Return patch call kind (`patch`, `patch.object`, `patch.dict`, `patch.multiple`) or None."""
    fn = node.func
    if isinstance(fn, ast.Name) and fn.id in patch_direct_names:
        return "patch"
    if isinstance(fn, ast.Attribute):
        if fn.attr == "patch" and has_mock_import:
            return "patch"
        if fn.attr in ("object", "dict", "multiple"):
            v = fn.value
            if isinstance(v, ast.Name) and v.id in patch_direct_names:
                return f"patch.{fn.attr}"
            if isinstance(v, ast.Attribute) and v.attr == "patch" and has_mock_import:
                return f"patch.{fn.attr}"
    return None


def _collect_verified_exit_stack_names(
    tree: ast.Module, main_guard_nodes: set[int]
) -> tuple[set[str], set[str]]:
    """Return unshadowed `(contextlib_aliases, exit_stack_aliases)` in `tree`."""
    cl_aliases: set[str] = set()
    es_aliases: set[str] = set()
    poisoned: set[str] = set()
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                bound = alias.asname or alias.name.split(".", 1)[0]
                if alias.name == "contextlib":
                    cl_aliases.add(bound)
                else:
                    poisoned.add(bound)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            for alias in node.names:
                if alias.name == "*":
                    continue
                bound = alias.asname or alias.name
                if node.level == 0 and mod == "contextlib" and alias.name == "ExitStack":
                    es_aliases.add(bound)
                else:
                    poisoned.add(bound)
        elif isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
            poisoned.add(node.id)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            poisoned.add(node.name)
        elif isinstance(node, ast.ExceptHandler) and isinstance(node.name, str):
            poisoned.add(node.name)
        elif isinstance(node, (ast.MatchAs, ast.MatchStar)) and isinstance(node.name, str):
            poisoned.add(node.name)
        elif isinstance(node, ast.MatchMapping) and isinstance(node.rest, str):
            poisoned.add(node.rest)
        elif isinstance(node, ast.arg):
            poisoned.add(node.arg)
    return cl_aliases - poisoned, es_aliases - poisoned


def _is_verified_exit_stack_ctor(
    expr: ast.expr, cl_aliases: set[str], es_aliases: set[str]
) -> bool:
    """Return True if `expr` is a 0-arg call to unshadowed `contextlib.ExitStack()`."""
    if not isinstance(expr, ast.Call) or expr.args or expr.keywords:
        return False
    fn = expr.func
    if isinstance(fn, ast.Name) and fn.id in es_aliases:
        return True
    return (
        isinstance(fn, ast.Attribute)
        and fn.attr == "ExitStack"
        and isinstance(fn.value, ast.Name)
        and fn.value.id in cl_aliases
    )


def _collect_safe_exit_stack_enter_calls(
    with_node: ast.With, stack_var: str
) -> set[int]:
    """Return `call` ids from `stack_var.enter_context(call)` iff `stack_var` never leaks."""
    safe_name_ids: set[int] = set()
    entered_call_ids: set[int] = set()
    for stmt in with_node.body:
        for sub in ast.walk(stmt):
            if (
                isinstance(sub, ast.Call)
                and not sub.keywords
                and len(sub.args) == 1
                and isinstance(sub.func, ast.Attribute)
                and sub.func.attr == "enter_context"
                and isinstance(sub.func.value, ast.Name)
                and sub.func.value.id == stack_var
            ):
                safe_name_ids.add(id(sub.func.value))
                if isinstance(sub.args[0], ast.Call):
                    entered_call_ids.add(id(sub.args[0]))
    for stmt in with_node.body:
        for sub in ast.walk(stmt):
            if isinstance(sub, ast.Name) and sub.id == stack_var and id(sub) not in safe_name_ids:
                return set()
            if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
                for inner in ast.walk(sub):
                    if isinstance(inner, ast.Name) and inner.id == stack_var:
                        return set()
    return entered_call_ids


def _collect_mock_patch_info(
    tree: ast.Module, main_guard_nodes: set[int]
) -> tuple[bool, set[str], set[int], set[int]]:
    """Collect `(has_mock_import, patch_direct_names, patch_call_owner_ids, with_ctx_call_ids)`."""
    has_mock_import = False
    patch_direct_names: set[str] = set()
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in ("unittest", "unittest.mock") or alias.name.startswith(
                    "unittest.mock."
                ):
                    has_mock_import = True
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod == "unittest" or mod == "unittest.mock" or mod.startswith("unittest.mock."):
                has_mock_import = True
                if mod == "unittest.mock":
                    for alias in node.names:
                        if alias.name == "patch":
                            patch_direct_names.add(alias.asname or "patch")
    cl_aliases, es_aliases = _collect_verified_exit_stack_names(tree, main_guard_nodes)
    with_ctx_call_ids: set[int] = set()
    patch_call_owner_ids: set[int] = set()
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, (ast.With, ast.AsyncWith)):
            for item in node.items:
                if isinstance(item.context_expr, ast.Call):
                    with_ctx_call_ids.add(id(item.context_expr))
                if (
                    isinstance(node, ast.With)
                    and isinstance(item.optional_vars, ast.Name)
                    and _is_verified_exit_stack_ctor(item.context_expr, cl_aliases, es_aliases)
                ):
                    with_ctx_call_ids.update(
                        _collect_safe_exit_stack_enter_calls(node, item.optional_vars.id)
                    )
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes or not isinstance(node, ast.Call):
            continue
        kind = _classify_patch_call(node, patch_direct_names, has_mock_import)
        if kind is not None:
            patch_call_owner_ids.add(id(node.func))
            if kind != "patch" and isinstance(node.func, ast.Attribute):
                patch_call_owner_ids.add(id(node.func.value))
    return has_mock_import, patch_direct_names, patch_call_owner_ids, with_ctx_call_ids


def _audit_mock_patch_node(
    node: ast.AST,
    *,
    rel_path: str,
    has_mock_import: bool,
    patch_direct_names: set[str],
    patch_call_owner_ids: set[int],
    with_ctx_call_ids: set[int],
    in_import_time: bool,
    seen_ut_tc: set[str],
    sys_modules_aliases: set[str],
    os_aliases: set[str],
    target_rel: str | None = None,
    target_mod_names: frozenset[str] = frozenset(),
    target_protected_names: frozenset[str] = frozenset(),
    extra_forbidden_objs: frozenset[str] = frozenset(),
    strict_scope: bool = True,
) -> str | None:
    """Reject unsafe `unittest.mock.patch*` references, leaks, or protected targets."""
    if isinstance(node, ast.ImportFrom) and (node.module or "") == "unittest.mock":
        for alias in node.names:
            if alias.name in _PY_MOCK_PRIVATE_PATCH_NAMES or alias.name.startswith("_patch"):
                return f"{rel_path}: importing private mock helper `{alias.name}` forbidden"
    if isinstance(node, ast.Name) and node.id in _PY_MOCK_PRIVATE_PATCH_NAMES:
        return f"{rel_path}: private mock helper `{node.id}` forbidden"
    if isinstance(node, ast.Attribute) and node.attr in _PY_MOCK_PRIVATE_PATCH_NAMES:
        return f"{rel_path}: private mock helper `{node.attr}` forbidden"

    if has_mock_import and strict_scope:
        if (
            isinstance(node, ast.Name)
            and node.id in patch_direct_names
            and id(node) not in patch_call_owner_ids
        ):
            return f"{rel_path}: indirect reference to `unittest.mock.patch` forbidden"
        if (
            isinstance(node, ast.Attribute)
            and node.attr == "patch"
            and id(node) not in patch_call_owner_ids
        ):
            return f"{rel_path}: indirect reference to `unittest.mock.patch` forbidden"

    if not isinstance(node, ast.Call):
        return None
    kind = _classify_patch_call(node, patch_direct_names, has_mock_import)
    if kind is None:
        return None
    if in_import_time:
        return f"{rel_path}: import-time `{kind}` call forbidden"
    if kind == "patch.multiple":
        return f"{rel_path}: `unittest.mock.patch.multiple` forbidden"
    if any(kw.arg is None for kw in node.keywords):
        return f"{rel_path}: `{kind}` with `**kwargs` forbidden"

    kw_map = {kw.arg: kw.value for kw in node.keywords if kw.arg is not None}
    own_stem = Path(rel_path).stem
    forbidden_roots = frozenset({
        "unittest", "builtins", "__builtins__", "importlib", "atexit", "gc",
        "ctypes", "_ctypes", "cffi",
    })
    allowed_builtin_patches = frozenset({"builtins.print", "builtins.input"})
    forbidden_patch_attrs = (
        _UNITTEST_RUNTIME_TARGET_ATTRS
        | frozenset({
            "TestCase", "TestResult", "TestLoader", "TestSuite", "load_tests",
            "__dict__", "__bases__", "__mro__", "__subclasses__", "__class__",
            "__globals__", "__code__", "__closure__", "__defaults__", "__kwdefaults__",
            "__func__", "__builtins__", "__name__",
        })
    )

    if kind == "patch":
        if strict_scope and id(node) not in with_ctx_call_ids:
            return f"{rel_path}: `unittest.mock.patch` must be scoped to a `with` block"
        tgt_expr = node.args[0] if node.args else kw_map.get("target")
        if not (isinstance(tgt_expr, ast.Constant) and isinstance(tgt_expr.value, str)):
            return f"{rel_path}: dynamic `unittest.mock.patch` target forbidden"
        tgt_str = tgt_expr.value
        if tgt_str in allowed_builtin_patches:
            return None
        segs = tgt_str.split(".")
        if (
            not segs
            or segs[0] in forbidden_roots
            or tgt_str == "sys.modules"
            or tgt_str.startswith("sys.modules.")
            or (segs[0] == "sys" and len(segs) > 1 and segs[1] in ("exit", "modules", "_getframe"))
            or (
                segs[0] in ("os", "posix")
                and len(segs) > 1
                and segs[1] in (_PY_EXIT_ATTRS | {"kill"} | _PY_GETPID_ATTRS)
            )
            or any(tgt_str == tm or tgt_str.startswith(f"{tm}.") for tm in target_mod_names)
            or any(
                seg in forbidden_patch_attrs
                or seg in target_protected_names
                or seg.startswith(("_call", "_test"))
                or (idx > 0 and seg.startswith("test_"))
                or (idx == 0 and seg.startswith("test_") and seg != own_stem)
                for idx, seg in enumerate(segs)
            )
        ):
            return f"{rel_path}: `unittest.mock.patch` targeting `{tgt_str}` forbidden"
        return None

    if kind == "patch.object":
        if strict_scope and id(node) not in with_ctx_call_ids:
            return f"{rel_path}: `unittest.mock.patch.object` must be scoped to a `with` block"
        obj_expr = node.args[0] if len(node.args) >= 1 else kw_map.get("target")
        attr_expr = node.args[1] if len(node.args) >= 2 else kw_map.get("attribute")
        if obj_expr is None:
            return f"{rel_path}: dynamic `unittest.mock.patch.object` target forbidden"
        attr_const = (
            attr_expr.value
            if isinstance(attr_expr, ast.Constant) and isinstance(attr_expr.value, str)
            else None
        )
        if strict_scope and attr_const is None:
            return f"{rel_path}: dynamic `unittest.mock.patch.object` target forbidden"
        r_obj, _ = _attr_chain(obj_expr)
        is_self_mod_sub = (
            rel_path != target_rel
            and isinstance(obj_expr, ast.Subscript)
            and _expr_roots_in_sys_modules(obj_expr, sys_modules_aliases)
            and isinstance(obj_expr.slice, ast.Name)
            and obj_expr.slice.id == "__name__"
        )
        protected_objs = seen_ut_tc | sys_modules_aliases | extra_forbidden_objs | target_protected_names
        if (
            _expr_refs_ut_alias(obj_expr, seen_ut_tc)
            or (isinstance(obj_expr, ast.Name) and obj_expr.id in protected_objs)
            or r_obj in protected_objs
            or (_expr_roots_in_sys_modules(obj_expr, sys_modules_aliases) and not is_self_mod_sub)
            or (
                attr_const is not None
                and (
                    attr_const in forbidden_patch_attrs
                    or attr_const in target_protected_names
                    or attr_const.startswith(("test_", "_call", "_test"))
                )
            )
        ):
            return f"{rel_path}: `unittest.mock.patch.object` targeting `{attr_const or '<dynamic>'}` forbidden"
        return None

    # kind == "patch.dict"
    dict_expr = node.args[0] if node.args else kw_map.get("in_dict")
    if dict_expr is None:
        return f"{rel_path}: empty `unittest.mock.patch.dict` forbidden"
    is_os_environ = (
        isinstance(dict_expr, ast.Attribute)
        and dict_expr.attr == "environ"
        and isinstance(dict_expr.value, ast.Name)
        and dict_expr.value.id in os_aliases
    )
    if strict_scope and id(node) not in with_ctx_call_ids and not is_os_environ:
        return f"{rel_path}: non-`with` `unittest.mock.patch.dict` only allowed on `os.environ`"
    if isinstance(dict_expr, ast.Constant) and isinstance(dict_expr.value, str):
        if dict_expr.value != "os.environ":
            return f"{rel_path}: `unittest.mock.patch.dict` targeting `{dict_expr.value}` forbidden"
        return None
    r_d, _ = _attr_chain(dict_expr)
    protected_dict_roots = (
        sys_modules_aliases
        | seen_ut_tc
        | extra_forbidden_objs
        | target_protected_names
        | frozenset({"builtins", "__builtins__"})
    )
    is_safe_attr_dict = (
        isinstance(dict_expr, ast.Attribute)
        and isinstance(dict_expr.value, ast.Name)
        and dict_expr.value.id not in protected_dict_roots
        and dict_expr.attr not in ("modules", "__dict__")
        and dict_expr.attr not in _FORBIDDEN_PY_TARGET_ATTRS
        and not dict_expr.attr.startswith("__")
    )
    if (
        (isinstance(dict_expr, ast.Attribute) and dict_expr.attr in ("modules", "__dict__"))
        or (isinstance(dict_expr, ast.Name) and dict_expr.id in (sys_modules_aliases | seen_ut_tc))
        or r_d in protected_dict_roots
        or _expr_refs_ut_alias(dict_expr, seen_ut_tc)
        or _expr_roots_in_sys_modules(dict_expr, sys_modules_aliases)
        or (
            isinstance(dict_expr, ast.Call)
            and isinstance(dict_expr.func, ast.Name)
            and dict_expr.func.id in ("vars", "globals", "locals")
        )
    ):
        return f"{rel_path}: `unittest.mock.patch.dict` on protected namespace forbidden"
    if strict_scope and not is_safe_attr_dict:
        return f"{rel_path}: dynamic or non-attribute `unittest.mock.patch.dict` target forbidden"
    return None


@dataclass(frozen=True)
class _PyModuleAuditContext:
    """Precomputed single-pass AST facts shared across module audit stages."""

    rebinds_dunder_name: bool
    main_guard_nodes: set[int]
    skip_names: set[str]
    seen_ut_tc: set[str]
    ffi_aliases: set[str]
    sys_modules_aliases: set[str]
    imported_mods: set[str]
    getter_aliases: set[str]
    allowed_sys_exit: set[int]
    sys_aliases: set[str]
    os_aliases: set[str]
    inspect_aliases: set[str]
    vars_results: set[str]
    local_import_names: set[str]
    direct_call_funcs: set[int]
    one_arg_vars_funcs: set[int]
    has_mock_import: bool
    patch_direct_names: set[str]
    patch_call_owner_ids: set[int]
    with_ctx_call_ids: set[int]
    import_nodes: tuple[ast.AST, ...]


def _build_py_module_audit_context(tree: ast.Module) -> _PyModuleAuditContext:
    """Build reusable AST alias and call tables for `tree` once."""
    rebinds_dunder = _tree_rebinds_dunder_name(tree)
    main_guard_nodes = _main_guard_node_ids(tree)
    edges = _collect_binding_edges(tree, main_guard_nodes)
    _, _, skip_seeds, _ = _collect_unittest_bindings(tree)
    skip_names = _propagate_aliases(tree.body, skip_seeds, skip_mode=True)
    seen_ut_tc = _collect_all_ut_aliases(tree, main_guard_nodes, edges=edges)
    ffi_aliases = _collect_ffi_aliases(tree, main_guard_nodes, edges=edges)
    sys_modules_aliases = _collect_sys_modules_aliases(tree, main_guard_nodes, edges=edges)
    imported_mods = _collect_imported_module_names(
        tree, main_guard_nodes, sys_modules_aliases, edges=edges
    )
    getter_aliases = _collect_getter_aliases(tree, main_guard_nodes, edges=edges)
    allowed_sys_exit = _collect_allowed_system_exit_nodes(tree)
    sys_aliases = _collect_module_aliases(tree, frozenset({"sys"}), main_guard_nodes, edges=edges)
    os_aliases = _collect_module_aliases(
        tree, frozenset({"os", "posix"}), main_guard_nodes, edges=edges
    )
    inspect_aliases = _collect_module_aliases(
        tree, frozenset({"inspect"}), main_guard_nodes, edges=edges
    )
    vars_results = _collect_vars_result_names(tree, main_guard_nodes, edges=edges)
    local_import_names = _collect_local_import_names(tree, main_guard_nodes, edges=edges)
    direct_call_funcs: set[int] = set()
    one_arg_vars_funcs: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            direct_call_funcs.add(id(node.func))
            if (
                isinstance(node.func, ast.Name)
                and node.func.id == "vars"
                and len(node.args) == 1
                and not node.keywords
            ):
                one_arg_vars_funcs.add(id(node.func))
    has_mock, patch_names, patch_owners, with_ctx = _collect_mock_patch_info(
        tree, main_guard_nodes
    )
    return _PyModuleAuditContext(
        rebinds_dunder_name=rebinds_dunder,
        main_guard_nodes=main_guard_nodes,
        skip_names=skip_names,
        seen_ut_tc=seen_ut_tc,
        ffi_aliases=ffi_aliases,
        sys_modules_aliases=sys_modules_aliases,
        imported_mods=imported_mods,
        getter_aliases=getter_aliases,
        allowed_sys_exit=allowed_sys_exit,
        sys_aliases=sys_aliases,
        os_aliases=os_aliases,
        inspect_aliases=inspect_aliases,
        vars_results=vars_results,
        local_import_names=local_import_names,
        direct_call_funcs=direct_call_funcs,
        one_arg_vars_funcs=one_arg_vars_funcs,
        has_mock_import=has_mock,
        patch_direct_names=patch_names,
        patch_call_owner_ids=patch_owners,
        with_ctx_call_ids=with_ctx,
        import_nodes=tuple(_iter_import_time_nodes(tree)),
    )


def _check_reflective_exit_lookup(
    node: ast.AST,
    *,
    rel_path: str,
    imported_mods: set[str],
    protected_globals: set[str],
    seen_ut_tc: set[str],
    getter_aliases: set[str],
    direct_call_funcs: set[int],
    check_dynamic_getattr: bool,
    sys_modules_aliases: set[str] | None = None,
    vars_results: set[str] | None = None,
) -> str | None:
    """Reject string-keyed or reflective lookups of exit/skip attributes."""
    protected = imported_mods | protected_globals | seen_ut_tc
    sm_names = sys_modules_aliases if sys_modules_aliases is not None else set()
    vr_names = vars_results if vars_results is not None else set()
    if isinstance(node, ast.Attribute) and node.attr == "__dict__":
        r_val, _ = _attr_chain(node.value)
        if (
            (isinstance(node.value, ast.Name) and node.value.id in (protected | {"self", "cls"}))
            or r_val in (protected | {"self", "cls"})
            or _expr_roots_in_sys_modules(node.value, sm_names)
            or (
                check_dynamic_getattr
                and isinstance(node.value, (ast.Call, ast.Subscript, ast.Attribute))
            )
        ):
            return f"{rel_path}: reading `__dict__` on module or protected object forbidden"

    if isinstance(node, ast.Name) and node.id in getter_aliases:
        if id(node) not in direct_call_funcs:
            return f"{rel_path}: indirect reference to `{node.id}` forbidden"

    if isinstance(node, ast.Attribute) and node.attr in ("attrgetter", "methodcaller"):
        if id(node) not in direct_call_funcs:
            return f"{rel_path}: indirect reference to `{node.attr}` forbidden"

    if isinstance(node, ast.Subscript):
        sl = node.slice
        if (
            isinstance(sl, ast.Constant)
            and isinstance(sl.value, str)
            and sl.value
            in (
                _PY_EXIT_ATTRS
                | _DYNAMIC_EXEC_CALLS
                | _PY_GETPID_ATTRS
                | _PY_FRAME_INSPECT_ATTRS
                | {"getattr", "setattr", "delattr", "kill", "exit"}
            )
        ):
            return f"{rel_path}: string-keyed lookup of `{sl.value}` forbidden"
        if check_dynamic_getattr and _expr_roots_in_sys_modules(node, sm_names):
            if not (isinstance(sl, ast.Name) and sl.id == "__name__"):
                return f"{rel_path}: reading `sys.modules[...]` forbidden"
        val_is_ns = (
            (isinstance(node.value, ast.Attribute) and node.value.attr == "__dict__")
            or (
                isinstance(node.value, ast.Call)
                and isinstance(node.value.func, ast.Name)
                and node.value.func.id in ("vars", "globals", "locals")
            )
            or (isinstance(node.value, ast.Name) and node.value.id in vr_names)
            or _expr_roots_in_sys_modules(node.value, sm_names)
        )
        if val_is_ns:
            if not (isinstance(sl, ast.Constant) and isinstance(sl.value, str)):
                return f"{rel_path}: dynamic namespace subscript lookup forbidden"
            if sl.value in _PY_DYNAMIC_SKIP_ATTRS:
                return f"{rel_path}: namespace lookup of `{sl.value}` forbidden"

    if isinstance(node, ast.Call):
        if (
            check_dynamic_getattr
            and isinstance(node.func, ast.Attribute)
            and (
                (isinstance(node.func.value, ast.Attribute) and node.func.value.attr == "modules")
                or (isinstance(node.func.value, ast.Name) and node.func.value.id in sm_names)
            )
        ):
            return f"{rel_path}: calling `sys.modules.{node.func.attr}(...)` forbidden"
        if (
            check_dynamic_getattr
            and isinstance(node.func, ast.Attribute)
            and isinstance(node.func.value, ast.Name)
            and node.func.value.id in vr_names
            and node.func.attr in ("get", "pop", "values", "items", "copy", "update", "clear")
        ):
            return f"{rel_path}: accessing `vars(...)` result via `.{node.func.attr}()` forbidden"
        is_getter = (
            (isinstance(node.func, ast.Name) and node.func.id in getter_aliases)
            or (
                isinstance(node.func, ast.Attribute)
                and node.func.attr in ("attrgetter", "methodcaller")
            )
        )
        if is_getter:
            if not node.args:
                return f"{rel_path}: empty attrgetter/methodcaller call forbidden"
            is_mc = (
                (isinstance(node.func, ast.Name) and node.func.id == "methodcaller")
                or (isinstance(node.func, ast.Attribute) and node.func.attr == "methodcaller")
            )
            check_args = node.args[:1] if is_mc else node.args
            for arg in check_args:
                if not (isinstance(arg, ast.Constant) and isinstance(arg.value, str)):
                    return f"{rel_path}: dynamic attrgetter/methodcaller argument forbidden"
                for part in arg.value.split("."):
                    if part in _PY_DYNAMIC_SKIP_ATTRS:
                        return (
                            f"{rel_path}: attrgetter/methodcaller targeting "
                            f"`{part}` forbidden"
                        )
        if (
            isinstance(node.func, ast.Name)
            and node.func.id == "vars"
            and len(node.args) == 1
        ):
            arg0 = node.args[0]
            r0, _ = _attr_chain(arg0)
            if (
                (isinstance(arg0, ast.Name) and arg0.id in (protected | {"self", "cls"}))
                or r0 in (protected | {"self", "cls"})
                or _expr_roots_in_sys_modules(arg0, sm_names)
                or (
                    check_dynamic_getattr
                    and isinstance(arg0, (ast.Call, ast.Subscript, ast.Attribute))
                )
            ):
                return f"{rel_path}: `vars(...)` on module or protected object forbidden"
        if check_dynamic_getattr and isinstance(node.func, ast.Name) and node.func.id == "getattr":
            if len(node.args) < 2 or not (
                isinstance(node.args[1], ast.Constant) and isinstance(node.args[1].value, str)
            ):
                return f"{rel_path}: dynamic `getattr(...)` lookup forbidden"
            if node.args[1].value in _PY_DYNAMIC_SKIP_ATTRS:
                return f"{rel_path}: `getattr(..., {node.args[1].value!r})` forbidden"
    return None


def _scan_file_for_py_mutations(
    tree: ast.Module,
    cls: ast.ClassDef,
    fn_name: str,
    cls_aliases: set[str],
    cls_fn_aliases: set[str],
    seen_ut_tc: set[str],
    audited_bases: set[str],
    watched: set[str],
    rel_path: str,
) -> str | None:
    """Audit the entire module AST for direct or indirect `TestCase`/`unittest` mutations."""
    testcase_method_nodes: set[int] = set()
    for item in cls.body:
        if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)):
            testcase_method_nodes.update(id(n) for n in ast.walk(item))

    if _tree_rebinds_dunder_name(tree):
        return f"{rel_path}: rebinding `__name__` forbidden"
    ctx = _build_py_module_audit_context(tree)
    main_guard_nodes = ctx.main_guard_nodes
    direct_call_funcs = ctx.direct_call_funcs
    one_arg_vars_funcs = ctx.one_arg_vars_funcs

    protected_globals = cls_aliases | cls_fn_aliases | seen_ut_tc | audited_bases | {cls.name}
    sys_modules_aliases = ctx.sys_modules_aliases
    imported_mods = ctx.imported_mods
    getter_aliases = ctx.getter_aliases
    allowed_sys_exit = ctx.allowed_sys_exit
    os_aliases = ctx.os_aliases
    vars_results = ctx.vars_results
    import_node_ids = {id(n) for n in ctx.import_nodes}
    target_protected = frozenset(protected_globals | {fn_name, "self", "cls"})
    for stmt in _iter_scope_stmts(tree.body):
        if id(stmt) in main_guard_nodes:
            continue
        if stmt is not cls and cls.name in _iter_assigned_or_deleted_names(stmt):
            reason = (
                "deleted after definition"
                if isinstance(stmt, ast.Delete)
                else "reassigned or shadowed"
            )
            return f"{rel_path}: TestCase `{cls.name}` {reason}"

    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if ref_err := _check_reflective_exit_lookup(
            node,
            rel_path=rel_path,
            imported_mods=imported_mods,
            protected_globals=protected_globals,
            seen_ut_tc=seen_ut_tc,
            getter_aliases=getter_aliases,
            direct_call_funcs=direct_call_funcs,
            check_dynamic_getattr=True,
            sys_modules_aliases=sys_modules_aliases,
            vars_results=vars_results,
        ):
            return ref_err
        if patch_err := _audit_mock_patch_node(
            node,
            rel_path=rel_path,
            has_mock_import=ctx.has_mock_import,
            patch_direct_names=ctx.patch_direct_names,
            patch_call_owner_ids=ctx.patch_call_owner_ids,
            with_ctx_call_ids=ctx.with_ctx_call_ids,
            in_import_time=id(node) in import_node_ids,
            seen_ut_tc=seen_ut_tc,
            sys_modules_aliases=sys_modules_aliases,
            os_aliases=os_aliases,
            target_rel=rel_path,
            target_protected_names=target_protected,
            extra_forbidden_objs=target_protected,
        ):
            return patch_err
        in_tc_method = id(node) in testcase_method_nodes
        if isinstance(node, (ast.Global, ast.Nonlocal)):
            bad_globals = sorted(set(node.names) & protected_globals)
            if bad_globals:
                return f"{rel_path}: `global`/`nonlocal` targeting `{bad_globals[0]}` forbidden"
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".", 1)[0]
                if (
                    root_mod in ("atexit", "builtins", "gc")
                    or root_mod in _PY_FRAME_INSPECT_MODS
                    or root_mod in _PY_FFI_MODS
                    or alias.name in ("importlib.util", "importlib.machinery", "importlib.abc")
                ):
                    return f"{rel_path}: importing `{alias.name}` forbidden in tripwire test"
        if isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".", 1)[0]
            for alias in node.names:
                if alias.name == "*":
                    return f"{rel_path}: star import `from {mod} import *` forbidden in tripwire test"
            if (
                root_mod in ("atexit", "builtins", "gc")
                or root_mod in _PY_FRAME_INSPECT_MODS
                or root_mod in _PY_FFI_MODS
                or mod in ("importlib.util", "importlib.machinery", "importlib.abc")
            ):
                return f"{rel_path}: importing from `{mod}` forbidden in tripwire test"
            for alias in node.names:
                if (
                    (
                        mod in ("os", "posix")
                        and (
                            alias.name in _PY_EXIT_ATTRS
                            or alias.name == "kill"
                            or alias.name in _PY_GETPID_ATTRS
                        )
                    )
                    or (
                        mod == "sys"
                        and alias.name
                        in (
                            "exit", "_getframe", "_current_frames",
                            "_current_exceptions", "settrace", "setprofile",
                            "addaudithook",
                        )
                    )
                    or (
                        mod == "inspect"
                        and alias.name
                        in (
                            "currentframe", "stack", "trace",
                            "getouterframes", "getinnerframes",
                        )
                    )
                    or (mod == "signal" and alias.name == "raise_signal")
                    or (
                        mod == "importlib"
                        and (
                            alias.name in _DYNAMIC_EXEC_CALLS
                            or alias.name in _PY_IMPORTLIB_LOADER_ATTRS
                            or alias.name in ("util", "machinery", "abc")
                        )
                    )
                ):
                    return f"{rel_path}: importing `{mod}.{alias.name}` forbidden"
        if isinstance(node, ast.Name) and node.id == "SystemExit":
            if id(node) not in allowed_sys_exit:
                return f"{rel_path}: `SystemExit` forbidden outside `except`/`assertRaises`"
        if isinstance(node, ast.Name) and node.id in _DYNAMIC_EXEC_CALLS:
            if id(node) not in direct_call_funcs:
                return f"{rel_path}: indirect reference to `{node.id}` forbidden"
        if isinstance(node, ast.Name) and node.id in ("getattr", "setattr", "delattr"):
            if id(node) not in direct_call_funcs:
                return f"{rel_path}: indirect reference to `{node.id}` forbidden"
        if isinstance(node, ast.Name) and node.id in _PY_FRAME_INSPECT_NAMES:
            return f"{rel_path}: frame/reflection helper `{node.id}` forbidden"
        if isinstance(node, ast.Name) and node.id in _PY_GETPID_ATTRS:
            return f"{rel_path}: process pid lookup `{node.id}` forbidden"
        if isinstance(node, ast.Name) and node.id in ("globals", "locals", "__builtins__"):
            return f"{rel_path}: reference to `{node.id}` forbidden"
        if (
            isinstance(node, ast.Name)
            and node.id == "vars"
            and id(node) not in one_arg_vars_funcs
        ):
            return f"{rel_path}: reference to `vars` forbidden"
        if isinstance(node, ast.Attribute):
            if node.attr in _PY_FORBIDDEN_DYNAMIC_ATTRS and not _is_safe_compile_attr(node):
                if id(node) in direct_call_funcs and node.attr in (
                    _DYNAMIC_EXEC_CALLS | _PY_IMPORTLIB_LOADER_ATTRS
                ):
                    return f"{rel_path}: forbidden dynamic call `{node.attr}`"
                return f"{rel_path}: forbidden dynamic attribute `{node.attr}`"
            if (
                node.attr in ("stack", "trace")
                and any(
                    isinstance(s, ast.Name) and s.id in ctx.inspect_aliases
                    for s in ast.walk(node.value)
                )
            ):
                return f"{rel_path}: frame inspection attribute `inspect.{node.attr}` forbidden"
            if node.attr == "SystemExit":
                return f"{rel_path}: `SystemExit` forbidden outside `except`/`assertRaises`"
            if node.attr in _PY_EXIT_ATTRS:
                return f"{rel_path}: process exit/signal attribute `{node.attr}` forbidden"
            if node.attr in _PY_GETPID_ATTRS:
                return f"{rel_path}: process pid attribute `{node.attr}` forbidden"
            if node.attr == "exit":
                return f"{rel_path}: process exit/signal attribute `sys.exit` forbidden"
            if node.attr == "kill" and id(node) not in direct_call_funcs:
                return f"{rel_path}: indirect reference to `os.kill` forbidden"
            if node.attr in ("globals", "locals", "vars", "__builtins__"):
                return f"{rel_path}: reference to `{node.attr}` forbidden"

        if isinstance(node, ast.stmt):
            for tgt in _iter_target_exprs(node):
                if _expr_roots_in_sys_modules(tgt, sys_modules_aliases):
                    return f"{rel_path}: `sys.modules` entry mutated"
                root, _ = _attr_chain(tgt)
                if root in seen_ut_tc:
                    return f"{rel_path}: unittest/TestCase alias `{root}` mutated"
                if root in cls_fn_aliases:
                    return f"{rel_path}: `{cls.name}.{fn_name}` alias `{root}` mutated"
                for sub_tgt in ast.walk(tgt):
                    if isinstance(sub_tgt, ast.Attribute) and (
                        sub_tgt.attr in watched
                        or sub_tgt.attr.startswith(("__", "_call", "_test"))
                    ):
                        return (
                            f"{rel_path}: forbidden unittest/TestCase attribute "
                            f"`{sub_tgt.attr}` mutated"
                        )
                    if (
                        isinstance(sub_tgt, ast.Subscript)
                        and isinstance(sub_tgt.value, ast.Attribute)
                        and sub_tgt.value.attr == "__dict__"
                    ):
                        return f"{rel_path}: `__dict__` subscript mutation forbidden"
                if (
                    isinstance(tgt, ast.Subscript)
                    and isinstance(tgt.value, ast.Call)
                    and isinstance(tgt.value.func, ast.Name)
                    and tgt.value.func.id in ("globals", "locals", "vars")
                    and isinstance(tgt.slice, ast.Constant)
                    and tgt.slice.value == cls.name
                ):
                    return f"{rel_path}: TestCase `{cls.name}` mutated via {tgt.value.func.id}()"

        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and (
                node.func.id in ("exit", "quit") or node.func.id in _PY_EXIT_ATTRS
            ):
                return f"{rel_path}: process exit call `{node.func.id}` forbidden"
            if (
                isinstance(node.func, ast.Name)
                and node.func.id == "vars"
                and len(node.args) == 1
            ):
                arg0 = node.args[0]
                r0, _ = _attr_chain(arg0)
                if (
                    (isinstance(arg0, ast.Name) and arg0.id in (protected_globals | {"self", "cls"}))
                    or r0 in (seen_ut_tc | {"self", "cls"})
                    or _expr_roots_in_sys_modules(arg0, sys_modules_aliases)
                    or isinstance(arg0, (ast.Call, ast.Subscript, ast.Attribute))
                ):
                    return f"{rel_path}: `vars(...)` on protected TestCase/unittest object forbidden"
            if isinstance(node.func, ast.Attribute) and node.func.attr == "kill":
                if not _is_safe_kill_call(
                    node, os_aliases, allow_liveness_probe=in_tc_method
                ):
                    return f"{rel_path}: `os.kill` call targeting self or non-zero signal forbidden"
            if dyn := _find_forbidden_dynamic_call(node):
                return f"{rel_path}: forbidden dynamic call `{dyn}`"
            if (
                isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Attribute)
                and node.func.value.attr == "__dict__"
                and node.func.attr in _NS_MUTATING_METHODS
            ):
                return f"{rel_path}: `__dict__.{node.func.attr}` mutation forbidden"
            if isinstance(node.func, ast.Name) and node.func.id in ("setattr", "delattr"):
                return f"{rel_path}: `{cls.name}` or object mutated via {node.func.id}"
            if (
                isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Call)
                and isinstance(node.func.value.func, ast.Name)
                and node.func.value.func.id in ("globals", "locals", "vars")
                and node.func.attr in _NS_MUTATING_METHODS
            ):
                ns_fn = node.func.value.func.id
                return f"{rel_path}: module namespace mutated via {ns_fn}().{node.func.attr}"
    return None


def _fn_has_direct_yield(fn: ast.FunctionDef) -> bool:
    """Return True if `fn`'s own body contains `yield`/`yield from` (a generator)."""
    stack: list[ast.AST] = list(fn.body)
    while stack:
        cur = stack.pop()
        if isinstance(cur, (ast.Yield, ast.YieldFrom)):
            return True
        if isinstance(
            cur,
            (
                ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda,
                ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
            ),
        ):
            continue
        stack.extend(ast.iter_child_nodes(cur))
    return False


def _check_testcase_class_body(
    cls: ast.ClassDef,
    rel_path: str,
    skip_names: set[str],
    *,
    target_fn: str | None = None,
) -> str | None:
    """Audit a `TestCase` or mixin class body for hook overrides, skips, and mutations."""
    if cls.keywords:
        return f"{rel_path}: TestCase `{cls.name}` forbids class keywords/metaclass"
    for dec in cls.decorator_list:
        dl = ast.unparse(dec).lower()
        if "skip" in dl or "expectedfailure" in dl:
            return f"{rel_path}: TestCase `{cls.name}` carries skip/expectedFailure"
        return f"{rel_path}: TestCase `{cls.name}` carries forbidden decorator `{ast.unparse(dec)}`"

    cls_skips = _propagate_aliases(cls.body, skip_names, skip_mode=True)
    fn_aliases = _propagate_aliases(cls.body, {target_fn}) if target_fn else set()
    methods: dict[str, ast.FunctionDef] = {}

    for item in _iter_scope_stmts(cls.body):
        bound = _iter_assigned_or_deleted_names(item)
        if "__unittest_skip__" in bound:
            return f"{rel_path}: `{cls.name}` sets __unittest_skip__"
        bad = sorted(n for n in bound if _is_forbidden_testcase_member(n))
        if bad:
            return f"{rel_path}: `{cls.name}` overrides or sets forbidden unittest hook `{bad[0]}`"
        if isinstance(item, ast.AsyncFunctionDef) and (
            item.name in _ALLOWED_LIFECYCLE or item.name == target_fn
        ):
            return f"{rel_path}: `{cls.name}.{item.name}` cannot be async"
        if isinstance(item, ast.FunctionDef):
            if (
                item.name in _ALLOWED_LIFECYCLE or item.name == target_fn
            ) and _fn_has_direct_yield(item):
                return f"{rel_path}: `{cls.name}.{item.name}` cannot be a generator"
            methods[item.name] = item
            if item.name in _ALLOWED_LIFECYCLE:
                for dec in item.decorator_list:
                    d_str = ast.unparse(dec)
                    if d_str not in ("classmethod", "staticmethod"):
                        return (
                            f"{rel_path}: `{cls.name}.{item.name}` carries "
                            f"forbidden decorator `{d_str}`"
                        )
                if _has_py_skip(item, cls_skips):
                    return f"{rel_path}: `{cls.name}.{item.name}` calls skip/SkipTest"
        elif bound & _ALLOWED_LIFECYCLE:
            return f"{rel_path}: `{cls.name}` assigns or deletes `setUp`/`setUpClass`"
        if any(_attr_chain(tgt)[0] in fn_aliases for tgt in _iter_target_exprs(item)):
            return f"{rel_path}: `{cls.name}.{target_fn}` mutated inside class body"
        if not isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if dyn := _find_forbidden_dynamic_call(item):
                return f"{rel_path}: `{cls.name}` calls forbidden dynamic `{dyn}` in class body"
            for sub in ast.walk(item):
                if (
                    isinstance(sub, ast.Call)
                    and isinstance(sub.func, ast.Name)
                    and sub.func.id in ("setattr", "delattr")
                    and sub.args
                    and isinstance(sub.args[0], ast.Name)
                    and sub.args[0].id in fn_aliases
                ):
                    return f"{rel_path}: `{cls.name}.{target_fn}` mutated via {sub.func.id}"

    for m_name, m_node in methods.items():
        if m_name != target_fn and m_name not in _ALLOWED_LIFECYCLE and _has_py_skip(m_node, cls_skips):
            return f"{rel_path}: `{cls.name}.{m_name}` helper calls skip/SkipTest"
    return None


def _extract_python_test_fn(
    text: str, rel_path: str, fn_name: str
) -> tuple[ast.FunctionDef | None, str | None, str | None]:
    """Locate and audit a Python `unittest.TestCase` method for tripwire binding."""
    if not fn_name.startswith("test"):
        return None, None, f"{rel_path}::{fn_name}: unittest method name must start with `test`"
    try:
        tree = ast.parse(text, filename=rel_path)
    except (SyntaxError, RecursionError) as exc:
        return None, None, f"{rel_path}: Python parse error: {exc}"
    try:
        return _extract_python_test_fn_from_tree(tree, rel_path, fn_name)
    except RecursionError as exc:
        return None, None, f"{rel_path}: Python AST recursion overflow: {exc}"


def _extract_python_test_fn_from_tree(
    tree: ast.Module, rel_path: str, fn_name: str
) -> tuple[ast.FunctionDef | None, str | None, str | None]:
    """Audit a parsed Python module AST for a tripwire `unittest.TestCase` method."""
    ut_aliases, tc_aliases, skip_names, seen_ut_tc = _collect_unittest_bindings(tree)
    class_defs_by_name: dict[str, list[tuple[int, ast.ClassDef]]] = {}
    for idx, node in enumerate(tree.body):
        if isinstance(node, ast.ClassDef):
            class_defs_by_name.setdefault(node.name, []).append((idx, node))

    non_main_body = (
        list(tree.body)
        if _tree_rebinds_dunder_name(tree)
        else [s for s in tree.body if not _is_main_guard(s)]
    )
    for stmt in _iter_scope_stmts(non_main_body):
        bound = _iter_assigned_or_deleted_names(stmt)
        for hook in ("load_tests", "__dir__", "__getattr__"):
            if hook in bound:
                return None, None, f"{rel_path}: module-level `{hook}` overrides unittest discovery"
        if isinstance(stmt, ast.AsyncFunctionDef) and stmt.name == "setUpModule":
            return None, None, f"{rel_path}: `setUpModule` cannot be async"
        if isinstance(stmt, ast.FunctionDef) and stmt.name == "setUpModule":
            if _fn_has_direct_yield(stmt):
                return None, None, f"{rel_path}: `setUpModule` cannot be a generator"
            if stmt.decorator_list or _has_py_skip(stmt, skip_names):
                return None, None, f"{rel_path}: `setUpModule` calls skip/SkipTest"
        elif "setUpModule" in bound:
            return None, None, f"{rel_path}: `setUpModule` assigned or imported at module scope"
        if not isinstance(stmt, ast.ClassDef) and _has_py_skip(stmt, skip_names):
            return None, None, f"{rel_path}: module-level statement calls skip/SkipTest"

    found: list[tuple[int, ast.ClassDef, ast.FunctionDef]] = []
    for idx, cls in enumerate(tree.body):
        if not isinstance(cls, ast.ClassDef):
            continue
        if not any(_is_unittest_testcase_base(b, ut_aliases, tc_aliases) for b in cls.bases):
            continue
        cls_err = _check_testcase_class_body(cls, rel_path, skip_names, target_fn=fn_name)
        if cls_err:
            return None, None, cls_err
        cls_fn_hits = 0
        for item in _iter_scope_stmts(cls.body):
            if isinstance(item, ast.FunctionDef) and item.name == fn_name:
                if item not in cls.body:
                    return None, None, f"{rel_path}::{fn_name}: unittest method conditionally defined"
                found.append((idx, cls, item))
                cls_fn_hits += 1
            elif cls_fn_hits and fn_name in _iter_assigned_or_deleted_names(item):
                return None, None, f"{rel_path}: `{cls.name}.{fn_name}` overwritten or deleted"

    if len(found) != 1:
        kind = "missing" if not found else "duplicate"
        return None, None, f"{rel_path}: {kind} unittest method `{fn_name}`"
    cls_idx, cls, fn = found[0]

    seen_bases = {cls.name}
    audited_bases: set[str] = set()
    base_q: list[tuple[int, ast.ClassDef]] = [(cls_idx, cls)]
    while base_q:
        child_idx, child_cls = base_q.pop()
        for base in child_cls.bases:
            if _is_unittest_testcase_base(base, ut_aliases, tc_aliases):
                continue
            if isinstance(base, ast.Name) and base.id == "object":
                continue
            if isinstance(base, ast.Name) and base.id in class_defs_by_name:
                defs = class_defs_by_name[base.id]
                if len(defs) != 1:
                    return (
                        None,
                        None,
                        f"{rel_path}: base class `{base.id}` redefined in module",
                    )
                base_idx, bcls = defs[0]
                if base_idx >= child_idx:
                    return (
                        None,
                        None,
                        f"{rel_path}: base class `{base.id}` must precede `{child_cls.name}`",
                    )
                for stmt in _iter_scope_stmts(tree.body):
                    if stmt is not bcls and base.id in _iter_assigned_or_deleted_names(stmt):
                        return (
                            None,
                            None,
                            f"{rel_path}: base class `{base.id}` reassigned or shadowed",
                        )
                if base.id not in seen_bases:
                    seen_bases.add(base.id)
                    audited_bases.add(base.id)
                    base_err = _check_testcase_class_body(bcls, rel_path, skip_names)
                    if base_err:
                        return None, None, base_err
                    base_q.append((base_idx, bcls))
            else:
                return (
                    None,
                    None,
                    f"{rel_path}: TestCase `{cls.name}` has unverified base `{ast.unparse(base)}`",
                )

    all_stmts = [n for n in ast.walk(tree) if isinstance(n, ast.stmt)]
    cls_aliases = _propagate_aliases(all_stmts, {cls.name})
    cls_fn_seeds: set[str] = set()
    for stmt in all_stmts:
        targets, val = _assign_targets_and_val(stmt)
        if val is None or not isinstance(val, ast.Attribute):
            continue
        root, attrs = _attr_chain(val)
        if root in cls_aliases and attrs == (fn_name,):
            cls_fn_seeds.update(t.id for t in targets if isinstance(t, ast.Name))
    cls_fn_aliases = _propagate_aliases(all_stmts, cls_fn_seeds)
    main_guard_nodes_ut = _main_guard_node_ids(tree)
    seen_ut_tc = _propagate_unittest_aliases(tree, seen_ut_tc, main_guard_nodes_ut)
    watched = (
        (_TESTCASE_ATTRS - {"maxDiff", "longMessage"})
        | _UNITTEST_RUNTIME_TARGET_ATTRS
        | _ALLOWED_LIFECYCLE
        | {fn_name, "__dict__"}
    )

    mut_err = _scan_file_for_py_mutations(
        tree,
        cls,
        fn_name,
        cls_aliases,
        cls_fn_aliases,
        seen_ut_tc,
        audited_bases,
        watched,
        rel_path,
    )
    if mut_err:
        return None, None, mut_err

    for dec in fn.decorator_list:
        dl = ast.unparse(dec).lower()
        if "skip" in dl or "expectedfailure" in dl:
            return None, None, f"{rel_path}::{fn_name}: skip/expectedFailure decorator forbidden"
        return None, None, f"{rel_path}::{fn_name}: decorator `{ast.unparse(dec)}` forbidden"
    if _has_py_skip(fn, skip_names):
        return None, None, f"{rel_path}::{fn_name}: skip/SkipTest forbidden"
    all_non_main_skips = _propagate_aliases(
        [n for s in non_main_body for n in ast.walk(s) if isinstance(n, (ast.Assign, ast.AnnAssign))],
        skip_names,
        skip_mode=True,
    )
    for stmt in non_main_body:
        if _has_py_skip(stmt, all_non_main_skips):
            return None, None, f"{rel_path}: helper class or statement calls skip/SkipTest"

    tokens: list[str] = []
    for node in ast.walk(fn):
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            tokens.append(node.value)
        elif isinstance(node, ast.Name):
            tokens.append(node.id)
        elif isinstance(node, ast.Attribute):
            tokens.extend((node.attr, f".{node.attr}"))
    return fn, " ".join(tokens), None


_PY_SHADOW_CORE_NAMES = frozenset({
    "unittest", "os", "sys", "signal", "builtins", "atexit",
    "sitecustomize", "usercustomize", "importlib", "functools",
    "inspect", "contextlib", "subprocess",
})
_PY_SHADOW_GUARD_NAMES = sys.stdlib_module_names | frozenset({
    "sitecustomize", "usercustomize",
})


def _probe_local_py_module(
    view: RepoView, base_dirs: list[str], parts: list[str]
) -> tuple[list[str], str | None]:
    """Probe repo-local `.py` / `__init__.py` paths for every prefix of `parts`."""
    found: list[str] = []
    if not parts:
        return found, None
    for base in base_dirs:
        prefix = f"{base}/" if base else ""
        for depth in range(1, len(parts) + 1):
            sub = "/".join(parts[:depth])
            for cand in (f"{prefix}{sub}/__init__.py", f"{prefix}{sub}.py"):
                ok_f, err_f = view.is_regular_file(cand)
                if not ok_f:
                    if err_f and "missing regular file" not in err_f:
                        return [], err_f
                    continue
                if cand not in found:
                    found.append(cand)
    return found, None


def _resolve_local_py_imports(
    view: RepoView,
    cur_rel: str,
    tree: ast.Module,
    *,
    require_resolvable: bool,
    allowed_external: frozenset[str] = frozenset(),
) -> tuple[list[str], str | None]:
    """Resolve repo-local Python modules imported by `tree` (outside `__main__`)."""
    main_guard_nodes = _main_guard_node_ids(tree)

    resolved: list[str] = []
    seen: set[str] = set()

    def _add(paths: list[str]) -> None:
        for p in paths:
            if p not in seen:
                seen.add(p)
                resolved.append(p)

    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                parts = [p for p in alias.name.split(".") if p]
                if not parts:
                    continue
                hits, err = _probe_local_py_module(view, ["ci", ""], parts)
                if err:
                    return [], f"{cur_rel}: {err}"
                if hits:
                    _add(hits)
                elif (
                    parts[0] not in sys.stdlib_module_names
                    and parts[0] not in allowed_external
                    and require_resolvable
                ):
                    return (
                        [],
                        f"{cur_rel}: unresolved non-stdlib import `{alias.name}` "
                        "forbidden in tripwire test",
                    )
        elif isinstance(node, ast.ImportFrom):
            mod_parts = [p for p in (node.module or "").split(".") if p]
            if node.level > 0:
                cur_dir_parts = list(Path(cur_rel).parent.parts)
                if cur_dir_parts == ["."]:
                    cur_dir_parts = []
                up = node.level - 1
                if up > len(cur_dir_parts):
                    return [], f"{cur_rel}: relative import escapes repository root"
                rel_base = "/".join(cur_dir_parts[: len(cur_dir_parts) - up])
                hits: list[str] = []
                if mod_parts:
                    m_hits, err = _probe_local_py_module(view, [rel_base], mod_parts)
                    if err:
                        return [], f"{cur_rel}: {err}"
                    hits.extend(m_hits)
                for alias in node.names:
                    if alias.name == "*":
                        continue
                    a_hits, err = _probe_local_py_module(
                        view, [rel_base], [*mod_parts, alias.name]
                    )
                    if err:
                        return [], f"{cur_rel}: {err}"
                    hits.extend(a_hits)
                if hits:
                    _add(hits)
                elif require_resolvable:
                    return (
                        [],
                        f"{cur_rel}: unresolved relative import forbidden in tripwire test",
                    )
            else:
                hits = []
                if mod_parts:
                    m_hits, err = _probe_local_py_module(view, ["ci", ""], mod_parts)
                    if err:
                        return [], f"{cur_rel}: {err}"
                    hits.extend(m_hits)
                for alias in node.names:
                    if alias.name == "*":
                        continue
                    a_hits, err = _probe_local_py_module(
                        view, ["ci", ""], [*mod_parts, alias.name]
                    )
                    if err:
                        return [], f"{cur_rel}: {err}"
                    hits.extend(a_hits)
                if hits:
                    _add(hits)
                elif (
                    mod_parts
                    and mod_parts[0] not in sys.stdlib_module_names
                    and mod_parts[0] not in allowed_external
                    and require_resolvable
                ):
                    return (
                        [],
                        f"{cur_rel}: unresolved non-stdlib import `{node.module}` "
                        "forbidden in tripwire test",
                    )
    return resolved, None


def _iter_import_time_nodes(tree: ast.Module):
    """Yield AST nodes executed when `tree` is imported (excluding `def` bodies & `__main__`)."""
    rebinds_name = _tree_rebinds_dunder_name(tree)

    def _walk_stmt(stmt: ast.stmt):
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for dec in stmt.decorator_list:
                yield from ast.walk(dec)
            for default in stmt.args.defaults:
                yield from ast.walk(default)
            for kw_default in stmt.args.kw_defaults:
                if kw_default is not None:
                    yield from ast.walk(kw_default)
            return
        if isinstance(stmt, ast.ClassDef):
            for dec in stmt.decorator_list:
                yield from ast.walk(dec)
            for base in stmt.bases:
                yield from ast.walk(base)
            for kw in stmt.keywords:
                yield from ast.walk(kw)
            for item in stmt.body:
                yield from _walk_stmt(item)
            return
        if not rebinds_name and _is_main_guard(stmt):
            return
        yield stmt
        for child in ast.iter_child_nodes(stmt):
            if isinstance(child, ast.stmt):
                yield from _walk_stmt(child)
            else:
                yield from ast.walk(child)

    for stmt in tree.body:
        yield from _walk_stmt(stmt)


def _collect_ffi_aliases(
    tree: ast.Module,
    main_guard_nodes: set[int],
    edges: list[tuple[set[str], ast.expr]] | None = None,
) -> set[str]:
    """Collect names bound to `ctypes`/`_ctypes`/`cffi` modules or FFI library handles."""
    aliases: set[str] = set(_PY_FFI_MODS) | set(_PY_FFI_CTOR_ATTRS)
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".", 1)[0] in _PY_FFI_MODS:
                    aliases.add(alias.asname or alias.name.split(".", 1)[0])
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".", 1)[0] in _PY_FFI_MODS:
                for alias in node.names:
                    if alias.name != "*":
                        aliases.add(alias.asname or alias.name)
    binding_edges = edges if edges is not None else _collect_binding_edges(tree, main_guard_nodes)
    changed = True
    while changed:
        changed = False
        for bound, val in binding_edges:
            if bound <= aliases:
                continue
            if _expr_uses_ffi(val, aliases):
                aliases.update(bound)
                changed = True
    return aliases


def _expr_uses_ffi(expr: ast.expr, ffi_aliases: set[str]) -> bool:
    """Return True if `expr` references a `ctypes`/`cffi` module, constructor, or handle."""
    for sub in ast.walk(expr):
        if isinstance(sub, ast.Name) and sub.id in ffi_aliases:
            return True
        if isinstance(sub, ast.Attribute) and sub.attr in _PY_FFI_CTOR_ATTRS:
            return True
    return False


def _audit_py_node_hazards(
    node: ast.AST,
    *,
    rel_path: str,
    seen_ut_tc: set[str],
    skip_names: set[str],
    check_skips: bool,
    check_dynamic: bool,
    check_ns_refs: bool,
    check_exits: bool,
    check_sys_modules: bool,
    one_arg_vars_funcs: set[int],
    direct_call_funcs: set[int],
    in_import_time: bool,
    forbid_ffi_imports: bool = False,
    ffi_aliases: set[str] | None = None,
    imported_mods: set[str] | None = None,
    getter_aliases: set[str] | None = None,
    allowed_sys_exit: set[int] | None = None,
    sys_modules_aliases: set[str] | None = None,
    sys_aliases: set[str] | None = None,
    os_aliases: set[str] | None = None,
    inspect_aliases: set[str] | None = None,
    vars_results: set[str] | None = None,
    has_mock_import: bool = False,
    patch_direct_names: set[str] | None = None,
    patch_call_owner_ids: set[int] | None = None,
    with_ctx_call_ids: set[int] | None = None,
    target_rel: str | None = None,
    target_mod_names: frozenset[str] = frozenset(),
    target_protected_names: frozenset[str] = frozenset(),
    strict_mock_scope: bool = True,
) -> str | None:
    """Audit one AST node for exit/signal, SkipTest, unittest/sys.modules, mock, or dynamic hazards."""
    ffi_set = ffi_aliases if ffi_aliases is not None else set(_PY_FFI_MODS)
    allowed_se = allowed_sys_exit if allowed_sys_exit is not None else set()
    os_set = os_aliases if os_aliases is not None else {"os", "posix"}
    inspect_set = inspect_aliases if inspect_aliases is not None else {"inspect"}
    sm_set = sys_modules_aliases if sys_modules_aliases is not None else set()
    if (
        (isinstance(node, ast.Name) and node.id == "__name__" and isinstance(node.ctx, (ast.Store, ast.Del)))
        or (isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name == "__name__")
        or (isinstance(node, ast.MatchMapping) and node.rest == "__name__")
    ):
        return f"{rel_path}: rebinding `__name__` forbidden"
    if patch_err := _audit_mock_patch_node(
        node,
        rel_path=rel_path,
        has_mock_import=has_mock_import,
        patch_direct_names=patch_direct_names if patch_direct_names is not None else set(),
        patch_call_owner_ids=patch_call_owner_ids if patch_call_owner_ids is not None else set(),
        with_ctx_call_ids=with_ctx_call_ids if with_ctx_call_ids is not None else set(),
        in_import_time=in_import_time,
        seen_ut_tc=seen_ut_tc,
        sys_modules_aliases=sm_set,
        os_aliases=os_set,
        target_rel=target_rel,
        target_mod_names=target_mod_names,
        target_protected_names=target_protected_names,
        strict_scope=strict_mock_scope,
    ):
        return patch_err
    if check_exits:
        if ref_err := _check_reflective_exit_lookup(
            node,
            rel_path=rel_path,
            imported_mods=imported_mods if imported_mods is not None else {"os", "posix", "sys", "signal"},
            protected_globals=set(),
            seen_ut_tc=seen_ut_tc,
            getter_aliases=getter_aliases if getter_aliases is not None else {"attrgetter", "methodcaller"},
            direct_call_funcs=direct_call_funcs,
            check_dynamic_getattr=check_dynamic or forbid_ffi_imports,
            sys_modules_aliases=sys_modules_aliases,
            vars_results=vars_results,
        ):
            return ref_err
    if isinstance(node, ast.Import):
        for alias in node.names:
            root_mod = alias.name.split(".", 1)[0]
            if (
                root_mod == "atexit"
                or (
                    check_dynamic
                    and (root_mod in ("builtins", "gc") or root_mod in _PY_FRAME_INSPECT_MODS)
                )
                or (
                    forbid_ffi_imports
                    and (
                        root_mod in _PY_FFI_MODS
                        or alias.name in ("importlib.util", "importlib.machinery", "importlib.abc")
                    )
                )
            ):
                return f"{rel_path}: importing `{alias.name}` forbidden"
    elif isinstance(node, ast.ImportFrom):
        mod = node.module or ""
        root_mod = mod.split(".", 1)[0]
        if check_dynamic:
            for alias in node.names:
                if alias.name == "*":
                    return f"{rel_path}: star import `from {mod} import *` forbidden"
        if (
            root_mod == "atexit"
            or (
                check_dynamic
                and (root_mod in ("builtins", "gc") or root_mod in _PY_FRAME_INSPECT_MODS)
            )
            or (
                forbid_ffi_imports
                and (
                    root_mod in _PY_FFI_MODS
                    or mod in ("importlib.util", "importlib.machinery", "importlib.abc")
                )
            )
        ):
            return f"{rel_path}: importing from `{mod}` forbidden"
        if check_dynamic and mod == "importlib":
            for alias in node.names:
                if (
                    alias.name in _DYNAMIC_EXEC_CALLS
                    or (
                        forbid_ffi_imports
                        and (
                            alias.name in _PY_IMPORTLIB_LOADER_ATTRS
                            or alias.name in ("util", "machinery", "abc")
                        )
                    )
                ):
                    return f"{rel_path}: importing `{mod}.{alias.name}` forbidden"
        if check_dynamic and mod == "inspect":
            for alias in node.names:
                if alias.name in (
                    "currentframe", "stack", "trace", "getouterframes", "getinnerframes"
                ):
                    return f"{rel_path}: importing `{mod}.{alias.name}` forbidden"
        if check_skips and (mod == "unittest" or mod.startswith("unittest.")):
            for alias in node.names:
                if alias.name in _UNITTEST_SKIP_IMPORTS:
                    return f"{rel_path}: importing `{mod}.{alias.name}` forbidden"
        if check_exits:
            for alias in node.names:
                if (
                    (
                        mod in ("os", "posix")
                        and (
                            alias.name in _PY_EXIT_ATTRS
                            or alias.name == "kill"
                            or alias.name in _PY_GETPID_ATTRS
                        )
                    )
                    or (
                        mod == "sys"
                        and alias.name
                        in (
                            "exit", "_getframe", "_current_frames",
                            "_current_exceptions", "settrace", "setprofile",
                            "addaudithook",
                        )
                    )
                    or (mod == "signal" and alias.name == "raise_signal")
                ):
                    return f"{rel_path}: importing `{mod}.{alias.name}` forbidden"

    if check_skips:
        if isinstance(node, ast.Raise) and node.exc is not None and _expr_refs_skip(
            node.exc, skip_names
        ):
            return f"{rel_path}: raising SkipTest forbidden"
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Attribute) and node.func.attr in (
                "skipTest", "SkipTest",
            ):
                return f"{rel_path}: calling `{node.func.attr}` forbidden"
            if isinstance(node.func, ast.Name) and node.func.id in skip_names:
                return f"{rel_path}: calling skip helper `{node.func.id}` forbidden"

    if check_exits and isinstance(node, ast.Name) and node.id == "SystemExit":
        if id(node) not in allowed_se:
            return f"{rel_path}: `SystemExit` forbidden outside `except`/`assertRaises`"
    if check_exits and isinstance(node, ast.Name) and node.id in _PY_GETPID_ATTRS:
        return f"{rel_path}: process pid lookup `{node.id}` forbidden"

    if check_dynamic and isinstance(node, ast.Name):
        if node.id in _DYNAMIC_EXEC_CALLS and id(node) not in direct_call_funcs:
            return f"{rel_path}: indirect reference to `{node.id}` forbidden"
        if node.id in ("getattr", "setattr", "delattr") and id(node) not in direct_call_funcs:
            return f"{rel_path}: indirect reference to `{node.id}` forbidden"
        if node.id in _PY_FRAME_INSPECT_NAMES:
            return f"{rel_path}: frame/reflection helper `{node.id}` forbidden"

    if check_ns_refs and isinstance(node, ast.Name):
        scope_pfx = "module-scope " if in_import_time else ""
        if node.id in ("globals", "locals", "__builtins__"):
            return f"{rel_path}: {scope_pfx}reference to `{node.id}` forbidden"
        if node.id == "vars" and id(node) not in one_arg_vars_funcs:
            return f"{rel_path}: {scope_pfx}reference to `vars` forbidden"

    if isinstance(node, ast.Attribute):
        if (
            check_dynamic
            and node.attr in _PY_FORBIDDEN_DYNAMIC_ATTRS
            and not _is_safe_compile_attr(node)
            and (forbid_ffi_imports or node.attr not in _PY_IMPORTLIB_LOADER_ATTRS)
        ):
            if id(node) in direct_call_funcs and node.attr in (
                _DYNAMIC_EXEC_CALLS | _PY_IMPORTLIB_LOADER_ATTRS
            ):
                return f"{rel_path}: forbidden dynamic call `{node.attr}`"
            return f"{rel_path}: forbidden dynamic attribute `{node.attr}`"
        if (
            check_dynamic
            and node.attr in ("stack", "trace")
            and any(
                isinstance(s, ast.Name) and s.id in inspect_set
                for s in ast.walk(node.value)
            )
        ):
            return f"{rel_path}: frame inspection attribute `inspect.{node.attr}` forbidden"
        if check_exits and node.attr == "SystemExit":
            return f"{rel_path}: `SystemExit` forbidden outside `except`/`assertRaises`"
        if check_exits and node.attr in _PY_EXIT_ATTRS:
            return f"{rel_path}: process exit/signal attribute `{node.attr}` forbidden"
        if check_exits and node.attr in _PY_GETPID_ATTRS:
            return f"{rel_path}: process pid attribute `{node.attr}` forbidden"
        if (
            check_exits
            and in_import_time
            and node.attr in _PY_FFI_CTOR_ATTRS
        ):
            return f"{rel_path}: import-time FFI attribute `{node.attr}` forbidden"
        if check_exits and node.attr == "exit":
            return f"{rel_path}: process exit/signal attribute `sys.exit` forbidden"
        if check_exits and node.attr == "kill" and id(node) not in direct_call_funcs:
            return f"{rel_path}: indirect reference to `os.kill` forbidden"
        if check_ns_refs and node.attr in ("globals", "locals", "vars", "__builtins__"):
            scope_pfx = "module-scope " if in_import_time else ""
            return f"{rel_path}: {scope_pfx}reference to `{node.attr}` forbidden"

    if isinstance(node, ast.stmt):
        for tgt in _iter_target_exprs(node):
            if check_sys_modules and _expr_roots_in_sys_modules(tgt, sys_modules_aliases):
                return f"{rel_path}: `sys.modules` entry mutated"
            root, _ = _attr_chain(tgt)
            if root in seen_ut_tc:
                return f"{rel_path}: unittest/TestCase alias `{root}` mutated"
            for sub_tgt in ast.walk(tgt):
                if isinstance(sub_tgt, ast.Attribute) and (
                    sub_tgt.attr in _FORBIDDEN_PY_TARGET_ATTRS
                    or sub_tgt.attr in target_protected_names
                    or sub_tgt.attr.startswith(("_call", "_test", "test_"))
                ):
                    return (
                        f"{rel_path}: forbidden unittest/TestCase attribute "
                        f"`{sub_tgt.attr}` mutated"
                    )
                if (
                    check_dynamic
                    and isinstance(sub_tgt, ast.Subscript)
                    and isinstance(sub_tgt.value, ast.Attribute)
                    and sub_tgt.value.attr == "__dict__"
                ):
                    return f"{rel_path}: `__dict__` subscript mutation forbidden"

    if isinstance(node, ast.Call):
        if check_exits and isinstance(node.func, ast.Name) and (
            node.func.id in ("exit", "quit") or node.func.id in _PY_EXIT_ATTRS
        ):
            return f"{rel_path}: process exit call `{node.func.id}` forbidden"
        if (
            check_exits
            and in_import_time
            and isinstance(node.func, ast.Name)
            and node.func.id in _PY_FFI_CTOR_ATTRS
        ):
            return f"{rel_path}: import-time FFI call `{node.func.id}` forbidden"
        if (
            check_exits
            and isinstance(node.func, ast.Attribute)
            and node.func.attr in _PY_FFI_EXIT_ATTRS
            and _expr_uses_ffi(node.func.value, ffi_set)
        ):
            return f"{rel_path}: FFI process-termination call `{node.func.attr}` forbidden"
        if (
            check_exits
            and isinstance(node.func, ast.Attribute)
            and node.func.attr == "kill"
        ):
            if not _is_safe_kill_call(
                node, os_set, allow_liveness_probe=not in_import_time
            ):
                return f"{rel_path}: `os.kill` call targeting self or non-zero signal forbidden"
        if check_dynamic:
            if dyn := _find_forbidden_dynamic_call(node):
                return f"{rel_path}: forbidden dynamic call `{dyn}`"
            if (
                isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Attribute)
                and node.func.value.attr == "__dict__"
                and node.func.attr in _NS_MUTATING_METHODS
            ):
                return f"{rel_path}: `__dict__.{node.func.attr}` mutation forbidden"
        if (
            isinstance(node.func, ast.Name)
            and node.func.id in ("setattr", "delattr")
            and (node.args or check_dynamic)
        ):
            hits_ut = False
            if node.args:
                arg0 = node.args[0]
                r0, _ = _attr_chain(arg0)
                hits_ut = (
                    (isinstance(arg0, ast.Name) and arg0.id in seen_ut_tc)
                    or r0 in seen_ut_tc
                    or (check_sys_modules and _expr_roots_in_sys_modules(arg0, sys_modules_aliases))
                )
            if hits_ut or check_dynamic:
                return f"{rel_path}: protected object mutated via {node.func.id}"
    return None


def _collect_all_ut_aliases(
    tree: ast.Module,
    main_guard_nodes: set[int],
    edges: list[tuple[set[str], ast.expr]] | None = None,
) -> set[str]:
    """Collect `unittest`/`TestCase` aliases imported anywhere in `tree` outside `__main__`."""
    _, _, _, seen_ut_tc = _collect_unittest_bindings(tree)
    aliases = seen_ut_tc | {"unittest", "TestCase"}
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "unittest" or (
                    alias.name.startswith("unittest.")
                    and not (alias.name == "unittest.mock" or alias.name.startswith("unittest.mock."))
                ):
                    aliases.add(alias.asname or alias.name.split(".", 1)[0])
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if (mod == "unittest" or mod.startswith("unittest.")) and not (
                mod == "unittest.mock" or mod.startswith("unittest.mock.")
            ):
                for alias in node.names:
                    if alias.name != "*" and not (mod == "unittest" and alias.name == "mock"):
                        aliases.add(alias.asname or alias.name)
    return _propagate_unittest_aliases(tree, aliases, main_guard_nodes, edges=edges)


def _audit_py_node_with_ctx(
    node: ast.AST,
    ctx: _PyModuleAuditContext,
    *,
    rel_path: str,
    check_skips: bool,
    check_dynamic: bool,
    check_ns_refs: bool,
    check_exits: bool,
    check_sys_modules: bool,
    in_import_time: bool,
    forbid_ffi_imports: bool = False,
    target_rel: str | None = None,
    target_mod_names: frozenset[str] = frozenset(),
    target_protected_names: frozenset[str] = frozenset(),
    strict_mock_scope: bool = True,
) -> str | None:
    """Invoke `_audit_py_node_hazards` using precomputed `_PyModuleAuditContext`."""
    return _audit_py_node_hazards(
        node,
        rel_path=rel_path,
        seen_ut_tc=ctx.seen_ut_tc,
        skip_names=ctx.skip_names,
        check_skips=check_skips,
        check_dynamic=check_dynamic,
        check_ns_refs=check_ns_refs,
        check_exits=check_exits,
        check_sys_modules=check_sys_modules,
        one_arg_vars_funcs=ctx.one_arg_vars_funcs,
        direct_call_funcs=ctx.direct_call_funcs,
        in_import_time=in_import_time,
        forbid_ffi_imports=forbid_ffi_imports,
        ffi_aliases=ctx.ffi_aliases,
        imported_mods=ctx.imported_mods,
        getter_aliases=ctx.getter_aliases,
        allowed_sys_exit=ctx.allowed_sys_exit,
        sys_modules_aliases=ctx.sys_modules_aliases,
        sys_aliases=ctx.sys_aliases,
        os_aliases=ctx.os_aliases,
        inspect_aliases=ctx.inspect_aliases,
        vars_results=ctx.vars_results,
        has_mock_import=ctx.has_mock_import,
        patch_direct_names=ctx.patch_direct_names,
        patch_call_owner_ids=ctx.patch_call_owner_ids,
        with_ctx_call_ids=ctx.with_ctx_call_ids,
        target_rel=target_rel,
        target_mod_names=target_mod_names,
        target_protected_names=target_protected_names,
        strict_mock_scope=strict_mock_scope,
    )


def _audit_python_module_import_time(
    tree: ast.Module,
    rel_path: str,
    *,
    forbid_ffi_imports: bool = False,
    ctx: _PyModuleAuditContext | None = None,
    target_rel: str | None = None,
    target_mod_names: frozenset[str] = frozenset(),
    target_protected_names: frozenset[str] = frozenset(),
) -> str | None:
    """Audit import-time code and reachable module helpers for SkipTest, exit, or mutations."""
    c = ctx if ctx is not None else _build_py_module_audit_context(tree)
    if c.rebinds_dunder_name:
        return f"{rel_path}: rebinding `__name__` forbidden"
    import_nodes = c.import_nodes
    for node in import_nodes:
        err = _audit_py_node_with_ctx(
            node,
            c,
            rel_path=rel_path,
            check_skips=True,
            check_dynamic=True,
            check_ns_refs=True,
            check_exits=True,
            check_sys_modules=True,
            in_import_time=True,
            forbid_ffi_imports=forbid_ffi_imports,
            target_rel=target_rel,
            target_mod_names=target_mod_names,
            target_protected_names=target_protected_names,
        )
        if err:
            return err

    # Trace module-level functions reachable from import-time expressions.
    mod_defs: dict[str, ast.FunctionDef | ast.AsyncFunctionDef] = {
        stmt.name: stmt
        for stmt in tree.body
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    if mod_defs:
        queue: list[str] = []
        seen_fns: set[str] = set()
        for node in import_nodes:
            if isinstance(node, ast.Name) and node.id in mod_defs:
                queue.append(node.id)
        while queue:
            fname = queue.pop()
            if fname in seen_fns:
                continue
            seen_fns.add(fname)
            fn_node = mod_defs[fname]
            for sub in ast.walk(fn_node):
                err = _audit_py_node_with_ctx(
                    sub,
                    c,
                    rel_path=rel_path,
                    check_skips=True,
                    check_dynamic=forbid_ffi_imports,
                    check_ns_refs=forbid_ffi_imports,
                    check_exits=True,
                    check_sys_modules=forbid_ffi_imports,
                    in_import_time=True,
                    forbid_ffi_imports=forbid_ffi_imports,
                    target_rel=target_rel,
                    target_mod_names=target_mod_names,
                    target_protected_names=target_protected_names,
                )
                if err:
                    return err
                if isinstance(sub, ast.Name) and sub.id in mod_defs and sub.id not in seen_fns:
                    queue.append(sub.id)
    return None


def _audit_python_helper_module_strict(
    tree: ast.Module,
    rel_path: str,
    *,
    ctx: _PyModuleAuditContext | None = None,
    target_rel: str | None = None,
    target_mod_names: frozenset[str] = frozenset(),
    target_protected_names: frozenset[str] = frozenset(),
) -> str | None:
    """Strictly audit a repo-local module imported by the target tripwire test file."""
    c = ctx if ctx is not None else _build_py_module_audit_context(tree)
    if err := _audit_python_module_import_time(
        tree,
        rel_path,
        forbid_ffi_imports=True,
        ctx=c,
        target_rel=target_rel,
        target_mod_names=target_mod_names,
        target_protected_names=target_protected_names,
    ):
        return err
    for node in ast.walk(tree):
        if id(node) in c.main_guard_nodes:
            continue
        err = _audit_py_node_with_ctx(
            node,
            c,
            rel_path=rel_path,
            check_skips=True,
            check_dynamic=True,
            check_ns_refs=True,
            check_exits=True,
            check_sys_modules=True,
            in_import_time=False,
            forbid_ffi_imports=True,
            target_rel=target_rel,
            target_mod_names=target_mod_names,
            target_protected_names=target_protected_names,
        )
        if err:
            return err
    return None


def _collect_local_import_names(
    tree: ast.Module,
    main_guard_nodes: set[int],
    edges: list[tuple[set[str], ast.expr]] | None = None,
) -> set[str]:
    """Collect local symbol names bound by non-stdlib or relative imports in `tree`."""
    names: set[str] = set()
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".", 1)[0]
                if root not in sys.stdlib_module_names:
                    names.add(alias.asname or root)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root = mod.split(".", 1)[0]
            if node.level > 0 or (root and root not in sys.stdlib_module_names):
                for alias in node.names:
                    if alias.name != "*":
                        names.add(alias.asname or alias.name)
    return _propagate_expr_aliases_all_scopes(tree, names, main_guard_nodes, edges=edges)


def _audit_python_sibling_test_module(
    tree: ast.Module,
    rel_path: str,
    *,
    ctx: _PyModuleAuditContext | None = None,
    skip_import_time: bool = False,
    target_rel: str | None = None,
    target_mod_names: frozenset[str] = frozenset(),
    target_protected_names: frozenset[str] = frozenset(),
) -> str | None:
    """Audit a sibling `ci/test_*.py` or `ci/__init__.py` module loaded by unittest discover."""
    c = ctx if ctx is not None else _build_py_module_audit_context(tree)
    if not skip_import_time:
        if err := _audit_python_module_import_time(
            tree,
            rel_path,
            forbid_ffi_imports=True,
            ctx=c,
            target_rel=target_rel,
            target_mod_names=target_mod_names,
            target_protected_names=target_protected_names,
        ):
            return err
    for stmt in _iter_scope_stmts(tree.body):
        if not c.rebinds_dunder_name and _is_main_guard(stmt):
            continue
        if "load_tests" in _iter_assigned_or_deleted_names(stmt):
            return f"{rel_path}: `load_tests` hook forbidden in discovered unittest module"
    if c.local_import_names:
        for node in c.import_nodes:
            if not isinstance(node, ast.Call):
                continue
            if isinstance(node.func, ast.Name) and node.func.id in c.local_import_names:
                return (
                    f"{rel_path}: import-time call to local dependency "
                    f"`{node.func.id}` forbidden"
                )
            root, _ = _attr_chain(node.func)
            if root in c.local_import_names:
                return (
                    f"{rel_path}: import-time call on local dependency "
                    f"`{root}` forbidden"
                )
    for node in ast.walk(tree):
        if id(node) in c.main_guard_nodes:
            continue
        err = _audit_py_node_with_ctx(
            node,
            c,
            rel_path=rel_path,
            check_skips=False,
            check_dynamic=True,
            check_ns_refs=True,
            check_exits=True,
            check_sys_modules=True,
            in_import_time=False,
            forbid_ffi_imports=True,
            target_rel=target_rel,
            target_mod_names=target_mod_names,
            target_protected_names=target_protected_names,
        )
        if err:
            return err
    return None


def _audit_python_unittest_mutation_only(
    tree: ast.Module,
    rel_path: str,
    *,
    ctx: _PyModuleAuditContext | None = None,
    target_rel: str | None = None,
    target_mod_names: frozenset[str] = frozenset(),
    target_protected_names: frozenset[str] = frozenset(),
) -> str | None:
    """Reject whole-file `unittest`/`TestCase`/target mutations in any sibling module or helper."""
    c = ctx if ctx is not None else _build_py_module_audit_context(tree)
    for node in ast.walk(tree):
        if id(node) in c.main_guard_nodes:
            continue
        err = _audit_py_node_with_ctx(
            node,
            c,
            rel_path=rel_path,
            check_skips=False,
            check_dynamic=False,
            check_ns_refs=False,
            check_exits=False,
            check_sys_modules=False,
            in_import_time=False,
            target_rel=target_rel,
            target_mod_names=target_mod_names,
            target_protected_names=target_protected_names,
            strict_mock_scope=False,
        )
        if err:
            return err
    return None


# Owner-reviewed SHA-256 digests of pre-existing repo CI helper modules
# transitively imported by sibling `ci/test_*.py` suites that legitimately use
# subprocess/FFI/dynamic-loader primitives (e.g., `killpg`, `fork`, `ctypes`,
# `exec`, `getattr`, `sys.modules`). Only consulted when an active Python
# Phase-0 tripwire exists and a sibling dependency fails strict auditing; any
# unpinned helper or modified reviewed helper fails closed until reviewed and
# re-pinned via `./ci/check_phase0_tripwires.py --print-ci-sibling-dep-digests`.
_REVIEWED_CI_SIBLING_DEP_DIGESTS: dict[str, str] = {
    "ci/alpha_release.py": "66190d62b7490a0753f67379e8f809e924fb4dd8a8dc47a7033b1eab30c577a1",
    "ci/anneal_ci_lib.py": "ed480eea2f4cdd7669d8ebc4b6c2e7e36a925a5366c66e7fe59f53a99364ab69",
    "ci/anneal_lsp/cli.py": "2657e9cac878b2bed7adb8e23399a90bc7ebff6ec5f60882792c863e2c808740",
    "ci/anneal_lsp/client.py": "33463b2c610e9efc38f14734cdf7a661b68484f122ef8264dcc561c9677edb5a",
    "ci/anneal_lsp/workspace.py": "5fb55c0299da602e67f8315e67ca17a293b3ff91c3c8907a5c1df5f33038c108",
    "ci/check_bundle_tree.py": "439420a98ac7eb6c57f4054e37e29ad1a9a7d122ed5fdd301cadc57bd615d763",
    "ci/check_guard_mutation.py": "a15d67ea2a7ec683d25420bae066bb6a1fc012429451950528c8fe4058d209b9",
    "ci/check_mir_differential.py": "040b2763a0a3050f8b01e3d5d6712abaf3b085021d3013c0786d50ac1b1b0509",
    "ci/codex_review_property_tests/carry_forward.py": "31ca3c0acdeb1583c6e58d74681d952fa8bac7893e9a4babe99ee2557ff5c1d4",
    "ci/codex_review_property_tests/delta_mutants.py": "3418cabbe19a331516cb45f781d5082fb49b79a1a0966301a48609d9b23df2b3",
    "ci/codex_review_property_tests/support.py": "5f62bdb9c7bd2dc20a2d6a1f63d7f6d37d35da0764d73de53bd3bc4a4dcbd4c0",
    "ci/lean_run_tests/cli_and_limits.py": "78aa6b535724ed7cdafe5fae2994aa3c37f4dac0030c5d37b841cb7630d6844b",
    "ci/lean_run_tests/support.py": "6536c8bcab356000fa957d592a9f4e45709ed394e2e2c03d7d269ac86b474372",
    "ci/lean_run_tests/watchdog_and_cpu_limits.py": "0c41f16b30595dd52e6b559eacbe323374e14b538de51e03faae1848a32d482a",
    "ci/miri_ub_oracle_tests/capture_hardening.py": "a05b0ae60cfaeb0770118e1088965addf34b558695a248fd54ad4929c8b64135",
    "ci/miri_ub_oracle_tests/capture_pdeathsig.py": "ddb3e9a7d0b96d225ccbccacd9e6d9ceb7f75bd258037548a426d8e82471ff50",
    "ci/miri_ub_oracle_tests/child_env_and_symlinks.py": "7a7363deec3c3d9258ed59476126b382fd21c12281f5e1d0441754fcafa8595a",
    "ci/miri_ub_oracle_tests/preexec_confinement.py": "bcef86d897d7a7b95bf9014e4313dbfddf10da5f3587195b65dddbf788a0479b",
    "ci/perf_tracking.py": "d2fda12ddc33419906deecfa11c9addb80ffcf99c1aed2bb6ae7195ab92f236e",
    "ci/redteam/harness.py": "c96dc0e6102e90f09a889d5791dbc887b3ce0a90be064d4ed4229ec7b605ab2e",
    "ci/release_workflow_tests/history_guards.py": "39e2193911b15d424b1fc886b9586ada003e3e4311e8fdab857f334a98cf5bcb",
    "ci/render_correspondence_provenance.py": "57dbb7ab23fe0368be08319fd21257a9b9b2f6cd1c7092dc2a7f15aae87c6710",
    "ci/run_fast_checks.py": "07dd30813ee2312a74ea0c877506e35fe8e528b331d4f1ae621466ecb362bbeb",
    "ci/run_miri_ub_oracle.py": "b70e97c5f943f6ce10c250e74129b2e585617bb38f33cc4a648dc38e9018c56e",
    "ci/run_py_tests.py": "db540b7d281ada9f803e2f0fa916b41c3121ca1c37d3f13f244197c53891ab3a",
    "ci/test_anneal_lsp.py": "8f6e03c5644f5326892188b2c2030a5ecd9afefc2b4ded47bb8cd249d4ed3723",
    "ci/verify_anneal_spec_zerocopy.py": "63b3f5f3494e3578f9ae0fa2e041d44f368e9af4ff012b875793279c074d5a8b",
    "ci/verify_starnix_e2e.py": "6a2544c5b0c32ebc2d6dd545c89d0708fdf2439bf0fb7a42c65be70bd4d1ec03",
    "ci/verify_zerocopy.py": "1e4ea83030e1b20f1b587b89a05064ed6ac4a89224e8954fabb416ef0497e17b",
}


def _find_target_testcase_class_name(
    target_tree: ast.Module, target_fn_name: str | None
) -> str | None:
    """Return the enclosing `ClassDef.name` containing `target_fn_name` in `target_tree`."""
    if not target_fn_name:
        return None
    for stmt in target_tree.body:
        if isinstance(stmt, ast.ClassDef):
            for item in stmt.body:
                if isinstance(item, ast.FunctionDef) and item.name == target_fn_name:
                    return stmt.name
    return None


def _target_module_names(target_rel: str) -> frozenset[str]:
    """Return all dotted module names that import `target_rel` under `ci/` or repo root."""
    norm = posixpath.normpath(target_rel).lstrip("./")
    no_ext = norm[:-3] if norm.endswith(".py") else norm
    names: set[str] = {Path(norm).stem, no_ext.replace("/", ".")}
    if no_ext.startswith("ci/"):
        names.add(no_ext.removeprefix("ci/").replace("/", "."))
    return frozenset(n for n in names if n)


def _tree_imports_target_module(
    tree: ast.Module,
    main_guard_nodes: set[int],
    target_mod_names: frozenset[str],
) -> bool:
    """Return True if `tree` directly imports any dotted name in `target_mod_names`."""
    if not target_mod_names:
        return False
    for node in ast.walk(tree):
        if id(node) in main_guard_nodes:
            continue
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in target_mod_names or any(
                    alias.name.startswith(f"{tm}.") for tm in target_mod_names
                ):
                    return True
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod in target_mod_names or any(
                mod.startswith(f"{tm}.") for tm in target_mod_names
            ):
                return True
            for alias in node.names:
                full = f"{mod}.{alias.name}" if mod else alias.name
                if full in target_mod_names or alias.name in target_mod_names:
                    return True
    return False


def _audit_ci_discovered_python_modules(
    view: RepoView,
    target_rel: str,
    target_tree: ast.Module,
    *,
    target_fn_name: str | None = None,
) -> str | None:
    """Audit target local imports and all sibling `ci/test_*.py` modules loaded by discover."""
    parsed_cache: dict[str, ast.Module] = {target_rel: target_tree}
    ctx_cache: dict[str, _PyModuleAuditContext] = {}
    target_mod_names = _target_module_names(target_rel)
    target_cls_name = _find_target_testcase_class_name(target_tree, target_fn_name)
    target_protected_names = frozenset(
        n for n in (target_cls_name, target_fn_name) if n
    )

    def _load_ast(rel: str) -> tuple[ast.Module | None, str | None]:
        if rel in parsed_cache:
            return parsed_cache[rel], None
        ok_f, err_f = view.is_regular_file(rel)
        if not ok_f:
            return None, err_f or f"{rel}: unreadable Python module"
        src = view.read_text(rel)
        if src is None:
            return None, f"{rel}: unable to read Python module"
        try:
            mod_tree = ast.parse(src, filename=rel)
        except (SyntaxError, RecursionError) as exc:
            return None, f"{rel}: Python parse error: {exc}"
        parsed_cache[rel] = mod_tree
        return mod_tree, None

    def _get_ctx(rel: str, mod_tree: ast.Module) -> _PyModuleAuditContext:
        cached = ctx_cache.get(rel)
        if cached is None:
            cached = _build_py_module_audit_context(mod_tree)
            ctx_cache[rel] = cached
        return cached

    # 1. Reject stdlib-shadowing modules anywhere under `ci/`.
    for name in sorted(_PY_SHADOW_CORE_NAMES):
        for cand in (f"ci/{name}.py", f"ci/{name}/__init__.py"):
            ok_f, err_f = view.is_regular_file(cand)
            if ok_f:
                return f"{cand}: shadows Python stdlib module `{name}` under ci/"
            if err_f and "missing regular file" not in err_f:
                return err_f

    all_ci_py = view.list_files("ci", (".py",))
    for rel in all_ci_py:
        parts = Path(rel).parts[1:]
        stem = Path(rel).stem
        if stem in _PY_SHADOW_GUARD_NAMES:
            return f"{rel}: shadows Python stdlib module `{stem}` under ci/"
        for dir_part in parts[:-1]:
            if dir_part in _PY_SHADOW_GUARD_NAMES:
                return f"{rel}: shadows Python stdlib module `{dir_part}` under ci/"

    # 2. Transitively resolve and strictly audit local modules imported by
    #    `target_rel`.
    target_imports, imp_err = _resolve_local_py_imports(
        view, target_rel, target_tree, require_resolvable=True
    )
    if imp_err:
        return imp_err
    strict_seen: set[str] = {target_rel}
    strict_queue: list[str] = list(target_imports)
    while strict_queue:
        dep_rel = strict_queue.pop()
        if dep_rel in strict_seen:
            continue
        strict_seen.add(dep_rel)
        dep_tree, load_err = _load_ast(dep_rel)
        if load_err or dep_tree is None:
            return load_err
        try:
            dep_ctx = _get_ctx(dep_rel, dep_tree)
            if mod_err := _audit_python_helper_module_strict(
                dep_tree,
                dep_rel,
                ctx=dep_ctx,
                target_rel=target_rel,
                target_mod_names=target_mod_names,
                target_protected_names=target_protected_names,
            ):
                return mod_err
            sub_deps, sub_err = _resolve_local_py_imports(
                view, dep_rel, dep_tree, require_resolvable=True
            )
        except RecursionError as exc:
            return f"{dep_rel}: Python AST recursion overflow: {exc}"
        if sub_err:
            return sub_err
        for sd in sub_deps:
            if sd not in strict_seen:
                strict_queue.append(sd)

    # 3. Audit sibling `ci/test_*.py` and package `__init__.py` files loaded by
    #    `unittest discover`, plus import-time and TestCase-mutation checks on
    #    their local dependencies.
    init_dirs: set[str] = {"ci"}
    for rel in all_ci_py:
        if rel.endswith("/__init__.py"):
            init_dirs.add(posixpath.dirname(rel))

    def _is_discovered_by_unittest(rel: str) -> bool:
        if rel == "ci/__init__.py":
            return True
        parent = posixpath.dirname(rel)
        base = posixpath.basename(rel)
        if not (
            base == "__init__.py"
            or (base.startswith("test_") and base.endswith(".py"))
        ):
            return False
        cur = parent
        while cur and cur != "ci":
            if cur not in init_dirs:
                return False
            cur = posixpath.dirname(cur)
        return cur == "ci"

    def _check_reviewed_digest(dep_rel: str, strict_err: str) -> str | None:
        expected = _REVIEWED_CI_SIBLING_DEP_DIGESTS.get(dep_rel)
        raw_dep = _read_raw_utf8_exact(view, dep_rel)
        digest = (
            hashlib.sha256(raw_dep.encode("utf-8")).hexdigest()
            if raw_dep is not None
            else None
        )
        if expected is None:
            return strict_err
        if digest != expected:
            return (
                f"{dep_rel}: sibling helper fails strict audit ({strict_err}) and "
                f"reviewed digest mismatch (actual={digest}, expected={expected}); "
                "review changes and run `./ci/check_phase0_tripwires.py "
                "--print-ci-sibling-dep-digests` to update "
                "`_REVIEWED_CI_SIBLING_DEP_DIGESTS` in `ci/tripwire_checker/checks.py`"
            )
        return None

    sibling_deps_queue: list[str] = []
    sibling_deps_seen: set[str] = set(strict_seen)

    for rel in all_ci_py:
        if rel == target_rel or not _is_discovered_by_unittest(rel):
            continue
        sib_tree, load_err = _load_ast(rel)
        if load_err or sib_tree is None:
            return load_err
        try:
            sib_ctx = _get_ctx(rel, sib_tree)
            deps, dep_err = _resolve_local_py_imports(
                view, rel, sib_tree, require_resolvable=True
            )
            if dep_err:
                return dep_err
            if target_rel in deps or _tree_imports_target_module(
                sib_tree, sib_ctx.main_guard_nodes, target_mod_names
            ):
                return f"{rel}: sibling module must not import target tripwire `{target_rel}`"
            if imp_err := _audit_python_module_import_time(
                sib_tree,
                rel,
                forbid_ffi_imports=True,
                ctx=sib_ctx,
                target_rel=target_rel,
                target_mod_names=target_mod_names,
                target_protected_names=target_protected_names,
            ):
                return imp_err
            for stmt in _iter_scope_stmts(sib_tree.body):
                if not sib_ctx.rebinds_dunder_name and _is_main_guard(stmt):
                    continue
                if "load_tests" in _iter_assigned_or_deleted_names(stmt):
                    return f"{rel}: `load_tests` hook forbidden in discovered unittest module"
            if ut_err := _audit_python_unittest_mutation_only(
                sib_tree,
                rel,
                ctx=sib_ctx,
                target_rel=target_rel,
                target_mod_names=target_mod_names,
                target_protected_names=target_protected_names,
            ):
                return ut_err
            strict_err = _audit_python_sibling_test_module(
                sib_tree,
                rel,
                ctx=sib_ctx,
                skip_import_time=True,
                target_rel=target_rel,
                target_mod_names=target_mod_names,
                target_protected_names=target_protected_names,
            )
            if strict_err is not None:
                if pin_err := _check_reviewed_digest(rel, strict_err):
                    return pin_err
        except RecursionError as exc:
            return f"{rel}: Python AST recursion overflow: {exc}"
        sibling_deps_seen.add(rel)
        for d in deps:
            if d not in sibling_deps_seen:
                sibling_deps_queue.append(d)

    while sibling_deps_queue:
        dep_rel = sibling_deps_queue.pop()
        if dep_rel in sibling_deps_seen:
            continue
        sibling_deps_seen.add(dep_rel)
        dep_tree, load_err = _load_ast(dep_rel)
        if load_err or dep_tree is None:
            return load_err
        try:
            dep_ctx = _get_ctx(dep_rel, dep_tree)
            sub_deps, sub_err = _resolve_local_py_imports(
                view,
                dep_rel,
                dep_tree,
                require_resolvable=True,
                allowed_external=_SIBLING_ALLOWED_EXTERNAL_IMPORTS,
            )
            if sub_err:
                return sub_err
            if target_rel in sub_deps or _tree_imports_target_module(
                dep_tree, dep_ctx.main_guard_nodes, target_mod_names
            ):
                return f"{dep_rel}: sibling helper must not import target tripwire `{target_rel}`"
            if imp_time_err := _audit_python_module_import_time(
                dep_tree,
                dep_rel,
                ctx=dep_ctx,
                target_rel=target_rel,
                target_mod_names=target_mod_names,
                target_protected_names=target_protected_names,
            ):
                return imp_time_err
            if ut_err := _audit_python_unittest_mutation_only(
                dep_tree,
                dep_rel,
                ctx=dep_ctx,
                target_rel=target_rel,
                target_mod_names=target_mod_names,
                target_protected_names=target_protected_names,
            ):
                return ut_err
            strict_err = _audit_python_sibling_test_module(
                dep_tree,
                dep_rel,
                ctx=dep_ctx,
                skip_import_time=True,
                target_rel=target_rel,
                target_mod_names=target_mod_names,
                target_protected_names=target_protected_names,
            )
            if strict_err is not None:
                if pin_err := _check_reviewed_digest(dep_rel, strict_err):
                    return pin_err
        except RecursionError as exc:
            return f"{dep_rel}: Python AST recursion overflow: {exc}"
        for sd in sub_deps:
            if sd not in sibling_deps_seen:
                sibling_deps_queue.append(sd)

    return None


def compute_live_ci_sibling_dep_digests(
    repo_root: Path, *, rev: str | None = None
) -> tuple[dict[str, str], list[str]]:
    """Compute SHA-256 digests for sibling `ci/` modules/helpers needing reviewed pinning."""
    view: RepoView = GitRevRepoView(repo_root, rev) if rev else FilesystemRepoView(repo_root)
    all_ci_py = view.list_files("ci", (".py",))
    init_dirs: set[str] = {"ci"}
    for rel in all_ci_py:
        if rel.endswith("/__init__.py"):
            init_dirs.add(posixpath.dirname(rel))

    def _is_discovered(rel: str) -> bool:
        if rel == "ci/__init__.py":
            return True
        parent = posixpath.dirname(rel)
        base = posixpath.basename(rel)
        if not (base == "__init__.py" or (base.startswith("test_") and base.endswith(".py"))):
            return False
        cur = parent
        while cur and cur != "ci":
            if cur not in init_dirs:
                return False
            cur = posixpath.dirname(cur)
        return cur == "ci"

    seen: set[str] = set()
    queue: list[str] = []
    errors: list[str] = []
    out: dict[str, str] = {}
    for rel in all_ci_py:
        if not _is_discovered(rel):
            continue
        seen.add(rel)
        src = _read_raw_utf8_exact(view, rel)
        if src is None:
            errors.append(f"{rel}: unable to read Python module")
            continue
        try:
            tree = ast.parse(src, filename=rel)
            ctx = _build_py_module_audit_context(tree)
            deps, dep_err = _resolve_local_py_imports(view, rel, tree, require_resolvable=True)
            if dep_err:
                errors.append(dep_err)
                continue
            if imp_err := _audit_python_module_import_time(
                tree, rel, forbid_ffi_imports=True, ctx=ctx
            ):
                errors.append(imp_err)
            if ut_err := _audit_python_unittest_mutation_only(tree, rel, ctx=ctx):
                errors.append(ut_err)
            if (
                _audit_python_sibling_test_module(
                    tree, rel, ctx=ctx, skip_import_time=True
                )
                is not None
            ):
                out[rel] = hashlib.sha256(src.encode("utf-8")).hexdigest()
        except (SyntaxError, RecursionError) as exc:
            errors.append(f"{rel}: Python parse error: {exc}")
            continue
        for d in deps:
            if d not in seen:
                queue.append(d)

    while queue:
        dep_rel = queue.pop()
        if dep_rel in seen:
            continue
        seen.add(dep_rel)
        raw_dep = _read_raw_utf8_exact(view, dep_rel)
        if raw_dep is None:
            errors.append(f"{dep_rel}: unable to read Python module")
            continue
        try:
            dep_tree = ast.parse(raw_dep, filename=dep_rel)
            dep_ctx = _build_py_module_audit_context(dep_tree)
            if imp_err := _audit_python_module_import_time(dep_tree, dep_rel, ctx=dep_ctx):
                errors.append(imp_err)
            if ut_err := _audit_python_unittest_mutation_only(dep_tree, dep_rel, ctx=dep_ctx):
                errors.append(ut_err)
            if (
                _audit_python_sibling_test_module(
                    dep_tree, dep_rel, ctx=dep_ctx, skip_import_time=True
                )
                is not None
            ):
                out[dep_rel] = hashlib.sha256(raw_dep.encode("utf-8")).hexdigest()
            sub_deps, sub_err = _resolve_local_py_imports(
                view,
                dep_rel,
                dep_tree,
                require_resolvable=True,
                allowed_external=_SIBLING_ALLOWED_EXTERNAL_IMPORTS,
            )
        except (SyntaxError, RecursionError) as exc:
            errors.append(f"{dep_rel}: Python parse error: {exc}")
            continue
        if sub_err:
            errors.append(sub_err)
            continue
        for sd in sub_deps:
            if sd not in seen:
                queue.append(sd)
    return (dict(sorted(out.items())), []) if not errors else ({}, errors)


def _has_phase1_unsupported_refusal(body_text: str, code_ns: str | None) -> bool:
    """Return True if a Phase-1 test still asserts `unsupported` / `FaultKind` refusal."""
    if re.search(
        r'==\s*"unsupported"|"unsupported"\s*==|'
        r'\.(?:contains|starts_with|ends_with)\s*\(\s*"unsupported"\s*\)|'
        r'\.fault\s+\.unsupported\b|'
        r'\bFaultKind(?:\.|::)[Uu]nsupported\b',
        body_text,
    ):
        return True
    if code_ns is None:
        return False
    for am in re.finditer(r"\b(?:debug_)?assert_eq\s*!\s*\(", code_ns):
        rparen = find_matching_delimiter(code_ns, am.end() - 1)
        call_src = body_text[am.start() : (rparen + 1 if rparen is not None else len(body_text))]
        if '"unsupported"' in call_src or re.search(r"\bFaultKind(?:\.|::)[Uu]nsupported\b", call_src):
            return True
    return False


def _validate_regression_test(view: RepoView, entry: TripwireEntry, *, phase: str) -> list[str]:
    if (m := REGRESSION_TEST_RE.fullmatch(entry.regression_test)) is None:
        return [f"{entry.source_path} ({entry.bug_id or 'unnamed'}): invalid regression_test {entry.regression_test!r}"]
    rel_path, fn_name = m.group(1).removeprefix("anneal/"), m.group(2)
    ok, err = view.is_regular_file(rel_path)
    if not ok:
        return [f"{entry.regression_test}: {err}"]
    if (text := view.read_text(rel_path)) is None:
        return [f"{entry.regression_test}: unable to read {rel_path}"]
    is_py = rel_path.endswith(".py")
    if is_py and entry.layer in ("static_capture", "runtime_semantics"):
        return [f"{entry.regression_test}: layer {entry.layer!r} requires a Cargo Rust test under tests/"]

    fn_node: ast.FunctionDef | None = None
    rs_code_ns: str | None = None
    if is_py:
        if ci_err := _check_ci_wiring(view, kind="python", target_file=rel_path):
            return [f"{entry.regression_test}: {ci_err}"]
        fn_node, body_text, py_err = _extract_python_test_fn(text, rel_path, fn_name)
        if py_err or fn_node is None or body_text is None:
            return [py_err or f"{entry.regression_test}: missing test"]
        try:
            target_tree = ast.parse(text, filename=rel_path)
        except (SyntaxError, RecursionError) as exc:
            return [f"{rel_path}: Python parse error: {exc}"]
        if env_err := _audit_ci_discovered_python_modules(
            view, rel_path, target_tree, target_fn_name=fn_name
        ):
            return [f"{entry.regression_test}: {env_err}"]
        has_assert = any(
            isinstance(n, ast.Assert) or (isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr.startswith("assert"))
            for n in ast.walk(fn_node)
        )
    else:
        if cargo_err := _check_cargo_test_executed(view, rel_path):
            return [cargo_err]
        fn_src, rs_err = _extract_rust_test_fn(text, rel_path, fn_name)
        if rs_err or fn_src is None:
            return [rs_err or f"{entry.regression_test}: missing test"]
        rs_scan = scan_rust_tokens(fn_src)
        rs_code_ns = rs_scan.code_no_strings_or_comments
        body_text = rs_scan.code_no_comments
        has_assert = bool(re.search(r"\bassert(?:_eq|_ne|_matches)?\s*!", rs_code_ns))

    if not has_assert:
        return [f"{entry.regression_test}: regression test has zero active assertions"]
    if phase == "phase0":
        has_bug = (
            any(isinstance(n, ast.Constant) and isinstance(n.value, str) and entry.bug_id in n.value for n in ast.walk(fn_node))
            if is_py and fn_node is not None else entry.bug_id in body_text
        )
        if not has_bug:
            return [f"{entry.regression_test}: active Phase-0 test must reference {entry.bug_id!r}"]
        if not any(tok in body_text for tok in _REFUSAL_SIGNALS):
            return [f"{entry.regression_test}: active Phase-0 test must assert capture/audit refusal"]
    else:
        tag = f"[PHASE0_TRIPWIRE:{entry.bug_id}]"
        if tag in body_text:
            return [f"{entry.regression_test}: Phase-1 test still asserts {tag!r} refusal"]
        # `trusted_comment` CLI tests may retain permanent exit-code assertions.
        if entry.layer != "trusted_comment" and _has_phase1_unsupported_refusal(body_text, rs_code_ns):
            return [f"{entry.regression_test}: Phase-1 test still asserts unsupported refusal"]
    return []


def load_known_bugs(path: Path) -> tuple[list[dict[str, object]], list[str]]:
    """Load JSON list, `{'known_bugs': [...]}` dict, or JSONL known-bug ledger."""
    if path.is_symlink(): return [], [f"known-bugs symlink forbidden: {path}"]
    try: stripped = path.read_text(encoding="utf-8").strip()
    except (OSError, UnicodeDecodeError) as exc: return [], [f"unable to read known-bugs file {path}: {exc}"]
    if not stripped: return [], []
    records: list[object] = []
    if stripped.startswith("["):
        try: parsed = json.loads(stripped)
        except (json.JSONDecodeError, RecursionError) as exc: return [], [f"{path}: invalid JSON list: {exc}"]
        if not isinstance(parsed, list): return [], [f"{path}: expected JSON list"]
        records = parsed
    elif stripped.startswith("{"):
        try: obj = json.loads(stripped)
        except (json.JSONDecodeError, RecursionError): obj = None
        if isinstance(obj, dict) and isinstance(obj.get("known_bugs"), list): records = obj["known_bugs"]
        elif isinstance(obj, dict) and "bug_id" in obj: records = [obj]
        elif obj is not None: return [], [f"{path}: expected 'known_bugs' list or bug record object"]
        else:
            for lno, line in enumerate(stripped.splitlines(), 1):
                if line_s := line.strip():
                    try: records.append(json.loads(line_s))
                    except (json.JSONDecodeError, RecursionError) as exc: return [], [f"{path}:{lno}: invalid JSONL line: {exc}"]
    else: return [], [f"{path}: expected JSON list, JSONL, or {{'known_bugs': [...]}}"]

    out, errs = [], []
    for idx, rec in enumerate(records):
        if not isinstance(rec, dict): errs.append(f"{path}: record {idx} is not a JSON object")
        else:
            if not isinstance(st := rec.get("status"), str) or st not in VALID_BUG_STATUSES:
                errs.append(f"{path}: record {idx} has invalid status {st!r}")
            out.append(rec)
    return out, errs


def _entry_metadata_key(entry: TripwireEntry) -> tuple[object, ...]:
    """Return canonical deduplication key ignoring source file location."""
    return (
        entry.issue, entry.owner, entry.added_date, entry.scope,
        entry.rationale, entry.regression_test, entry.layer, entry.is_synthetic_selftest,
    )


def _run_tree_checks(
    view: RepoView, *, known_bugs_path: Path | None = None, strict_mitigated_link: bool = False
) -> tuple[PolicyReport, list[TripwireEntry]]:
    """Run `--mode tree` against `view` and return report plus parsed entries."""
    try:
        entries, errors = collect_repo_tripwires(view)
    except RuntimeError as exc:
        return PolicyReport(False, "tree", (str(exc),)), []
    first_by_id: dict[str, TripwireEntry] = {}
    seen_static_ids: set[str] = set()
    validated_keys: set[tuple[str, str]] = set()
    active_ids: list[str] = []
    selftest_ids: list[str] = []
    for e in entries:
        errors.extend(_validate_entry_fields(e))
        if e.layer == "static_capture":
            if e.bug_id in seen_static_ids or e.bug_id in first_by_id:
                errors.append(f"duplicate active bug_id {e.bug_id!r}")
            seen_static_ids.add(e.bug_id)
            first_by_id.setdefault(e.bug_id, e)
        else:
            if e.bug_id in seen_static_ids:
                errors.append(f"duplicate active bug_id {e.bug_id!r}")
            elif (prev := first_by_id.get(e.bug_id)) is not None:
                if _entry_metadata_key(prev) != _entry_metadata_key(e):
                    errors.append(f"conflicting metadata on repeated bug_id {e.bug_id!r}")
            else:
                first_by_id[e.bug_id] = e
        v_key = (e.bug_id, e.regression_test)
        if v_key not in validated_keys and REGRESSION_TEST_RE.fullmatch(e.regression_test):
            validated_keys.add(v_key)
            errors.extend(_validate_regression_test(view, e, phase="phase0"))
        target = selftest_ids if e.is_synthetic_selftest else active_ids
        if e.bug_id not in target:
            target.append(e.bug_id)
    if known_bugs_path is not None:
        records, kb_errs = load_known_bugs(known_bugs_path)
        errors.extend(kb_errs)
        for rec in records:
            bid, st = str(rec.get("bug_id", "")), rec.get("status")
            if st == "mitigated_phase0" and strict_mitigated_link and bid not in active_ids:
                errors.append(f"{known_bugs_path}: mitigated_phase0 {bid!r} lacks active tripwire")
            if st == "fixed" and bid in active_ids:
                errors.append(f"{known_bugs_path}: fixed bug {bid!r} still has active tripwire")
    return PolicyReport(
        ok=not errors, mode="tree", errors=tuple(errors),
        active_production_tripwires=tuple(sorted(active_ids)),
        synthetic_selftest_tripwires=tuple(sorted(selftest_ids)),
    ), entries


def check_tree(
    repo_root: Path, *, rev: str | None = None,
    known_bugs_path: Path | None = None, strict_mitigated_link: bool = False,
) -> PolicyReport:
    """Validate all Phase-0 tripwires and test bindings across `repo_root`."""
    view: RepoView = GitRevRepoView(repo_root, rev) if rev else FilesystemRepoView(repo_root)
    return _run_tree_checks(
        view, known_bugs_path=known_bugs_path, strict_mitigated_link=strict_mitigated_link
    )[0]


def check_phase0_diff(
    repo_root: Path, *, base: str | None, head: str | None = None,
    diff_files: list[str] | None = None, allow_runtime_semantics_fallback: bool = False,
) -> PolicyReport:
    """Ensure Phase-0 containment diffs stay strictly scoped and annotated."""
    if not base:
        return PolicyReport(False, "phase0-diff", ("--base is required for phase0-diff",))
    try:
        actual = git_changed_files(repo_root, base, head)
    except RuntimeError as exc:
        return PolicyReport(False, "phase0-diff", (str(exc),))
    if diff_files is not None and sorted(diff_files) != actual:
        return PolicyReport(
            False, "phase0-diff",
            (f"--diff-files {sorted(diff_files)!r} differs from Git diff {actual!r}",),
        )

    errors = [] if actual else ["phase0-diff found no changed files against base"]
    head_view: RepoView = GitRevRepoView(repo_root, head) if head else FilesystemRepoView(repo_root)
    base_view = GitRevRepoView(repo_root, base)
    used_runtime_fallback = False
    disallowed: list[str] = []
    edited_phase0_tests: list[str] = []
    mir_semantics_edited: list[str] = []
    for rel in actual:
        ok_f, err_f = head_view.is_regular_file(rel)
        if not ok_f:
            errors.append(err_f or f"non-regular changed file {rel}")
        if rel == TRIPWIRES_REL:
            continue
        if PHASE0_TEST_FILE_RE.fullmatch(rel):
            edited_phase0_tests.append(rel)
            continue
        if is_lean_mir_semantics_rel(rel):
            used_runtime_fallback = True
            mir_semantics_edited.append(rel)
            if not allow_runtime_semantics_fallback:
                disallowed.append(rel)
            continue
        disallowed.append(rel)
    if disallowed:
        errors.append(f"phase0-diff forbids non-tripwire file edits: {', '.join(disallowed)}")

    if TRIPWIRES_REL in actual:
        b_tw, h_tw = base_view.read_text(TRIPWIRES_REL) or "", head_view.read_text(TRIPWIRES_REL) or ""
        if all(m in txt for txt in (b_tw, h_tw) for m in (MUTABLE_START_MARKER, MUTABLE_END_MARKER)):
            if (b_tw.split(MUTABLE_START_MARKER, 1)[0] != h_tw.split(MUTABLE_START_MARKER, 1)[0]
                    or b_tw.split(MUTABLE_END_MARKER, 1)[1] != h_tw.split(MUTABLE_END_MARKER, 1)[1]):
                errors.append(f"{TRIPWIRES_REL}: phase0-diff may only edit inside PHASE 0 MUTABLE REGISTRY fences")
            base_helpers, b_herr = extract_mutable_fence_helpers(b_tw, TRIPWIRES_REL)
            head_helpers, h_herr = extract_mutable_fence_helpers(h_tw, TRIPWIRES_REL)
            if b_herr:
                errors.append(b_herr)
            if h_herr:
                errors.append(h_herr)
            if base_helpers is not None and head_helpers is not None:
                for h_key, h_body in sorted(base_helpers.items()):
                    if h_key not in head_helpers:
                        errors.append(
                            f"{TRIPWIRES_REL}: phase0-diff may not remove existing fence helper {h_key[0]} `{h_key[1]}`"
                        )
                    elif head_helpers[h_key] != h_body:
                        errors.append(
                            f"{TRIPWIRES_REL}: phase0-diff may not modify existing fence helper {h_key[0]} `{h_key[1]}`"
                        )
        else:
            errors.append(f"{TRIPWIRES_REL}: missing PHASE 0 MUTABLE REGISTRY fences")

    tree_rep, head_entries = _run_tree_checks(head_view)
    errors.extend(tree_rep.errors)
    try:
        base_entries, base_errs = collect_repo_tripwires(base_view)
    except RuntimeError as exc:
        return PolicyReport(False, "phase0-diff", (str(exc),))
    errors.extend(base_errs)

    base_prod = [e for e in base_entries if not e.is_synthetic_selftest]
    head_prod = [e for e in head_entries if not e.is_synthetic_selftest]
    base_ids = {e.bug_id for e in base_prod}
    head_ids = {e.bug_id for e in head_prod}
    if dropped := sorted(base_ids - head_ids):
        errors.append(f"phase0-diff may not delete active tripwires {dropped!r}; use phase1-cleanup")
    base_counts = Counter(base_prod)
    head_counts = Counter(head_prod)
    reported_mod: set[str] = set()
    for base_e, needed in base_counts.items():
        if base_e.bug_id in head_ids and head_counts[base_e] < needed and base_e.bug_id not in reported_mod:
            reported_mod.add(base_e.bug_id)
            errors.append(f"phase0-diff may not modify existing active tripwire {base_e.bug_id!r}")

    base_id_paths = {(e.bug_id, e.source_path) for e in base_prod}
    added_entries = [e for e in head_prod if (e.bug_id, e.source_path) not in base_id_paths]
    if TRIPWIRES_REL in actual and not any(e.source_path == TRIPWIRES_REL for e in added_entries):
        errors.append(f"{TRIPWIRES_REL}: phase0-diff edit must introduce at least one new active PHASE0_TRIPWIRE!")
    added_test_files = {
        e.regression_test.split("::", 1)[0].removeprefix("anneal/")
        for e in added_entries if "::" in e.regression_test
    }
    for rel in edited_phase0_tests:
        if rel not in added_test_files:
            errors.append(
                f"{rel}: phase0-diff changed unbound test file without a newly added PHASE0_TRIPWIRE referencing it"
            )
    if used_runtime_fallback:
        annotated_mir = {e.source_path for e in added_entries if e.layer == "runtime_semantics"}
        if missing_mir := [rel for rel in mir_semantics_edited if rel not in annotated_mir]:
            errors.append(
                "Trusted/MirSemantics fallback edits require a new -- PHASE0_TRIPWIRE(...) "
                f"annotation in: {', '.join(missing_mir)}"
            )
    return PolicyReport(
        ok=not errors, mode="phase0-diff", errors=tuple(errors),
        active_production_tripwires=tree_rep.active_production_tripwires,
        synthetic_selftest_tripwires=tree_rep.synthetic_selftest_tripwires,
        isolated_tripwire_surface=not used_runtime_fallback and not disallowed and not errors,
        requires_full_semantic_review=used_runtime_fallback,
    )


def check_phase1_cleanup(
    repo_root: Path, *, base: str | None = None, head: str | None = None,
    resolved_bugs: list[str] | None = None, test_refs: dict[str, str] | None = None,
    known_bugs_path: Path | None = None,
) -> PolicyReport:
    """Verify resolved bug IDs leave zero trusted stubs and retain flipped tests."""
    head_view: RepoView = GitRevRepoView(repo_root, head) if head else FilesystemRepoView(repo_root)
    base_view = GitRevRepoView(repo_root, base) if base else None
    try:
        head_entries, errors = collect_repo_tripwires(head_view)
        head_active_ids = {e.bug_id for e in head_entries if not e.is_synthetic_selftest}

        base_map: dict[str, TripwireEntry] = {}
        if base_view is not None:
            base_entries, base_errs = collect_repo_tripwires(base_view)
            errors.extend(base_errs)
            base_map = {e.bug_id: e for e in base_entries if not e.is_synthetic_selftest}
    except RuntimeError as exc:
        return PolicyReport(False, "phase1-cleanup", (str(exc),))

    known_map: dict[str, tuple[str | None, str | None]] = {}
    known_fixed: set[str] = set()
    if known_bugs_path is not None:
        records, kb_errs = load_known_bugs(known_bugs_path)
        errors.extend(kb_errs)
        for rec in records:
            if bid := str(rec.get("bug_id", "")):
                rt, lay = rec.get("regression_test"), rec.get("layer")
                known_map[bid] = (rt if isinstance(rt, str) else None, lay if isinstance(lay, str) else None)
                if rec.get("status") == "fixed": known_fixed.add(bid)

    targets = set(resolved_bugs or ()) | {bid for bid in base_map if bid not in head_active_ids} | known_fixed
    if not targets: errors.append("phase1-cleanup found no resolved bug IDs (pass --base, --resolved-bug, or --known-bugs)")

    trusted_texts = {
        rel: txt for rel in head_view.list_files(TRUSTED_DIR_REL, (".rs", ".lean"))
        if head_view.is_regular_file(rel)[0] and (txt := head_view.read_text(rel)) is not None
    }
    for bid in sorted(targets):
        if not BUG_ID_RE.fullmatch(bid): errors.append(f"invalid resolved bug_id {bid!r}"); continue
        if bid in head_active_ids: errors.append(f"Phase-1 incomplete for {bid}: tripwire still active")
        for rel, full_txt in sorted(trusted_texts.items()):
            if bid in full_txt: errors.append(f"Phase-1 incomplete for {bid}: residual reference in {rel}")
        base_e = base_map.get(bid)
        known_rt, known_lay = known_map.get(bid, (None, None))
        override_rt = (test_refs or {}).get(bid)
        if base_e and known_rt and known_rt != base_e.regression_test:
            errors.append(f"{bid}: known_bugs regression_test {known_rt!r} conflicts with --base {base_e.regression_test!r}")
        auth_rt = base_e.regression_test if base_e else known_rt
        if auth_rt and override_rt and override_rt != auth_rt:
            errors.append(f"{bid}: --test-ref {override_rt!r} conflicts with authoritative {auth_rt!r}")
        if not (bound_rt := auth_rt or override_rt):
            errors.append(f"{bid}: missing regression test binding (--base, --known-bugs, or --test-ref)"); continue
        inferred_layer = (
            base_e.layer if base_e
            else (
                known_lay
                or ("trusted_comment" if bound_rt.split("::", 1)[0].endswith(".py") else "static_capture")
            )
        )
        syn = TripwireEntry(
            bug_id=bid, issue="", owner="", added_date="", scope="", rationale="",
            regression_test=bound_rt, layer=inferred_layer,
            is_synthetic_selftest=False, source_path=TRIPWIRES_REL,
        )
        errors.extend(_validate_regression_test(head_view, syn, phase="phase1"))
    return PolicyReport(
        ok=not errors, mode="phase1-cleanup", errors=tuple(errors),
        active_production_tripwires=tuple(sorted(head_active_ids)),
        synthetic_selftest_tripwires=tuple(sorted(e.bug_id for e in head_entries if e.is_synthetic_selftest)),
    )
