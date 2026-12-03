#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Read-only item-level TCB metrics and clarity reporter for `trusted/`.

Computes and prints (as a human-readable table or `--json`) read-only metrics:
  1. Item-level brace/semicolon-balanced `#[cfg(test)]` Rust production LOC
     and production `unsafe`-keyword line counts across all `trusted/*/src`
     crates and `trusted/*/build.rs` build scripts (excluding non-production
     example/template assets under `trusted/cargo-anneal/{examples,assets}`).
  2. Nested-comment Lean production LOC across `trusted/lean/`,
     `trusted/audit/`, and `trusted/correspondence/`.
  3. Readability/clarity telemetry: `(...)`/`[...]`-only depth-0 semicolon
     density (explicitly excluding `{...}` so packed one-line function bodies
     are detected without false positives on array/repeat/for-header syntax)
     and `p99` production code line lengths.
  4. External Cargo crate closure counts (`cargo-anneal` and each `trusted/`
     crate versus the workspace `Cargo.lock`).

This script is strictly read-only telemetry; it does not enforce caps or fail
builds based on metric thresholds.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import math
import os
from pathlib import Path
import stat
import sys
import tomllib
from typing import Any


SCHEMA_VERSION = 1
DEFAULT_SEMICOLON_THRESHOLD = 2
LEAN_TRUSTED_DIRS = ("trusted/lean", "trusted/audit", "trusted/correspondence")

# Three-valued logic for evaluating `#[cfg(...)]` predicates under production
# (`test = false`) compilation.
_CFG_FALSE = 0
_CFG_TRUE = 1
_CFG_UNKNOWN = 2

_ITEM_QUALIFIERS = frozenset({"default", "auto", "unsafe", "async"})
_SEMICOLON_ITEM_KEYWORDS = frozenset({"use", "type", "static"})
_BLOCK_OR_SEMI_ITEM_KEYWORDS = frozenset(
    {
        "mod",
        "fn",
        "struct",
        "enum",
        "union",
        "trait",
        "impl",
        "macro_rules",
        "macro",
        "match",
        "while",
        "for",
        "loop",
    }
)


@dataclass(frozen=True)
class RustToken:
    kind: str  # IDENT, RAW_IDENT, STRING, CHAR, LIFETIME, PUNCT, OTHER
    text: str
    line: int
    end_line: int


@dataclass(frozen=True)
class SemicolonFinding:
    file: str
    line: int
    semicolons: int
    text: str


@dataclass(frozen=True)
class ExternalModDecl:
    name: str
    path_override: str | None
    enclosing_mods: tuple[str, ...]
    is_test_only: bool


@dataclass(frozen=True)
class RustFileMetrics:
    rel_path: str
    raw_lines: int
    prod_code_lines: int
    test_code_lines: int
    prod_unsafe_lines: int
    prod_line_lengths: tuple[int, ...]
    max_depth0_semicolons: int
    semicolon_findings: tuple[SemicolonFinding, ...]
    external_mod_decls: tuple[ExternalModDecl, ...] = ()


@dataclass(frozen=True)
class ManifestDep:
    key: str
    package: str
    optional: bool
    default_features: bool
    features: tuple[str, ...]


@dataclass(frozen=True)
class CrateManifest:
    name: str
    deps: tuple[ManifestDep, ...]
    features: dict[str, tuple[str, ...]]


@dataclass(frozen=True)
class LeanFileMetrics:
    rel_path: str
    raw_lines: int
    code_lines: int
    code_line_lengths: tuple[int, ...]


def _split_lf_lines(source: str) -> list[str]:
    """Split on `\\n` only (matching lexer line numbers), stripping trailing `\\r`."""
    if not source:
        return []
    parts = source.split("\n")
    if parts and parts[-1] == "":
        parts.pop()
    return [line[:-1] if line.endswith("\r") else line for line in parts]


def _is_ident_start(ch: str) -> bool:
    return ch == "_" or ("a" <= ch <= "z") or ("A" <= ch <= "Z")


def _is_ident_continue(ch: str) -> bool:
    return _is_ident_start(ch) or ("0" <= ch <= "9")


def _is_prev_ident_char(source: str, idx: int) -> bool:
    if idx <= 0:
        return False
    prev = source[idx - 1]
    return prev.isalnum() or prev == "_"


def _skip_rust_quoted_string(source: str, quote_idx: int, line: int) -> tuple[int, int]:
    """Consume a double-quoted Rust string starting at `quote_idx`."""
    n = len(source)
    i = quote_idx + 1
    while i < n:
        ch = source[i]
        if ch == "\\":
            i += 1
            if i < n:
                if source[i] == "\n":
                    line += 1
                i += 1
            continue
        if ch == '"':
            return i + 1, line
        if ch == "\n":
            line += 1
        i += 1
    return n, line


def _try_rust_raw_string(source: str, idx: int, line: int) -> tuple[int, int] | None:
    """If `source[idx:]` starts a raw/byte-raw/c-raw string, consume it."""
    if _is_prev_ident_char(source, idx):
        return None
    n = len(source)
    p = idx
    if source[p] in ("b", "c") and p + 1 < n and source[p + 1] == "r":
        p += 2
    elif source[p] == "r":
        p += 1
    else:
        return None
    hashes = 0
    while p < n and source[p] == "#":
        hashes += 1
        p += 1
    if p >= n or source[p] != '"':
        return None
    i = p + 1
    closing = '"' + ("#" * hashes)
    close_len = len(closing)
    while i < n:
        if source[i] == '"' and source.startswith(closing, i):
            return i + close_len, line
        if source[i] == "\n":
            line += 1
        i += 1
    return n, line


def _try_rust_char_literal(source: str, quote_idx: int, line: int) -> tuple[int, int] | None:
    """If `source[quote_idx:]` is a Rust char/byte-char literal, consume it."""
    n = len(source)
    if quote_idx + 1 >= n:
        return None
    nxt = source[quote_idx + 1]
    if nxt == "\n" or nxt == "\r":
        return None
    if nxt == "\\":
        i = quote_idx + 2
        if i >= n:
            return None
        esc = source[i]
        i += 1
        if esc == "x":
            i = min(n, i + 2)
        elif esc == "u" and i < n and source[i] == "{":
            end_brace = source.find("}", i + 1)
            if end_brace == -1 or "\n" in source[i:end_brace]:
                return None
            i = end_brace + 1
        if i < n and source[i] == "'":
            return i + 1, line
        return None
    if nxt != "'" and quote_idx + 2 < n and source[quote_idx + 2] == "'":
        return quote_idx + 3, line
    return None


def tokenize_rust(source: str) -> list[RustToken]:
    """Tokenize Rust source, stripping line and nested block comments."""
    tokens: list[RustToken] = []
    n = len(source)
    i = 0
    line = 1

    while i < n:
        ch = source[i]

        # Whitespace
        if ch in (" ", "\t", "\r"):
            i += 1
            continue
        if ch == "\n":
            line += 1
            i += 1
            continue

        # Line comment `// ...`
        if ch == "/" and i + 1 < n and source[i + 1] == "/":
            nl = source.find("\n", i + 2)
            if nl == -1:
                break
            i = nl + 1
            line += 1
            continue

        # Nested block comment `/* ... */`
        if ch == "/" and i + 1 < n and source[i + 1] == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "*":
                    depth += 1
                    i += 2
                elif source[i] == "*" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if source[i] == "\n":
                        line += 1
                    i += 1
            continue

        # Raw strings: `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`
        if ch in ("r", "b", "c"):
            raw_res = _try_rust_raw_string(source, i, line)
            if raw_res is not None:
                end_i, end_line = raw_res
                tokens.append(RustToken("STRING", source[i:end_i], line, end_line))
                i = end_i
                line = end_line
                continue

        # Byte / C double-quoted strings: `b"..."`, `c"..."`
        if (
            ch in ("b", "c")
            and not _is_prev_ident_char(source, i)
            and i + 1 < n
            and source[i + 1] == '"'
        ):
            end_i, end_line = _skip_rust_quoted_string(source, i + 1, line)
            tokens.append(RustToken("STRING", source[i:end_i], line, end_line))
            i = end_i
            line = end_line
            continue

        # Byte char literal: `b'...'`
        if (
            ch == "b"
            and not _is_prev_ident_char(source, i)
            and i + 1 < n
            and source[i + 1] == "'"
        ):
            char_res = _try_rust_char_literal(source, i + 1, line)
            if char_res is not None:
                end_i, end_line = char_res
                tokens.append(RustToken("CHAR", source[i:end_i], line, end_line))
                i = end_i
                line = end_line
                continue

        # Normal string literal: `"..."`
        if ch == '"':
            end_i, end_line = _skip_rust_quoted_string(source, i, line)
            tokens.append(RustToken("STRING", source[i:end_i], line, end_line))
            i = end_i
            line = end_line
            continue

        # Char literal vs lifetime / label
        if ch == "'":
            char_res = _try_rust_char_literal(source, i, line)
            if char_res is not None:
                end_i, end_line = char_res
                tokens.append(RustToken("CHAR", source[i:end_i], line, end_line))
                i = end_i
                line = end_line
                continue
            j = i + 1
            if j < n and _is_ident_start(source[j]):
                j += 1
                while j < n and _is_ident_continue(source[j]):
                    j += 1
                tokens.append(RustToken("LIFETIME", source[i:j], line, line))
                i = j
                continue
            tokens.append(RustToken("PUNCT", "'", line, line))
            i += 1
            continue

        # Raw identifier `r#ident`
        if (
            ch == "r"
            and not _is_prev_ident_char(source, i)
            and i + 2 < n
            and source[i + 1] == "#"
            and _is_ident_start(source[i + 2])
        ):
            j = i + 3
            while j < n and _is_ident_continue(source[j]):
                j += 1
            tokens.append(RustToken("RAW_IDENT", source[i:j], line, line))
            i = j
            continue

        # Identifier / keyword
        if _is_ident_start(ch):
            j = i + 1
            while j < n and _is_ident_continue(source[j]):
                j += 1
            tokens.append(RustToken("IDENT", source[i:j], line, line))
            i = j
            continue

        # Numeric literal (grouped so digit suffixes do not confuse prefixes)
        if "0" <= ch <= "9":
            j = i + 1
            while j < n and (_is_ident_continue(source[j])):
                j += 1
            tokens.append(RustToken("OTHER", source[i:j], line, line))
            i = j
            continue

        # Punctuation / other non-whitespace character
        tokens.append(RustToken("PUNCT", ch, line, line))
        i += 1

    return tokens


def _find_matching_delim(
    tokens: list[RustToken], open_idx: int, open_ch: str, close_ch: str
) -> int:
    """Return index of matching closing delimiter, or `len(tokens) - 1`."""
    depth = 0
    n = len(tokens)
    for idx in range(open_idx, n):
        tok = tokens[idx]
        if tok.kind == "PUNCT":
            if tok.text == open_ch:
                depth += 1
            elif tok.text == close_ch:
                depth -= 1
                if depth == 0:
                    return idx
    return n - 1


def _parse_cfg_predicate(
    tokens: list[RustToken], idx: int, end: int
) -> tuple[int, bool, int]:
    """Evaluate a `cfg(...)` predicate in production (`test = false`).

    Returns `(truth_value, mentions_test, next_idx)`.
    """
    if idx >= end:
        return _CFG_UNKNOWN, False, idx

    tok = tokens[idx]
    if tok.kind != "IDENT":
        # Unknown/malformed predicate fragment; skip to next comma or end.
        depth = 0
        j = idx
        while j < end:
            t = tokens[j]
            if t.kind == "PUNCT":
                if t.text in ("(", "[", "{"):
                    depth += 1
                elif t.text in (")", "]", "}"):
                    if depth == 0:
                        break
                    depth -= 1
                elif t.text == "," and depth == 0:
                    break
            j += 1
        return _CFG_UNKNOWN, False, j

    name = tok.text
    j = idx + 1

    # Handle path-qualified predicate (rare) like `foo::bar`.
    while (
        j + 2 < end
        and tokens[j].kind == "PUNCT"
        and tokens[j].text == ":"
        and tokens[j + 1].kind == "PUNCT"
        and tokens[j + 1].text == ":"
        and tokens[j + 2].kind == "IDENT"
    ):
        name = f"{name}::{tokens[j + 2].text}"
        j += 3

    # Function-like combinator: `all(...)`, `any(...)`, `not(...)`, or unknown.
    if j < end and tokens[j].kind == "PUNCT" and tokens[j].text == "(":
        close_idx = _find_matching_delim(tokens, j, "(", ")")
        inner_end = min(close_idx, end)
        args: list[tuple[int, bool]] = []
        k = j + 1
        while k < inner_end:
            val, mentions, k = _parse_cfg_predicate(tokens, k, inner_end)
            args.append((val, mentions))
            if k < inner_end and tokens[k].kind == "PUNCT" and tokens[k].text == ",":
                k += 1
            else:
                break
        next_idx = min(close_idx + 1, end)
        mentions_any = any(m for _, m in args)

        if name == "not" and len(args) == 1:
            v, m = args[0]
            if v == _CFG_TRUE:
                return _CFG_FALSE, m, next_idx
            if v == _CFG_FALSE:
                return _CFG_TRUE, m, next_idx
            return _CFG_UNKNOWN, m, next_idx

        if name == "all":
            if any(v == _CFG_FALSE for v, _ in args):
                return _CFG_FALSE, mentions_any, next_idx
            if all(v == _CFG_TRUE for v, _ in args):
                return _CFG_TRUE, mentions_any, next_idx
            return _CFG_UNKNOWN, mentions_any, next_idx

        if name == "any":
            if any(v == _CFG_TRUE for v, _ in args):
                return _CFG_TRUE, mentions_any, next_idx
            if all(v == _CFG_FALSE for v, _ in args):
                return _CFG_FALSE, mentions_any, next_idx
            return _CFG_UNKNOWN, mentions_any, next_idx

        return _CFG_UNKNOWN, False, next_idx

    # Key-value predicate: `target_os = "linux"`, `feature = "setup"`, etc.
    if j < end and tokens[j].kind == "PUNCT" and tokens[j].text == "=":
        j += 1
        if j < end:
            j += 1
        return _CFG_UNKNOWN, False, j

    # Bare atomic predicate: `test`, `unix`, `true`, `false`, etc.
    if name == "test":
        return _CFG_FALSE, True, j
    if name == "true":
        return _CFG_TRUE, False, j
    if name == "false":
        return _CFG_FALSE, False, j
    return _CFG_UNKNOWN, False, j


def is_test_only_cfg_attr(attr_inner_tokens: list[RustToken]) -> bool:
    """Return True iff `#[<attr_inner_tokens>]` is a test-only `cfg(...)` attr."""
    if len(attr_inner_tokens) < 3:
        return False
    # Accept `cfg(...)`, `core::cfg(...)`, or `::core::cfg(...)`.
    idx = 0
    if (
        len(attr_inner_tokens) >= 2
        and attr_inner_tokens[0].kind == "PUNCT"
        and attr_inner_tokens[0].text == ":"
        and attr_inner_tokens[1].kind == "PUNCT"
        and attr_inner_tokens[1].text == ":"
    ):
        idx = 2
    if idx >= len(attr_inner_tokens) or attr_inner_tokens[idx].kind != "IDENT":
        return False
    last_ident = attr_inner_tokens[idx].text
    idx += 1
    while (
        idx + 2 < len(attr_inner_tokens)
        and attr_inner_tokens[idx].kind == "PUNCT"
        and attr_inner_tokens[idx].text == ":"
        and attr_inner_tokens[idx + 1].kind == "PUNCT"
        and attr_inner_tokens[idx + 1].text == ":"
        and attr_inner_tokens[idx + 2].kind == "IDENT"
    ):
        last_ident = attr_inner_tokens[idx + 2].text
        idx += 3
    if last_ident != "cfg":
        return False
    if (
        idx >= len(attr_inner_tokens)
        or attr_inner_tokens[idx].kind != "PUNCT"
        or attr_inner_tokens[idx].text != "("
    ):
        return False
    close_idx = _find_matching_delim(attr_inner_tokens, idx, "(", ")")
    if close_idx != len(attr_inner_tokens) - 1:
        return False
    val, mentions_test, _ = _parse_cfg_predicate(attr_inner_tokens, idx + 1, close_idx)
    return mentions_test and val == _CFG_FALSE


def _skip_visibility(tokens: list[RustToken], idx: int) -> int:
    """Skip `pub` or `pub(...)` if present at `idx`."""
    n = len(tokens)
    if idx < n and tokens[idx].kind == "IDENT" and tokens[idx].text == "pub":
        idx += 1
        if idx < n and tokens[idx].kind == "PUNCT" and tokens[idx].text == "(":
            idx = _find_matching_delim(tokens, idx, "(", ")") + 1
    return idx


def _scan_to_semicolon(tokens: list[RustToken], start: int) -> int:
    """Scan until `;` at relative `(brace=0, paren=0, bracket=0)`."""
    n = len(tokens)
    rb = rp = rk = 0
    pos = start
    while pos < n:
        tok = tokens[pos]
        if tok.kind == "PUNCT":
            ch = tok.text
            if ch == "{":
                rb += 1
            elif ch == "}":
                if rb == 0:
                    return pos
                rb -= 1
            elif ch == "(":
                rp += 1
            elif ch == ")":
                if rp == 0:
                    return pos
                rp -= 1
            elif ch == "[":
                rk += 1
            elif ch == "]":
                if rk == 0:
                    return pos
                rk -= 1
            elif ch == ";" and rb == 0 and rp == 0 and rk == 0:
                return pos + 1
        pos += 1
    return n


_GENERIC_HEADER_ITEM_KEYWORDS = frozenset(
    {"fn", "struct", "enum", "union", "trait", "impl"}
)


def _scan_block_or_semicolon(
    tokens: list[RustToken],
    start: int,
    *,
    track_generics: bool = False,
    allow_let_pattern: bool = False,
    for_header: bool = False,
) -> int:
    """Scan a Rust item or control-flow form ending at `{ ... }` or `;`."""
    n = len(tokens)
    rp = rk = ra = 0
    in_let_pattern = False
    in_for_pattern = for_header
    pos = start
    while pos < n:
        tok = tokens[pos]
        if rp == 0 and rk == 0 and tok.kind == "IDENT":
            if allow_let_pattern and tok.text == "let":
                in_let_pattern = True
            elif in_for_pattern and tok.text == "in":
                in_for_pattern = False
        elif tok.kind == "PUNCT":
            ch = tok.text
            if ch == "(":
                rp += 1
            elif ch == ")":
                if rp == 0:
                    return pos
                rp -= 1
            elif ch == "[":
                rk += 1
            elif ch == "]":
                if rk == 0:
                    return pos
                rk -= 1
            elif rp == 0 and rk == 0:
                if (
                    ch in ("-", "=")
                    and pos + 1 < n
                    and tokens[pos + 1].kind == "PUNCT"
                    and tokens[pos + 1].text == ">"
                ):
                    pos += 2
                    continue
                if in_let_pattern and ch == "=":
                    prev_ch = (
                        tokens[pos - 1].text
                        if pos > start and tokens[pos - 1].kind == "PUNCT"
                        else ""
                    )
                    next_ch = (
                        tokens[pos + 1].text
                        if pos + 1 < n and tokens[pos + 1].kind == "PUNCT"
                        else ""
                    )
                    if prev_ch not in ("=", "!", "<", ">") and next_ch != "=":
                        in_let_pattern = False
                if track_generics and ch == "<":
                    if (
                        pos + 1 < n
                        and tokens[pos + 1].kind == "PUNCT"
                        and tokens[pos + 1].text in ("=", "<")
                    ):
                        pos += 2
                        continue
                    ra += 1
                elif track_generics and ch == ">":
                    if ra > 0:
                        ra -= 1
                elif ch == "{":
                    close_idx = _find_matching_delim(tokens, pos, "{", "}")
                    if in_let_pattern or in_for_pattern or (track_generics and ra > 0):
                        pos = close_idx + 1
                        continue
                    return close_idx + 1
                elif ch == "}":
                    return pos
                elif ch == ";" and (not track_generics or ra == 0):
                    return pos + 1
        pos += 1
    return n


def _scan_if_chain(tokens: list[RustToken], start: int) -> int:
    """Scan `if ... { ... } (else if ... { ... })* (else { ... })?`."""
    n = len(tokens)
    pos = _scan_block_or_semicolon(tokens, start, allow_let_pattern=True)
    while pos < n and tokens[pos].kind == "IDENT" and tokens[pos].text == "else":
        pos += 1
        if pos < n and tokens[pos].kind == "IDENT" and tokens[pos].text == "if":
            pos = _scan_block_or_semicolon(tokens, pos, allow_let_pattern=True)
        else:
            pos = _scan_block_or_semicolon(tokens, pos)
    return pos


def _has_matching_angle_close(tokens: list[RustToken], open_idx: int) -> bool:
    """Return True if `<` at `open_idx` closes with `>` as generic arguments."""
    n = len(tokens)
    depth = 0
    rb = rp = rk = 0
    pos = open_idx
    while pos < n:
        tok = tokens[pos]
        if tok.kind == "PUNCT":
            ch = tok.text
            # `->` is valid inside generic args (e.g. `Fn(u32) -> i32`).
            if (
                ch == "-"
                and pos + 1 < n
                and tokens[pos + 1].kind == "PUNCT"
                and tokens[pos + 1].text == ">"
            ):
                pos += 2
                continue
            if ch == "{":
                rb += 1
            elif ch == "}":
                if rb == 0:
                    return False
                rb -= 1
            elif ch == "(":
                rp += 1
            elif ch == ")":
                if rp == 0:
                    return False
                rp -= 1
            elif ch == "[":
                rk += 1
            elif ch == "]":
                if rk == 0:
                    return False
                rk -= 1
            elif rb == 0 and rp == 0 and rk == 0:
                if ch in (";", "#"):
                    return False
                # Reject operators/tokens that cannot appear at depth 0 inside
                # generic arguments (`=>`, `&&`, `||`, `==`, `!=`, single `:`).
                if ch == ":":
                    if (
                        pos + 1 < n
                        and tokens[pos + 1].kind == "PUNCT"
                        and tokens[pos + 1].text == ":"
                    ):
                        pos += 2
                        continue
                    return False
                if (
                    ch in ("=", "!", "&", "|")
                    and pos + 1 < n
                    and tokens[pos + 1].kind == "PUNCT"
                ):
                    nxt_ch = tokens[pos + 1].text
                    if (
                        (ch == "=" and nxt_ch in (">", "="))
                        or (ch == "!" and nxt_ch == "=")
                        or (ch == "&" and nxt_ch == "&")
                        or (ch == "|" and nxt_ch == "|")
                    ):
                        return False
                if ch == "<":
                    if (
                        pos + 1 < n
                        and tokens[pos + 1].kind == "PUNCT"
                        and tokens[pos + 1].text in ("=", "<")
                    ):
                        pos += 2
                        continue
                    depth += 1
                elif ch == ">":
                    if depth == 0:
                        return False
                    depth -= 1
                    if depth == 0:
                        return True
        pos += 1
    return False


def _find_annotated_item_end(
    tokens: list[RustToken], start: int, *, in_container: bool
) -> int:
    """Return the token index immediately after the item annotated at `start`."""
    n = len(tokens)
    if start >= n:
        return n

    # Skip optional loop/block label prefix (e.g. `'outer: loop { ... }`).
    if (
        tokens[start].kind == "LIFETIME"
        and start + 2 < n
        and tokens[start + 1].kind == "PUNCT"
        and tokens[start + 1].text == ":"
    ):
        start += 2

    first = tokens[start]

    # Bare block `{ ... }`
    if first.kind == "PUNCT" and first.text == "{":
        return _find_matching_delim(tokens, start, "{", "}") + 1

    # `let ... = ...;` statement (may embed `{ ... }` inside initializer!)
    if first.kind == "IDENT" and first.text == "let":
        return _scan_to_semicolon(tokens, start)

    # `if ... { ... } else { ... }` expression/statement
    if first.kind == "IDENT" and first.text == "if":
        end_pos = _scan_if_chain(tokens, start)
        if in_container and end_pos < n and tokens[end_pos].kind == "PUNCT":
            if tokens[end_pos].text in (",", ";"):
                return end_pos + 1
        return end_pos

    # Inspect past optional visibility and item qualifiers.
    probe = _skip_visibility(tokens, start)
    saw_qualifier = False
    while probe < n and tokens[probe].kind == "IDENT":
        kw = tokens[probe].text
        if kw == "async":
            saw_qualifier = True
            probe += 1
            if (
                probe < n
                and tokens[probe].kind == "IDENT"
                and tokens[probe].text == "move"
            ):
                probe += 1
            continue
        if kw in _ITEM_QUALIFIERS:
            saw_qualifier = True
            probe += 1
            continue
        if kw == "const":
            nxt = probe + 1
            if nxt < n and (
                (
                    tokens[nxt].kind == "IDENT"
                    and tokens[nxt].text in ("fn", "unsafe", "extern")
                )
                or (tokens[nxt].kind == "PUNCT" and tokens[nxt].text == "{")
            ):
                saw_qualifier = True
                probe += 1
                continue
            # `const NAME: Type = expr;`
            return _scan_to_semicolon(tokens, start)
        if kw == "extern":
            nxt = probe + 1
            if nxt < n and tokens[nxt].kind == "IDENT" and tokens[nxt].text == "crate":
                return _scan_to_semicolon(tokens, start)
            saw_qualifier = True
            probe += 1
            if probe < n and tokens[probe].kind == "STRING":
                probe += 1
            continue
        break

    if probe < n:
        ptok = tokens[probe]
        if ptok.kind == "IDENT":
            if ptok.text in _SEMICOLON_ITEM_KEYWORDS:
                return _scan_to_semicolon(tokens, start)
            if ptok.text in _BLOCK_OR_SEMI_ITEM_KEYWORDS:
                return _scan_block_or_semicolon(
                    tokens,
                    start,
                    track_generics=(ptok.text in _GENERIC_HEADER_ITEM_KEYWORDS),
                    allow_let_pattern=(ptok.text == "while"),
                    for_header=(ptok.text == "for"),
                )
        elif saw_qualifier and ptok.kind == "PUNCT" and ptok.text == "{":
            # `unsafe { ... }`, `async [move] { ... }`, `const { ... }`,
            # `extern "C" { ... }`
            end_pos = _find_matching_delim(tokens, probe, "{", "}") + 1
            if end_pos < n and tokens[end_pos].kind == "PUNCT":
                if tokens[end_pos].text == ";":
                    return end_pos + 1
                if in_container and tokens[end_pos].text == ",":
                    return end_pos + 1
            return end_pos

    # General fallback: struct/initializer field, enum variant, match arm,
    # macro invocation, expression statement, or array/tuple element.
    rb = rp = rk = ra = 0
    saw_fat_arrow = False
    saw_field_colon = False
    saw_assign_eq = False
    pos = start
    while pos < n:
        tok = tokens[pos]
        if tok.kind == "PUNCT":
            ch = tok.text
            # Ignore `->` so it never decrements generic angle depth `ra`.
            if (
                ch == "-"
                and pos + 1 < n
                and tokens[pos + 1].kind == "PUNCT"
                and tokens[pos + 1].text == ">"
            ):
                pos += 2
                continue
            # Track single `:` (field type separator) vs `::` (path/turbofish).
            if ch == ":" and rb == 0 and rp == 0 and rk == 0 and ra == 0:
                if (
                    pos + 1 < n
                    and tokens[pos + 1].kind == "PUNCT"
                    and tokens[pos + 1].text == ":"
                ):
                    pos += 2
                    continue
                if not saw_fat_arrow and not saw_assign_eq:
                    saw_field_colon = True
                pos += 1
                continue
            if (
                ch == "="
                and rb == 0
                and rp == 0
                and rk == 0
                and ra == 0
                and pos + 1 < n
                and tokens[pos + 1].kind == "PUNCT"
                and tokens[pos + 1].text == ">"
            ):
                saw_fat_arrow = True
                pos += 2
                rhs = pos
                if (
                    rhs + 2 < n
                    and tokens[rhs].kind == "LIFETIME"
                    and tokens[rhs + 1].kind == "PUNCT"
                    and tokens[rhs + 1].text == ":"
                ):
                    rhs += 2
                arm_block_end: int | None = None
                if rhs < n:
                    rtok = tokens[rhs]
                    if rtok.kind == "PUNCT" and rtok.text == "{":
                        arm_block_end = _find_matching_delim(tokens, rhs, "{", "}") + 1
                    elif rtok.kind == "IDENT":
                        if rtok.text == "if":
                            arm_block_end = _scan_if_chain(tokens, rhs)
                        elif rtok.text == "while":
                            arm_block_end = _scan_block_or_semicolon(
                                tokens, rhs, allow_let_pattern=True
                            )
                        elif rtok.text == "for":
                            arm_block_end = _scan_block_or_semicolon(
                                tokens, rhs, for_header=True
                            )
                        elif rtok.text in ("loop", "match"):
                            arm_block_end = _scan_block_or_semicolon(tokens, rhs)
                        elif rtok.text in ("unsafe", "const", "try", "async"):
                            bprobe = rhs + 1
                            if (
                                rtok.text == "async"
                                and bprobe < n
                                and tokens[bprobe].kind == "IDENT"
                                and tokens[bprobe].text == "move"
                            ):
                                bprobe += 1
                            if (
                                bprobe < n
                                and tokens[bprobe].kind == "PUNCT"
                                and tokens[bprobe].text == "{"
                            ):
                                arm_block_end = (
                                    _find_matching_delim(tokens, bprobe, "{", "}") + 1
                                )
                if arm_block_end is not None:
                    # Only end at a block-like arm RHS if it is not chained
                    # into a postfix expression (e.g. `0 => { make() }.f(),`).
                    chained = (
                        arm_block_end < n
                        and tokens[arm_block_end].kind == "PUNCT"
                        and tokens[arm_block_end].text in (".", "?")
                    )
                    if not chained:
                        if (
                            in_container
                            and arm_block_end < n
                            and tokens[arm_block_end].kind == "PUNCT"
                            and tokens[arm_block_end].text == ","
                        ):
                            return arm_block_end + 1
                        return arm_block_end
                    pos = arm_block_end
                continue
            if ch == "=" and rb == 0 and rp == 0 and rk == 0 and ra == 0:
                saw_assign_eq = True
            if ch == "{":
                if rb == 0 and rp == 0 and rk == 0 and ra == 0:
                    prev_is_bang = (
                        pos > start
                        and tokens[pos - 1].kind == "PUNCT"
                        and tokens[pos - 1].text == "!"
                    )
                    close_idx = _find_matching_delim(tokens, pos, "{", "}")
                    if prev_is_bang:
                        end_pos = close_idx + 1
                        if (
                            in_container
                            and end_pos < n
                            and tokens[end_pos].kind == "PUNCT"
                            and tokens[end_pos].text == ","
                        ):
                            return end_pos + 1
                        return end_pos
                    pos = close_idx + 1
                    continue
                rb += 1
            elif ch == "}":
                if rb == 0:
                    return pos
                rb -= 1
            elif ch == "(":
                rp += 1
            elif ch == ")":
                if rp == 0:
                    return pos
                rp -= 1
            elif ch == "[":
                rk += 1
            elif ch == "]":
                if rk == 0:
                    return pos
                rk -= 1
            elif ch == "<" and rb == 0 and rp == 0 and rk == 0:
                if (
                    pos + 1 < n
                    and tokens[pos + 1].kind == "PUNCT"
                    and tokens[pos + 1].text in ("=", "<")
                ):
                    pos += 2
                    continue
                is_turbofish = (
                    pos >= 2
                    and tokens[pos - 1].kind == "PUNCT"
                    and tokens[pos - 1].text == ":"
                    and tokens[pos - 2].kind == "PUNCT"
                    and tokens[pos - 2].text == ":"
                )
                in_field_type = saw_field_colon and not saw_fat_arrow and not saw_assign_eq
                if ra > 0 or (
                    (is_turbofish or in_field_type)
                    and _has_matching_angle_close(tokens, pos)
                ):
                    ra += 1
            elif ch == ">" and rb == 0 and rp == 0 and rk == 0:
                if ra > 0:
                    ra -= 1
            elif ch == ";" and rb == 0 and rp == 0 and rk == 0 and ra == 0:
                return pos + 1
            elif in_container and ch == "," and rb == 0 and rp == 0 and rk == 0 and ra == 0:
                return pos + 1
        pos += 1
    return n


def _unquote_rust_string(token_text: str) -> str | None:
    """Extract raw string value from a simple Rust string literal token."""
    if token_text.startswith('"') and token_text.endswith('"') and len(token_text) >= 2:
        inner = token_text[1:-1]
        out: list[str] = []
        idx = 0
        while idx < len(inner):
            ch = inner[idx]
            if ch == "\\" and idx + 1 < len(inner):
                nxt = inner[idx + 1]
                escapes = {"n": "\n", "r": "\r", "t": "\t", "\\": "\\", '"': '"', "'": "'"}
                out.append(escapes.get(nxt, nxt))
                idx += 2
                continue
            out.append(ch)
            idx += 1
        return "".join(out)
    if token_text.startswith("r"):
        p = 1
        while p < len(token_text) and token_text[p] == "#":
            p += 1
        hashes = p - 1
        if p < len(token_text) and token_text[p] == '"':
            suffix = '"' + ("#" * hashes)
            if token_text.endswith(suffix) and len(token_text) >= p + 1 + len(suffix):
                return token_text[p + 1 : len(token_text) - len(suffix)]
    return None


def _extract_path_attr(attr_inner_tokens: list[RustToken]) -> str | None:
    """Return path string if `attr_inner_tokens` is `path = "..."`."""
    if (
        len(attr_inner_tokens) == 3
        and attr_inner_tokens[0].kind == "IDENT"
        and attr_inner_tokens[0].text == "path"
        and attr_inner_tokens[1].kind == "PUNCT"
        and attr_inner_tokens[1].text == "="
        and attr_inner_tokens[2].kind == "STRING"
    ):
        return _unquote_rust_string(attr_inner_tokens[2].text)
    return None


def _strip_raw_ident(tok: RustToken) -> str | None:
    if tok.kind == "IDENT":
        return tok.text
    if tok.kind == "RAW_IDENT" and tok.text.startswith("r#"):
        return tok.text[2:]
    return None


def _try_parse_mod_header(
    tokens: list[RustToken], start: int, end: int
) -> tuple[str, str, int] | None:
    """Match `[pub(...)] [unsafe] mod NAME (; | {)` at `start`.

    Returns `(mod_name, ";" | "{", next_idx)` or None.
    """
    pos = _skip_visibility(tokens, start)
    if pos < end and tokens[pos].kind == "IDENT" and tokens[pos].text == "unsafe":
        pos += 1
    if pos >= end or tokens[pos].kind != "IDENT" or tokens[pos].text != "mod":
        return None
    if pos + 2 >= end:
        return None
    mod_name = _strip_raw_ident(tokens[pos + 1])
    if mod_name is None:
        return None
    delim = tokens[pos + 2]
    if delim.kind == "PUNCT" and delim.text in (";", "{"):
        return mod_name, delim.text, pos + 3
    return None


def _collect_external_mod_decls_in_range(
    tokens: list[RustToken],
    start: int,
    end: int,
    enclosing_mods: list[str],
    *,
    mark_test_only: bool,
    out: list[ExternalModDecl],
) -> None:
    """Scan a token slice for out-of-line `mod NAME;` declarations."""
    mod_stack: list[tuple[str, int]] = []
    brace_depth = 0
    i = start
    while i < end:
        tok = tokens[i]
        path_override: str | None = None
        if (
            tok.kind == "PUNCT"
            and tok.text == "#"
            and i + 1 < end
            and tokens[i + 1].kind == "PUNCT"
            and tokens[i + 1].text == "["
        ):
            j = i
            while (
                j + 1 < end
                and tokens[j].kind == "PUNCT"
                and tokens[j].text == "#"
                and tokens[j + 1].kind == "PUNCT"
                and tokens[j + 1].text == "["
            ):
                close_idx = _find_matching_delim(tokens, j + 1, "[", "]")
                maybe_path = _extract_path_attr(tokens[j + 2 : close_idx])
                if maybe_path is not None:
                    path_override = maybe_path
                j = min(close_idx + 1, end)
            mod_hdr = _try_parse_mod_header(tokens, j, end)
            if mod_hdr is not None:
                mod_name, delim, next_idx = mod_hdr
                cur_mods = tuple(enclosing_mods) + tuple(m for m, _ in mod_stack)
                if delim == ";":
                    out.append(
                        ExternalModDecl(
                            name=mod_name,
                            path_override=path_override,
                            enclosing_mods=cur_mods,
                            is_test_only=mark_test_only,
                        )
                    )
                    i = next_idx
                    continue
                brace_depth += 1
                mod_stack.append((mod_name, brace_depth))
                i = next_idx
                continue
            i = j
            continue

        mod_hdr = _try_parse_mod_header(tokens, i, end)
        if mod_hdr is not None:
            mod_name, delim, next_idx = mod_hdr
            cur_mods = tuple(enclosing_mods) + tuple(m for m, _ in mod_stack)
            if delim == ";":
                out.append(
                    ExternalModDecl(
                        name=mod_name,
                        path_override=None,
                        enclosing_mods=cur_mods,
                        is_test_only=mark_test_only,
                    )
                )
                i = next_idx
                continue
            brace_depth += 1
            mod_stack.append((mod_name, brace_depth))
            i = next_idx
            continue

        if tok.kind == "PUNCT":
            if tok.text == "{":
                brace_depth += 1
            elif tok.text == "}":
                while mod_stack and mod_stack[-1][1] == brace_depth:
                    mod_stack.pop()
                brace_depth = max(0, brace_depth - 1)
        i += 1


def analyze_rust_source(
    source: str,
    rel_path: str = "<memory>",
    *,
    semicolon_threshold: int = DEFAULT_SEMICOLON_THRESHOLD,
    force_test_only: bool = False,
) -> RustFileMetrics:
    """Analyze a Rust file with item-level `#[cfg(test)]` exclusion."""
    raw_lines = _split_lf_lines(source)
    tokens = tokenize_rust(source)
    n = len(tokens)

    prod_lines: set[int] = set()
    prod_line_counts: dict[int, int] = {}
    test_lines: set[int] = set()
    unsafe_lines: set[int] = set()
    unsafe_line_counts: dict[int, int] = {}
    depth0_semicolons: dict[int, int] = {}
    external_mods: list[ExternalModDecl] = []

    def _record_lines(target: set[int], tok: RustToken) -> None:
        for ln in range(tok.line, tok.end_line + 1):
            if 1 <= ln <= len(raw_lines) and raw_lines[ln - 1].strip():
                target.add(ln)

    def _record_prod_token(tok: RustToken) -> None:
        for ln in range(tok.line, tok.end_line + 1):
            if 1 <= ln <= len(raw_lines) and raw_lines[ln - 1].strip():
                prod_lines.add(ln)
                prod_line_counts[ln] = prod_line_counts.get(ln, 0) + 1
        if tok.kind == "IDENT" and tok.text == "unsafe":
            unsafe_lines.add(tok.line)
            unsafe_line_counts[tok.line] = unsafe_line_counts.get(tok.line, 0) + 1

    def _move_prod_tokens_to_test(header_tokens: list[RustToken]) -> None:
        for htok in header_tokens:
            for ln in range(htok.line, htok.end_line + 1):
                if 1 <= ln <= len(raw_lines) and raw_lines[ln - 1].strip():
                    rem = prod_line_counts.get(ln, 0) - 1
                    if rem <= 0:
                        prod_line_counts.pop(ln, None)
                        prod_lines.discard(ln)
                    else:
                        prod_line_counts[ln] = rem
                    test_lines.add(ln)
            if htok.kind == "IDENT" and htok.text == "unsafe":
                rem_u = unsafe_line_counts.get(htok.line, 0) - 1
                if rem_u <= 0:
                    unsafe_line_counts.pop(htok.line, None)
                    unsafe_lines.discard(htok.line)
                else:
                    unsafe_line_counts[htok.line] = rem_u

    if force_test_only:
        for tok in tokens:
            _record_lines(test_lines, tok)
        _collect_external_mod_decls_in_range(
            tokens, 0, n, [], mark_test_only=True, out=external_mods
        )
        return RustFileMetrics(
            rel_path=rel_path,
            raw_lines=len(raw_lines),
            prod_code_lines=0,
            test_code_lines=len(test_lines),
            prod_unsafe_lines=0,
            prod_line_lengths=(),
            max_depth0_semicolons=0,
            semicolon_findings=(),
            external_mod_decls=tuple(external_mods),
        )

    brace_depth = 0
    paren_depth = 0
    bracket_depth = 0
    delim_stack: list[str] = []
    file_inner_attr_tokens: list[RustToken] = []
    file_accepts_inner_attrs = True
    # Each entry: [mod_name, brace_depth, header_tokens, accepts_inner_attrs]
    inline_mod_stack: list[list[Any]] = []
    pending_mod_outer_attrs: list[RustToken] = []

    def _pop_delim(expected_open: str) -> None:
        for idx in range(len(delim_stack) - 1, -1, -1):
            if delim_stack[idx] == expected_open:
                delim_stack.pop(idx)
                return

    i = 0
    while i < n:
        tok = tokens[i]

        # Inner attribute: `#![ ... ]`
        if (
            tok.kind == "PUNCT"
            and tok.text == "#"
            and i + 2 < n
            and tokens[i + 1].kind == "PUNCT"
            and tokens[i + 1].text == "!"
            and tokens[i + 2].kind == "PUNCT"
            and tokens[i + 2].text == "["
        ):
            pending_mod_outer_attrs = []
            close_idx = _find_matching_delim(tokens, i + 2, "[", "]")
            inner = tokens[i + 3 : close_idx]
            if is_test_only_cfg_attr(inner):
                for k in range(i, close_idx + 1):
                    _record_lines(test_lines, tokens[k])
                owns_closing_brace = False
                if brace_depth == 0 and file_accepts_inner_attrs:
                    _move_prod_tokens_to_test(file_inner_attr_tokens)
                    file_inner_attr_tokens.clear()
                    file_accepts_inner_attrs = False
                elif (
                    inline_mod_stack
                    and inline_mod_stack[-1][1] == brace_depth
                    and inline_mod_stack[-1][3]
                ):
                    _move_prod_tokens_to_test(inline_mod_stack[-1][2])
                    inline_mod_stack[-1][2].clear()
                    owns_closing_brace = True

                scope_start = close_idx + 1
                scope_end = scope_start
                rel_brace = 0
                while scope_end < n:
                    stok = tokens[scope_end]
                    if stok.kind == "PUNCT":
                        if stok.text == "{":
                            rel_brace += 1
                        elif stok.text == "}":
                            if rel_brace == 0 and brace_depth > 0:
                                break
                            rel_brace = max(0, rel_brace - 1)
                    scope_end += 1

                for k in range(scope_start, scope_end):
                    _record_lines(test_lines, tokens[k])
                _collect_external_mod_decls_in_range(
                    tokens,
                    scope_start,
                    scope_end,
                    [m[0] for m in inline_mod_stack],
                    mark_test_only=True,
                    out=external_mods,
                )

                if owns_closing_brace and scope_end < n:
                    _record_lines(test_lines, tokens[scope_end])
                    while inline_mod_stack and inline_mod_stack[-1][1] == brace_depth:
                        inline_mod_stack.pop()
                    _pop_delim("{")
                    brace_depth = max(0, brace_depth - 1)
                    i = scope_end + 1
                else:
                    i = scope_end
                continue

            attr_slice = tokens[i : close_idx + 1]
            for htok in attr_slice:
                _record_prod_token(htok)
            if brace_depth == 0 and file_accepts_inner_attrs:
                file_inner_attr_tokens.extend(attr_slice)
            elif (
                inline_mod_stack
                and inline_mod_stack[-1][1] == brace_depth
                and inline_mod_stack[-1][3]
            ):
                inline_mod_stack[-1][2].extend(attr_slice)
            i = close_idx + 1
            continue

        # Any non-inner-attribute token ends the current inner-attr prologue.
        if brace_depth == 0:
            file_accepts_inner_attrs = False
        if inline_mod_stack and inline_mod_stack[-1][1] == brace_depth:
            inline_mod_stack[-1][3] = False

        # Outer attribute run: one or more consecutive `#[ ... ]`
        if (
            tok.kind == "PUNCT"
            and tok.text == "#"
            and i + 1 < n
            and tokens[i + 1].kind == "PUNCT"
            and tokens[i + 1].text == "["
        ):
            attr_start = i
            j = i
            any_test_only = False
            path_override: str | None = None
            while (
                j + 1 < n
                and tokens[j].kind == "PUNCT"
                and tokens[j].text == "#"
                and tokens[j + 1].kind == "PUNCT"
                and tokens[j + 1].text == "["
            ):
                close_idx = _find_matching_delim(tokens, j + 1, "[", "]")
                inner_attr = tokens[j + 2 : close_idx]
                if is_test_only_cfg_attr(inner_attr):
                    any_test_only = True
                maybe_path = _extract_path_attr(inner_attr)
                if maybe_path is not None:
                    path_override = maybe_path
                j = close_idx + 1

            if any_test_only:
                pending_mod_outer_attrs = []
                in_container = (
                    brace_depth > 0 or paren_depth > 0 or bracket_depth > 0
                )
                item_end = _find_annotated_item_end(
                    tokens, j, in_container=in_container
                )
                for k in range(attr_start, item_end):
                    _record_lines(test_lines, tokens[k])
                cur_mods = [m[0] for m in inline_mod_stack]
                mod_hdr = _try_parse_mod_header(tokens, j, item_end)
                if mod_hdr is not None:
                    mod_name, delim, next_idx = mod_hdr
                    if delim == ";":
                        external_mods.append(
                            ExternalModDecl(
                                name=mod_name,
                                path_override=path_override,
                                enclosing_mods=tuple(cur_mods),
                                is_test_only=True,
                            )
                        )
                    else:
                        _collect_external_mod_decls_in_range(
                            tokens,
                            next_idx,
                            max(next_idx, item_end - 1),
                            cur_mods + [mod_name],
                            mark_test_only=True,
                            out=external_mods,
                        )
                i = item_end
                continue

            # Production attribute(s): record lines and advance past `[ ... ]`.
            for k in range(attr_start, j):
                _record_prod_token(tokens[k])
            pending_mod_outer_attrs = []
            if paren_depth == 0 and bracket_depth == 0:
                mod_hdr = _try_parse_mod_header(tokens, j, n)
                if mod_hdr is not None:
                    if mod_hdr[1] == ";":
                        external_mods.append(
                            ExternalModDecl(
                                name=mod_hdr[0],
                                path_override=path_override,
                                enclosing_mods=tuple(m[0] for m in inline_mod_stack),
                                is_test_only=False,
                            )
                        )
                    else:
                        pending_mod_outer_attrs = list(tokens[attr_start:j])
            i = j
            continue

        # Track unattributed out-of-line & inline module declarations in prod.
        if paren_depth == 0 and bracket_depth == 0:
            mod_hdr = _try_parse_mod_header(tokens, i, n)
            if mod_hdr is not None:
                mod_name, delim, next_idx = mod_hdr
                if delim == ";":
                    pending_mod_outer_attrs = []
                    # Avoid duplicate if already recorded via outer attribute.
                    already = (
                        bool(external_mods)
                        and external_mods[-1].name == mod_name
                        and external_mods[-1].enclosing_mods
                        == tuple(m[0] for m in inline_mod_stack)
                        and not external_mods[-1].is_test_only
                    )
                    if not already:
                        external_mods.append(
                            ExternalModDecl(
                                name=mod_name,
                                path_override=None,
                                enclosing_mods=tuple(m[0] for m in inline_mod_stack),
                                is_test_only=False,
                            )
                        )
                else:
                    header_tokens = list(pending_mod_outer_attrs)
                    pending_mod_outer_attrs = []
                    for k in range(i, next_idx):
                        _record_prod_token(tokens[k])
                        header_tokens.append(tokens[k])
                    brace_depth += 1
                    delim_stack.append("{")
                    inline_mod_stack.append([mod_name, brace_depth, header_tokens, True])
                    i = next_idx
                    continue

        pending_mod_outer_attrs = []

        # Regular production token.
        _record_prod_token(tok)

        if tok.kind == "PUNCT":
            ch = tok.text
            if ch == "{":
                brace_depth += 1
                delim_stack.append("{")
            elif ch == "}":
                while inline_mod_stack and inline_mod_stack[-1][1] == brace_depth:
                    inline_mod_stack.pop()
                _pop_delim("{")
                brace_depth = max(0, brace_depth - 1)
            elif ch == "(":
                paren_depth += 1
                delim_stack.append("(")
            elif ch == ")":
                _pop_delim("(")
                paren_depth = max(0, paren_depth - 1)
            elif ch == "[":
                bracket_depth += 1
                delim_stack.append("[")
            elif ch == "]":
                _pop_delim("[")
                bracket_depth = max(0, bracket_depth - 1)
            elif ch == ";" and (not delim_stack or delim_stack[-1] == "{"):
                depth0_semicolons[tok.line] = depth0_semicolons.get(tok.line, 0) + 1

        i += 1

    # Lines carrying any production token are counted as production lines;
    # test-only code lines exclude shared lines so counts partition cleanly.
    test_only_lines = test_lines - prod_lines
    sorted_prod_lines = sorted(prod_lines)
    prod_lengths = tuple(len(raw_lines[ln - 1]) for ln in sorted_prod_lines)

    findings: list[SemicolonFinding] = []
    max_semis = 0
    for ln, count in sorted(depth0_semicolons.items()):
        if count > max_semis:
            max_semis = count
        if count > semicolon_threshold:
            findings.append(
                SemicolonFinding(
                    file=rel_path,
                    line=ln,
                    semicolons=count,
                    text=raw_lines[ln - 1].strip(),
                )
            )

    return RustFileMetrics(
        rel_path=rel_path,
        raw_lines=len(raw_lines),
        prod_code_lines=len(prod_lines),
        test_code_lines=len(test_only_lines),
        prod_unsafe_lines=len(unsafe_lines),
        prod_line_lengths=prod_lengths,
        max_depth0_semicolons=max_semis,
        semicolon_findings=tuple(findings),
        external_mod_decls=tuple(external_mods),
    )


def _is_lean_prev_ident_char(source: str, idx: int) -> bool:
    if idx <= 0:
        return False
    prev = source[idx - 1]
    return prev.isalnum() or prev in ("_", "'")


def _try_lean_char_literal(source: str, quote_idx: int) -> int | None:
    """If `source[quote_idx:]` is a Lean char literal, return end index."""
    n = len(source)
    if quote_idx + 1 >= n:
        return None
    nxt = source[quote_idx + 1]
    if nxt == "\n" or nxt == "\r":
        return None
    if nxt == "\\":
        i = quote_idx + 2
        if i >= n:
            return None
        esc = source[i]
        i += 1
        if esc == "x":
            i = min(n, i + 2)
        elif esc == "u":
            i = min(n, i + 4)
        if i < n and source[i] == "'":
            return i + 1
        return None
    if nxt != "'" and quote_idx + 2 < n and source[quote_idx + 2] == "'":
        return quote_idx + 3
    return None


def _try_lean_raw_string(
    source: str, idx: int, line: int
) -> tuple[int, int] | None:
    """If `source[idx:]` starts a Lean 4 raw string (`r"..."`, `r#"..."#`), consume it."""
    if _is_lean_prev_ident_char(source, idx):
        return None
    n = len(source)
    if source[idx] != "r":
        return None
    p = idx + 1
    hashes = 0
    while p < n and source[p] == "#":
        hashes += 1
        p += 1
    if p >= n or source[p] != '"':
        return None
    i = p + 1
    closing = '"' + ("#" * hashes)
    close_len = len(closing)
    while i < n:
        if source[i] == '"' and source.startswith(closing, i):
            return i + close_len, line
        if source[i] == "\n":
            line += 1
        i += 1
    return n, line


def analyze_lean_source(source: str, rel_path: str = "<memory>") -> LeanFileMetrics:
    """Analyze a Lean 4 file, stripping `--` and nested `/- ... -/` comments."""
    raw_lines = _split_lf_lines(source)
    code_lines: set[int] = set()
    n = len(source)
    i = 0
    line = 1
    block_depth = 0

    while i < n:
        ch = source[i]

        if block_depth > 0:
            if ch == "/" and i + 1 < n and source[i + 1] == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and i + 1 < n and source[i + 1] == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                line += 1
            i += 1
            continue

        # Block comment open `/-` (includes `/--` and `/-!`)
        if ch == "/" and i + 1 < n and source[i + 1] == "-":
            block_depth = 1
            i += 2
            continue

        # Line comment `--`
        if ch == "-" and i + 1 < n and source[i + 1] == "-":
            nl = source.find("\n", i + 2)
            if nl == -1:
                break
            i = nl + 1
            line += 1
            continue

        # Raw string literal `r"..."` / `r#"..."#`
        if ch == "r":
            raw_res = _try_lean_raw_string(source, i, line)
            if raw_res is not None:
                end_i, end_line = raw_res
                for ln in range(line, end_line + 1):
                    if 1 <= ln <= len(raw_lines) and raw_lines[ln - 1].strip():
                        code_lines.add(ln)
                i = end_i
                line = end_line
                continue

        # String literal `"..."`
        if ch == '"':
            if 1 <= line <= len(raw_lines) and raw_lines[line - 1].strip():
                code_lines.add(line)
            i += 1
            while i < n:
                sc = source[i]
                if sc == "\\":
                    i += 1
                    if i < n:
                        if source[i] == "\n":
                            line += 1
                            if 1 <= line <= len(raw_lines) and raw_lines[line - 1].strip():
                                code_lines.add(line)
                        i += 1
                    continue
                if sc == '"':
                    i += 1
                    break
                if sc == "\n":
                    line += 1
                    if 1 <= line <= len(raw_lines) and raw_lines[line - 1].strip():
                        code_lines.add(line)
                i += 1
            continue

        # Guillemet-escaped Lean identifier `«...»`
        if ch == "«":
            if 1 <= line <= len(raw_lines) and raw_lines[line - 1].strip():
                code_lines.add(line)
            i += 1
            while i < n:
                gc = source[i]
                if gc == "»":
                    i += 1
                    break
                if gc == "\n":
                    line += 1
                    if 1 <= line <= len(raw_lines) and raw_lines[line - 1].strip():
                        code_lines.add(line)
                i += 1
            continue

        # Char literal vs prime in identifier (`x'`)
        if ch == "'" and not _is_lean_prev_ident_char(source, i):
            char_end = _try_lean_char_literal(source, i)
            if char_end is not None:
                code_lines.add(line)
                i = char_end
                continue

        if ch == "\n":
            line += 1
            i += 1
            continue
        if ch in (" ", "\t", "\r"):
            i += 1
            continue

        code_lines.add(line)
        i += 1

    sorted_lines = sorted(code_lines)
    lengths = tuple(len(raw_lines[ln - 1]) for ln in sorted_lines)
    return LeanFileMetrics(
        rel_path=rel_path,
        raw_lines=len(raw_lines),
        code_lines=len(code_lines),
        code_line_lengths=lengths,
    )


def compute_percentile(values: list[int], pct: float) -> int:
    """Return the deterministic nearest-rank percentile (0 when empty)."""
    if not values:
        return 0
    ordered = sorted(values)
    idx = max(0, min(len(ordered) - 1, math.ceil((pct / 100.0) * len(ordered)) - 1))
    return ordered[idx]


def _walk_regular_files(root: Path, suffix: str) -> list[Path]:
    """Walk `root` without following symlinks and return sorted regular files."""
    root_st = root.lstat()
    if stat.S_ISLNK(root_st.st_mode) or not stat.S_ISDIR(root_st.st_mode):
        raise ValueError(f"expected regular directory: {root}")

    def _on_error(err: OSError) -> None:
        raise ValueError(f"failed traversing {root}: {err}") from err

    found: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(
        root, followlinks=False, onerror=_on_error
    ):
        dirnames.sort()
        base = Path(dirpath)
        for name in dirnames:
            entry = base / name
            st = entry.lstat()
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"symlink or non-directory forbidden: {entry}")
        for name in sorted(filenames):
            if not name.endswith(suffix):
                continue
            entry = base / name
            st = entry.lstat()
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
                raise ValueError(f"symlink or non-regular file forbidden: {entry}")
            found.append(entry)
    found.sort()
    return found


def _read_regular_text(path: Path) -> str:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(path, flags)
    except OSError as exc:
        raise ValueError(f"expected regular file (non-symlink): {path}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"expected regular file: {path}")
        with os.fdopen(fd, "r", encoding="utf-8") as fh:
            fd = -1
            return fh.read()
    finally:
        if fd >= 0:
            os.close(fd)


def _parse_crate_manifest(manifest: dict[str, Any]) -> CrateManifest | None:
    """Parse non-dev dependencies and `[features]` from a `Cargo.toml` dict."""
    pkg_name = manifest.get("package", {}).get("name")
    if not isinstance(pkg_name, str):
        return None

    deps: list[ManifestDep] = []

    def _collect_table(table: Any) -> None:
        if not isinstance(table, dict):
            return
        for key, spec in table.items():
            if isinstance(spec, dict):
                pkg = spec.get("package") if isinstance(spec.get("package"), str) else key
                optional = bool(spec.get("optional", False))
                default_features = bool(
                    spec.get("default-features", spec.get("default_features", True))
                )
                raw_feats = spec.get("features", [])
                feats = tuple(f for f in raw_feats if isinstance(f, str))
                deps.append(
                    ManifestDep(
                        key=key,
                        package=pkg,
                        optional=optional,
                        default_features=default_features,
                        features=feats,
                    )
                )
            else:
                deps.append(
                    ManifestDep(
                        key=key,
                        package=key,
                        optional=False,
                        default_features=True,
                        features=(),
                    )
                )

    for section in ("dependencies", "build-dependencies"):
        _collect_table(manifest.get(section))
    target_table = manifest.get("target", {})
    if isinstance(target_table, dict):
        for target_cfg in target_table.values():
            if isinstance(target_cfg, dict):
                for section in ("dependencies", "build-dependencies"):
                    _collect_table(target_cfg.get(section))

    features_map: dict[str, tuple[str, ...]] = {}
    raw_features = manifest.get("features", {})
    if isinstance(raw_features, dict):
        for fname, items in raw_features.items():
            if isinstance(fname, str) and isinstance(items, list):
                features_map[fname] = tuple(x for x in items if isinstance(x, str))

    return CrateManifest(name=pkg_name, deps=tuple(deps), features=features_map)


def _resolve_active_deps(
    manifest: CrateManifest,
    requested_features: set[str],
    *,
    use_default_features: bool,
) -> tuple[list[ManifestDep], dict[str, set[str]], dict[str, bool]]:
    """Resolve active non-dev deps and downstream feature activations.

    Returns `(active_deps, extra_features_by_pkg, enable_default_by_pkg)`.
    """
    enabled_feats: set[str] = set(requested_features)
    if use_default_features and "default" in manifest.features:
        enabled_feats.add("default")

    optional_keys = {d.key for d in manifest.deps if d.optional}
    enabled_opt_keys: set[str] = set()
    weak_dep_feats: dict[str, set[str]] = {}
    strong_dep_feats: dict[str, set[str]] = {}

    # Seed any requested feature that names an implicit optional dependency.
    for f in list(enabled_feats):
        if f in optional_keys:
            enabled_opt_keys.add(f)

    # Compute transitive closure over `[features]` entries.
    queue = list(enabled_feats)
    seen_feats: set[str] = set()
    while queue:
        feat = queue.pop()
        if feat in seen_feats:
            continue
        seen_feats.add(feat)
        if feat in optional_keys:
            enabled_opt_keys.add(feat)
        for item in manifest.features.get(feat, ()):
            if item.startswith("dep:"):
                enabled_opt_keys.add(item[4:])
            elif "/" in item:
                dep_part, sub_feat = item.split("/", 1)
                if dep_part.endswith("?"):
                    dep_key = dep_part[:-1]
                    weak_dep_feats.setdefault(dep_key, set()).add(sub_feat)
                else:
                    dep_key = dep_part
                    if dep_key in manifest.features and dep_key not in seen_feats:
                        queue.append(dep_key)
                    if dep_key in optional_keys:
                        enabled_opt_keys.add(dep_key)
                    strong_dep_feats.setdefault(dep_key, set()).add(sub_feat)
            else:
                if item in manifest.features and item not in seen_feats:
                    queue.append(item)
                if item in optional_keys:
                    enabled_opt_keys.add(item)

    active_deps: list[ManifestDep] = []
    extra_feats_by_pkg: dict[str, set[str]] = {}
    enable_default_by_pkg: dict[str, bool] = {}

    for dep in manifest.deps:
        if dep.optional and dep.key not in enabled_opt_keys:
            continue
        active_deps.append(dep)
        pkg_feats = extra_feats_by_pkg.setdefault(dep.package, set())
        pkg_feats.update(dep.features)
        pkg_feats.update(strong_dep_feats.get(dep.key, ()))
        pkg_feats.update(weak_dep_feats.get(dep.key, ()))
        if dep.default_features:
            enable_default_by_pkg[dep.package] = True
        else:
            enable_default_by_pkg.setdefault(dep.package, False)

    return active_deps, extra_feats_by_pkg, enable_default_by_pkg


def _resolve_lock_dep(
    dep_str: str,
    by_name: dict[str, list[dict[str, Any]]],
) -> tuple[str, str, str | None]:
    """Resolve a `Cargo.lock` dependency entry string to `(name, version, source)`."""
    parts = dep_str.split()
    if not parts:
        raise ValueError("empty dependency entry in Cargo.lock")
    name = parts[0]
    candidates = by_name.get(name)
    if not candidates:
        raise ValueError(f"unresolved Cargo.lock dependency: {dep_str}")
    if len(candidates) == 1:
        pkg = candidates[0]
        return (pkg["name"], pkg["version"], pkg.get("source"))
    if len(parts) < 2:
        raise ValueError(f"ambiguous Cargo.lock dependency without version: {dep_str}")
    version = parts[1]
    version_matches = [p for p in candidates if p["version"] == version]
    if len(version_matches) == 1:
        pkg = version_matches[0]
        return (pkg["name"], pkg["version"], pkg.get("source"))
    if len(parts) >= 3:
        raw_source = " ".join(parts[2:])
        if raw_source.startswith("(") and raw_source.endswith(")"):
            raw_source = raw_source[1:-1]
        for pkg in version_matches:
            if pkg.get("source") == raw_source:
                return (pkg["name"], pkg["version"], pkg.get("source"))
    raise ValueError(f"could not uniquely resolve Cargo.lock dependency: {dep_str}")


def analyze_cargo_closures(repo_root: Path) -> dict[str, Any]:
    """Compute external Cargo crate closure counts from `Cargo.lock` + manifests.

    First-party `trusted/*/Cargo.toml` edges honor `optional = true`,
    `default-features`, and `[features]` activation; transitive edges among
    external crates follow `Cargo.lock` (a lockfile-reachable upper bound).
    """
    lock_path = repo_root / "Cargo.lock"
    if not lock_path.exists() and not lock_path.is_symlink():
        return {
            "cargo_lock_present": False,
            "closure_scope": (
                "feature_aware_trusted_manifests_with_lockfile_upper_bound_"
                "for_external_crates"
            ),
            "workspace_lock": {
                "workspace_packages": 0,
                "external_packages": 0,
                "external_unique_names": 0,
            },
            "cargo_anneal": None,
            "trusted_crates": {},
            "trusted_union": {
                "external_packages": 0,
                "external_unique_names": 0,
            },
        }

    lock_data = tomllib.loads(_read_regular_text(lock_path))
    packages: list[dict[str, Any]] = lock_data.get("package", [])

    by_name: dict[str, list[dict[str, Any]]] = {}
    by_key: dict[tuple[str, str, str | None], dict[str, Any]] = {}
    workspace_pkgs: dict[str, tuple[str, str, str | None]] = {}
    external_keys: set[tuple[str, str, str | None]] = set()

    for pkg in packages:
        key = (pkg["name"], pkg["version"], pkg.get("source"))
        by_name.setdefault(pkg["name"], []).append(pkg)
        by_key[key] = pkg
        if pkg.get("source") is None:
            workspace_pkgs[pkg["name"]] = key
        else:
            external_keys.add(key)

    # Read manifests for each `trusted/*/Cargo.toml` crate.
    trusted_dir = repo_root / "trusted"
    trusted_manifests: dict[str, CrateManifest] = {}
    if trusted_dir.exists() or trusted_dir.is_symlink():
        if trusted_dir.is_symlink() or not trusted_dir.is_dir():
            raise ValueError(f"symlink or non-directory forbidden: {trusted_dir}")
        for entry in sorted(trusted_dir.iterdir()):
            if entry.is_symlink():
                raise ValueError(f"symlink forbidden under trusted/: {entry}")
            if not entry.is_dir():
                continue
            manifest_path = entry / "Cargo.toml"
            if manifest_path.exists() or manifest_path.is_symlink():
                parsed = _parse_crate_manifest(
                    tomllib.loads(_read_regular_text(manifest_path))
                )
                if parsed is not None:
                    trusted_manifests[parsed.name] = parsed

    def _compute_closure(
        root_name: str, *, include_dev_for_trusted: bool
    ) -> tuple[set[tuple[str, str, str | None]], list[str]]:
        root_key = workspace_pkgs.get(root_name)
        if root_key is None:
            raise ValueError(f"workspace package {root_name!r} not found in Cargo.lock")

        if include_dev_for_trusted:
            visited: set[tuple[str, str, str | None]] = set()
            stack: list[tuple[str, str, str | None]] = [root_key]
            while stack:
                key = stack.pop()
                if key in visited:
                    continue
                visited.add(key)
                for dep_str in by_key[key].get("dependencies", []):
                    dep_key = _resolve_lock_dep(dep_str, by_name)
                    if dep_key not in visited:
                        stack.append(dep_key)
            return {k for k in visited if k[2] is not None}, []

        # Fixed-point feature propagation across `trusted/` crates, then
        # lockfile reachability across external crates.
        crate_feats: dict[str, set[str]] = {root_name: set()}
        crate_defaults: dict[str, bool] = {root_name: True}
        changed = True
        root_direct_pkgs: list[str] = []
        active_by_trusted: dict[str, set[str]] = {}
        while changed:
            changed = False
            for cname in list(crate_feats):
                manifest = trusted_manifests.get(cname)
                if manifest is None:
                    continue
                active, extra_feats, enable_defs = _resolve_active_deps(
                    manifest,
                    crate_feats[cname],
                    use_default_features=crate_defaults.get(cname, False),
                )
                pkg_set = {d.package for d in active}
                active_by_trusted[cname] = pkg_set
                if cname == root_name:
                    root_direct_pkgs = sorted(pkg_set)
                for dep_pkg in pkg_set:
                    if dep_pkg not in trusted_manifests:
                        continue
                    prev_feats = crate_feats.get(dep_pkg)
                    new_feats = extra_feats.get(dep_pkg, set())
                    want_def = enable_defs.get(dep_pkg, False)
                    if prev_feats is None:
                        crate_feats[dep_pkg] = set(new_feats)
                        crate_defaults[dep_pkg] = want_def
                        changed = True
                    else:
                        if not new_feats.issubset(prev_feats):
                            prev_feats.update(new_feats)
                            changed = True
                        if want_def and not crate_defaults.get(dep_pkg, False):
                            crate_defaults[dep_pkg] = True
                            changed = True

        visited_ext: set[tuple[str, str, str | None]] = set()
        stack_keys: list[tuple[str, str, str | None]] = [root_key]
        visited_all: set[tuple[str, str, str | None]] = set()
        while stack_keys:
            key = stack_keys.pop()
            if key in visited_all:
                continue
            visited_all.add(key)
            if key[2] is not None:
                visited_ext.add(key)
            allowed = (
                active_by_trusted.get(key[0])
                if key[2] is None and key[0] in trusted_manifests
                else None
            )
            for dep_str in by_key[key].get("dependencies", []):
                dep_name = dep_str.split()[0]
                if allowed is not None and dep_name not in allowed:
                    continue
                dep_key = _resolve_lock_dep(dep_str, by_name)
                if dep_key not in visited_all:
                    stack_keys.append(dep_key)
        return visited_ext, root_direct_pkgs

    trusted_crate_closures: dict[str, dict[str, Any]] = {}
    trusted_union: set[tuple[str, str, str | None]] = set()
    for crate_name in sorted(trusted_manifests):
        if crate_name not in workspace_pkgs:
            continue
        non_dev_ext, direct_active = _compute_closure(
            crate_name, include_dev_for_trusted=False
        )
        all_lock_ext, _ = _compute_closure(crate_name, include_dev_for_trusted=True)
        trusted_union.update(non_dev_ext)
        trusted_crate_closures[crate_name] = {
            "external_packages": len(non_dev_ext),
            "external_unique_names": len({k[0] for k in non_dev_ext}),
            "all_lock_dependencies_external_packages": len(all_lock_ext),
            "direct_non_dev_dependencies": direct_active,
        }

    return {
        "cargo_lock_present": True,
        "closure_scope": (
            "feature_aware_trusted_manifests_with_lockfile_upper_bound_"
            "for_external_crates"
        ),
        "workspace_lock": {
            "workspace_packages": len(workspace_pkgs),
            "external_packages": len(external_keys),
            "external_unique_names": len({k[0] for k in external_keys}),
        },
        "cargo_anneal": trusted_crate_closures.get("cargo-anneal"),
        "trusted_crates": trusted_crate_closures,
        "trusted_union": {
            "external_packages": len(trusted_union),
            "external_unique_names": len({k[0] for k in trusted_union}),
        },
    }


def _resolve_external_mod_file(
    declaring_file: Path,
    decl: ExternalModDecl,
    src_root: Path,
    crate_file_set: set[Path],
) -> Path | None:
    """Resolve an out-of-line `mod NAME;` declaration to a file in `src_root`."""
    if declaring_file.name in ("lib.rs", "main.rs", "mod.rs"):
        base_dir = declaring_file.parent
    else:
        base_dir = declaring_file.parent / declaring_file.stem

    nested_dir = base_dir
    for mod_part in decl.enclosing_mods:
        nested_dir = nested_dir / mod_part

    candidates: list[Path] = []
    if decl.path_override is not None:
        if nested_dir != declaring_file.parent:
            candidates.append(nested_dir / decl.path_override)
        candidates.append(declaring_file.parent / decl.path_override)
    else:
        candidates.append(nested_dir / f"{decl.name}.rs")
        candidates.append(nested_dir / decl.name / "mod.rs")

    resolved_src_root = src_root.resolve()
    for cand in candidates:
        if cand.is_symlink():
            raise ValueError(f"symlink forbidden in module path: {cand}")
        if cand.exists():
            resolved = cand.resolve()
            try:
                resolved.relative_to(resolved_src_root)
            except ValueError:
                continue
            if resolved in crate_file_set:
                return resolved
    return None


def collect_tcb_metrics(
    repo_root: Path,
    *,
    semicolon_threshold: int = DEFAULT_SEMICOLON_THRESHOLD,
    include_files: bool = False,
) -> dict[str, Any]:
    """Collect read-only TCB LOC, clarity, and Cargo closure telemetry."""
    repo_root = repo_root.resolve()
    trusted_dir = repo_root / "trusted"
    if not trusted_dir.exists() or trusted_dir.is_symlink() or not trusted_dir.is_dir():
        raise ValueError(f"missing trusted/ directory under {repo_root}")

    # 1. Rust crates under `trusted/*/src` and `trusted/*/build.rs` scripts
    rust_crates: dict[str, dict[str, Any]] = {}
    rust_build_scripts: dict[str, dict[str, Any]] = {}
    rust_files_report: list[dict[str, Any]] = []
    rust_all_lengths: list[int] = []
    all_semicolon_findings: list[SemicolonFinding] = []
    rust_max_depth0_semis = 0

    rust_totals = {
        "files": 0,
        "raw_lines": 0,
        "prod_code_lines": 0,
        "test_code_lines": 0,
        "prod_unsafe_lines": 0,
    }
    build_script_totals = {
        "files": 0,
        "raw_lines": 0,
        "prod_code_lines": 0,
        "test_code_lines": 0,
        "prod_unsafe_lines": 0,
    }

    for entry in sorted(trusted_dir.iterdir()):
        if entry.is_symlink():
            raise ValueError(f"symlink forbidden under trusted/: {entry}")
        if not entry.is_dir():
            continue
        src_dir = entry / "src"
        if src_dir.exists() or src_dir.is_symlink():
            crate_key = f"trusted/{entry.name}/src"
            crate_files = _walk_regular_files(src_dir, ".rs")
            resolved_files = [fp.resolve() for fp in crate_files]
            crate_file_set = set(resolved_files)
            raw_sources: dict[Path, str] = {}
            initial_metrics: dict[Path, RustFileMetrics] = {}
            for fp, rfp in zip(crate_files, resolved_files):
                rel = fp.relative_to(repo_root).as_posix()
                src_text = _read_regular_text(fp)
                raw_sources[rfp] = src_text
                initial_metrics[rfp] = analyze_rust_source(
                    src_text,
                    rel_path=rel,
                    semicolon_threshold=semicolon_threshold,
                )

            # Propagate `#[cfg(test)] mod NAME;` across out-of-line files,
            # while never excluding any file reachable via a production `mod`
            # edge from a crate entry point (or dual-mounted in production).
            prod_edges: dict[Path, set[Path]] = {rfp: set() for rfp in resolved_files}
            test_edges: dict[Path, set[Path]] = {rfp: set() for rfp in resolved_files}
            incoming_any: set[Path] = set()
            for rfp, fm in initial_metrics.items():
                for decl in fm.external_mod_decls:
                    target = _resolve_external_mod_file(
                        rfp, decl, src_dir, crate_file_set
                    )
                    if target is None:
                        continue
                    incoming_any.add(target)
                    if decl.is_test_only:
                        test_edges[rfp].add(target)
                    else:
                        prod_edges[rfp].add(target)

            # Crate entry points (`lib.rs`, `main.rs`, `bin/*.rs`) and any
            # file with zero incoming `mod` edges are production roots.
            resolved_src = src_dir.resolve()
            prod_mounted_files: set[Path] = set()
            prod_queue: list[Path] = []
            for rfp in resolved_files:
                rel_in_src = rfp.relative_to(resolved_src).parts
                is_entry = (
                    rel_in_src in (("lib.rs",), ("main.rs",))
                    or (len(rel_in_src) >= 2 and rel_in_src[0] == "bin")
                )
                if is_entry or rfp not in incoming_any:
                    prod_mounted_files.add(rfp)
                    prod_queue.append(rfp)
            while prod_queue:
                cur_file = prod_queue.pop()
                for target in prod_edges[cur_file]:
                    if target not in prod_mounted_files:
                        prod_mounted_files.add(target)
                        prod_queue.append(target)

            test_only_files: set[Path] = set()
            mod_queue: list[Path] = []
            for rfp in resolved_files:
                for target in test_edges[rfp]:
                    if target not in prod_mounted_files and target not in test_only_files:
                        test_only_files.add(target)
                        mod_queue.append(target)
            while mod_queue:
                cur_file = mod_queue.pop()
                for target in prod_edges[cur_file] | test_edges[cur_file]:
                    if target not in prod_mounted_files and target not in test_only_files:
                        test_only_files.add(target)
                        mod_queue.append(target)

            crate_summary = {
                "files": len(crate_files),
                "raw_lines": 0,
                "prod_code_lines": 0,
                "test_code_lines": 0,
                "prod_unsafe_lines": 0,
            }
            for fp, rfp in zip(crate_files, resolved_files):
                if rfp in test_only_files:
                    rel = fp.relative_to(repo_root).as_posix()
                    fm = analyze_rust_source(
                        raw_sources[rfp],
                        rel_path=rel,
                        semicolon_threshold=semicolon_threshold,
                        force_test_only=True,
                    )
                else:
                    fm = initial_metrics[rfp]
                crate_summary["raw_lines"] += fm.raw_lines
                crate_summary["prod_code_lines"] += fm.prod_code_lines
                crate_summary["test_code_lines"] += fm.test_code_lines
                crate_summary["prod_unsafe_lines"] += fm.prod_unsafe_lines
                rust_all_lengths.extend(fm.prod_line_lengths)
                if fm.max_depth0_semicolons > rust_max_depth0_semis:
                    rust_max_depth0_semis = fm.max_depth0_semicolons
                all_semicolon_findings.extend(fm.semicolon_findings)
                if include_files:
                    rust_files_report.append(
                        {
                            "file": fm.rel_path,
                            "raw_lines": fm.raw_lines,
                            "prod_code_lines": fm.prod_code_lines,
                            "test_code_lines": fm.test_code_lines,
                            "prod_unsafe_lines": fm.prod_unsafe_lines,
                            "max_depth0_semicolons": fm.max_depth0_semicolons,
                        }
                    )
            rust_crates[crate_key] = crate_summary
            for k in rust_totals:
                rust_totals[k] += crate_summary[k]

        build_rs = entry / "build.rs"
        if build_rs.exists() or build_rs.is_symlink():
            rel = build_rs.relative_to(repo_root).as_posix()
            fm = analyze_rust_source(
                _read_regular_text(build_rs),
                rel_path=rel,
                semicolon_threshold=semicolon_threshold,
            )
            script_summary = {
                "files": 1,
                "raw_lines": fm.raw_lines,
                "prod_code_lines": fm.prod_code_lines,
                "test_code_lines": fm.test_code_lines,
                "prod_unsafe_lines": fm.prod_unsafe_lines,
            }
            rust_build_scripts[rel] = script_summary
            for k in build_script_totals:
                build_script_totals[k] += script_summary[k]
            rust_all_lengths.extend(fm.prod_line_lengths)
            if fm.max_depth0_semicolons > rust_max_depth0_semis:
                rust_max_depth0_semis = fm.max_depth0_semicolons
            all_semicolon_findings.extend(fm.semicolon_findings)
            if include_files:
                rust_files_report.append(
                    {
                        "file": fm.rel_path,
                        "raw_lines": fm.raw_lines,
                        "prod_code_lines": fm.prod_code_lines,
                        "test_code_lines": fm.test_code_lines,
                        "prod_unsafe_lines": fm.prod_unsafe_lines,
                        "max_depth0_semicolons": fm.max_depth0_semicolons,
                    }
                )

    # 2. Lean files under `trusted/lean/`, `trusted/audit/`, and
    # `trusted/correspondence/`
    lean_dirs: dict[str, dict[str, Any]] = {}
    lean_files_report: list[dict[str, Any]] = []
    lean_all_lengths: list[int] = []
    lean_totals = {
        "files": 0,
        "raw_lines": 0,
        "prod_code_lines": 0,
    }

    for rel_dir in LEAN_TRUSTED_DIRS:
        dir_path = repo_root / rel_dir
        if not dir_path.exists() and not dir_path.is_symlink():
            lean_dirs[rel_dir] = {"files": 0, "raw_lines": 0, "prod_code_lines": 0}
            continue
        lfiles = _walk_regular_files(dir_path, ".lean")
        dir_summary = {
            "files": len(lfiles),
            "raw_lines": 0,
            "prod_code_lines": 0,
        }
        for fp in lfiles:
            rel = fp.relative_to(repo_root).as_posix()
            lm = analyze_lean_source(_read_regular_text(fp), rel_path=rel)
            dir_summary["raw_lines"] += lm.raw_lines
            dir_summary["prod_code_lines"] += lm.code_lines
            lean_all_lengths.extend(lm.code_line_lengths)
            if include_files:
                lean_files_report.append(
                    {
                        "file": lm.rel_path,
                        "raw_lines": lm.raw_lines,
                        "prod_code_lines": lm.code_lines,
                    }
                )
        lean_dirs[rel_dir] = dir_summary
        for k in lean_totals:
            lean_totals[k] += dir_summary[k]

    # 3. Clarity telemetry
    combined_lengths = rust_all_lengths + lean_all_lengths
    clarity = {
        "semicolon_density_threshold": semicolon_threshold,
        "semicolon_density_rule": "paren_bracket_depth_0_excluding_braces",
        "max_depth0_semicolons_per_line": rust_max_depth0_semis,
        "semicolon_density_violations": len(all_semicolon_findings),
        "semicolon_density_findings": [
            {
                "file": f.file,
                "line": f.line,
                "semicolons": f.semicolons,
                "text": f.text,
            }
            for f in all_semicolon_findings
        ],
        "rust_prod_line_length_p99": compute_percentile(rust_all_lengths, 99.0),
        "rust_prod_line_length_max": max(rust_all_lengths, default=0),
        "lean_prod_line_length_p99": compute_percentile(lean_all_lengths, 99.0),
        "lean_prod_line_length_max": max(lean_all_lengths, default=0),
        "combined_prod_line_length_p99": compute_percentile(combined_lengths, 99.0),
        "combined_prod_line_length_max": max(combined_lengths, default=0),
    }

    # 4. External Cargo crate closure
    cargo = analyze_cargo_closures(repo_root)

    report: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "totals": {
            "trusted_raw_lines": (
                rust_totals["raw_lines"]
                + build_script_totals["raw_lines"]
                + lean_totals["raw_lines"]
            ),
            "trusted_prod_code_lines": (
                rust_totals["prod_code_lines"]
                + build_script_totals["prod_code_lines"]
                + lean_totals["prod_code_lines"]
            ),
            "rust_prod_code_lines": rust_totals["prod_code_lines"],
            "rust_test_code_lines": rust_totals["test_code_lines"],
            "rust_prod_unsafe_lines": rust_totals["prod_unsafe_lines"],
            "rust_build_script_prod_code_lines": build_script_totals["prod_code_lines"],
            "rust_build_script_prod_unsafe_lines": build_script_totals["prod_unsafe_lines"],
            "lean_prod_code_lines": lean_totals["prod_code_lines"],
        },
        "rust": {
            "totals": rust_totals,
            "crates": rust_crates,
            "build_script_totals": build_script_totals,
            "build_scripts": rust_build_scripts,
        },
        "lean": {
            "totals": lean_totals,
            "directories": lean_dirs,
        },
        "clarity": clarity,
        "cargo": cargo,
    }
    if include_files:
        report["rust"]["files"] = rust_files_report
        report["lean"]["files"] = lean_files_report
    return report


def format_table(report: dict[str, Any]) -> str:
    """Format a TCB metrics report as a compact human-readable table."""
    totals = report["totals"]
    clarity = report["clarity"]
    cargo = report["cargo"]

    lines: list[str] = []
    lines.append("Anneal First-Party `trusted/` TCB Metrics (Read-Only)")
    lines.append("=" * 68)
    lines.append(
        "Scope: trusted/*/src, trusted/*/build.rs, "
        "trusted/{lean,audit,correspondence} (excludes vendor/ and ci/)"
    )
    lines.append(
        f"Total trusted prod LOC : {totals['trusted_prod_code_lines']:,} "
        f"(raw: {totals['trusted_raw_lines']:,})"
    )
    lines.append(
        f"  Rust src prod LOC    : {totals['rust_prod_code_lines']:,} "
        f"(test-only code LOC: {totals['rust_test_code_lines']:,}, "
        f"prod unsafe lines: {totals['rust_prod_unsafe_lines']:,})"
    )
    lines.append(
        f"  Rust build.rs LOC    : {totals['rust_build_script_prod_code_lines']:,} "
        f"(prod unsafe lines: {totals['rust_build_script_prod_unsafe_lines']:,})"
    )
    lines.append(f"  Lean prod LOC        : {totals['lean_prod_code_lines']:,}")
    lines.append("")

    lines.append("Rust Crates (`trusted/*/src`, item-level #[cfg(test)] excluded):")
    lines.append(
        f"  {'Crate':<32} {'Files':>5} {'Raw':>8} {'Prod LOC':>9} {'Test LOC':>9} {'Unsafe':>7}"
    )
    lines.append("  " + "-" * 74)
    for crate_key, info in report["rust"]["crates"].items():
        lines.append(
            f"  {crate_key:<32} {info['files']:>5} {info['raw_lines']:>8,} "
            f"{info['prod_code_lines']:>9,} {info['test_code_lines']:>9,} "
            f"{info['prod_unsafe_lines']:>7,}"
        )
    if report["rust"].get("build_scripts"):
        lines.append("")
        lines.append("Rust Build Scripts (`trusted/*/build.rs`):")
        lines.append(
            f"  {'Script':<32} {'Files':>5} {'Raw':>8} {'Prod LOC':>9} {'Test LOC':>9} {'Unsafe':>7}"
        )
        lines.append("  " + "-" * 74)
        for script_key, info in report["rust"]["build_scripts"].items():
            lines.append(
                f"  {script_key:<32} {info['files']:>5} {info['raw_lines']:>8,} "
                f"{info['prod_code_lines']:>9,} {info['test_code_lines']:>9,} "
                f"{info['prod_unsafe_lines']:>7,}"
            )
    lines.append("")

    lines.append("Lean Trees (nested `/- ... -/` and `--` comments excluded):")
    lines.append(f"  {'Directory':<32} {'Files':>5} {'Raw':>8} {'Prod LOC':>9}")
    lines.append("  " + "-" * 58)
    for dir_key, info in report["lean"]["directories"].items():
        lines.append(
            f"  {dir_key:<32} {info['files']:>5} {info['raw_lines']:>8,} "
            f"{info['prod_code_lines']:>9,}"
        )
    lines.append("")

    lines.append("Clarity Telemetry (Read-Only):")
    lines.append(
        f"  Depth-0 `;` (> {clarity['semicolon_density_threshold']}/line, "
        f"`(...)`/`[...]` only, excl. `{{...}}`): "
        f"{clarity['semicolon_density_violations']} findings "
        f"(max {clarity['max_depth0_semicolons_per_line']}/line)"
    )
    lines.append(
        f"  Code line length p99 / max : "
        f"Rust {clarity['rust_prod_line_length_p99']} / {clarity['rust_prod_line_length_max']}, "
        f"Lean {clarity['lean_prod_line_length_p99']} / {clarity['lean_prod_line_length_max']}, "
        f"Combined {clarity['combined_prod_line_length_p99']} / {clarity['combined_prod_line_length_max']}"
    )
    for finding in clarity["semicolon_density_findings"][:10]:
        lines.append(
            f"    - {finding['file']}:{finding['line']} "
            f"({finding['semicolons']} depth-0 `;`): {finding['text'][:80]}"
        )
    lines.append("")

    lines.append(
        "External Cargo Crate Closures "
        "(Cargo.lock upper bound; feature-aware for trusted/):"
    )
    if not cargo["cargo_lock_present"]:
        lines.append("  Cargo.lock not found.")
    else:
        ws = cargo["workspace_lock"]
        lines.append(
            f"  Workspace Cargo.lock : {ws['external_packages']} external pkg versions "
            f"({ws['external_unique_names']} unique names; "
            f"{ws['workspace_packages']} workspace pkgs)"
        )
        ca = cargo["cargo_anneal"]
        if ca is not None:
            lines.append(
                f"  cargo-anneal closure : {ca['external_packages']} external pkg versions "
                f"({ca['external_unique_names']} unique names; "
                f"{len(ca['direct_non_dev_dependencies'])} direct non-dev deps)"
            )
        tu = cargo["trusted_union"]
        lines.append(
            f"  All trusted/ union   : {tu['external_packages']} external pkg versions "
            f"({tu['external_unique_names']} unique names)"
        )
        for crate_name, info in cargo["trusted_crates"].items():
            lines.append(
                f"    - {crate_name:<24} : {info['external_packages']:>3} external pkg versions "
                f"({info['external_unique_names']:>3} unique names)"
            )

    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Read-only item-level TCB metrics and clarity reporter for trusted/."
        )
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[1],
        help="Path to the repository root (defaults to parent of ci/).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit structured JSON telemetry to stdout instead of a table.",
    )
    parser.add_argument(
        "--include-files",
        action="store_true",
        help="Include per-file metrics in JSON output.",
    )
    parser.add_argument(
        "--semicolon-threshold",
        type=int,
        default=DEFAULT_SEMICOLON_THRESHOLD,
        help="Report production Rust lines with strictly more than N depth-0 semicolons (default: 2).",
    )
    args = parser.parse_args(argv)
    if args.semicolon_threshold < 0:
        parser.error("--semicolon-threshold must be non-negative")

    report = collect_tcb_metrics(
        args.repo_root,
        semicolon_threshold=args.semicolon_threshold,
        include_files=args.include_files,
    )
    if args.json:
        sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    else:
        sys.stdout.write(format_table(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
