#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""On-demand generator for `docs/generated/mir_coverage.md`.

Programmatically extracts the supported MIR coverage matrix from:
- `trusted/lean/Trusted/MirAst/*.lean` (Lean AST inductive constructors),
- `trusted/rustc-capture/src/ir/*.rs` (Rust capture IR enum variants), and
- `trusted/locks/cartridges.lock.json` (cartridge stability and toolchain pins).

This script is intentionally on-demand / docs-publish only and is NOT wired
into synchronous per-PR lockstep CI checks.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import sys
import tempfile
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUTPUT_REL = Path("docs/generated/mir_coverage.md")

LEAN_TOP_LEVEL_KW_RE = re.compile(
    r"^(?:public\s+|private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(?:inductive|structure|def|theorem|lemma|abbrev|class|instance|axiom|opaque|"
    r"namespace|section|end|mutual|deriving|variable|universe|open|export|attribute|"
    r"set_option|#|@\[)"
)
LEAN_INDUCTIVE_HEADER_RE = re.compile(
    r"^(?:(?:public|private|protected)\s+)?inductive\s+([A-Za-z_][A-Za-z0-9_]*)\b"
)
RUST_ENUM_HEADER_RE = re.compile(
    r"^(?:pub(?:\([^)]*\))?\s+)?enum\s+([A-Za-z_][A-Za-z0-9_]*)\b"
)
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*")


@dataclass(frozen=True)
class MatrixPairSpec:
    section: str
    label: str
    lean_file: str
    lean_type: str
    rust_file: str | None
    rust_enum: str | None
    rust_aliases: tuple[tuple[str, str], ...] = ()


MATRIX_PAIRS: tuple[MatrixPairSpec, ...] = (
    MatrixPairSpec(
        section="Types and Layouts",
        label="MIR Types",
        lean_file="trusted/lean/Trusted/MirAst/Types.lean",
        lean_type="MirTy",
        rust_file="trusted/rustc-capture/src/ir/types.rs",
        rust_enum="Ty",
    ),
    MatrixPairSpec(
        section="Types and Layouts",
        label="Integer Widths",
        lean_file="trusted/lean/Trusted/MirAst/Types.lean",
        lean_type="IntWidth",
        rust_file="trusted/rustc-capture/src/ir/types.rs",
        rust_enum="IntWidth",
    ),
    MatrixPairSpec(
        section="Types and Layouts",
        label="Float Widths",
        lean_file="trusted/lean/Trusted/MirAst/Types.lean",
        lean_type="FloatWidth",
        rust_file="trusted/rustc-capture/src/ir/types.rs",
        rust_enum="FloatWidth",
    ),
    MatrixPairSpec(
        section="Types and Layouts",
        label="Enum Tag Representations",
        lean_file="trusted/lean/Trusted/MirAst/Types.lean",
        lean_type="EnumTagRepr",
        rust_file="trusted/rustc-capture/src/ir/types.rs",
        rust_enum="EnumTagRepr",
    ),
    MatrixPairSpec(
        section="Types and Layouts",
        label="ADT Tag Encodings",
        lean_file="trusted/lean/Trusted/MirAst/Types.lean",
        lean_type="AdtTagEncoding",
        rust_file="trusted/rustc-capture/src/ir/types.rs",
        rust_enum="AdtTagEncoding",
    ),
    MatrixPairSpec(
        section="Places, Operands, and Constants",
        label="Place Projections",
        lean_file="trusted/lean/Trusted/MirAst/Places.lean",
        lean_type="ProjectionElem",
        rust_file="trusted/rustc-capture/src/ir/rvalues.rs",
        rust_enum="PlaceElem",
    ),
    MatrixPairSpec(
        section="Places, Operands, and Constants",
        label="Operands",
        lean_file="trusted/lean/Trusted/MirAst/Places.lean",
        lean_type="Operand",
        rust_file="trusted/rustc-capture/src/ir/rvalues.rs",
        rust_enum="Operand",
    ),
    MatrixPairSpec(
        section="Places, Operands, and Constants",
        label="Constant Literals",
        lean_file="trusted/lean/Trusted/MirAst/Places.lean",
        lean_type="ConstLit",
        rust_file="trusted/rustc-capture/src/ir/types.rs",
        rust_enum="ConstLit",
    ),
    MatrixPairSpec(
        section="Operators and Rvalues",
        label="Rvalues",
        lean_file="trusted/lean/Trusted/MirAst/Rvalues.lean",
        lean_type="Rvalue",
        rust_file="trusted/rustc-capture/src/ir/rvalues.rs",
        rust_enum="Rvalue",
        rust_aliases=(("Binary", "binaryOp"), ("Unary", "unaryOp")),
    ),
    MatrixPairSpec(
        section="Operators and Rvalues",
        label="Binary Operators",
        lean_file="trusted/lean/Trusted/MirAst/Rvalues.lean",
        lean_type="BinOp",
        rust_file="trusted/rustc-capture/src/ir/rvalues.rs",
        rust_enum="BinOp",
    ),
    MatrixPairSpec(
        section="Operators and Rvalues",
        label="Unary Operators",
        lean_file="trusted/lean/Trusted/MirAst/Rvalues.lean",
        lean_type="UnOp",
        rust_file="trusted/rustc-capture/src/ir/rvalues.rs",
        rust_enum="UnOp",
    ),
    MatrixPairSpec(
        section="Operators and Rvalues",
        label="Cast Kinds",
        lean_file="trusted/lean/Trusted/MirAst/Rvalues.lean",
        lean_type="CastKind",
        rust_file="trusted/rustc-capture/src/ir/rvalues.rs",
        rust_enum="CastKind",
    ),
    MatrixPairSpec(
        section="Statements and Control Flow",
        label="Statements",
        lean_file="trusted/lean/Trusted/MirAst/Statements.lean",
        lean_type="StatementKind",
        rust_file="trusted/rustc-capture/src/ir/rvalues.rs",
        rust_enum="Statement",
    ),
    MatrixPairSpec(
        section="Statements and Control Flow",
        label="Terminators",
        lean_file="trusted/lean/Trusted/MirAst/Terminators.lean",
        lean_type="TerminatorKind",
        rust_file="trusted/rustc-capture/src/ir/terminators.rs",
        rust_enum="Terminator",
        rust_aliases=(("Ret", "return_"),),
    ),
    MatrixPairSpec(
        section="Statements and Control Flow",
        label="Assert Kinds",
        lean_file="trusted/lean/Trusted/MirAst/Terminators.lean",
        lean_type="AssertKind",
        rust_file="trusted/rustc-capture/src/ir/terminators.rs",
        rust_enum="AssertKind",
    ),
    MatrixPairSpec(
        section="Statements and Control Flow",
        label="Unwind Actions",
        lean_file="trusted/lean/Trusted/MirAst/Terminators.lean",
        lean_type="UnwindAction",
        rust_file="trusted/rustc-capture/src/ir/terminators.rs",
        rust_enum="UnwindAction",
    ),
    MatrixPairSpec(
        section="Statements and Control Flow",
        label="ABI Kinds",
        lean_file="trusted/lean/Trusted/MirAst/Body.lean",
        lean_type="AbiKind",
        rust_file="trusted/rustc-capture/src/ir/terminators.rs",
        rust_enum="AbiKind",
    ),
    MatrixPairSpec(
        section="Modeled Core and Sysroot Calls",
        label="Core Call Operations",
        lean_file="trusted/lean/Trusted/MirAst/Terminators.lean",
        lean_type="CoreCallOp",
        rust_file="trusted/rustc-capture/src/ir/terminators.rs",
        rust_enum="CoreCallOp",
    ),
    MatrixPairSpec(
        section="Modeled Core and Sysroot Calls",
        label="Sysroot Numeric Call Kinds",
        lean_file="trusted/lean/Trusted/MirAst/Terminators.lean",
        lean_type="SysrootNumKind",
        rust_file="trusted/rustc-capture/src/ir/terminators.rs",
        rust_enum="SysrootNumKind",
    ),
    MatrixPairSpec(
        section="Modeled Core and Sysroot Calls",
        label="Call Dispatch Modes",
        lean_file="trusted/lean/Trusted/MirAst/Terminators.lean",
        lean_type="CallVia",
        rust_file="trusted/rustc-capture/src/ir/terminators.rs",
        rust_enum="CallVia",
    ),
)


def strip_lean_comments(source: str) -> str:
    """Strip Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(source)
    in_string = False
    while i < n:
        ch = source[i]
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(source[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if source.startswith("--", i):
            nl = source.find("\n", i + 2)
            if nl < 0:
                break
            out.append("\n")
            i = nl + 1
            continue
        if source.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    if source[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _split_top_level_pipes(line: str) -> list[str]:
    """Split a Lean constructor line on `|` at delimiter depth 0."""
    parts: list[str] = []
    buf: list[str] = []
    depth = 0
    in_string = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_string:
            buf.append(ch)
            if ch == "\\" and i + 1 < n:
                buf.append(line[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            buf.append(ch)
            i += 1
            continue
        if ch in "([{":
            depth += 1
            buf.append(ch)
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
            continue
        if ch == "|" and depth == 0:
            parts.append("".join(buf))
            buf = []
            i += 1
            continue
        buf.append(ch)
        i += 1
    parts.append("".join(buf))
    return parts


def parse_lean_inductives(source: str) -> dict[str, list[str]]:
    """Extract `{inductive_name: [constructor, ...]}` from Lean source text."""
    cleaned = strip_lean_comments(source)
    lines = cleaned.splitlines()
    result: dict[str, list[str]] = {}
    i = 0
    n = len(lines)
    while i < n:
        raw_line = lines[i]
        stripped = raw_line.strip()
        m = LEAN_INDUCTIVE_HEADER_RE.match(stripped)
        if not m:
            i += 1
            continue
        name = m.group(1)
        ctors: list[str] = []
        saw_where = "where" in stripped.split()
        # Advance across multi-line inductive headers until `where` or `|`.
        i += 1
        while i < n:
            cur = lines[i]
            cur_s = cur.strip()
            if not cur_s:
                i += 1
                continue
            is_indented = len(cur) > len(cur.lstrip(" \t"))
            if not is_indented and LEAN_TOP_LEVEL_KW_RE.match(cur_s):
                break
            if not saw_where:
                if "where" in cur_s.split():
                    saw_where = True
                    i += 1
                    continue
                if cur_s.startswith("|"):
                    saw_where = True
                else:
                    i += 1
                    continue
            if cur_s.startswith("|"):
                for chunk in _split_top_level_pipes(cur_s)[1:]:
                    tok = chunk.strip()
                    im = IDENT_RE.match(tok)
                    if im:
                        ctors.append(im.group(0))
            i += 1
        result[name] = ctors
    return result


def strip_rust_comments(source: str) -> str:
    """Strip Rust `//` line comments and nested `/* ... */` block comments."""
    out: list[str] = []
    i = 0
    n = len(source)
    in_string = False
    while i < n:
        ch = source[i]
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(source[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if source.startswith("//", i):
            nl = source.find("\n", i + 2)
            if nl < 0:
                break
            out.append("\n")
            i = nl + 1
            continue
        if source.startswith("/*", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if source.startswith("/*", i):
                    depth += 1
                    i += 2
                elif source.startswith("*/", i):
                    depth -= 1
                    i += 2
                else:
                    if source[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _extract_rust_enum_variants(body: str) -> list[str]:
    """Extract top-level variant identifiers from a Rust enum `{ ... }` body."""
    variants: list[str] = []
    i = 0
    n = len(body)
    depth = 0
    expect_variant = True
    while i < n:
        ch = body[i]
        if ch in " \t\r\n":
            i += 1
            continue
        if depth == 0 and body.startswith("#[", i):
            # Skip attribute `#[...]`.
            i += 2
            attr_depth = 1
            while i < n and attr_depth > 0:
                if body[i] == "[":
                    attr_depth += 1
                elif body[i] == "]":
                    attr_depth -= 1
                i += 1
            continue
        if ch in "({[":
            depth += 1
            i += 1
            continue
        if ch in ")}]":
            depth = max(0, depth - 1)
            i += 1
            continue
        if ch == "," and depth == 0:
            expect_variant = True
            i += 1
            continue
        if depth == 0 and expect_variant:
            im = IDENT_RE.match(body[i:])
            if im:
                variants.append(im.group(0))
                expect_variant = False
                i += len(im.group(0))
                continue
        i += 1
    return variants


def parse_rust_enums(source: str) -> dict[str, list[str]]:
    """Extract `{enum_name: [variant, ...]}` from Rust source text."""
    cleaned = strip_rust_comments(source)
    result: dict[str, list[str]] = {}
    i = 0
    n = len(cleaned)
    while i < n:
        line_end = cleaned.find("\n", i)
        if line_end < 0:
            line_end = n
        line_stripped = cleaned[i:line_end].strip()
        m = RUST_ENUM_HEADER_RE.match(line_stripped)
        if not m:
            i = line_end + 1
            continue
        name = m.group(1)
        brace_open = cleaned.find("{", i)
        if brace_open < 0:
            break
        depth = 1
        j = brace_open + 1
        while j < n and depth > 0:
            if cleaned[j] == "{":
                depth += 1
            elif cleaned[j] == "}":
                depth -= 1
            j += 1
        body = cleaned[brace_open + 1 : j - 1]
        result[name] = _extract_rust_enum_variants(body)
        i = j
    return result


def normalize_variant_key(name: str) -> str:
    """Normalize a Lean camelCase or Rust PascalCase variant name for matching."""
    return name.rstrip("_").replace("_", "").lower()


def collect_coverage_data(repo_root: Path) -> dict[str, Any]:
    """Collect structured MIR coverage data from Lean AST, Rust IR, and locks."""
    lean_cache: dict[str, dict[str, list[str]]] = {}
    rust_cache: dict[str, dict[str, list[str]]] = {}

    def get_lean(rel: str) -> dict[str, list[str]]:
        if rel not in lean_cache:
            path = repo_root / rel
            if not path.is_file():
                raise RuntimeError(f"missing Lean MirAst source: {path}")
            lean_cache[rel] = parse_lean_inductives(path.read_text(encoding="utf-8"))
        return lean_cache[rel]

    def get_rust(rel: str) -> dict[str, list[str]]:
        if rel not in rust_cache:
            path = repo_root / rel
            if not path.is_file():
                raise RuntimeError(f"missing Rust capture IR source: {path}")
            rust_cache[rel] = parse_rust_enums(path.read_text(encoding="utf-8"))
        return rust_cache[rel]

    lock_path = repo_root / "trusted/locks/cartridges.lock.json"
    if not lock_path.is_file():
        raise RuntimeError(f"missing cartridge lockfile: {lock_path}")
    cartridges_lock = json.loads(lock_path.read_text(encoding="utf-8"))

    categories: list[dict[str, Any]] = []
    for spec in MATRIX_PAIRS:
        lean_inds = get_lean(spec.lean_file)
        if spec.lean_type not in lean_inds:
            raise RuntimeError(
                f"Lean inductive `{spec.lean_type}` not found in {spec.lean_file}"
            )
        lean_variants = lean_inds[spec.lean_type]

        rust_variants: list[str] = []
        if spec.rust_file and spec.rust_enum:
            rust_enums = get_rust(spec.rust_file)
            if spec.rust_enum not in rust_enums:
                raise RuntimeError(
                    f"Rust enum `{spec.rust_enum}` not found in {spec.rust_file}"
                )
            rust_variants = rust_enums[spec.rust_enum]

        alias_map = {
            normalize_variant_key(rust_name): normalize_variant_key(lean_name)
            for rust_name, lean_name in spec.rust_aliases
        }
        lean_by_key = {normalize_variant_key(v): v for v in lean_variants}
        rust_by_key = {
            alias_map.get(normalize_variant_key(v), normalize_variant_key(v)): v
            for v in rust_variants
        }

        ordered_keys: list[str] = []
        seen_keys: set[str] = set()
        for v in lean_variants:
            k = normalize_variant_key(v)
            if k not in seen_keys:
                seen_keys.add(k)
                ordered_keys.append(k)
        for v in rust_variants:
            raw_k = normalize_variant_key(v)
            k = alias_map.get(raw_k, raw_k)
            if k not in seen_keys:
                seen_keys.add(k)
                ordered_keys.append(k)

        rows: list[dict[str, Any]] = []
        matched_count = 0
        lean_only_count = 0
        rust_only_count = 0
        for key in ordered_keys:
            lv = lean_by_key.get(key)
            rv = rust_by_key.get(key)
            if lv is not None and rv is not None:
                status = "Captured & Modeled"
                matched_count += 1
            elif lv is not None:
                status = (
                    "Fail-Closed Sentinel"
                    if key == "unsupported"
                    else "Lean Model-Only"
                )
                lean_only_count += 1
            else:
                status = "Capture-Only / Lowered"
                rust_only_count += 1
            rows.append(
                {
                    "key": key,
                    "lean": lv,
                    "rust": rv,
                    "status": status,
                }
            )

        categories.append(
            {
                "section": spec.section,
                "label": spec.label,
                "lean_file": spec.lean_file,
                "lean_type": spec.lean_type,
                "rust_file": spec.rust_file,
                "rust_enum": spec.rust_enum,
                "lean_count": len(lean_variants),
                "rust_count": len(rust_variants),
                "matched_count": matched_count,
                "lean_only_count": lean_only_count,
                "rust_only_count": rust_only_count,
                "rows": rows,
            }
        )

    return {
        "schema_version": 1,
        "cartridges_lock": {
            "schema_version": cartridges_lock.get("schema_version"),
            "reference_lean_id": cartridges_lock.get("reference_lean_id"),
            "polarized_bridge_rustc_commit": cartridges_lock.get(
                "polarized_bridge_rustc_commit"
            ),
            "cartridges": cartridges_lock.get("cartridges", []),
        },
        "categories": categories,
    }


def _rel_link(output_dir: Path, repo_root: Path, target_rel: str) -> str:
    rel = os.path.relpath(repo_root / target_rel, start=output_dir)
    return Path(rel).as_posix()


def render_markdown(data: dict[str, Any], *, repo_root: Path, output_path: Path) -> str:
    """Render deterministic Markdown for `docs/generated/mir_coverage.md`."""
    out_dir = output_path.parent
    lock = data["cartridges_lock"]
    categories = data["categories"]

    lines: list[str] = [
        "<!-- Copyright 2026 The Fuchsia Authors",
        "",
        "Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0",
        "<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT",
        "license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.",
        "This file may not be copied, modified, or distributed except according to",
        "those terms. -->",
        "",
        "<!-- Generated on demand by `python3 -I -B ci/generate_mir_coverage.py`.",
        "Do not edit by hand. -->",
        "",
        "# MIR Coverage Matrix",
        "",
        "Programmatic summary of MIR constructs modeled in Lean",
        f"([`Trusted.MirAst`]({_rel_link(out_dir, repo_root, 'trusted/lean/Trusted/MirAst/Body.lean')})),",
        "captured by `anneal-rustc-capture`",
        f"([`trusted/rustc-capture/src/ir/`]({_rel_link(out_dir, repo_root, 'trusted/rustc-capture/src/ir/mod.rs')})),",
        "and governed by",
        f"[`trusted/locks/cartridges.lock.json`]({_rel_link(out_dir, repo_root, 'trusted/locks/cartridges.lock.json')}).",
        "",
        "> **Regeneration:** Run `python3 -I -B ci/generate_mir_coverage.py` on demand",
        "> (or `--check` in docs-publish workflows). This artifact is intentionally",
        "> decoupled from per-PR CI checks to avoid lockstep merge conflicts across",
        "> parallel MIR PRs.",
        "",
        "## Toolchain and Cartridge Stability",
        "",
        f"- **Reference Lean toolchain:** `{lock.get('reference_lean_id', 'unknown')}`",
        f"- **Pinned `rustc` commit:** `{lock.get('polarized_bridge_rustc_commit', 'unknown')}`",
        "",
        "| Cartridge | Namespace Prefix | Stability | Semantic Epoch | Stage-L Required | Parents |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for cart in lock.get("cartridges", []):
        parents = ", ".join(f"`{p}`" for p in cart.get("parents", [])) or "*(root)*"
        stage_l = "yes" if cart.get("stage_l_required") else "no"
        lines.append(
            f"| `{cart['id']}` | `{cart['namespace_prefix']}` | `{cart['stability']}` "
            f"| `{cart['required_semantic_epoch']}` | {stage_l} | {parents} |"
        )

    lines.extend(
        [
            "",
            "## Summary by Category",
            "",
            "| Category | Lean `Trusted.MirAst` Type | Rust Capture IR Enum | Lean Constructors | Rust Variants | Matched | Lean-Only | Capture-Only |",
            "| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |",
        ]
    )
    total_lean = 0
    total_rust = 0
    total_matched = 0
    total_lean_only = 0
    total_rust_only = 0
    for cat in categories:
        total_lean += cat["lean_count"]
        total_rust += cat["rust_count"]
        total_matched += cat["matched_count"]
        total_lean_only += cat["lean_only_count"]
        total_rust_only += cat["rust_only_count"]
        lean_link = (
            f"[`{cat['lean_type']}`]({_rel_link(out_dir, repo_root, cat['lean_file'])})"
        )
        rust_link = (
            f"[`{cat['rust_enum']}`]({_rel_link(out_dir, repo_root, cat['rust_file'])})"
            if cat["rust_file"] and cat["rust_enum"]
            else "—"
        )
        lines.append(
            f"| {cat['label']} | {lean_link} | {rust_link} "
            f"| {cat['lean_count']} | {cat['rust_count']} | {cat['matched_count']} "
            f"| {cat['lean_only_count']} | {cat['rust_only_count']} |"
        )
    lines.append(
        f"| **Total** | | | **{total_lean}** | **{total_rust}** | **{total_matched}** "
        f"| **{total_lean_only}** | **{total_rust_only}** |"
    )

    current_section: str | None = None
    for cat in categories:
        if cat["section"] != current_section:
            current_section = cat["section"]
            lines.extend(["", f"## {current_section}"])
        lean_link = (
            f"[`{cat['lean_type']}`]({_rel_link(out_dir, repo_root, cat['lean_file'])})"
        )
        rust_link = (
            f"[`{cat['rust_enum']}`]({_rel_link(out_dir, repo_root, cat['rust_file'])})"
            if cat["rust_file"] and cat["rust_enum"]
            else "*(none)*"
        )
        lines.extend(
            [
                "",
                f"### {cat['label']}",
                "",
                f"- Lean ({cat['lean_count']}):",
                f"  {lean_link}",
                f"- Rust capture IR ({cat['rust_count']}):",
                f"  {rust_link}",
                "",
                "| Lean Constructor | Rust IR Variant | Status |",
                "| --- | --- | --- |",
            ]
        )
        for row in cat["rows"]:
            lean_cell = f"`{row['lean']}`" if row["lean"] is not None else "—"
            rust_cell = f"`{row['rust']}`" if row["rust"] is not None else "—"
            lines.append(f"| {lean_cell} | {rust_cell} | {row['status']} |")

    lines.append("")
    return "\n".join(lines)


def _atomic_write_text(path: Path, text: str) -> None:
    if path.is_symlink():
        raise ValueError(f"output file must not be a symlink: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(
        prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent)
    )
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(text.encode("utf-8"))
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp_path, path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate docs/generated/mir_coverage.md on demand from MIR AST, capture IR, and cartridge locks."
    )
    parser.add_argument(
        "--repo-root",
        default=str(REPO_ROOT),
        help="Path to the Anneal repository root.",
    )
    parser.add_argument(
        "--output",
        default=str(DEFAULT_OUTPUT_REL),
        help="Output Markdown path (relative to --repo-root unless absolute; '-' prints to stdout).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Check that the output file is up to date without writing.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print extracted coverage data as JSON to stdout instead of writing Markdown.",
    )
    args = parser.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    data = collect_coverage_data(repo_root)

    if args.json:
        print(json.dumps(data, indent=2))
        return 0

    if args.output == "-":
        out_path = repo_root / DEFAULT_OUTPUT_REL
        sys.stdout.write(render_markdown(data, repo_root=repo_root, output_path=out_path))
        return 0

    out_path = Path(args.output)
    if not out_path.is_absolute():
        out_path = repo_root / out_path
    rendered = render_markdown(data, repo_root=repo_root, output_path=out_path)

    if args.check:
        if not out_path.is_file():
            print(f"ERROR: missing generated coverage doc: {out_path}", file=sys.stderr)
            return 1
        existing = out_path.read_text(encoding="utf-8")
        if existing != rendered:
            print(
                f"ERROR: {out_path} is out of date; run `python3 -I -B ci/generate_mir_coverage.py`",
                file=sys.stderr,
            )
            return 1
        try:
            display = out_path.relative_to(repo_root).as_posix()
        except ValueError:
            display = str(out_path)
        print(f"generate_mir_coverage: OK ({display})")
        return 0

    _atomic_write_text(out_path, rendered)
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
