#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Validate `ci/stdlib_intrinsics.toml` and emit Tier-2 boilerplate dry-runs.

Tier-2 trusted intrinsics (`CoreCallOp`) are strictly restricted to compiler,
raw-memory, allocator, and panic primitives that cannot be lowered into
0-TCB `theory/Anneal/Stdlib/` MIR libraries.

This script is strictly read-only (never mutates `trusted/`):
- `--check` validates the declarative schema and enforces two-way lockstep:
  every `status = "implemented"` entry must match `Terminators.lean`,
  `ir/terminators.rs` (`pub enum CoreCallOp` and `Terminator::ast_nodes`),
  `lean.rs`, and `canonical_taxonomy_v1.json`; every `status = "planned"` entry
  must be absent from `Terminators.lean` and `ir/terminators.rs`; and every
  live `CoreCallOp` in `Terminators.lean` and `ir/terminators.rs` must be
  classified as either `implemented` or `[[excluded]]` (`rust_paths` is
  informational human-facing metadata and is not validated against
  `extract/calls/core_ops.rs` dispatch tables).
- `--dry-run` (or default output mode) prints deterministic boilerplate
  fragments for future batched `--tcb` intrinsic PR trains.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys
import tomllib

CI_DIR = Path(__file__).resolve().parent
REPO_ROOT = CI_DIR.parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

from check_taxonomy_lockstep import (  # noqa: E402
    lean_inductive_ctors,
    rust_enum_variants,
)

DEFAULT_REGISTRY = CI_DIR / "stdlib_intrinsics.toml"

VALID_TIERS = frozenset({"tier2_intrinsic"})
VALID_STATUSES = frozenset({"implemented", "planned"})
VALID_CATEGORIES = frozenset({
    "raw_ptr",
    "slice_intrinsic",
    "mem_intrinsic",
    "bit_intrinsic",
    "alloc_intrinsic",
    "hint_intrinsic",
    "panic_intrinsic",
})
VALID_RUST_STYLES = frozenset({"unit", "tuple", "struct"})
VALID_PARAM_KINDS = frozenset({"ty", "mutability", "int_ty", "bool", "nat"})

ALLOWED_ENTRY_KEYS = frozenset({
    "id",
    "tier",
    "status",
    "category",
    "lean_ctor",
    "rust_variant",
    "rust_style",
    "taxonomy_construct",
    "rust_paths",
    "can_panic",
    "diverges",
    "requires_unsafe",
    "tier1_ineligible_reason",
    "params",
})
ALLOWED_PARAM_KEYS = frozenset({"name", "kind"})
ALLOWED_EXCLUDED_KEYS = frozenset({"lean_ctor", "rust_variant", "reason", "note"})
VALID_EXCLUDED_REASONS = frozenset({
    "tier1_candidate",
    "existing_tier2_unmigrated",
})

ID_RE = re.compile(r"^[a-z][a-z0-9_]*$")
LEAN_CTOR_RE = re.compile(r"^[a-z][A-Za-z0-9_]*$")
RUST_VARIANT_RE = re.compile(r"^[A-Z][A-Za-z0-9]*$")
PARAM_NAME_RE = re.compile(r"^[a-z][a-z0-9_]*$")


@dataclass(frozen=True)
class IntrinsicParam:
    name: str
    kind: str


@dataclass(frozen=True)
class IntrinsicSpec:
    id: str
    tier: str
    status: str
    category: str
    lean_ctor: str
    rust_variant: str
    rust_style: str
    taxonomy_construct: str
    rust_paths: tuple[str, ...]
    can_panic: bool
    diverges: bool
    requires_unsafe: bool
    tier1_ineligible_reason: str
    params: tuple[IntrinsicParam, ...]


@dataclass(frozen=True)
class ExcludedOp:
    lean_ctor: str
    rust_variant: str
    reason: str
    note: str


def _pascal_to_camel(name: str) -> str:
    return name[0].lower() + name[1:] if name else name


def _snake_to_camel(name: str) -> str:
    parts = name.split("_")
    return parts[0] + "".join(p.capitalize() for p in parts[1:])


def load_registry(
    registry_path: Path,
) -> tuple[list[IntrinsicSpec], list[ExcludedOp], list[str]]:
    """Parse and fail-closed validate `stdlib_intrinsics.toml` (both
    `[[intrinsics]]` and `[[excluded]]`)."""
    errors: list[str] = []
    if registry_path.is_symlink() or not registry_path.is_file():
        return [], [], [f"registry must be a regular file: {registry_path}"]
    try:
        raw = tomllib.loads(registry_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return [], [], [f"TOML parse error in {registry_path}: {exc}"]
    if not isinstance(raw, dict):
        return [], [], ["registry root must be a TOML table"]

    unknown_top = set(raw.keys()) - {"schema_version", "intrinsics", "excluded"}
    if unknown_top:
        errors.append(f"unknown top-level keys: {sorted(unknown_top)}")
    sv = raw.get("schema_version")
    if type(sv) is not int or sv != 1:
        errors.append(
            f"schema_version must be integer 1, got {sv!r}"
        )

    raw_items = raw.get("intrinsics")
    if not isinstance(raw_items, list) or not raw_items:
        errors.append("`intrinsics` must be a non-empty array of tables")
        return [], [], errors

    specs: list[IntrinsicSpec] = []
    seen_ids: set[str] = set()
    seen_lean: set[str] = set()
    seen_rust: set[str] = set()
    seen_paths: dict[str, str] = {}

    for idx, entry in enumerate(raw_items):
        loc = f"intrinsics[{idx}]"
        if not isinstance(entry, dict):
            errors.append(f"{loc}: entry must be a table")
            continue
        unknown = set(entry.keys()) - ALLOWED_ENTRY_KEYS
        missing = ALLOWED_ENTRY_KEYS - set(entry.keys())
        if unknown:
            errors.append(f"{loc}: unknown keys {sorted(unknown)}")
        if missing:
            errors.append(f"{loc}: missing required keys {sorted(missing)}")
        if missing:
            continue

        eid = entry["id"]
        if not isinstance(eid, str) or not ID_RE.fullmatch(eid):
            errors.append(f"{loc}: invalid id {eid!r}")
            continue
        loc = f"intrinsic `{eid}`"
        if eid in seen_ids:
            errors.append(f"{loc}: duplicate id")
        seen_ids.add(eid)

        tier = entry["tier"]
        if not isinstance(tier, str) or tier not in VALID_TIERS:
            errors.append(f"{loc}: invalid tier {tier!r}")
        status = entry["status"]
        if not isinstance(status, str) or status not in VALID_STATUSES:
            errors.append(f"{loc}: invalid status {status!r}")
        category = entry["category"]
        if not isinstance(category, str) or category not in VALID_CATEGORIES:
            errors.append(f"{loc}: invalid category {category!r}")

        lean_ctor = entry["lean_ctor"]
        if not isinstance(lean_ctor, str) or not LEAN_CTOR_RE.fullmatch(
            lean_ctor
        ):
            errors.append(f"{loc}: invalid lean_ctor {lean_ctor!r}")
        elif lean_ctor in seen_lean:
            errors.append(f"{loc}: duplicate lean_ctor `{lean_ctor}`")
        else:
            seen_lean.add(lean_ctor)

        rust_variant = entry["rust_variant"]
        if not isinstance(rust_variant, str) or not RUST_VARIANT_RE.fullmatch(
            rust_variant
        ):
            errors.append(f"{loc}: invalid rust_variant {rust_variant!r}")
        elif rust_variant in seen_rust:
            errors.append(f"{loc}: duplicate rust_variant `{rust_variant}`")
        else:
            seen_rust.add(rust_variant)

        if (
            isinstance(lean_ctor, str)
            and isinstance(rust_variant, str)
            and _pascal_to_camel(rust_variant) != lean_ctor
        ):
            errors.append(
                f"{loc}: lean_ctor `{lean_ctor}` must match lowerCamelCase "
                f"of rust_variant `{rust_variant}`"
            )

        rust_style = entry["rust_style"]
        if not isinstance(rust_style, str) or rust_style not in VALID_RUST_STYLES:
            errors.append(f"{loc}: invalid rust_style {rust_style!r}")

        taxonomy = entry["taxonomy_construct"]
        if not isinstance(taxonomy, str) or not ID_RE.fullmatch(taxonomy):
            errors.append(f"{loc}: invalid taxonomy_construct {taxonomy!r}")

        rust_paths_raw = entry["rust_paths"]
        rust_paths: list[str] = []
        if not isinstance(rust_paths_raw, list) or not rust_paths_raw:
            errors.append(f"{loc}: rust_paths must be a non-empty string list")
        else:
            for p in rust_paths_raw:
                if not isinstance(p, str) or not p.startswith(
                    ("core::", "alloc::")
                ):
                    errors.append(
                        f"{loc}: rust_path must start with core:: or alloc::, "
                        f"got {p!r}"
                    )
                    continue
                if p in seen_paths:
                    errors.append(
                        f"{loc}: duplicate rust_path `{p}` (also in "
                        f"`{seen_paths[p]}`)"
                    )
                else:
                    seen_paths[p] = eid
                rust_paths.append(p)

        for bkey in ("can_panic", "diverges", "requires_unsafe"):
            if not isinstance(entry[bkey], bool):
                errors.append(f"{loc}: `{bkey}` must be a bool")

        reason = entry["tier1_ineligible_reason"]
        if not isinstance(reason, str) or len(reason.strip()) < 10:
            errors.append(
                f"{loc}: tier1_ineligible_reason must explain why Tier-1 is "
                "ineligible (>= 10 chars)"
            )

        raw_params = entry["params"]
        params: list[IntrinsicParam] = []
        if not isinstance(raw_params, list):
            errors.append(f"{loc}: params must be a list")
        else:
            seen_pnames: set[str] = set()
            for pidx, p in enumerate(raw_params):
                if not isinstance(p, dict):
                    errors.append(f"{loc}: params[{pidx}] must be a table")
                    continue
                p_unk = set(p.keys()) - ALLOWED_PARAM_KEYS
                p_mis = ALLOWED_PARAM_KEYS - set(p.keys())
                if p_unk or p_mis:
                    errors.append(
                        f"{loc}: params[{pidx}] invalid keys "
                        f"(unknown={sorted(p_unk)}, missing={sorted(p_mis)})"
                    )
                    continue
                pname, pkind = p["name"], p["kind"]
                if not isinstance(pname, str) or not PARAM_NAME_RE.fullmatch(
                    pname
                ):
                    errors.append(f"{loc}: params[{pidx}] bad name {pname!r}")
                    continue
                if pname in seen_pnames:
                    errors.append(f"{loc}: duplicate param `{pname}`")
                    continue
                seen_pnames.add(pname)
                if not isinstance(pkind, str) or pkind not in VALID_PARAM_KINDS:
                    errors.append(f"{loc}: param `{pname}` bad kind {pkind!r}")
                    continue
                params.append(IntrinsicParam(name=pname, kind=pkind))

        if sum(1 for p in params if p.kind == "int_ty") > 1:
            errors.append(
                f"{loc}: at most one `int_ty` parameter is supported"
            )

        has_int_ty = any(p.kind == "int_ty" for p in params)
        seen_lean_binders: set[str] = (
            {"width", "signed"} if has_int_ty else set()
        )
        for p in params:
            if p.kind == "int_ty":
                continue
            camel = _snake_to_camel(p.name)
            if camel in seen_lean_binders:
                errors.append(
                    f"{loc}: param `{p.name}` Lean binder `{camel}` "
                    "collides with another parameter"
                )
            seen_lean_binders.add(camel)
            if has_int_ty and rust_style == "tuple" and p.name == "ity":
                errors.append(
                    f"{loc}: tuple param `{p.name}` collides with "
                    "`int_ty` Rust binding `ity`"
                )

        if rust_style == "unit" and params:
            errors.append(f"{loc}: rust_style `unit` cannot have params")
        elif rust_style == "tuple" and not params:
            errors.append(f"{loc}: rust_style `tuple` requires >= 1 param")
        elif rust_style == "struct" and not params:
            errors.append(f"{loc}: rust_style `struct` requires >= 1 param")

        if not errors:
            specs.append(
                IntrinsicSpec(
                    id=eid,
                    tier=tier,
                    status=status,
                    category=category,
                    lean_ctor=lean_ctor,
                    rust_variant=rust_variant,
                    rust_style=rust_style,
                    taxonomy_construct=taxonomy,
                    rust_paths=tuple(rust_paths),
                    can_panic=entry["can_panic"],
                    diverges=entry["diverges"],
                    requires_unsafe=entry["requires_unsafe"],
                    tier1_ineligible_reason=reason.strip(),
                    params=tuple(params),
                )
            )

    excluded: list[ExcludedOp] = []
    raw_excluded = raw.get("excluded", [])
    if not isinstance(raw_excluded, list):
        errors.append("`excluded` must be a list of tables")
    else:
        seen_excl_lean: set[str] = set()
        seen_excl_rust: set[str] = set()
        for eidx, ex in enumerate(raw_excluded):
            eloc = f"excluded[{eidx}]"
            if not isinstance(ex, dict):
                errors.append(f"{eloc}: entry must be a table")
                continue
            unk = set(ex.keys()) - ALLOWED_EXCLUDED_KEYS
            mis = ALLOWED_EXCLUDED_KEYS - set(ex.keys())
            if unk:
                errors.append(f"{eloc}: unknown keys {sorted(unk)}")
            if mis:
                errors.append(f"{eloc}: missing required keys {sorted(mis)}")
                continue
            lc, rv = ex["lean_ctor"], ex["rust_variant"]
            reason, note = ex["reason"], ex["note"]
            if not isinstance(lc, str) or not LEAN_CTOR_RE.fullmatch(lc):
                errors.append(f"{eloc}: invalid lean_ctor {lc!r}")
            elif lc in seen_lean:
                errors.append(
                    f"{eloc}: lean_ctor `{lc}` overlaps with `intrinsics`"
                )
            elif lc in seen_excl_lean:
                errors.append(f"{eloc}: duplicate excluded lean_ctor `{lc}`")
            else:
                seen_excl_lean.add(lc)
            if not isinstance(rv, str) or not RUST_VARIANT_RE.fullmatch(rv):
                errors.append(f"{eloc}: invalid rust_variant {rv!r}")
            elif rv in seen_rust:
                errors.append(
                    f"{eloc}: rust_variant `{rv}` overlaps with `intrinsics`"
                )
            elif rv in seen_excl_rust:
                errors.append(f"{eloc}: duplicate excluded rust_variant `{rv}`")
            else:
                seen_excl_rust.add(rv)
            if (
                isinstance(lc, str)
                and isinstance(rv, str)
                and _pascal_to_camel(rv) != lc
            ):
                errors.append(
                    f"{eloc}: lean_ctor `{lc}` must match lowerCamelCase "
                    f"of rust_variant `{rv}`"
                )
            if (
                not isinstance(reason, str)
                or reason not in VALID_EXCLUDED_REASONS
            ):
                errors.append(f"{eloc}: invalid reason {reason!r}")
            if not isinstance(note, str) or len(note.strip()) < 10:
                errors.append(
                    f"{eloc}: note must explain exclusion (>= 10 chars)"
                )
            if not errors:
                excluded.append(
                    ExcludedOp(
                        lean_ctor=lc,
                        rust_variant=rv,
                        reason=reason,
                        note=note.strip(),
                    )
                )

    return specs, excluded, errors


def load_and_validate_registry(
    registry_path: Path,
) -> tuple[list[IntrinsicSpec], list[str]]:
    """Parse and fail-closed validate `stdlib_intrinsics.toml`."""
    specs, _, errors = load_registry(registry_path)
    return specs, errors


def render_lean_ctor(spec: IntrinsicSpec) -> str:
    """Render the `Trusted.MirAst.CoreCallOp` Lean constructor line."""
    if not spec.params:
        return f"  | {spec.lean_ctor}"
    parts: list[str] = []
    for p in spec.params:
        if p.kind == "ty":
            parts.append(f"({_snake_to_camel(p.name)} : MirTy)")
        elif p.kind == "mutability":
            parts.append(f"({_snake_to_camel(p.name)} : Mutability)")
        elif p.kind == "int_ty":
            parts.append("(width : IntWidth) (signed : Bool)")
        elif p.kind == "bool":
            parts.append(f"({_snake_to_camel(p.name)} : Bool)")
        elif p.kind == "nat":
            parts.append(f"({_snake_to_camel(p.name)} : Nat)")
    return f"  | {spec.lean_ctor} " + " ".join(parts)


def _rust_type_for(kind: str) -> str:
    return {
        "ty": "Ty",
        "mutability": "Mutability",
        "int_ty": "IntTy",
        "bool": "bool",
        "nat": "usize",
    }[kind]


def render_rust_ir_variant(spec: IntrinsicSpec) -> str:
    """Render the `ir::CoreCallOp` Rust enum variant declaration."""
    if spec.rust_style == "unit":
        return f"    {spec.rust_variant},"
    if spec.rust_style == "tuple":
        tys = ", ".join(_rust_type_for(p.kind) for p in spec.params)
        return f"    {spec.rust_variant}({tys}),"
    fields = ", ".join(
        f"{p.name}: {_rust_type_for(p.kind)}" for p in spec.params
    )
    return f"    {spec.rust_variant} {{ {fields} }},"


def render_rust_ast_nodes_arm(spec: IntrinsicSpec) -> str:
    """Render the `Terminator::ast_nodes` Rust match arm for `CoreCallOp`."""
    ty_params = [p.name for p in spec.params if p.kind == "ty"]
    if not ty_params:
        if spec.rust_style == "unit":
            return f"CoreCallOp::{spec.rust_variant} => 1,"
        if spec.rust_style == "tuple":
            wilds = ", ".join("_" for _ in spec.params)
            return f"CoreCallOp::{spec.rust_variant}({wilds}) => 1,"
        return f"CoreCallOp::{spec.rust_variant} {{ .. }} => 1,"
    if spec.rust_style == "tuple":
        pats = ", ".join(
            p.name if p.kind == "ty" else "_" for p in spec.params
        )
        expr = " + ".join(f"{name}.ast_nodes()" for name in ty_params)
        return f"CoreCallOp::{spec.rust_variant}({pats}) => 1 + {expr},"
    extra = len(ty_params) < len(spec.params)
    pat_fields = ", ".join(ty_params) + (", .." if extra else "")
    expr = " + ".join(f"{name}.ast_nodes()" for name in ty_params)
    return f"CoreCallOp::{spec.rust_variant} {{ {pat_fields} }} => 1 + {expr},"


def render_lean_emitter_arm(spec: IntrinsicSpec) -> str:
    """Render the `lean.rs::core_call_op` Rust match arm."""
    ctor = f"Trusted.MirAst.CoreCallOp.{spec.lean_ctor}"
    if spec.rust_style == "unit":
        return f'CoreCallOp::{spec.rust_variant} => "{ctor}".into(),'
    if spec.rust_style == "tuple":
        binds = [
            "ity" if p.kind == "int_ty" else p.name for p in spec.params
        ]
        pat = f"CoreCallOp::{spec.rust_variant}({', '.join(binds)})"
    else:
        binds = [p.name for p in spec.params]
        pat = f"CoreCallOp::{spec.rust_variant} {{ {', '.join(binds)} }}"

    fmt_tokens: list[str] = [ctor]
    fmt_args: list[str] = []
    for p, b in zip(spec.params, binds):
        if p.kind == "ty":
            fmt_tokens.append("{}")
            fmt_args.append(f"ty_at(tys, {b}, indent)")
        elif p.kind == "mutability":
            fmt_tokens.append("Trusted.MirAst.Mutability.{}")
            fmt_args.append(f"{b}.lean_name()")
        elif p.kind == "int_ty":
            fmt_tokens.append("Trusted.MirAst.IntWidth.{} {}")
            fmt_args.append(f"{b}.width.lean_name()")
            fmt_args.append(f"{b}.signed")
        elif p.kind in ("bool", "nat"):
            fmt_tokens.append(f"{{{b}}}")
    fmt_str = "(" + " ".join(fmt_tokens) + ")"
    if fmt_args:
        return f'{pat} => format!("{fmt_str}", {", ".join(fmt_args)}),'
    return f'{pat} => format!("{fmt_str}"),'


def render_taxonomy_entries(spec: IntrinsicSpec) -> dict[str, str]:
    """Render `canonical_taxonomy_v1.json` `variant_to_construct_map` entries."""
    return {
        f"ir:CoreCallOp::{spec.rust_variant}": spec.taxonomy_construct,
        f"lean:CoreCallOp::{spec.lean_ctor}": spec.taxonomy_construct,
    }


def _guard_shard_target(category: str) -> tuple[str, str, str, str]:
    """Return `(shard_file, target_file, target_module, id_prefix)` for category."""
    if category == "alloc_intrinsic":
        return (
            "ci/guard_mutation/mir_alloc_contracts.toml",
            "trusted/lean/Trusted/MirSemantics/AllocContracts.lean",
            "Trusted/MirSemantics/AllocContracts",
            "alloc",
        )
    if category == "panic_intrinsic":
        return (
            "ci/guard_mutation/mir_step.toml",
            "trusted/lean/Trusted/MirSemantics/Step.lean",
            "Trusted/MirSemantics/Step",
            "core",
        )
    return (
        "ci/guard_mutation/mir_core_contracts.toml",
        "trusted/lean/Trusted/MirSemantics/CoreContracts.lean",
        "Trusted/MirSemantics/CoreContracts",
        "core",
    )


def render_guard_stub(spec: IntrinsicSpec) -> str:
    """Render a schema-valid `MirSemanticsGuard` scaffold stub for a planned
    intrinsic, with explicit placeholder `anchor`/`replacement` lines."""
    shard, target_file, target_mod, prefix = _guard_shard_target(spec.category)
    return (
        f"# Target shard: {shard}\n"
        "[[guards]]\n"
        f'guard_id = "{prefix}_{spec.id}_dispatch"\n'
        f'target_file = "{target_file}"\n'
        f'target_module = "{target_mod}"\n'
        f'description = "Guard for Tier-2 intrinsic `{spec.lean_ctor}`"\n'
        'anchor = "REPLACE_WITH_EXACT_ANCHOR_LINE"\n'
        'replacement = "REPLACE_WITH_MUTATED_LINE"\n'
        'fixture_module = "StepRefutations"\n'
        f'theorem_name = "refute_{prefix}_{spec.id}"'
    )


def generate_boilerplate(specs: list[IntrinsicSpec]) -> dict[str, object]:
    """Deterministically generate all dry-run boilerplate artifacts."""
    ordered = sorted(specs, key=lambda s: s.id)
    taxonomy_map: dict[str, str] = {}
    for spec in ordered:
        taxonomy_map.update(render_taxonomy_entries(spec))
    return {
        "schema_version": 1,
        "count": len(ordered),
        "ids": [s.id for s in ordered],
        "lean_terminators": [render_lean_ctor(s) for s in ordered],
        "rust_ir_variants": [render_rust_ir_variant(s) for s in ordered],
        "rust_ast_nodes_arms": [render_rust_ast_nodes_arm(s) for s in ordered],
        "rust_lean_emitter_arms": [render_lean_emitter_arm(s) for s in ordered],
        "taxonomy_entries": dict(sorted(taxonomy_map.items())),
        "guard_mutation_stubs": [
            render_guard_stub(s) for s in ordered if s.status == "planned"
        ],
    }


def _normalize_ws(text: str) -> str:
    return " ".join(text.split())


def _has_symlink_component(root: Path, rel: str) -> bool:
    cur = root
    for part in Path(rel).parts:
        cur = cur / part
        if cur.is_symlink():
            return True
    return False


_RUST_LIT_OR_COMMENT_RE = re.compile(
    r'//[^\n]*'
    r'|/\*'
    r'|(?<![A-Za-z0-9_])[bc]?r(#*)"'
    r'|(?<![A-Za-z0-9_])[bc]?"(?:\\[\s\S]|[^"\\])*"'
    r"|(?<![A-Za-z0-9_'])b?'(?:\\(?:x[0-9A-Fa-f]{2}|u\{[0-9A-Fa-f_]+\}|.)|[^'\\])'"
)
_RUST_BLOCK_COMMENT_RE = re.compile(r"/\*|\*/")
_RUST_RAW_STR_RE = re.compile(r'(?<![A-Za-z0-9_])[bc]?r(#*)"')
_RUST_STR_RE = re.compile(r'(?<![A-Za-z0-9_])[bc]?"(?:\\[\s\S]|[^"\\])*"')
_RUST_CHAR_RE = re.compile(
    r"(?<![A-Za-z0-9_'])b?'(?:\\(?:x[0-9A-Fa-f]{2}|u\{[0-9A-Fa-f_]+\}|.)|[^'\\])'"
)


def _match_rust_literal(src: str, pos: int) -> int | None:
    """If a Rust string, raw string, or char/byte literal starts at `pos`,
    return its end index; otherwise return `None`."""
    m = _RUST_RAW_STR_RE.match(src, pos)
    if m:
        end_tok = '"' + m.group(1)
        j = src.find(end_tok, m.end())
        return len(src) if j == -1 else j + len(end_tok)
    m = _RUST_STR_RE.match(src, pos)
    if m:
        return m.end()
    m = _RUST_CHAR_RE.match(src, pos)
    if m:
        return m.end()
    return None


def _strip_rust_comments(src: str) -> str:
    """Remove Rust `//` line comments and nested `/* ... */` block comments,
    preserving normal strings, raw strings (`r#"..."#`), and char/byte literals
    (`'"'`, `'{'`, `'\\''`, etc.)."""
    out: list[str] = []
    pos = 0
    n = len(src)
    while pos < n:
        m = _RUST_LIT_OR_COMMENT_RE.search(src, pos)
        if not m:
            out.append(src[pos:])
            break
        out.append(src[pos : m.start()])
        tok = m.group(0)
        if tok.startswith("//"):
            pos = m.end()
        elif tok == "/*":
            depth = 1
            cur = m.end()
            while depth > 0:
                bm = _RUST_BLOCK_COMMENT_RE.search(src, cur)
                if not bm:
                    out.append("\n" * src[cur:].count("\n"))
                    cur = n
                    break
                out.append("\n" * src[cur : bm.start()].count("\n"))
                depth += 1 if bm.group(0) == "/*" else -1
                cur = bm.end()
            out.append(" ")
            pos = cur
        elif m.group(1) is not None:
            end_tok = '"' + m.group(1)
            j = src.find(end_tok, m.end())
            if j == -1:
                out.append(src[m.start() :])
                pos = n
            else:
                end_pos = j + len(end_tok)
                out.append(src[m.start() : end_pos])
                pos = end_pos
        else:
            out.append(tok)
            pos = m.end()
    return "".join(out)


def _strip_lean_comments(src: str) -> str:
    """Remove Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    in_str = False
    block_depth = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _extract_brace_block(src: str, open_brace_idx: int) -> str | None:
    """Return substring inside matching `{ ... }` starting at `open_brace_idx`,
    ignoring braces inside Rust strings, raw strings, and char/byte literals."""
    if open_brace_idx < 0 or open_brace_idx >= len(src) or src[open_brace_idx] != "{":
        return None
    depth = 0
    i = open_brace_idx
    n = len(src)
    while i < n:
        lit_end = _match_rust_literal(src, i)
        if lit_end is not None:
            i = lit_end
            continue
        ch = src[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return src[open_brace_idx + 1 : i]
        i += 1
    return None


def _parse_lean_core_call_op_ctors(term_src: str) -> dict[str, str] | None:
    """Parse `inductive CoreCallOp where` into `{ctor_name: normalized_line}`."""
    clean = _strip_lean_comments(term_src)
    m = re.search(r"(?m)^inductive\s+CoreCallOp\s+where\b[^\n]*\n", clean)
    if not m:
        return None
    tail = clean[m.end() :]
    ctors: dict[str, str] = {}
    cur_name: str | None = None
    cur_parts: list[str] = []
    for raw_line in tail.splitlines():
        stripped = raw_line.strip()
        if not stripped:
            if cur_name is not None:
                ctors[cur_name] = _normalize_ws(" ".join(cur_parts))
                cur_name = None
                cur_parts = []
            continue
        if re.match(r"^\|\s*([A-Za-z_][A-Za-z0-9_']*)\b", stripped):
            if cur_name is not None:
                ctors[cur_name] = _normalize_ws(" ".join(cur_parts))
            cm = re.match(r"^\|\s*([A-Za-z_][A-Za-z0-9_']*)\b", stripped)
            assert cm is not None
            cur_name = cm.group(1)
            cur_parts = [stripped]
        elif raw_line[:1].isspace() and cur_name is not None:
            cur_parts.append(stripped)
        else:
            break
    if cur_name is not None:
        ctors[cur_name] = _normalize_ws(" ".join(cur_parts))
    return ctors


def _normalize_rust_variant_decl(decl: str) -> str:
    """Normalize whitespace and trailing struct-field commas in a Rust variant."""
    norm = _normalize_ws(decl)
    norm = re.sub(r"\s*,\s*}", " }", norm)
    norm = re.sub(r"\(\s+", "(", norm)
    norm = re.sub(r"\s+\)", ")", norm)
    norm = re.sub(r"\s+,", ",", norm)
    norm = re.sub(r"\s*:\s*", ": ", norm)
    return norm


def _strip_rust_attrs(text: str) -> str:
    """Strip Rust `#[...]` attributes with balanced `[...]` and literal awareness."""
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        if text.startswith("#[", i):
            depth = 0
            j = i + 1
            while j < n:
                lit_end = _match_rust_literal(text, j)
                if lit_end is not None:
                    j = lit_end
                    continue
                if text[j] == "[":
                    depth += 1
                elif text[j] == "]":
                    depth -= 1
                    if depth == 0:
                        j += 1
                        break
                j += 1
            out.append(" ")
            i = j
            continue
        lit_end = _match_rust_literal(text, i)
        if lit_end is not None:
            out.append(text[i:lit_end])
            i = lit_end
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def _parse_rust_core_call_op_variants(ir_src: str) -> dict[str, str] | None:
    """Parse `pub enum CoreCallOp { ... }` into `{variant: normalized_decl}`."""
    clean = _strip_rust_comments(ir_src)
    m = re.search(r"\bpub\s+enum\s+CoreCallOp\s*\{", clean)
    if not m:
        return None
    body = _extract_brace_block(clean, m.end() - 1)
    if body is None:
        return None
    entries: list[str] = []
    cur: list[str] = []
    depth_b = 0
    depth_p = 0
    depth_sq = 0
    i = 0
    n = len(body)
    while i < n:
        lit_end = _match_rust_literal(body, i)
        if lit_end is not None:
            cur.append(body[i:lit_end])
            i = lit_end
            continue
        ch = body[i]
        if ch == "{":
            depth_b += 1
        elif ch == "}":
            depth_b -= 1
        elif ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p -= 1
        elif ch == "[":
            depth_sq += 1
        elif ch == "]":
            depth_sq -= 1
        if ch == "," and depth_b == 0 and depth_p == 0 and depth_sq == 0:
            entries.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
        i += 1
    if cur:
        entries.append("".join(cur))

    variants: dict[str, str] = {}
    for entry in entries:
        text = _strip_rust_attrs(entry).strip()
        if not text:
            continue
        vm = re.match(r"^([A-Z][A-Za-z0-9]*)\b", text)
        if not vm:
            continue
        variants[vm.group(1)] = _normalize_rust_variant_decl(text)
    return variants


def _normalize_rust_match_arm(arm: str) -> str:
    """Normalize whitespace, optional outer RHS block, and trailing commas in
    a `CoreCallOp` match arm (`pat => expr`)."""
    norm = _normalize_ws(arm).rstrip(",").strip()
    norm = re.sub(r"\s*,\s*}", " }", norm)
    norm = re.sub(r"\s*,\s*\)", ")", norm)
    norm = re.sub(r"\{\s+", "{ ", norm)
    norm = re.sub(r"\s+\}", " }", norm)
    norm = re.sub(r"\(\s+", "(", norm)
    norm = re.sub(r"\s+\)", ")", norm)
    norm = re.sub(r"\s+,", ",", norm)
    return norm


def _split_rust_match_arms(match_body: str) -> list[str]:
    """Split a comment-stripped Rust `match` block body into top-level arms."""
    arms: list[str] = []
    cur: list[str] = []
    i = 0
    n = len(match_body)
    depth_b = 0
    depth_p = 0
    depth_sq = 0
    seen_arrow = False
    rhs_started = False
    rhs_is_block = False

    def flush() -> None:
        nonlocal cur, seen_arrow, rhs_started, rhs_is_block
        text = "".join(cur).strip()
        if text:
            arms.append(text)
        cur = []
        seen_arrow = False
        rhs_started = False
        rhs_is_block = False

    while i < n:
        lit_end = _match_rust_literal(match_body, i)
        if lit_end is not None:
            if seen_arrow and not rhs_started and depth_b == depth_p == depth_sq == 0:
                rhs_started = True
                rhs_is_block = False
            cur.append(match_body[i:lit_end])
            i = lit_end
            continue
        ch = match_body[i]
        if depth_b == 0 and depth_p == 0 and depth_sq == 0:
            if not seen_arrow and match_body.startswith("=>", i):
                cur.append("=>")
                seen_arrow = True
                i += 2
                continue
            if seen_arrow and not rhs_started and not ch.isspace():
                rhs_started = True
                rhs_is_block = ch == "{"
            if seen_arrow and ch == ",":
                flush()
                i += 1
                continue
        if ch == "{":
            depth_b += 1
            cur.append(ch)
            i += 1
        elif ch == "}":
            depth_b -= 1
            cur.append(ch)
            i += 1
            if (
                seen_arrow
                and rhs_is_block
                and depth_b == 0
                and depth_p == 0
                and depth_sq == 0
            ):
                while i < n and match_body[i].isspace():
                    i += 1
                if i < n and match_body[i] == ",":
                    i += 1
                flush()
        elif ch == "(":
            depth_p += 1
            cur.append(ch)
            i += 1
        elif ch == ")":
            depth_p -= 1
            cur.append(ch)
            i += 1
        elif ch == "[":
            depth_sq += 1
            cur.append(ch)
            i += 1
        elif ch == "]":
            depth_sq -= 1
            cur.append(ch)
            i += 1
        else:
            cur.append(ch)
            i += 1
    flush()
    return arms


def _parse_lean_rs_core_call_op_arms(lean_rs_src: str) -> dict[str, str] | None:
    """Parse `fn core_call_op` match arms into
    `{rust_variant: normalized_arm}` (`pat => expr`)."""
    clean = _strip_rust_comments(lean_rs_src)
    m = re.search(r"\bfn\s+core_call_op\b[^{]*\{", clean)
    if not m:
        return None
    fn_body = _extract_brace_block(clean, m.end() - 1)
    if fn_body is None:
        return None
    mm = re.search(r"\bmatch\b[^{]*\{", fn_body)
    if not mm:
        return None
    match_body = _extract_brace_block(fn_body, mm.end() - 1)
    if match_body is None:
        return None

    arms: dict[str, str] = {}
    for raw_arm in _split_rust_match_arms(match_body):
        if "=>" not in raw_arm:
            continue
        lhs, rhs = raw_arm.split("=>", 1)
        lhs = _strip_rust_attrs(lhs).strip()
        rhs = rhs.strip()
        vm = re.match(r"^CoreCallOp::([A-Z][A-Za-z0-9]*)\b", lhs)
        if not vm:
            continue
        variant = vm.group(1)
        if rhs.startswith("{"):
            inner = _extract_brace_block(rhs, 0)
            if inner is not None and len(inner) + 2 == len(rhs):
                rhs = inner.strip()
        normalized = _normalize_rust_match_arm(f"{lhs} => {rhs}")
        if variant in arms:
            arms[variant] = f"<duplicate: {arms[variant]} | {normalized}>"
        else:
            arms[variant] = normalized
    return arms


def _split_rust_or_patterns(lhs: str) -> list[str]:
    """Split a comment-stripped Rust match arm LHS on top-level `|`."""
    pats: list[str] = []
    cur: list[str] = []
    i = 0
    n = len(lhs)
    depth_b = 0
    depth_p = 0
    depth_sq = 0
    while i < n:
        lit_end = _match_rust_literal(lhs, i)
        if lit_end is not None:
            cur.append(lhs[i:lit_end])
            i = lit_end
            continue
        ch = lhs[i]
        if ch == "{":
            depth_b += 1
        elif ch == "}":
            depth_b -= 1
        elif ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p -= 1
        elif ch == "[":
            depth_sq += 1
        elif ch == "]":
            depth_sq -= 1
        if ch == "|" and depth_b == 0 and depth_p == 0 and depth_sq == 0:
            part = "".join(cur).strip()
            if part:
                pats.append(part)
            cur = []
        else:
            cur.append(ch)
        i += 1
    tail = "".join(cur).strip()
    if tail:
        pats.append(tail)
    return pats


def _parse_rust_ast_nodes_arms(ir_src: str) -> dict[str, str] | None:
    """Parse `Terminator::ast_nodes`'s `match op { ... }` arms in
    `ir/terminators.rs` (expanding merged `|` or-patterns) into
    `{rust_variant: normalized_arm}`."""
    clean = _strip_rust_comments(ir_src)
    im = re.search(r"\bimpl\s+Terminator\s*\{", clean)
    if not im:
        return None
    impl_body = _extract_brace_block(clean, im.end() - 1)
    if impl_body is None:
        return None
    fm = re.search(r"\bfn\s+ast_nodes\b[^{]*\{", impl_body)
    if not fm:
        return None
    fn_body = _extract_brace_block(impl_body, fm.end() - 1)
    if fn_body is None:
        return None
    mm = re.search(r"\bmatch\s+op\s*\{", fn_body)
    if not mm:
        return None
    match_body = _extract_brace_block(fn_body, mm.end() - 1)
    if match_body is None:
        return None

    arms: dict[str, str] = {}
    for raw_arm in _split_rust_match_arms(match_body):
        if "=>" not in raw_arm:
            continue
        lhs, rhs = raw_arm.split("=>", 1)
        rhs = rhs.strip()
        if rhs.startswith("{"):
            inner = _extract_brace_block(rhs, 0)
            if inner is not None and len(inner) + 2 == len(rhs):
                rhs = inner.strip()
        for pat in _split_rust_or_patterns(lhs):
            pat_clean = _strip_rust_attrs(pat).strip()
            vm = re.match(r"^CoreCallOp::([A-Z][A-Za-z0-9]*)\b", pat_clean)
            if not vm:
                continue
            variant = vm.group(1)
            normalized = _normalize_rust_match_arm(f"{pat_clean} => {rhs}")
            if variant in arms:
                arms[variant] = f"<duplicate: {arms[variant]} | {normalized}>"
            else:
                arms[variant] = normalized
    return arms


def check_against_repo(
    repo_root: Path, registry_path: Path
) -> tuple[list[IntrinsicSpec], list[str]]:
    """Validate registry schema and two-way live repo lockstep."""
    if repo_root.is_symlink() or not repo_root.is_dir():
        return [], [f"repo_root must be a regular directory: {repo_root}"]
    specs, excluded, errors = load_registry(registry_path)
    if errors:
        return specs, errors

    rel_paths = (
        "trusted/lean/Trusted/MirAst/Terminators.lean",
        "trusted/rustc-capture/src/ir/terminators.rs",
        "trusted/rustc-capture/src/lean.rs",
        "tools/anneal-corpus-scan/canonical_taxonomy_v1.json",
    )
    resolved_paths: list[Path] = []
    for rel in rel_paths:
        p = repo_root / rel
        if _has_symlink_component(repo_root, rel) or not p.is_file():
            errors.append(f"missing or symlinked required repo file: {p}")
        resolved_paths.append(p)
    if errors:
        return specs, errors
    term_path, ir_path, lean_rs_path, tax_path = resolved_paths

    lean_ctors = lean_inductive_ctors([term_path], "CoreCallOp")
    if lean_ctors is None:
        errors.append("could not parse `inductive CoreCallOp` in Terminators.lean")
        return specs, errors
    lean_ctor_set = set(lean_ctors)

    term_src = term_path.read_text(encoding="utf-8")
    lean_ctor_sigs = _parse_lean_core_call_op_ctors(term_src)
    if lean_ctor_sigs is None:
        errors.append(
            "could not parse `inductive CoreCallOp` signatures in Terminators.lean"
        )
        return specs, errors

    ir_src = ir_path.read_text(encoding="utf-8")
    rust_variants = rust_enum_variants(ir_src, "CoreCallOp")
    if rust_variants is None:
        errors.append(
            "could not parse `pub enum CoreCallOp` in ir/terminators.rs"
        )
        return specs, errors
    rust_variant_set = set(rust_variants)
    rust_variant_decls = _parse_rust_core_call_op_variants(ir_src)
    if rust_variant_decls is None:
        errors.append(
            "could not parse `pub enum CoreCallOp` bodies in ir/terminators.rs"
        )
        return specs, errors

    ast_nodes_arms = _parse_rust_ast_nodes_arms(ir_src)
    if ast_nodes_arms is None:
        errors.append(
            "could not parse `Terminator::ast_nodes` `match op` in "
            "ir/terminators.rs"
        )
        return specs, errors

    lean_rs_src = lean_rs_path.read_text(encoding="utf-8")
    lean_rs_arms = _parse_lean_rs_core_call_op_arms(lean_rs_src)
    if lean_rs_arms is None:
        errors.append("could not parse `fn core_call_op` in lean.rs")
        return specs, errors

    tax_data = json.loads(tax_path.read_text(encoding="utf-8"))
    v2c = tax_data.get("variant_to_construct_map", {})
    valid_constructs = {
        c["id"] for c in tax_data.get("constructs", []) if isinstance(c, dict)
    }

    impl_lean_set: set[str] = set()
    impl_rust_set: set[str] = set()
    for spec in specs:
        if spec.taxonomy_construct not in valid_constructs:
            errors.append(
                f"intrinsic `{spec.id}`: unknown taxonomy_construct "
                f"`{spec.taxonomy_construct}`"
            )

        if spec.status == "implemented":
            impl_lean_set.add(spec.lean_ctor)
            impl_rust_set.add(spec.rust_variant)
            if spec.lean_ctor not in lean_ctor_set:
                errors.append(
                    f"implemented `{spec.id}` missing Lean ctor "
                    f"`{spec.lean_ctor}` in Terminators.lean"
                )
            else:
                expected_line = _normalize_ws(render_lean_ctor(spec))
                actual_line = lean_ctor_sigs.get(spec.lean_ctor)
                if actual_line != expected_line:
                    errors.append(
                        f"implemented `{spec.id}` Lean ctor signature drift: "
                        f"expected `{expected_line}`, got `{actual_line}`"
                    )
            if spec.rust_variant not in rust_variant_set:
                errors.append(
                    f"implemented `{spec.id}` missing Rust variant "
                    f"`{spec.rust_variant}` in ir/terminators.rs"
                )
            else:
                expected_decl = _normalize_rust_variant_decl(
                    render_rust_ir_variant(spec).rstrip(",")
                )
                actual_decl = rust_variant_decls.get(spec.rust_variant)
                if actual_decl != expected_decl:
                    errors.append(
                        f"implemented `{spec.id}` Rust variant drift in "
                        f"ir/terminators.rs: "
                        f"expected `{expected_decl}`, got `{actual_decl}`"
                    )
            expected_ast = _normalize_rust_match_arm(
                render_rust_ast_nodes_arm(spec)
            )
            actual_ast = ast_nodes_arms.get(spec.rust_variant)
            if actual_ast != expected_ast:
                errors.append(
                    f"implemented `{spec.id}` Terminator::ast_nodes mismatch "
                    f"for `CoreCallOp::{spec.rust_variant}`: expected "
                    f"`{expected_ast}`, got `{actual_ast}`"
                )
            expected_arm = _normalize_rust_match_arm(
                render_lean_emitter_arm(spec)
            )
            actual_arm = lean_rs_arms.get(spec.rust_variant)
            if actual_arm != expected_arm:
                errors.append(
                    f"implemented `{spec.id}` lean.rs emitter mismatch for "
                    f"`CoreCallOp::{spec.rust_variant}`: expected "
                    f"`{expected_arm}`, got `{actual_arm}`"
                )
            for k, expected_c in render_taxonomy_entries(spec).items():
                actual_c = v2c.get(k)
                if actual_c != expected_c:
                    errors.append(
                        f"implemented `{spec.id}` taxonomy mismatch for `{k}`: "
                        f"expected `{expected_c}`, got `{actual_c}`"
                    )
        else:
            if spec.lean_ctor in lean_ctor_set:
                errors.append(
                    f"planned `{spec.id}` already exists as Lean ctor "
                    f"`{spec.lean_ctor}` (flip status to `implemented`)"
                )
            if spec.rust_variant in rust_variant_set:
                errors.append(
                    f"planned `{spec.id}` already exists as Rust variant "
                    f"`{spec.rust_variant}` (flip status to `implemented`)"
                )

    excl_lean_set: set[str] = set()
    excl_rust_set: set[str] = set()
    for ex in excluded:
        excl_lean_set.add(ex.lean_ctor)
        excl_rust_set.add(ex.rust_variant)
        if ex.lean_ctor not in lean_ctor_set:
            errors.append(
                f"stale excluded Lean ctor `{ex.lean_ctor}` not found in "
                "Terminators.lean"
            )
        if ex.rust_variant not in rust_variant_set:
            errors.append(
                f"stale excluded Rust variant `{ex.rust_variant}` not found "
                "in ir/terminators.rs"
            )

    # Reverse lockstep: every live CoreCallOp must be either registered as
    # `implemented` or explicitly accounted for in `[[excluded]]`.
    unclassified_lean = sorted(lean_ctor_set - impl_lean_set - excl_lean_set)
    if unclassified_lean:
        errors.append(
            "unclassified Lean CoreCallOp ctor(s) in Terminators.lean "
            f"(register or add to [[excluded]]): {unclassified_lean}"
        )
    unclassified_rust = sorted(
        rust_variant_set - impl_rust_set - excl_rust_set
    )
    if unclassified_rust:
        errors.append(
            "unclassified Rust CoreCallOp variant(s) in ir/terminators.rs "
            f"(register or add to [[excluded]]): {unclassified_rust}"
        )

    return specs, errors


def format_dry_run_text(bundle: dict[str, object]) -> str:
    """Format dry-run boilerplate bundle as human-readable text."""
    lines: list[str] = [
        f"# Tier-2 Stdlib Intrinsics Dry-Run ({bundle['count']} ops)",
        "",
        "## Trusted/MirAst/Terminators.lean (inductive CoreCallOp)",
        *bundle["lean_terminators"],  # type: ignore[misc]
        "",
        "## trusted/rustc-capture/src/ir/terminators.rs (pub enum CoreCallOp)",
        *bundle["rust_ir_variants"],  # type: ignore[misc]
        "",
        "## trusted/rustc-capture/src/ir/terminators.rs (Terminator::ast_nodes)",
        *bundle["rust_ast_nodes_arms"],  # type: ignore[misc]
        "",
        "## trusted/rustc-capture/src/lean.rs (core_call_op)",
        *bundle["rust_lean_emitter_arms"],  # type: ignore[misc]
        "",
        "## tools/anneal-corpus-scan/canonical_taxonomy_v1.json",
        json.dumps(bundle["taxonomy_entries"], indent=2, sort_keys=True),
    ]
    stubs = bundle["guard_mutation_stubs"]
    if stubs:
        lines.extend([
            "",
            "## ci/guard_mutation/*.toml (planned stubs; see per-stub Target shard)",
            *stubs,  # type: ignore[misc]
        ])
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=REPO_ROOT,
        help="Repository root directory.",
    )
    parser.add_argument(
        "--registry",
        type=Path,
        default=None,
        help="Path to stdlib_intrinsics.toml (default: <repo>/ci/stdlib_intrinsics.toml).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Validate schema and live repo golden baseline.",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Emit deterministic boilerplate fragments to stdout (read-only).",
    )
    parser.add_argument(
        "--status",
        choices=("all", "implemented", "planned"),
        default="all",
        help="Filter entries emitted in dry-run mode.",
    )
    parser.add_argument(
        "--op",
        action="append",
        default=[],
        help="Filter to specific intrinsic ID(s) in dry-run mode.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON output.",
    )
    args = parser.parse_args(argv)

    raw_repo_root: Path = args.repo_root
    if raw_repo_root.is_symlink() or not raw_repo_root.is_dir():
        print(
            f"ERROR: --repo-root must be a regular directory: {raw_repo_root}",
            file=sys.stderr,
        )
        return 1
    repo_root = raw_repo_root.resolve()
    if args.registry is not None:
        raw_reg: Path = args.registry
        if raw_reg.is_symlink() or not raw_reg.is_file():
            print(
                f"ERROR: --registry must be a regular file: {raw_reg}",
                file=sys.stderr,
            )
            return 1
        reg_path = raw_reg.resolve()
    else:
        if _has_symlink_component(repo_root, "ci/stdlib_intrinsics.toml"):
            print(
                "ERROR: default registry path contains a symlink component: "
                f"{repo_root / 'ci/stdlib_intrinsics.toml'}",
                file=sys.stderr,
            )
            return 1
        reg_path = repo_root / "ci/stdlib_intrinsics.toml"

    if args.check:
        specs, errors = check_against_repo(repo_root, reg_path)
        if errors:
            for err in errors:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        _, excluded, _ = load_registry(reg_path)
        impl_n = sum(1 for s in specs if s.status == "implemented")
        plan_n = sum(1 for s in specs if s.status == "planned")
        if args.json:
            print(
                json.dumps(
                    {
                        "status": "ok",
                        "total": len(specs),
                        "implemented": impl_n,
                        "planned": plan_n,
                        "excluded": len(excluded),
                    },
                    sort_keys=True,
                )
            )
        else:
            print(
                f"stdlib_intrinsics: OK ({len(specs)} total: "
                f"{impl_n} implemented, {plan_n} planned; "
                f"{len(excluded)} excluded)"
            )
        return 0

    specs, errors = load_and_validate_registry(reg_path)
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1

    filtered = specs
    if args.status != "all":
        filtered = [s for s in filtered if s.status == args.status]
    if args.op:
        wanted = set(args.op)
        known = {s.id for s in specs}
        missing = sorted(wanted - known)
        if missing:
            print(
                f"ERROR: unknown --op id(s): {', '.join(missing)}",
                file=sys.stderr,
            )
            return 1
        filtered = [s for s in filtered if s.id in wanted]

    bundle = generate_boilerplate(filtered)
    if args.json:
        print(json.dumps(bundle, indent=2, sort_keys=True))
    else:
        sys.stdout.write(format_dry_run_text(bundle))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
