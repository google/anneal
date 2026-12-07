#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Local 0-TCB developer scaffolder for new `CoreCallOp` and `MirTy` entries.

Emits deterministic, schema-validated boilerplate snippets, coverage fragments,
guard-mutation templates, Lean/Rust match-arm skeletons, and next-step
verification checklists for adding a new `CoreCallOp` intrinsic or `MirTy`
type constructor.

Safety properties:
- Pure Python stdlib; zero `trusted/` file mutations.
- Default mode is `--dry-run` (prints preview to stdout, writes zero files).
- `--output-dir <dir>` writes preview artifacts only into `<dir>` after strict
  path-traversal, symlink, and protected-tree checks.
- `--apply` is strictly opt-in, preflights all targets before any write, never
  modifies `trusted/`, `.github/`, or `ci/checks.toml`, and updates only safe
  additive non-TCB registry/coverage files (`ci/stdlib_intrinsics.toml` with
  `status = "planned"` for `core-call`, and
  `tests/corpora/v2_coverage/<Cluster>/<id>.json`).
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
import tomllib
from typing import Any
import unicodedata

# `python3 -I` omits the script directory from `sys.path`.
CI_DIR = Path(__file__).resolve().parent
REPO_ROOT = CI_DIR.parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

from check_taxonomy_lockstep import (  # noqa: E402
    _reject_duplicate_keys,
    lean_inductive_ctors,
    rust_enum_variants,
)
from check_v2_coverage_manifest import (  # noqa: E402
    SCHEMA_VERSION as V2_COVERAGE_SCHEMA_VERSION,
    VALID_CLUSTERS,
    load_v2_coverage_fragments,
)
from gen_stdlib_intrinsics import (  # noqa: E402
    ID_RE,
    LEAN_CTOR_RE,
    PARAM_NAME_RE,
    RUST_VARIANT_RE,
    VALID_CATEGORIES as CORE_CALL_CATEGORIES,
    VALID_PARAM_KINDS as CORE_CALL_PARAM_KINDS,
    VALID_RUST_STYLES,
    VALID_STATUSES as INTRINSIC_STATUSES,
    IntrinsicParam,
    IntrinsicSpec,
    _pascal_to_camel,
    _snake_to_camel,
    load_registry,
    render_lean_ctor,
    render_lean_emitter_arm,
    render_rust_ast_nodes_arm,
    render_rust_ir_variant,
    render_taxonomy_entries,
)

SCHEMA_ID = "anneal-mir-op-scaffold/v1"
DEFAULT_TRACKING_ISSUE = 59
MAX_IDENT_LEN = 80
MAX_TEXT_LEN = 512

VALID_MIR_TY_PARAM_KINDS = frozenset({"ty", "ty_list", "mutability", "int_ty", "bool", "nat"})

# Reserved Lean 4 and Rust (2024) keywords rejected as bare ctor/param names.
LEAN_KEYWORDS = frozenset(
    "abbrev attribute axiom by class def deriving do else end example extends "
    "false for fun have if import in inductive instance lemma let local macro "
    "match meta module mutual namespace noncomputable notation opaque open "
    "partial prelude private protected public repeat return scoped section "
    "set_option show struct structure syntax then theorem true try universe "
    "unsafe variable where with".split()
)
RUST_KEYWORDS = frozenset(
    "Self abstract as async await become box break const continue crate dyn "
    "else enum extern false final fn for gen if impl in let loop macro match "
    "mod move mut override priv pub ref return self static struct super trait "
    "true try type typeof unsafe unsized use virtual where while yield".split()
)

DEFAULT_CORE_CALL_TAXONOMY_CONSTRUCT = {
    "slice_intrinsic": "term_call_core_slice_ops",
    "alloc_intrinsic": "term_call_alloc_vec_box",
    "panic_intrinsic": "term_call_panic_abort",
    "raw_ptr": "term_call_core_scalar_cmp_mem_option",
    "mem_intrinsic": "term_call_core_scalar_cmp_mem_option",
    "bit_intrinsic": "term_call_core_scalar_cmp_mem_option",
    "hint_intrinsic": "term_call_core_scalar_cmp_mem_option",
}
DEFAULT_CORE_CALL_TIER1_REASON = {
    "raw_ptr": "Performs raw pointer provenance operation outside Tier-1.",
    "slice_intrinsic": "Performs unchecked slice metadata or pointer offset.",
    "mem_intrinsic": "Requires raw memory or compiler layout intrinsic.",
    "bit_intrinsic": "Lowers directly to compiler bit-manipulation intrinsic.",
    "alloc_intrinsic": "Mutates heap allocation state via allocator contract.",
    "hint_intrinsic": "Lowers to compiler optimization hint intrinsic.",
    "panic_intrinsic": "Triggers diverging panic abort path outside Tier-1.",
}
RUST_PATH_RE = re.compile(r"^(?:core|alloc)::[A-Za-z0-9_:<>\[\]()&, *]+$")
PROTECTED_REPO_PREFIXES = ("trusted", ".git", ".github")


@dataclass(frozen=True)
class GuardTarget:
    """Resolved `ci/guard_mutation/*.toml` shard and Lean fixture metadata."""

    shard_rel: str
    target_file: str
    target_module: str
    fixture_module: str
    sanity_module: str
    needs_wf_helper: bool
    id_prefix: str
    lean_fn_name: str
    lean_fail_closed_ret: str


@dataclass(frozen=True)
class ScaffoldRequest:
    """Validated scaffolding request for either `core-call` or `mir-ty`."""

    kind: str  # "core-call" | "mir-ty"
    op_id: str
    lean_ctor: str
    rust_variant: str
    rust_style: str
    category: str
    taxonomy_construct: str
    new_taxonomy_construct: bool
    rust_paths: tuple[str, ...]
    params: tuple[IntrinsicParam, ...]
    cluster: str
    issue_number: int
    status: str  # "planned" | "implemented" (core-call only)
    can_panic: bool
    diverges: bool
    requires_unsafe: bool
    tier1_ineligible_reason: str
    unsized: bool
    unsafe_class: str
    notes: str


def _toml_str(value: str) -> str:
    """Serialize a Python string as a single-line TOML 1.0 basic string."""
    esc = {"\\": "\\\\", '"': '\\"', "\b": "\\b", "\t": "\\t", "\n": "\\n", "\f": "\\f", "\r": "\\r"}
    out = ['"']
    for ch in value:
        code = ord(ch)
        if ch in esc:
            out.append(esc[ch])
        elif code <= 0x1F or code == 0x7F:
            out.append(f"\\u{code:04X}")
        elif 0xD800 <= code <= 0xDFFF:
            raise ValueError(f"invalid UTF-16 surrogate U+{code:04X} in TOML string")
        elif code > 0xFFFF:
            out.append(f"\\U{code:08X}")
        elif code > 0x7E:
            out.append(f"\\u{code:04X}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _validate_single_line_text(label: str, value: str, *, min_len: int = 0) -> str:
    """Reject control, bidi/format, line-separator, surrogate, and long text."""
    if not isinstance(value, str):
        raise ValueError(f"{label} must be a string")
    for ch in value:
        code = ord(ch)
        if (
            code < 0x20
            or 0x7F <= code <= 0x9F
            or 0xD800 <= code <= 0xDFFF
            or unicodedata.category(ch) in ("Cc", "Cf", "Zl", "Zp")
        ):
            raise ValueError(
                f"{label} contains forbidden control, bidi/format, or surrogate character"
            )
    trimmed = value.strip()
    if len(trimmed) < min_len:
        raise ValueError(f"{label} must be at least {min_len} characters")
    if len(trimmed) > MAX_TEXT_LEN:
        raise ValueError(f"{label} exceeds maximum length ({MAX_TEXT_LEN})")
    return trimmed


def _has_symlink_component(root: Path, rel: Path) -> bool:
    cur = root
    for part in rel.parts:
        cur = cur / part
        if cur.is_symlink():
            return True
    return False


def _read_regular_text(repo_root: Path, rel: str) -> str:
    rel_path = Path(rel)
    if rel_path.is_absolute() or ".." in rel_path.parts:
        raise ValueError(f"invalid repository-relative path: {rel!r}")
    if _has_symlink_component(repo_root, rel_path):
        raise ValueError(f"symlink forbidden at repository path: {rel}")
    target = repo_root / rel_path
    if not target.is_file():
        raise ValueError(f"missing required repository file: {rel}")
    return target.read_text(encoding="utf-8")


def _load_taxonomy(repo_root: Path) -> dict[str, Any]:
    raw = _read_regular_text(repo_root, "tools/anneal-corpus-scan/canonical_taxonomy_v1.json")
    try:
        data = json.loads(raw, object_pairs_hook=_reject_duplicate_keys)
    except (json.JSONDecodeError, ValueError) as exc:
        raise ValueError(f"invalid canonical_taxonomy_v1.json: {exc}") from exc
    if not isinstance(data, dict):
        raise ValueError("canonical_taxonomy_v1.json root must be an object")
    return data


def _load_existing_guard_ids(repo_root: Path) -> set[str]:
    gm_dir = repo_root / "ci/guard_mutation"
    if gm_dir.is_symlink() or not gm_dir.is_dir():
        raise ValueError(f"missing or symlinked guard_mutation dir: {gm_dir}")
    guard_ids: set[str] = set()
    for shard in sorted(gm_dir.glob("*.toml")):
        if shard.is_symlink() or not shard.is_file():
            raise ValueError(f"guard shard must be a regular file: {shard}")
        try:
            obj = tomllib.loads(shard.read_text(encoding="utf-8"))
        except tomllib.TOMLDecodeError as exc:
            raise ValueError(f"invalid TOML shard {shard.name}: {exc}") from exc
        for entry in obj.get("guards", []):
            if isinstance(entry, dict) and isinstance(entry.get("guard_id"), str):
                guard_ids.add(entry["guard_id"])
    return guard_ids


def _load_existing_v2_ops(repo_root: Path) -> set[str]:
    v2_dir = repo_root / "tests/corpora/v2_coverage"
    if v2_dir.is_symlink() or not v2_dir.is_dir():
        raise ValueError(f"missing or symlinked v2_coverage dir: {v2_dir}")
    ops: set[str] = set()
    for path in sorted(v2_dir.rglob("*.json")):
        if path.is_symlink():
            raise ValueError(f"symlink forbidden in v2_coverage: {path}")
        ops.add(path.stem)
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            raise ValueError(f"invalid JSON in v2_coverage fragment {path.name}: {exc}") from exc
        if isinstance(data, dict) and isinstance(data.get("op"), str):
            ops.add(data["op"])
    return ops


def _parse_params(
    raw_params: list[str], *, kind: str, rust_style: str
) -> tuple[IntrinsicParam, ...]:
    valid_kinds = CORE_CALL_PARAM_KINDS if kind == "core-call" else VALID_MIR_TY_PARAM_KINDS
    parsed: list[IntrinsicParam] = []
    seen_names: set[str] = set()
    for spec in raw_params:
        _validate_single_line_text("param", spec, min_len=3)
        if spec.count(":") != 1:
            raise ValueError(f"invalid --param {spec!r}; expected `<name>:<kind>`")
        pname, pkind = spec.split(":", 1)
        if not PARAM_NAME_RE.fullmatch(pname) or len(pname) > MAX_IDENT_LEN:
            raise ValueError(f"invalid param name {pname!r}; must match {PARAM_NAME_RE.pattern}")
        if pname in LEAN_KEYWORDS or pname in RUST_KEYWORDS:
            raise ValueError(f"param name {pname!r} is a reserved Lean/Rust keyword")
        if pname in seen_names:
            raise ValueError(f"duplicate param name {pname!r}")
        seen_names.add(pname)
        if pkind not in valid_kinds:
            raise ValueError(
                f"invalid param kind {pkind!r} for {kind}; expected one of {sorted(valid_kinds)}"
            )
        parsed.append(IntrinsicParam(name=pname, kind=pkind))

    if sum(1 for p in parsed if p.kind == "int_ty") > 1:
        raise ValueError("at most one `int_ty` parameter is supported")

    has_int_ty = any(p.kind == "int_ty" for p in parsed)
    seen_lean_binders: set[str] = {"width", "signed"} if has_int_ty else set()
    for p in parsed:
        if p.kind == "int_ty":
            continue
        camel = _snake_to_camel(p.name)
        if camel in LEAN_KEYWORDS:
            raise ValueError(f"param `{p.name}` derives reserved Lean keyword binder `{camel}`")
        if camel in seen_lean_binders:
            raise ValueError(f"param `{p.name}` Lean binder `{camel}` collides with another param")
        seen_lean_binders.add(camel)
        if has_int_ty and rust_style == "tuple" and p.name == "ity":
            raise ValueError("tuple param `ity` collides with `int_ty` Rust binding `ity`")

    if rust_style == "unit" and parsed:
        raise ValueError("rust_style `unit` cannot have parameters")
    if rust_style == "tuple":
        if len(parsed) != 1 or parsed[0].kind != "int_ty":
            raise ValueError(
                "rust_style `tuple` is only valid for a single `int_ty` param "
                "under internally-tagged serde (`#[serde(tag = \"kind\")]`); "
                "use `--rust-style struct` for other parameter shapes"
            )
    if rust_style == "struct" and not parsed:
        raise ValueError("rust_style `struct` requires at least one --param")
    return tuple(parsed)


def _guard_target_for(req: ScaffoldRequest) -> GuardTarget:
    if req.kind == "mir-ty":
        return GuardTarget(
            "ci/guard_mutation/mir_layout.toml",
            "trusted/lean/Trusted/MirSemantics/Layout.lean",
            "Trusted/MirSemantics/Layout",
            "LayoutRefutations",
            "LayoutSanity",
            False,
            "layout",
            "layoutOfTyV2",
            "none",
        )
    if req.category == "alloc_intrinsic":
        return GuardTarget(
            "ci/guard_mutation/mir_alloc_contracts.toml",
            "trusted/lean/Trusted/MirSemantics/AllocContracts.lean",
            "Trusted/MirSemantics/AllocContracts",
            "AllocRefutations",
            "AllocContractsSanity",
            False,
            "alloc",
            "execAllocCoreCallOutcome",
            "some (.fault .unsupported)",
        )
    if req.category == "panic_intrinsic":
        return GuardTarget(
            "ci/guard_mutation/mir_step_calls_term_v2.toml",
            "trusted/lean/Trusted/MirSemantics/Step/CallsTermV2.lean",
            "Trusted/MirSemantics/Step/CallsTermV2",
            "StepCallsTermRefutations",
            "PositiveSanity",
            True,
            "step_v2_core",
            "evalTerminatorV2",
            ".fault .unsupported",
        )
    if req.category in ("raw_ptr", "slice_intrinsic"):
        return GuardTarget(
            "ci/guard_mutation/mir_step_core_dispatch_v2.toml",
            "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
            "Trusted/MirSemantics/Step/CoreDispatchV2",
            "StepCoreDispatchRefutations",
            "StepCoreDispatchSanity",
            False,
            "step_v2",
            "execCoreCallOp",
            ".error .unsupported",
        )
    return GuardTarget(
        "ci/guard_mutation/mir_core_contracts.toml",
        "trusted/lean/Trusted/MirSemantics/CoreContracts.lean",
        "Trusted/MirSemantics/CoreContracts",
        "CoreContractsRefutations",
        "CoreContractsSanity",
        False,
        "core",
        "execCoreContractOpOutcome",
        ".fault .unsupported",
    )


def _guard_id_for(req: ScaffoldRequest) -> str:
    target = _guard_target_for(req)
    return f"{target.id_prefix}_{req.op_id}_{'layout' if req.kind == 'mir-ty' else 'dispatch'}"


def _check_live_enum_absent(
    repo_root: Path,
    rust_rel: str,
    rust_enum: str,
    rust_variant: str,
    lean_rel: str,
    lean_ind: str,
    lean_ctor: str,
) -> None:
    rs_path = repo_root / rust_rel
    if rs_path.is_symlink():
        raise ValueError(f"symlink forbidden at {rust_rel}")
    if rs_path.is_file():
        live_rs = rust_enum_variants(rs_path.read_text(encoding="utf-8"), rust_enum)
        if live_rs and rust_variant in live_rs:
            raise ValueError(f"duplicate {rust_enum} variant {rust_variant!r} in {rust_rel}")
    lean_path = repo_root / lean_rel
    if lean_path.is_symlink():
        raise ValueError(f"symlink forbidden at {lean_rel}")
    if lean_path.is_file():
        live_lean = lean_inductive_ctors([lean_path], lean_ind)
        if live_lean and lean_ctor in live_lean:
            raise ValueError(f"duplicate {lean_ind} constructor {lean_ctor!r} in {lean_rel}")


def validate_request(req: ScaffoldRequest, *, repo_root: Path) -> None:
    """Fail-closed validation of identifiers, schemas, and duplicates."""
    if req.kind not in ("core-call", "mir-ty"):
        raise ValueError(f"unsupported kind {req.kind!r}")

    for label, val, regex in (
        ("id", req.op_id, ID_RE),
        ("lean_ctor", req.lean_ctor, LEAN_CTOR_RE),
        ("rust_variant", req.rust_variant, RUST_VARIANT_RE),
        ("taxonomy_construct", req.taxonomy_construct, ID_RE),
    ):
        _validate_single_line_text(label, val, min_len=1)
        if len(val) > MAX_IDENT_LEN:
            raise ValueError(f"{label} exceeds maximum length ({MAX_IDENT_LEN})")
        if not regex.fullmatch(val):
            raise ValueError(f"invalid {label} {val!r}; must match {regex.pattern}")

    if req.op_id in LEAN_KEYWORDS or req.op_id in RUST_KEYWORDS:
        raise ValueError(f"id {req.op_id!r} is a reserved Lean/Rust keyword")
    if req.lean_ctor in LEAN_KEYWORDS:
        raise ValueError(f"lean_ctor {req.lean_ctor!r} is a reserved Lean keyword")
    if req.rust_variant in RUST_KEYWORDS:
        raise ValueError(f"rust_variant {req.rust_variant!r} is a reserved Rust keyword")

    expected_camel = _pascal_to_camel(req.rust_variant)
    allowed_ctors = {expected_camel}
    if req.kind == "mir-ty" and expected_camel in LEAN_KEYWORDS:
        allowed_ctors.add(f"{expected_camel}_")
    if req.lean_ctor not in allowed_ctors:
        raise ValueError(
            f"lean_ctor {req.lean_ctor!r} must match lowerCamelCase of "
            f"rust_variant {req.rust_variant!r} ({sorted(allowed_ctors)})"
        )

    if req.rust_style not in VALID_RUST_STYLES:
        raise ValueError(f"invalid rust_style {req.rust_style!r}")
    if req.cluster not in VALID_CLUSTERS:
        raise ValueError(f"invalid cluster {req.cluster!r}")
    if isinstance(req.issue_number, bool) or req.issue_number < 1:
        raise ValueError("issue number must be a positive integer")

    _parse_params([f"{p.name}:{p.kind}" for p in req.params], kind=req.kind, rust_style=req.rust_style)
    _validate_single_line_text("notes", req.notes)

    taxonomy = _load_taxonomy(repo_root)
    tax_categories = set(taxonomy.get("categories", {}).keys())
    tax_unsafe_classes = set(taxonomy.get("vocabularies", {}).get("unsafe_class", {}).keys())
    tax_vmap = taxonomy.get("variant_to_construct_map", {})
    tax_cids = {c["id"] for c in taxonomy.get("constructs", []) if isinstance(c, dict) and isinstance(c.get("id"), str)}

    if req.unsafe_class not in tax_unsafe_classes:
        raise ValueError(f"invalid unsafe_class {req.unsafe_class!r}")
    if req.new_taxonomy_construct and req.taxonomy_construct in tax_cids:
        raise ValueError(f"taxonomy_construct {req.taxonomy_construct!r} already exists in taxonomy")
    if not req.new_taxonomy_construct and req.taxonomy_construct not in tax_cids:
        raise ValueError(
            f"unknown taxonomy_construct {req.taxonomy_construct!r}; pass an existing ID "
            "or --new-taxonomy-construct"
        )

    seen_req_paths: set[str] = set()
    for rp in req.rust_paths:
        cleaned = _validate_single_line_text("rust_path", rp, min_len=7)
        if cleaned != rp or not RUST_PATH_RE.fullmatch(rp):
            raise ValueError(f"invalid rust_path {rp!r}; must start with core:: or alloc::")
        if rp in seen_req_paths:
            raise ValueError(f"duplicate --rust-path {rp!r}")
        seen_req_paths.add(rp)

    if req.kind == "core-call":
        if req.category not in CORE_CALL_CATEGORIES:
            raise ValueError(f"invalid category {req.category!r}")
        if req.status not in INTRINSIC_STATUSES:
            raise ValueError(f"invalid status {req.status!r}")
        if not req.rust_paths:
            raise ValueError("core-call requires at least one --rust-path")
        _validate_single_line_text("tier1_ineligible_reason", req.tier1_ineligible_reason, min_len=10)

        specs, excluded, reg_errors = load_registry(repo_root / "ci/stdlib_intrinsics.toml")
        if reg_errors:
            raise ValueError(f"live stdlib_intrinsics.toml failed validation: {reg_errors[0]}")
        if any(s.id == req.op_id for s in specs):
            raise ValueError(f"duplicate id {req.op_id!r} already exists in ci/stdlib_intrinsics.toml")
        if req.lean_ctor in ({s.lean_ctor for s in specs} | {e.lean_ctor for e in excluded}):
            raise ValueError(f"duplicate lean_ctor {req.lean_ctor!r} already exists in ci/stdlib_intrinsics.toml")
        if req.rust_variant in ({s.rust_variant for s in specs} | {e.rust_variant for e in excluded}):
            raise ValueError(f"duplicate rust_variant {req.rust_variant!r} already exists in ci/stdlib_intrinsics.toml")
        existing_paths = {p for s in specs for p in s.rust_paths}
        for rp in req.rust_paths:
            if rp in existing_paths:
                raise ValueError(f"duplicate rust_path {rp!r} already exists in ci/stdlib_intrinsics.toml")

        for k in (f"ir:CoreCallOp::{req.rust_variant}", f"lean:CoreCallOp::{req.lean_ctor}"):
            if k in tax_vmap:
                raise ValueError(f"duplicate taxonomy variant {k!r} already exists in canonical_taxonomy_v1.json")
        _check_live_enum_absent(
            repo_root,
            "trusted/rustc-capture/src/ir/terminators.rs",
            "CoreCallOp",
            req.rust_variant,
            "trusted/lean/Trusted/MirAst/Terminators.lean",
            "CoreCallOp",
            req.lean_ctor,
        )
    else:
        if req.category not in tax_categories:
            raise ValueError(f"invalid category {req.category!r} for mir-ty")
        for k in (f"ir:Ty::{req.rust_variant}", f"lean:MirTy::{req.lean_ctor}"):
            if k in tax_vmap:
                raise ValueError(f"duplicate taxonomy variant {k!r} already exists in canonical_taxonomy_v1.json")
        _check_live_enum_absent(
            repo_root,
            "trusted/rustc-capture/src/ir/types.rs",
            "Ty",
            req.rust_variant,
            "trusted/lean/Trusted/MirAst/Types.lean",
            "MirTy",
            req.lean_ctor,
        )

    if req.op_id in _load_existing_v2_ops(repo_root):
        raise ValueError(f"duplicate V2Coverage op {req.op_id!r} already exists under tests/corpora/v2_coverage/")
    guard_id = _guard_id_for(req)
    if guard_id in _load_existing_guard_ids(repo_root):
        raise ValueError(f"duplicate guard_id {guard_id!r} already exists under ci/guard_mutation/")


def _to_intrinsic_spec(req: ScaffoldRequest) -> IntrinsicSpec:
    return IntrinsicSpec(
        id=req.op_id, tier="tier2_intrinsic", status=req.status, category=req.category,
        lean_ctor=req.lean_ctor, rust_variant=req.rust_variant, rust_style=req.rust_style,
        taxonomy_construct=req.taxonomy_construct, rust_paths=req.rust_paths,
        can_panic=req.can_panic, diverges=req.diverges, requires_unsafe=req.requires_unsafe,
        tier1_ineligible_reason=req.tier1_ineligible_reason, params=req.params,
    )


def render_stdlib_intrinsics_toml(req: ScaffoldRequest) -> str | None:
    """Render a `[[intrinsics]]` TOML block for `ci/stdlib_intrinsics.toml`."""
    if req.kind != "core-call":
        return None
    lines = [
        "[[intrinsics]]",
        f"id = {_toml_str(req.op_id)}",
        'tier = "tier2_intrinsic"',
        f"status = {_toml_str(req.status)}",
        f"category = {_toml_str(req.category)}",
        f"lean_ctor = {_toml_str(req.lean_ctor)}",
        f"rust_variant = {_toml_str(req.rust_variant)}",
        f"rust_style = {_toml_str(req.rust_style)}",
        f"taxonomy_construct = {_toml_str(req.taxonomy_construct)}",
    ]
    if len(req.rust_paths) == 1:
        lines.append(f"rust_paths = [{_toml_str(req.rust_paths[0])}]")
    else:
        lines.extend(["rust_paths = [", *(f"  {_toml_str(rp)}," for rp in req.rust_paths), "]"])
    lines.extend([
        f"can_panic = {'true' if req.can_panic else 'false'}",
        f"diverges = {'true' if req.diverges else 'false'}",
        f"requires_unsafe = {'true' if req.requires_unsafe else 'false'}",
        f"tier1_ineligible_reason = {_toml_str(req.tier1_ineligible_reason)}",
    ])
    if not req.params:
        lines.append("params = []")
    else:
        lines.extend([
            "params = [",
            *(f"  {{ name = {_toml_str(p.name)}, kind = {_toml_str(p.kind)} }}," for p in req.params),
            "]",
        ])
    return "\n".join(lines) + "\n"


def render_taxonomy_patch(req: ScaffoldRequest, *, repo_root: Path) -> dict[str, Any]:
    """Render schema-valid `canonical_taxonomy_v1.json` patch payload."""
    taxonomy = _load_taxonomy(repo_root)
    existing_ids = {c["id"] for c in taxonomy.get("constructs", []) if isinstance(c, dict) and isinstance(c.get("id"), str)}
    is_new = req.taxonomy_construct not in existing_ids

    if req.kind == "core-call":
        vmap_entries = dict(sorted(render_taxonomy_entries(_to_intrinsic_spec(req)).items()))
        enum_deltas = {"ir:CoreCallOp": 1, "lean:CoreCallOp": 1}
        mir_family = "TerminatorKind"
        primary_cat = (
            "memory_refs_slices" if req.category in ("slice_intrinsic", "alloc_intrinsic")
            else ("unsafe_ops" if req.requires_unsafe else "scalars_control_flow")
        )
        rust_ref = "trusted/rustc-capture/src/extract/calls/core_ops.rs#core_call_op; trusted/rustc-capture/src/extract/calls.rs#terminator"
        lean_sem_map = {
            "alloc_intrinsic": "trusted/lean/Trusted/MirSemantics/AllocContracts.lean#execAllocCoreCallOutcome",
            "panic_intrinsic": "trusted/lean/Trusted/MirSemantics/Step/CallsTermV2.lean#evalTerminatorV2",
            "raw_ptr": "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean#execCoreCallOp",
            "slice_intrinsic": "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean#execCoreCallOp",
        }
        sem_ref = lean_sem_map.get(
            req.category, "trusted/lean/Trusted/MirSemantics/CoreContracts.lean#execCoreContractOpOutcome"
        )
        lean_ref = f"trusted/lean/Trusted/MirAst/Terminators.lean#CoreCallOp; {sem_ref}"
        variant_desc = f"Call(CoreCallOp::{req.rust_variant}: {', '.join(req.rust_paths)})"
    else:
        vmap_entries = {
            f"ir:Ty::{req.rust_variant}": req.taxonomy_construct,
            f"lean:MirTy::{req.lean_ctor}": req.taxonomy_construct,
        }
        enum_deltas = {"ir:Ty": 1, "lean:MirTy": 1}
        mir_family, primary_cat = "TyKind", req.category
        rust_ref = "trusted/rustc-capture/src/extract/types.rs#ty_in"
        lean_ref = (
            "trusted/lean/Trusted/MirAst/Types.lean#MirTy; "
            "trusted/lean/Trusted/MirSemantics/Layout.lean#layoutOfTyV2"
        )
        suffix = f" ({', '.join(req.rust_paths)})" if req.rust_paths else ""
        variant_desc = f"Ty::{req.rust_variant} / MirTy.{req.lean_ctor}{suffix}"

    source_variants = sorted(vmap_entries.keys())
    construct_entry: dict[str, Any] | None = None
    if is_new:
        construct_entry = {
            "id": req.taxonomy_construct,
            "mir_family": mir_family,
            "variant": variant_desc,
            "primary_category": primary_cat,
            "secondary_categories": [],
            "status": "CAPTURED_ONLY_NO_SEMANTICS",
            "admissible_for_coverage": False,
            "capture_lean_mismatch": True,
            "unsafe_class": req.unsafe_class,
            "oracle_coverage": "ANNEAL_MODEL_ONLY",
            "correspondence_tier": "NOT_APPLICABLE",
            "rustc_capture_ref": rust_ref,
            "lean_semantics_ref": lean_ref,
            "atomic_subcodes": [],
            "source_variants": source_variants,
        }
    return {
        "target_file": "tools/anneal-corpus-scan/canonical_taxonomy_v1.json",
        "mode": "new_construct" if is_new else "append_to_existing_construct",
        "construct_id": req.taxonomy_construct,
        "variant_to_construct_map_additions": vmap_entries,
        "source_variants_additions": source_variants,
        "construct_entry": construct_entry,
        "lockstep_count_deltas": {
            "total_constructs": 1 if is_new else 0,
            "status_counts": {construct_entry["status"]: 1} if construct_entry is not None else {},
            "oracle_coverage_counts": (
                {construct_entry["oracle_coverage"]: 1} if construct_entry is not None else {}
            ),
            "correspondence_tier_counts": (
                {construct_entry["correspondence_tier"]: 1} if construct_entry is not None else {}
            ),
            "gated_variant_count": 2,
            "mapped_to_construct_count": 2,
            "enum_counts": enum_deltas,
        },
    }


def render_v2_coverage_fragment(req: ScaffoldRequest) -> dict[str, Any]:
    """Render an additive `tests/corpora/v2_coverage/<Cluster>/<op>.json` obj."""
    default_note = (
        f"CoreCallOp.{req.lean_ctor} ({', '.join(req.rust_paths)}) Profile v2 correspondence pending."
        if req.kind == "core-call"
        else f"MirTy.{req.lean_ctor} (Ty::{req.rust_variant}) Profile v2 correspondence pending."
    )
    return {
        "schema_version": V2_COVERAGE_SCHEMA_VERSION,
        "cluster": req.cluster,
        "op": req.op_id,
        "status": "UNBRIDGED_V2",
        "issue": f"https://github.com/google/anneal/issues/{req.issue_number}",
        "notes": req.notes or default_note,
    }


def render_guard_mutation_toml(req: ScaffoldRequest) -> str:
    """Render a schema-valid `[[guards]]` TOML template for `ci/guard_mutation/`."""
    target = _guard_target_for(req)
    guard_id = _guard_id_for(req)
    desc = (
        f"Guard for CoreCallOp.{req.lean_ctor} fail-closed precondition"
        if req.kind == "core-call"
        else f"Guard for MirTy.{req.lean_ctor} layout and validity checks"
    )
    lines = [
        f"# Target shard: {target.shard_rel}",
        "[[guards]]",
        f"guard_id = {_toml_str(guard_id)}",
        f"target_file = {_toml_str(target.target_file)}",
        f"target_module = {_toml_str(target.target_module)}",
        f"description = {_toml_str(desc)}",
        f"anchor = {_toml_str(f'-- REPLACE_WITH_EXACT_ANCHOR_FOR_{req.op_id}')}",
        f"replacement = {_toml_str(f'-- REPLACE_WITH_MUTATED_GUARD_FOR_{req.op_id}')}",
        f"fixture_module = {_toml_str(target.fixture_module)}",
        f"theorem_name = {_toml_str(f'refute_{guard_id}')}",
        f"sanity_module = {_toml_str(target.sanity_module)}",
        f"needs_wf_helper = {'true' if target.needs_wf_helper else 'false'}",
    ]
    return "\n".join(lines) + "\n"


def _lean_pattern(req: ScaffoldRequest) -> str:
    binders: list[str] = []
    for p in req.params:
        binders.extend(["width", "signed"] if p.kind == "int_ty" else [_snake_to_camel(p.name)])
    return f".{req.lean_ctor}" if not binders else f".{req.lean_ctor} " + " ".join(binders)


def _render_mir_ty_lean_ctor(req: ScaffoldRequest) -> str:
    if not req.params:
        return f"  | {req.lean_ctor}"
    type_map = {"ty": "MirTy", "ty_list": "List MirTy", "mutability": "Mutability", "bool": "Bool", "nat": "Nat"}
    parts = [
        "(width : IntWidth) (signed : Bool)"
        if p.kind == "int_ty"
        else f"({_snake_to_camel(p.name)} : {type_map[p.kind]})"
        for p in req.params
    ]
    return f"  | {req.lean_ctor} " + " ".join(parts)


def _render_mir_ty_beq_arm(req: ScaffoldRequest) -> str:
    if not req.params:
        return f"    | .{req.lean_ctor}, .{req.lean_ctor} => true"
    lhs, rhs, checks = [], [], []
    eq_fn = {"ty": "MirTy.beq", "ty_list": "MirTy.beqList", "mutability": "Mutability.beq", "nat": "Nat.beq"}
    for p in req.params:
        if p.kind == "int_ty":
            lhs.extend(["width1", "signed1"])
            rhs.extend(["width2", "signed2"])
            checks.append("IntWidth.beq width1 width2 && (signed1 == signed2)")
            continue
        b = _snake_to_camel(p.name)
        v1, v2 = f"{b}1", f"{b}2"
        lhs.append(v1)
        rhs.append(v2)
        checks.append(f"({v1} == {v2})" if p.kind == "bool" else f"{eq_fn[p.kind]} {v1} {v2}")
    return f"    | .{req.lean_ctor} {' '.join(lhs)}, .{req.lean_ctor} {' '.join(rhs)} => {' && '.join(checks)}"


def _mir_ty_rust_field_type(kind: str) -> str:
    return {"ty": "Box<Ty>", "ty_list": "Vec<Ty>", "mutability": "Mutability", "int_ty": "IntTy", "bool": "bool", "nat": "usize"}[kind]


def _render_mir_ty_rust_variant(req: ScaffoldRequest) -> str:
    if req.rust_style == "unit":
        return f"    {req.rust_variant},"
    if req.rust_style == "tuple":
        return f"    {req.rust_variant}({', '.join(_mir_ty_rust_field_type(p.kind) for p in req.params)}),"
    lines = [f"    {req.rust_variant} {{"]
    for p in req.params:
        if p.kind == "ty":
            lines.append('        #[serde(serialize_with = "serialize_boxed_ty")]')
        elif p.kind == "ty_list":
            lines.append('        #[serde(serialize_with = "serialize_ty_slice")]')
        lines.append(f"        {p.name}: {_mir_ty_rust_field_type(p.kind)},")
    lines.append("    },")
    return "\n".join(lines)


def _render_mir_ty_lean_emitter_arm(req: ScaffoldRequest) -> str:
    ctor = f"Trusted.MirAst.MirTy.{req.lean_ctor}"
    if req.rust_style == "unit":
        return f'        Ty::{req.rust_variant} => "{ctor}".into(),'
    binds = ["ity" if (req.rust_style == "tuple" and p.kind == "int_ty") else p.name for p in req.params]
    pat = (
        f"Ty::{req.rust_variant}({', '.join(binds)})"
        if req.rust_style == "tuple"
        else f"Ty::{req.rust_variant} {{ {', '.join(binds)} }}"
    )
    fmt_tokens, fmt_args = [ctor], []
    for p, b in zip(req.params, binds):
        if p.kind == "ty":
            fmt_tokens.append("{}")
            fmt_args.append(f"ty_at(tys, {b}, indent)")
        elif p.kind == "ty_list":
            fmt_tokens.append("{}")
            fmt_args.append(f"list_pretty({b}, indent, |v, i| ty_at(tys, v, i))")
        elif p.kind == "mutability":
            fmt_tokens.append("Trusted.MirAst.Mutability.{}")
            fmt_args.append(f"{b}.lean_name()")
        elif p.kind == "int_ty":
            fmt_tokens.append("Trusted.MirAst.IntWidth.{} {}")
            fmt_args.extend([f"{b}.width.lean_name()", f"{b}.signed"])
        else:
            fmt_tokens.append(f"{{{b}}}")
    fmt_str = "(" + " ".join(fmt_tokens) + ")"
    return f'        {pat} => format!("{fmt_str}", {", ".join(fmt_args)}),' if fmt_args else f'        {pat} => format!("{fmt_str}"),'


def render_lean_skeleton(req: ScaffoldRequest) -> str:
    """Render Lean AST, semantics dispatch, and refutation skeletons."""
    target = _guard_target_for(req)
    guard_id = _guard_id_for(req)
    pat = _lean_pattern(req)
    if req.kind == "core-call":
        if req.category == "panic_intrinsic":
            op_pat = f"({pat})" if req.params else pat
            arm_header = f"  | .coreCall {op_pat} args dst none unwind =>"
        else:
            arm_header = f"  | {pat}, _ =>"
        return (
            "-- 1. trusted/lean/Trusted/MirAst/Terminators.lean (CoreCallOp)\n"
            f"{render_lean_ctor(_to_intrinsic_spec(req))}\n\n"
            f"-- 2. {target.target_file} (`{target.lean_fn_name}`)\n"
            f"{arm_header}\n"
            "    -- Validate operands, memory safety, and destination type (fail closed).\n"
            f"    {target.lean_fail_closed_ret}\n\n"
            f"-- 3. ci/fixtures/guard_mutation/{target.fixture_module}.lean\n"
            f"/-- Guard `{guard_id}`: replace with concrete negative refutation. -/\n"
            f"theorem refute_{guard_id} : True :=\n"
            "  trivial\n"
        )
    unsized_line = (
        f"  | {pat} => true\n" if req.unsized else "  -- Sized type: falls through `| _ => false` in `isUnsizedTy`.\n"
    )
    return (
        "-- 1. trusted/lean/Trusted/MirAst/Types.lean (MirTy & MirTy.beq)\n"
        f"{_render_mir_ty_lean_ctor(req)}\n\n"
        "-- In `MirTy.beq`:\n"
        f"{_render_mir_ty_beq_arm(req)}\n\n"
        "-- In `isUnsizedTy`:\n"
        f"{unsized_line}\n"
        "-- 2. trusted/lean/Trusted/MirSemantics/Layout.lean (layoutOfTyV2)\n"
        f"  | {pat} =>\n"
        "    -- Compute size and alignLog2; return `none` on ill-formed layout.\n"
        "    none\n\n"
        "-- 3. Additional touchpoints: Bytes.lean, Memory.lean, Step/CoreDispatchV2.lean\n\n"
        f"-- 4. ci/fixtures/guard_mutation/{target.fixture_module}.lean\n"
        f"/-- Guard `{guard_id}`: replace with concrete layout/validity refutation. -/\n"
        f"theorem refute_{guard_id} : True :=\n"
        "  trivial\n"
    )


def render_rust_skeleton(req: ScaffoldRequest) -> str:
    """Render Rust IR, Lean emitter, extractor, and test skeletons."""
    if req.kind == "core-call":
        spec = _to_intrinsic_spec(req)
        path_patterns = " | ".join(f'"{p}"' for p in req.rust_paths)
        extract_loc = (
            "trusted/rustc-capture/src/extract/calls.rs (`terminator` / `admit_core_panicking_abort`)"
            if req.category == "panic_intrinsic"
            else "trusted/rustc-capture/src/extract/calls/core_ops.rs (`core_call_op`)"
        )
        return (
            "// 1. trusted/rustc-capture/src/ir/terminators.rs\n"
            f"{render_rust_ir_variant(spec)}\n\n"
            "// In `Terminator::ast_nodes`:\n"
            f"            {render_rust_ast_nodes_arm(spec)}\n\n"
            "// 2. trusted/rustc-capture/src/lean.rs (`core_call_op`)\n"
            f"        {render_lean_emitter_arm(spec)}\n\n"
            f"// 3. {extract_loc}\n"
            f"        {path_patterns} => {{\n"
            f"            // Validate signature and ABI before returning ir::CoreCallOp::{req.rust_variant}.\n"
            '            Err("unimplemented extraction arm".into())\n'
            "        }\n\n"
            "// 4. tests/rustc-capture/tests/typed_capture.rs\n"
            "#[test]\n"
            f"fn captures_{req.op_id}_and_rejects_out_of_profile() {{\n"
            "    // Positive fixture + negative refusal verifying diagnostic substring.\n"
            "}\n\n"
            "// 5. Miri differential test (tests/differential/ & tests/corpora/)\n"
            "#[test]\n"
            f"fn differential_miri_{req.op_id}() {{\n"
            "    // Compare Lean Profile v2 evaluation against pinned Miri oracle.\n"
            "}\n"
        )

    ty_params = [p for p in req.params if p.kind in ("ty", "ty_list")]
    expr = " + ".join(
        f"{p.name}.iter().map(Self::ast_nodes).sum::<usize>()" if p.kind == "ty_list" else f"{p.name}.ast_nodes()"
        for p in ty_params
    )
    if req.rust_style == "unit":
        ast_arm = f"            Self::{req.rust_variant} => 1,"
        retag_arm = f"            Self::{req.rust_variant} => false,"
    elif req.rust_style == "tuple":
        binds = [p.name if p.kind in ("ty", "ty_list") else "_" for p in req.params]
        ast_arm = f"            Self::{req.rust_variant}({', '.join(binds)}) => {'1 + ' + expr if expr else '1'},"
        retag_arm = f"            Self::{req.rust_variant}(..) => false,"
    else:
        if not ty_params:
            ast_arm = f"            Self::{req.rust_variant} {{ .. }} => 1,"
        else:
            extra = ", .." if len(ty_params) < len(req.params) else ""
            ast_arm = f"            Self::{req.rust_variant} {{ {', '.join(p.name for p in ty_params)}{extra} }} => 1 + {expr},"
        retag_arm = f"            Self::{req.rust_variant} {{ .. }} => false,"
    path_hint = f" // Rust path(s): {', '.join(req.rust_paths)}" if req.rust_paths else ""
    return (
        "// 1. trusted/rustc-capture/src/ir/types.rs (`pub enum Ty`)\n"
        f"{_render_mir_ty_rust_variant(req)}\n\n"
        "// In `Ty::ast_nodes`:\n"
        f"{ast_arm}\n\n"
        "// In `Ty::is_retag_noop` (default false is fail-closed):\n"
        f"{retag_arm}\n\n"
        "// 2. trusted/rustc-capture/src/lean.rs (`ty_at`)\n"
        f"{_render_mir_ty_lean_emitter_arm(req)}\n\n"
        "// 3. trusted/rustc-capture/src/extract/types.rs (`ty_in`)\n"
        f"// Match rustc `TyKind` -> `Ty::{req.rust_variant}`.{path_hint}\n\n"
        "// 4. tests/rustc-capture/tests/typed_capture.rs\n"
        "#[test]\n"
        f"fn captures_ty_{req.op_id}_and_rejects_ill_formed() {{\n"
        "    // Positive typed capture + negative refusal asserting diagnostic substring.\n"
        "}\n\n"
        "// 5. Miri differential test (tests/differential/ & tests/corpora/)\n"
        "#[test]\n"
        f"fn differential_miri_ty_{req.op_id}() {{\n"
        "    // Compare Lean Profile v2 layout/validity/eval against pinned Miri oracle.\n"
        "}\n"
    )


def render_verification_checklist() -> list[str]:
    """Return exact next-step verification commands in execution order."""
    return [
        "python3 -I -B ci/gen_stdlib_intrinsics.py --check",
        "python3 -I -B ci/check_taxonomy_lockstep.py",
        "python3 -I -B ci/check_v2_coverage_manifest.py",
        "python3 -I -B ci/generate_semantics_profile_card.py --check",
        "python3 -I -B ci/mir_preflight_checks.py --base origin/main --head HEAD",
        "python3 -I -B ci/check_guard_mutation.py --diff-base origin/main",
    ]


def build_scaffold_bundle(req: ScaffoldRequest, *, repo_root: Path) -> dict[str, Any]:
    """Validate `req` and construct all deterministic scaffold artifacts."""
    validate_request(req, repo_root=repo_root)
    target = _guard_target_for(req)
    is_cc = req.kind == "core-call"
    if not is_cc:
        rust_extract = "trusted/rustc-capture/src/extract/types.rs"
    elif req.category == "panic_intrinsic":
        rust_extract = "trusted/rustc-capture/src/extract/calls.rs"
    else:
        rust_extract = "trusted/rustc-capture/src/extract/calls/core_ops.rs"
    return {
        "schema": SCHEMA_ID,
        "kind": req.kind,
        "id": req.op_id,
        "lean_ctor": req.lean_ctor,
        "rust_variant": req.rust_variant,
        "rust_style": req.rust_style,
        "category": req.category,
        "cluster": req.cluster,
        "guard_id": _guard_id_for(req),
        "target_paths": {
            "stdlib_intrinsics": "ci/stdlib_intrinsics.toml" if is_cc else None,
            "canonical_taxonomy": "tools/anneal-corpus-scan/canonical_taxonomy_v1.json",
            "v2_coverage": f"tests/corpora/v2_coverage/{req.cluster}/{req.op_id}.json",
            "guard_mutation_shard": target.shard_rel,
            "guard_refutation_lean": f"ci/fixtures/guard_mutation/{target.fixture_module}.lean",
            "lean_ast": "trusted/lean/Trusted/MirAst/Terminators.lean" if is_cc else "trusted/lean/Trusted/MirAst/Types.lean",
            "lean_semantics": target.target_file,
            "rust_ir": "trusted/rustc-capture/src/ir/terminators.rs" if is_cc else "trusted/rustc-capture/src/ir/types.rs",
            "rust_lean_emitter": "trusted/rustc-capture/src/lean.rs",
            "rust_extract": rust_extract,
            "typed_capture_tests": "tests/rustc-capture/tests/typed_capture.rs",
        },
        "artifacts": {
            "stdlib_intrinsics_toml": render_stdlib_intrinsics_toml(req),
            "taxonomy_patch": render_taxonomy_patch(req, repo_root=repo_root),
            "v2_coverage_fragment": render_v2_coverage_fragment(req),
            "guard_mutation_toml": render_guard_mutation_toml(req),
            "lean_skeleton": render_lean_skeleton(req),
            "rust_skeleton": render_rust_skeleton(req),
        },
        "verification_checklist": render_verification_checklist(),
    }


def _render_checklist_md(bundle: dict[str, Any]) -> str:
    lines = [f"# Verification Checklist for `{bundle['id']}` (`{bundle['kind']}`)", "", "## Target Paths", ""]
    lines.extend(f"- `{k}`: `{v}`" for k, v in bundle["target_paths"].items() if v is not None)
    lines.extend(["", "## Lockstep & Guard Verification Commands", ""])
    lines.extend(f"{i}. `{cmd}`" for i, cmd in enumerate(bundle["verification_checklist"], 1))
    return "\n".join(lines) + "\n"


def render_human_preview(bundle: dict[str, Any]) -> str:
    """Format a deterministic human-readable `--dry-run` preview."""
    arts = bundle["artifacts"]
    toml_block = (
        arts["stdlib_intrinsics_toml"].rstrip()
        if arts["stdlib_intrinsics_toml"] is not None
        else "# Not applicable for `mir-ty` (registry tracks `CoreCallOp` only)."
    )
    sections = [
        f"=== Anneal MIR Op Scaffold Preview ({bundle['kind']}: {bundle['id']}) ===",
        f"Lean ctor: {bundle['lean_ctor']} | Rust variant: {bundle['rust_variant']} "
        f"| Style: {bundle['rust_style']} | Cluster: {bundle['cluster']}",
        "",
        "--- [1/6] ci/stdlib_intrinsics.toml ---",
        toml_block,
        "",
        "--- [2/6] tools/anneal-corpus-scan/canonical_taxonomy_v1.json ---",
        json.dumps(arts["taxonomy_patch"], indent=2, sort_keys=True),
        "",
        f"--- [3/6] {bundle['target_paths']['v2_coverage']} ---",
        json.dumps(arts["v2_coverage_fragment"], indent=2),
        "",
        f"--- [4/6] {bundle['target_paths']['guard_mutation_shard']} ---",
        arts["guard_mutation_toml"].rstrip(),
        "",
        "--- [5/6] Lean & Rust Match-Arm / Test Skeletons ---",
        arts["lean_skeleton"].rstrip(),
        "",
        arts["rust_skeleton"].rstrip(),
        "",
        "--- [6/6] Next-Step Verification Checklist ---",
        *(f"  {i}. {cmd}" for i, cmd in enumerate(bundle["verification_checklist"], 1)),
    ]
    return "\n".join(sections) + "\n"


def validate_output_dir(raw_output_dir: str | Path, *, repo_root: Path) -> Path:
    """Validate `--output-dir` against traversal, symlinks, and protected trees."""
    raw_str = os.fspath(raw_output_dir)
    if not raw_str or not raw_str.strip():
        raise ValueError("--output-dir must not be empty")
    if any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in raw_str):
        raise ValueError("--output-dir contains forbidden control characters")
    if ".." in re.split(r"[/\\]+", raw_str):
        raise ValueError(f"--output-dir must not contain path traversal ('..'): {raw_str!r}")

    candidate = Path(raw_str)
    was_relative = not candidate.is_absolute()
    if was_relative:
        cwd = Path.cwd()
        candidate = cwd / candidate
        walk_base = cwd
        walk_parts = Path(raw_str).parts
    else:
        tmp_root = Path(tempfile.gettempdir())
        try:
            rel_tmp = candidate.relative_to(tmp_root)
        except ValueError:
            walk_base = Path(candidate.anchor) if candidate.anchor else Path(".")
            walk_parts = candidate.parts[1:] if candidate.anchor else candidate.parts
        else:
            walk_base = tmp_root
            walk_parts = rel_tmp.parts

    cur = walk_base
    for part in walk_parts:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"--output-dir path must not traverse or target a symlink: {cur}")
    if candidate.is_symlink():
        raise ValueError(f"--output-dir path must not target a symlink: {candidate}")
    if candidate.exists() and not candidate.is_dir():
        raise ValueError(f"--output-dir exists and is not a directory: {candidate}")

    resolved_repo = repo_root.resolve()
    resolved_out = candidate.resolve(strict=False)
    try:
        rel_in_repo = resolved_out.relative_to(resolved_repo)
    except ValueError:
        rel_in_repo = None
    if rel_in_repo is not None:
        if not rel_in_repo.parts:
            raise ValueError("--output-dir must not be the repository root itself")
        if rel_in_repo.parts[0].lower() in PROTECTED_REPO_PREFIXES:
            raise ValueError(
                f"--output-dir must not target protected repository path `{rel_in_repo.as_posix()}`"
            )
    return resolved_out


def _safe_write_under(base_dir: Path, rel_path: str, content: str) -> Path:
    rel = Path(rel_path)
    if rel.is_absolute() or ".." in rel.parts:
        raise ValueError(f"invalid relative artifact path: {rel_path!r}")
    dest = base_dir / rel
    cur = base_dir
    for part in rel.parts[:-1]:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"refusing to traverse symlink directory: {cur}")
        cur.mkdir(exist_ok=True)
    if dest.is_symlink():
        raise ValueError(f"refusing to overwrite symlink file: {dest}")
    try:
        dest.resolve(strict=False).relative_to(base_dir.resolve())
    except ValueError as exc:
        raise ValueError(f"artifact destination escapes output dir: {dest}") from exc
    dest.write_text(content, encoding="utf-8")
    return dest


def write_output_bundle(bundle: dict[str, Any], output_dir: str | Path, *, repo_root: Path) -> list[str]:
    """Write preview artifacts deterministically into `output_dir`."""
    safe_dir = validate_output_dir(output_dir, repo_root=repo_root)
    safe_dir.mkdir(parents=True, exist_ok=True)
    arts = bundle["artifacts"]
    files: list[tuple[str, str]] = [
        ("manifest.json", json.dumps(bundle, indent=2, sort_keys=True) + "\n"),
        ("taxonomy_entry.json", json.dumps(arts["taxonomy_patch"], indent=2, sort_keys=True) + "\n"),
        (f"v2_coverage/{bundle['cluster']}/{bundle['id']}.json", json.dumps(arts["v2_coverage_fragment"], indent=2) + "\n"),
        ("guard_mutation_snippet.toml", arts["guard_mutation_toml"]),
        ("lean_skeleton.lean", arts["lean_skeleton"]),
        ("rust_skeleton.rs", arts["rust_skeleton"]),
        ("CHECKLIST.md", _render_checklist_md(bundle)),
    ]
    if arts["stdlib_intrinsics_toml"] is not None:
        files.insert(1, ("stdlib_intrinsics_snippet.toml", arts["stdlib_intrinsics_toml"]))
    for rel, content in files:
        _safe_write_under(safe_dir, rel, content)
    return [rel for rel, _ in files]


def _insert_intrinsic_before_excluded(reg_text: str, snippet: str) -> str:
    """Insert a `[[intrinsics]]` entry before `[[excluded]]` (or at EOF)."""
    m = re.search(r"(?m)^(?:# -+\n(?:#[^\n]*\n)*\n*)?\[\[excluded\]\]", reg_text)
    if m is None:
        sep = "" if reg_text.endswith("\n\n") else ("\n" if reg_text.endswith("\n") else "\n\n")
        return reg_text + sep + snippet
    prefix = reg_text[: m.start()].rstrip("\n")
    suffix = reg_text[m.start() :]
    return prefix + "\n\n" + snippet.rstrip("\n") + "\n\n" + suffix


def apply_safe_non_tcb_changes(
    req: ScaffoldRequest, bundle: dict[str, Any], *, repo_root: Path
) -> dict[str, Any]:
    """Opt-in `--apply`: write ONLY safe additive non-TCB repo files."""
    arts = bundle["artifacts"]
    updated: list[str] = []
    new_reg_text: str | None = None
    reg_text = ""
    reg_path = repo_root / "ci/stdlib_intrinsics.toml"

    if req.kind == "core-call":
        if req.status != "planned":
            raise ValueError(
                "--apply requires --status planned for core-call so "
                "ci/gen_stdlib_intrinsics.py --check stays green before trusted/ lands"
            )
        taxonomy = _load_taxonomy(repo_root)
        tax_cids = {
            c["id"]
            for c in taxonomy.get("constructs", [])
            if isinstance(c, dict) and isinstance(c.get("id"), str)
        }
        if req.new_taxonomy_construct or req.taxonomy_construct not in tax_cids:
            raise ValueError(
                "--apply does not edit canonical_taxonomy_v1.json and therefore "
                "requires an existing --taxonomy-construct for core-call so "
                "ci/gen_stdlib_intrinsics.py --check stays green"
            )
        reg_text = _read_regular_text(repo_root, "ci/stdlib_intrinsics.toml")
        snippet = arts["stdlib_intrinsics_toml"]
        assert snippet is not None
        new_reg_text = _insert_intrinsic_before_excluded(reg_text, snippet)
        with tempfile.TemporaryDirectory(prefix="anneal-scaffold-check-") as tmp:
            tmp_reg = Path(tmp) / "stdlib_intrinsics.toml"
            tmp_reg.write_text(new_reg_text, encoding="utf-8")
            _, _, reg_errs = load_registry(tmp_reg)
            if reg_errs:
                raise ValueError(f"merged stdlib_intrinsics.toml failed validation: {reg_errs[0]}")

    cov_rel = Path(bundle["target_paths"]["v2_coverage"])
    if _has_symlink_component(repo_root, cov_rel):
        raise ValueError(f"symlink forbidden at {cov_rel.as_posix()}")
    cur_anc = repo_root
    for part in cov_rel.parent.parts:
        cur_anc = cur_anc / part
        if cur_anc.exists() and not cur_anc.is_dir():
            raise ValueError(f"expected directory at {cur_anc}, found non-directory")
    cov_path = repo_root / cov_rel
    if cov_path.exists():
        raise ValueError(f"V2Coverage fragment already exists: {cov_rel.as_posix()}")

    cov_parent_existed = cov_path.parent.exists()
    wrote_reg = False
    wrote_cov = False
    try:
        if new_reg_text is not None:
            reg_path.write_text(new_reg_text, encoding="utf-8")
            wrote_reg = True
            updated.append("ci/stdlib_intrinsics.toml")

        cov_path.parent.mkdir(parents=True, exist_ok=True)
        cov_path.write_text(
            json.dumps(arts["v2_coverage_fragment"], indent=2) + "\n", encoding="utf-8"
        )
        wrote_cov = True
        _, cov_errs = load_v2_coverage_fragments(repo_root)
        if cov_errs:
            raise ValueError(
                f"generated v2_coverage fragment failed validation: {cov_errs[0]}"
            )
        updated.append(cov_rel.as_posix())
    except BaseException:
        if wrote_cov:
            cov_path.unlink(missing_ok=True)
        if not cov_parent_existed and cov_path.parent.is_dir():
            try:
                cov_path.parent.rmdir()
            except OSError:
                pass
        if wrote_reg:
            reg_path.write_text(reg_text, encoding="utf-8")
        raise

    followups = [
        bundle["target_paths"][k]
        for k in (
            "canonical_taxonomy", "guard_mutation_shard", "guard_refutation_lean",
            "lean_ast", "lean_semantics", "rust_ir", "rust_lean_emitter",
            "rust_extract", "typed_capture_tests",
        )
    ]
    return {"applied_files": updated, "manual_followups": followups}


def _add_shared_args(parser: argparse.ArgumentParser, *, kind: str) -> None:
    parser.add_argument("--id", required=True, dest="op_id", help="Snake-case op/type ID.")
    parser.add_argument("--lean-ctor", required=True, help="Lean constructor (lowerCamelCase).")
    parser.add_argument("--rust-variant", required=True, help="Rust enum variant (PascalCase).")
    parser.add_argument("--rust-style", choices=sorted(VALID_RUST_STYLES), default=None)
    pk = sorted(CORE_CALL_PARAM_KINDS if kind == "core-call" else VALID_MIR_TY_PARAM_KINDS)
    parser.add_argument("--param", action="append", default=[], metavar="NAME:KIND", help=f"Kinds: {', '.join(pk)}.")
    parser.add_argument("--taxonomy-construct", default=None)
    parser.add_argument("--new-taxonomy-construct", action="store_true")
    parser.add_argument("--cluster", choices=sorted(VALID_CLUSTERS), default=None)
    parser.add_argument("--issue", type=int, default=DEFAULT_TRACKING_ISSUE)
    parser.add_argument("--notes", default="")
    parser.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="Print preview without writing files (default).")
    mode.add_argument("--output-dir", default=None, help="Write deterministic preview files here.")
    mode.add_argument("--apply", action="store_true", help="Opt-in: apply safe additive non-TCB updates only.")
    parser.add_argument("--json", action="store_true", help="Emit JSON to stdout.")


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="scaffold_mir_op.py",
        description="0-TCB scaffolder for CoreCallOp/MirTy additions (`core-call`, `mir-ty`, or `--kind`).",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    cc = sub.add_parser("core-call", help="Scaffold a new Tier-2 CoreCallOp intrinsic.")
    _add_shared_args(cc, kind="core-call")
    cc.add_argument("--category", required=True, choices=sorted(CORE_CALL_CATEGORIES))
    cc.add_argument("--rust-path", action="append", required=True, dest="rust_paths")
    cc.add_argument("--status", choices=sorted(INTRINSIC_STATUSES), default="planned")
    cc.add_argument("--can-panic", action="store_true")
    cc.add_argument("--diverges", action="store_true")
    cc.add_argument("--requires-unsafe", action="store_true")
    cc.add_argument("--tier1-ineligible-reason", default=None)
    cc.add_argument("--unsafe-class", default=None)

    mt = sub.add_parser("mir-ty", help="Scaffold a new MirTy / ir::Ty constructor.")
    _add_shared_args(mt, kind="mir-ty")
    mt.add_argument("--category", default="memory_refs_slices")
    mt.add_argument("--rust-path", action="append", default=[], dest="rust_paths")
    mt.add_argument("--unsized", action="store_true")
    mt.add_argument("--unsafe-class", default="none")
    return parser


_VALUE_OPTIONS = frozenset({
    "--id", "--lean-ctor", "--rust-variant", "--rust-style", "--param",
    "--taxonomy-construct", "--cluster", "--issue", "--notes", "--repo-root",
    "--output-dir", "--category", "--rust-path", "--status",
    "--tier1-ineligible-reason", "--unsafe-class",
})


def _normalize_argv(argv: list[str]) -> list[str]:
    """Allow `--kind <core-call|mir-ty>` as an ergonomic alias for subcommands."""
    if not argv:
        return argv
    kind_val: str | None = None
    cleaned: list[str] = []
    i = 0
    while i < len(argv):
        tok = argv[i]
        if tok == "--":
            cleaned.extend(argv[i:])
            break
        if tok in _VALUE_OPTIONS:
            cleaned.append(tok)
            if i + 1 < len(argv):
                cleaned.append(argv[i + 1])
                i += 2
            else:
                i += 1
            continue
        if tok == "--kind":
            if i + 1 >= len(argv):
                raise ValueError("--kind requires a value (`core-call` or `mir-ty`)")
            if kind_val is not None:
                raise ValueError("--kind may only be specified once")
            kind_val = argv[i + 1]
            i += 2
            continue
        if tok.startswith("--kind="):
            if kind_val is not None:
                raise ValueError("--kind may only be specified once")
            kind_val = tok.split("=", 1)[1]
            i += 1
            continue
        cleaned.append(tok)
        i += 1
    if kind_val is None:
        return argv
    if kind_val not in ("core-call", "mir-ty"):
        raise ValueError(f"invalid --kind {kind_val!r}; expected 'core-call' or 'mir-ty'")
    if cleaned and cleaned[0] in ("core-call", "mir-ty"):
        if cleaned[0] != kind_val:
            raise ValueError(f"conflicting subcommand {cleaned[0]!r} and --kind {kind_val!r}")
        return cleaned
    return [kind_val, *cleaned]


def _request_from_args(args: argparse.Namespace) -> ScaffoldRequest:
    kind = args.command
    rust_style = args.rust_style or ("struct" if args.param else "unit")
    params = _parse_params(args.param, kind=kind, rust_style=rust_style)
    if kind == "core-call":
        cat = args.category
        req_unsafe = bool(args.requires_unsafe)
        return ScaffoldRequest(
            kind="core-call",
            op_id=args.op_id,
            lean_ctor=args.lean_ctor,
            rust_variant=args.rust_variant,
            rust_style=rust_style,
            category=cat,
            taxonomy_construct=args.taxonomy_construct or DEFAULT_CORE_CALL_TAXONOMY_CONSTRUCT[cat],
            new_taxonomy_construct=bool(args.new_taxonomy_construct),
            rust_paths=tuple(args.rust_paths),
            params=params,
            cluster=args.cluster or ("CallsTermV2" if cat == "panic_intrinsic" else "CoreDispatchV2"),
            issue_number=args.issue,
            status=args.status,
            can_panic=bool(args.can_panic or cat == "panic_intrinsic"),
            diverges=bool(args.diverges or cat == "panic_intrinsic"),
            requires_unsafe=req_unsafe,
            tier1_ineligible_reason=(
                args.tier1_ineligible_reason
                if args.tier1_ineligible_reason is not None
                else DEFAULT_CORE_CALL_TIER1_REASON[cat]
            ),
            unsized=False,
            unsafe_class=args.unsafe_class if args.unsafe_class is not None else ("raw_ptr_deref" if req_unsafe else "none"),
            notes=args.notes,
        )
    defaulted_construct = args.taxonomy_construct is None
    return ScaffoldRequest(
        kind="mir-ty",
        op_id=args.op_id,
        lean_ctor=args.lean_ctor,
        rust_variant=args.rust_variant,
        rust_style=rust_style,
        category=args.category,
        taxonomy_construct=args.taxonomy_construct or f"ty_{args.op_id}_v2",
        new_taxonomy_construct=bool(args.new_taxonomy_construct or defaulted_construct),
        rust_paths=tuple(args.rust_paths),
        params=params,
        cluster=args.cluster or "RvaluesV2",
        issue_number=args.issue,
        status="planned",
        can_panic=False,
        diverges=False,
        requires_unsafe=False,
        tier1_ineligible_reason="",
        unsized=bool(args.unsized),
        unsafe_class=args.unsafe_class,
        notes=args.notes,
    )


def main(argv: list[str] | None = None) -> int:
    try:
        norm_argv = _normalize_argv(list(sys.argv[1:] if argv is None else argv))
    except (ValueError, OSError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    args = _build_parser().parse_args(norm_argv)
    repo_root = Path(os.path.abspath(args.repo_root))
    try:
        req = _request_from_args(args)
        bundle = build_scaffold_bundle(req, repo_root=repo_root)
        if args.output_dir is not None:
            written = write_output_bundle(bundle, args.output_dir, repo_root=repo_root)
            out_path = str(validate_output_dir(args.output_dir, repo_root=repo_root))
            summary = {
                "mode": "output-dir",
                "output_dir": out_path,
                "written_files": written,
                "verification_checklist": bundle["verification_checklist"],
            }
            if args.json:
                print(json.dumps(summary, indent=2, sort_keys=True))
            else:
                print(f"Wrote {len(written)} scaffold preview files to {out_path}:")
                for rel in written:
                    print(f"  - {rel}")
            return 0
        if args.apply:
            applied = apply_safe_non_tcb_changes(req, bundle, repo_root=repo_root)
            summary = {"mode": "apply", **applied, "verification_checklist": bundle["verification_checklist"]}
            if args.json:
                print(json.dumps(summary, indent=2, sort_keys=True))
            else:
                print("Applied safe additive non-TCB files:")
                for rel in applied["applied_files"]:
                    print(f"  - {rel}")
            return 0
        print(json.dumps(bundle, indent=2, sort_keys=True) if args.json else render_human_preview(bundle), end="")
        return 0
    except (ValueError, OSError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
