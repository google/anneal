#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Synchronized MIR completeness gap scaffolding CLI (no trusted/ edits).

Generates four artifacts for a new Profile v2 MIR completeness gap without
editing `ci/check_guard_mutation.py`, `tests/corpora/miri_ub/floor.json`,
`ci/miri_oracle_pin.json`, `trusted_bundle.rs`, or `docs/*.md`:

1. Appends a `[[guards]]` TOML entry to the cluster's guard catalog under
   `ci/guard_mutation/` (per-cluster shard if present, else `mir_step.toml`;
   fails closed if missing).
2. Appends a minimal leaf refutation theorem template to the cluster's
   `ci/fixtures/guard_mutation/<RefutationModule>.lean` (per-cluster module if
   present, else `StepRefutations.lean`; fails closed if missing).
3. Creates a per-feature Cargo integration test file
   `tests/cargo-anneal/tests/profile_v2_<gap_id>.rs`.
4. Creates an additive coverage fragment
   `tests/corpora/v2_coverage/<Cluster>/<gap_id>.json` without a placeholder
   `litmus_fixture_id`. Op-specific Tier B fixtures are added separately once
   authored, together with refreshing `tier_b_corpus_sha256` in
   `ci/miri_oracle_pin.json` and `docs/semantics/PROFILE_CARD.md`.

All target files and ID collisions are validated before any file is written.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import sys
import tomllib


GAP_ID_RE = re.compile(r"^[a-z][a-z0-9_]*$")

CLUSTER_SPECS: dict[str, dict[str, str]] = {
    "PlacesV2": {
        "cluster_catalog": "mir_step_places_v2.toml",
        "fallback_catalog": "mir_step.toml",
        "cluster_target_file": "trusted/lean/Trusted/MirSemantics/Step/PlacesV2.lean",
        "cluster_target_module": "Trusted/MirSemantics/Step/PlacesV2",
        "cluster_fixture_module": "StepPlacesRefutations",
    },
    "CoreDispatchV2": {
        "cluster_catalog": "mir_step_core_dispatch_v2.toml",
        "fallback_catalog": "mir_step.toml",
        "cluster_target_file": "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
        "cluster_target_module": "Trusted/MirSemantics/Step/CoreDispatchV2",
        "cluster_fixture_module": "StepCoreDispatchRefutations",
    },
    "RvaluesV2": {
        "cluster_catalog": "mir_step_rvalues_v2.toml",
        "fallback_catalog": "mir_step.toml",
        "cluster_target_file": "trusted/lean/Trusted/MirSemantics/Step/RvaluesV2.lean",
        "cluster_target_module": "Trusted/MirSemantics/Step/RvaluesV2",
        "cluster_fixture_module": "StepRvaluesRefutations",
    },
    "AssignV2": {
        "cluster_catalog": "mir_step_assign_v2.toml",
        "fallback_catalog": "mir_step.toml",
        "cluster_target_file": "trusted/lean/Trusted/MirSemantics/Step/AssignV2.lean",
        "cluster_target_module": "Trusted/MirSemantics/Step/AssignV2",
        "cluster_fixture_module": "StepAssignRefutations",
    },
    "CallsTermV2": {
        "cluster_catalog": "mir_step_calls_term_v2.toml",
        "fallback_catalog": "mir_step.toml",
        "cluster_target_file": "trusted/lean/Trusted/MirSemantics/Step/CallsTermV2.lean",
        "cluster_target_module": "Trusted/MirSemantics/Step/CallsTermV2",
        "cluster_fixture_module": "StepCallsTermRefutations",
    },
    "EvalStep": {
        "cluster_catalog": "mir_step_eval_step.toml",
        "fallback_catalog": "mir_step.toml",
        "cluster_target_file": "trusted/lean/Trusted/MirSemantics/Step/EvalStep.lean",
        "cluster_target_module": "Trusted/MirSemantics/Step/EvalStep",
        "cluster_fixture_module": "StepEvalRefutations",
    },
}


def _toml_str(value: str) -> str:
    """Serialize a Python string as a single-line TOML 1.0 basic string."""
    out = ['"']
    for ch in value:
        code = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\b":
            out.append("\\b")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\f":
            out.append("\\f")
        elif ch == "\r":
            out.append("\\r")
        elif code <= 0x1F or code == 0x7F:
            out.append(f"\\u{code:04X}")
        elif 0xD800 <= code <= 0xDFFF:
            raise ValueError(
                f"invalid UTF-16 surrogate U+{code:04X} in TOML string"
            )
        elif code > 0xFFFF:
            out.append(f"\\U{code:08X}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _resolve_guard_targets(
    anneal_root: Path, spec: dict[str, str]
) -> tuple[Path, Path, str, str, str]:
    """Resolve real TOML catalog and Lean refutation paths (fail closed)."""
    gm_dir = anneal_root / "ci/guard_mutation"
    cluster_cat = gm_dir / spec["cluster_catalog"]
    if cluster_cat.is_file():
        catalog_path = cluster_cat
        target_file = spec["cluster_target_file"]
        target_module = spec["cluster_target_module"]
    else:
        fallback_cat = gm_dir / spec["fallback_catalog"]
        if not fallback_cat.is_file():
            raise ValueError(
                f"guard catalog not found: expected {cluster_cat} or "
                f"{fallback_cat}"
            )
        catalog_path = fallback_cat
        target_file = "trusted/lean/Trusted/MirSemantics/Step.lean"
        target_module = "Trusted/MirSemantics/Step"

    fix_dir = anneal_root / "ci/fixtures/guard_mutation"
    cluster_fix = fix_dir / f"{spec['cluster_fixture_module']}.lean"
    if cluster_fix.is_file():
        fixture_path = cluster_fix
        fixture_module = spec["cluster_fixture_module"]
    else:
        fallback_fix = fix_dir / "StepRefutations.lean"
        if not fallback_fix.is_file():
            raise ValueError(
                f"guard refutation module not found: expected {cluster_fix} "
                f"or {fallback_fix}"
            )
        fixture_path = fallback_fix
        fixture_module = "StepRefutations"

    return catalog_path, fixture_path, target_file, target_module, fixture_module


def scaffold_mir_gap(
    *,
    anneal_root: Path,
    cluster: str,
    gap_id: str,
    issue_number: int,
    description: str = "",
) -> dict[str, object]:
    """Emit all four scaffolding artifacts atomically (preflight before write)."""
    if cluster not in CLUSTER_SPECS:
        raise ValueError(
            f"unknown cluster {cluster!r}; expected one of {sorted(CLUSTER_SPECS)}"
        )
    if not GAP_ID_RE.fullmatch(gap_id):
        raise ValueError(
            f"invalid gap_id {gap_id!r}; must match {GAP_ID_RE.pattern}"
        )
    if issue_number < 1:
        raise ValueError("issue_number must be a positive integer")

    spec = CLUSTER_SPECS[cluster]
    issue_url = f"https://github.com/google/anneal/issues/{issue_number}"
    desc = description or f"Profile v2 gap `{gap_id}` ({issue_url})"

    # Preflight ALL 4 artifact targets before writing any file to disk.
    catalog_path, fixture_path, target_file, target_module, fixture_module = (
        _resolve_guard_targets(anneal_root, spec)
    )
    guard_id = f"step_v2_{gap_id}"
    theorem_name = f"refute_{guard_id}"

    cat_text = catalog_path.read_text(encoding="utf-8")
    try:
        tomllib.loads(cat_text)
    except tomllib.TOMLDecodeError as exc:
        raise ValueError(f"invalid TOML guard catalog {catalog_path}: {exc}") from exc

    # Check guard_id uniqueness across ALL ci/guard_mutation/*.toml shards.
    for shard_p in sorted((anneal_root / "ci/guard_mutation").glob("*.toml")):
        try:
            shard_obj = tomllib.loads(shard_p.read_text(encoding="utf-8"))
        except tomllib.TOMLDecodeError as exc:
            raise ValueError(
                f"invalid TOML guard catalog {shard_p}: {exc}"
            ) from exc
        shard_ids = {
            g.get("guard_id")
            for g in shard_obj.get("guards", [])
            if isinstance(g, dict)
        }
        if guard_id in shard_ids:
            raise ValueError(f"guard_id {guard_id!r} already exists in {shard_p}")

    ftext = fixture_path.read_text(encoding="utf-8")
    if re.search(rf"\b{re.escape(theorem_name)}\b", ftext):
        raise ValueError(f"theorem {theorem_name!r} already exists in {fixture_path}")

    integ_test_path = anneal_root / "tests/cargo-anneal/tests" / f"profile_v2_{gap_id}.rs"
    if integ_test_path.exists():
        raise ValueError(f"integration test already exists: {integ_test_path}")

    v2_root = anneal_root / "tests/corpora/v2_coverage"
    cov_path = v2_root / cluster / f"{gap_id}.json"
    if cov_path.exists():
        raise ValueError(f"V2Coverage fragment already exists: {cov_path}")
    # Check global op uniqueness across all clusters under v2_coverage/.
    if v2_root.is_dir():
        for existing_frag in sorted(v2_root.rglob("*.json")):
            if existing_frag.stem == gap_id:
                raise ValueError(
                    f"V2Coverage op {gap_id!r} already exists at {existing_frag}"
                )

    # Build and preflight-validate the updated TOML guard catalog before
    # writing any file to disk.
    toml_entry = (
        "\n[[guards]]\n"
        f"guard_id = {_toml_str(guard_id)}\n"
        f"target_file = {_toml_str(target_file)}\n"
        f"target_module = {_toml_str(target_module)}\n"
        f"description = {_toml_str(desc)}\n"
        f"anchor = {_toml_str(f'-- REPLACE_WITH_EXACT_GUARD_ANCHOR_FOR_{gap_id}')}\n"
        f"replacement = {_toml_str(f'-- REPLACE_WITH_MUTATED_GUARD_FOR_{gap_id}')}\n"
        f"fixture_module = {_toml_str(fixture_module)}\n"
        f"theorem_name = {_toml_str(theorem_name)}\n"
        "needs_wf_helper = true\n"
    )
    sep = "" if cat_text.endswith("\n") else "\n"
    new_cat_text = cat_text + sep + toml_entry
    try:
        tomllib.loads(new_cat_text)
    except tomllib.TOMLDecodeError as exc:
        raise ValueError(
            f"generated TOML guard catalog is invalid for {catalog_path}: {exc}"
        ) from exc

    # All preflight checks passed; write all 4 artifacts cleanly.
    created_or_updated: list[str] = []

    # 1. Append [[guards]] entry to the TOML guard catalog.
    catalog_path.write_text(new_cat_text, encoding="utf-8")
    created_or_updated.append(catalog_path.relative_to(anneal_root).as_posix())

    # 2. Append leaf refutation theorem template.
    stub = (
        f"\n/-- Guard `{guard_id}` ({issue_url}): replace with concrete UB\n"
        "refutation. -/\n"
        f"theorem {theorem_name} : True :=\n"
        "  trivial\n"
    )
    if "\nend GuardMutation" in ftext:
        ftext = ftext.replace("\nend GuardMutation", stub + "\nend GuardMutation", 1)
    else:
        ftext = ftext + stub
    fixture_path.write_text(ftext, encoding="utf-8")
    created_or_updated.append(fixture_path.relative_to(anneal_root).as_posix())

    # 3. Per-feature Cargo integration test (auto-discovered, no Cargo.toml).
    integ_test_path.parent.mkdir(parents=True, exist_ok=True)
    integ_test_path.write_text(
        "// Copyright 2026 The Fuchsia Authors\n"
        "//\n"
        "// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0\n"
        "// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT\n"
        "// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.\n"
        "// This file may not be copied, modified, or distributed except according to\n"
        "// those terms.\n\n"
        f"//! Per-feature Profile v2 integration test scaffold for `{gap_id}`\n"
        f"//! ({issue_url}).\n\n"
        "#[test]\n"
        f"fn profile_v2_{gap_id}_scaffold_smoke() {{\n"
        f"    let gap_id = std::hint::black_box(\"{gap_id}\");\n"
        "    assert!(!gap_id.is_empty());\n"
        "}\n",
        encoding="utf-8",
    )
    created_or_updated.append(integ_test_path.relative_to(anneal_root).as_posix())

    # 4. Additive V2Coverage fragment (omit litmus_fixture_id until a real
    # op-specific Tier B fixture is added and ci/miri_oracle_pin.json is
    # refreshed).
    cov_path.parent.mkdir(parents=True, exist_ok=True)
    cov_path.write_text(
        json.dumps({
            "schema_version": 1,
            "cluster": cluster,
            "op": gap_id,
            "status": "UNBRIDGED_V2",
            "issue": issue_url,
            "notes": desc,
        }, indent=2) + "\n",
        encoding="utf-8",
    )
    created_or_updated.append(cov_path.relative_to(anneal_root).as_posix())

    return {
        "cluster": cluster,
        "gap_id": gap_id,
        "issue": issue_url,
        "files": created_or_updated,
        "next_steps": [
            "Add op-specific Tier B fixture + sidecar under tests/corpora/miri_ub/fixtures/<id>.json",
            "Refresh tier_b_corpus_sha256 in ci/miri_oracle_pin.json and run ci/generate_semantics_profile_card.py --write",
            "Set litmus_fixture_id in the V2Coverage fragment once the op-specific fixture exists",
        ],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Scaffold 4 artifacts for a Profile v2 MIR gap."
    )
    parser.add_argument(
        "--cluster",
        required=True,
        choices=sorted(CLUSTER_SPECS.keys()),
        help="Target Step/* cluster name.",
    )
    parser.add_argument(
        "--gap-id",
        required=True,
        help="Snake-case identifier for the MIR gap (e.g. endian_from_be_bytes).",
    )
    parser.add_argument(
        "--issue",
        type=int,
        required=True,
        help="Public google/anneal issue number tracking this gap.",
    )
    parser.add_argument(
        "--description",
        default="",
        help="Optional short description.",
    )
    parser.add_argument(
        "--anneal-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent.parent,
        help="Path to the anneal repository root.",
    )
    args = parser.parse_args(argv)
    try:
        report = scaffold_mir_gap(
            anneal_root=Path(os.path.abspath(args.anneal_root)),
            cluster=args.cluster,
            gap_id=args.gap_id,
            issue_number=args.issue,
            description=args.description,
        )
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
