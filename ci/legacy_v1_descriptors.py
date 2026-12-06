#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Frozen legacy `anneal-perf-record/v1` metric descriptor table."""

from __future__ import annotations

import re
from typing import Any

LEGACY_CATEGORIES = frozenset({
    "verify",
    "theory_elab",
    "memory_rss",
    "artifact_size",
    "zerocopy_proofs",
    "differential_oracle",
})

AUDIT_TIMING_MS_KEYS: tuple[tuple[str, str], ...] = (
    ("conRon", "con_ron"),
    ("exportExpected", "export_expected"),
    ("exportProof", "export_proof"),
    ("initPrimitives", "init_primitives"),
    ("nanoda", "nanoda"),
    ("paranoidQuorum", "paranoid_quorum"),
    ("rustCompare", "rust_compare"),
    ("sysrootPins", "sysroot_pins"),
    ("targetConsts", "target_consts"),
    ("total", "total"),
)
_AUDIT_TIMING_SLUGS = frozenset(slug for _, slug in AUDIT_TIMING_MS_KEYS)

_LEGACY_SUITE_MAP = {
    "verify": ("verify_scalar", "verify_pipeline"),
    "theory_elab": ("theory_elab", "mir_theory_auto"),
    "artifact_size": ("artifact_footprints", "ci_packaging"),
    "zerocopy_proofs": ("zerocopy_proofs", "first_customer"),
    "differential_oracle": ("differential_oracle", "tcb_assurance"),
}


def _enrich_v1_descriptor(desc: dict[str, Any], parts: list[str]) -> dict[str, Any]:
    """Attach canonical v2 metadata defaults to a legacy v1 descriptor."""
    cat = desc["category"]
    mid = desc["id"]
    if cat == "memory_rss":
        target = parts[1]
        if target.startswith("theory"):
            suite, subsystem = "theory_elab", "mir_theory_auto"
        elif target.startswith("zerocopy"):
            suite, subsystem = "zerocopy_proofs", "first_customer"
        elif target.startswith("verify"):
            suite, subsystem = "verify_scalar", "verify_pipeline"
        else:
            suite, subsystem = "verify_memory_cgroup", "verify_pipeline"
        signal_class = "low_variance_memory"
    else:
        if cat == "artifact_size" and mid.startswith(
            (
                "artifact_size.module.",
                "artifact_size.bundled_olean.",
                "artifact_size.bundled_olean_public.",
                "artifact_size.bundled_toolchain_raw.",
            )
        ):
            suite, subsystem = "theory_elab", "mir_theory_auto"
        else:
            suite, subsystem = _LEGACY_SUITE_MAP[cat]
        if desc["deterministic"]:
            signal_class = "deterministic_exact"
        elif mid.endswith("_artifacts_bytes"):
            signal_class = "low_variance_artifact_bytes"
        else:
            signal_class = "noisy_wall_clock"

    is_primary = False
    if cat == "verify":
        # `*_audit_*_ms` sub-timings are secondary, but `*_proof_audit_ms`
        # (whose name also contains `_audit_`) is a primary phase total.
        is_audit_subtiming = "_audit_" in mid and not mid.endswith(
            "_proof_audit_ms"
        )
        is_primary = (
            mid.endswith(("_total_ms", "f1_total_ms", "t_incr_ms"))
            or mid.endswith(("capture_ms", "proof_audit_ms"))
            or mid.endswith(("proof_to_rust_ratio", "proof_lines_count"))
        ) and not is_audit_subtiming
    elif cat == "memory_rss":
        is_primary = mid.startswith("memory_rss.verify_scalar.") or (
            mid == "memory_rss.theory_elab.max_module_maxrss_kib"
        )
    elif cat == "theory_elab":
        is_primary = parts[1] == "summary"
    elif cat == "artifact_size":
        is_primary = parts[1] != "module"
    elif cat == "zerocopy_proofs":
        is_primary = parts[1] == "suite" and not parts[2].startswith("audit_")
    elif cat == "differential_oracle":
        is_primary = True

    out = dict(desc)
    out.setdefault("suite", suite)
    out.setdefault("subsystem", subsystem)
    out.setdefault("signal_class", signal_class)
    out.setdefault("display_tier", "primary" if is_primary else "secondary")
    out.setdefault("zone", "z2-public")
    return out


LEGACY_TWO_PART_METRIC_IDS = frozenset(
    {
        "artifact_size.prefix_ndjson_zst_bytes",
    }
)
_METRIC_ID_RE = re.compile(r"^[a-z0-9_]+(\.[a-z0-9_-]+){2,}$")


def describe_legacy_v1_metric(metric_id: str) -> dict[str, Any] | None:
    """Resolve frozen v1 metadata for `metric_id`, or `None` if not v1."""
    if not isinstance(metric_id, str) or not (
        _METRIC_ID_RE.match(metric_id)
        or metric_id in LEGACY_TWO_PART_METRIC_IDS
    ):
        return None
    parts = metric_id.split(".")
    category = parts[0]
    if category not in LEGACY_CATEGORIES:
        return None

    desc: dict[str, Any]
    if category == "verify":
        subject = parts[1]
        measure = parts[2]
        if measure == "f1_total_ms":
            desc = {
                "id": metric_id,
                "label": f"{subject} verify (F1 total, capture included)",
                "category": "verify",
                "group": f"verify.{subject}.f1",
                "unit": "ms",
                "direction": "lower_is_better",
                "deterministic": False,
            }
        elif measure == "t_incr_ms":
            desc = {
                "id": metric_id,
                "label": f"{subject} verify (T_incr warm incremental)",
                "category": "verify",
                "group": f"verify.{subject}.t_incr",
                "unit": "ms",
                "direction": "lower_is_better",
                "deterministic": False,
            }
        elif measure in (
            "proof_lines_count",
            "spec_lines_count",
            "rust_lines_count",
        ):
            kind = measure.removesuffix("_lines_count")
            desc = {
                "id": metric_id,
                "label": f"{subject} {kind} lines",
                "category": "verify",
                "group": f"verify.{subject}.loc",
                "unit": "count",
                "direction": (
                    "lower_is_better" if kind == "proof" else "informational"
                ),
                "deterministic": True,
            }
        elif measure in ("proof_to_rust_ratio", "spec_to_rust_ratio"):
            is_proof = measure == "proof_to_rust_ratio"
            desc = {
                "id": metric_id,
                "label": (
                    f"{subject} proof-to-Rust ratio (R)"
                    if is_proof
                    else f"{subject} spec-to-Rust ratio"
                ),
                "category": "verify",
                "group": f"verify.{subject}.ratio",
                "unit": "x",
                "direction": (
                    "lower_is_better" if is_proof else "informational"
                ),
                "deterministic": True,
            }
        elif measure.endswith("_ms"):
            mode_raw, sep, sub_raw = measure.removesuffix("_ms").partition(
                "_audit_"
            )
            if sep and sub_raw in _AUDIT_TIMING_SLUGS:
                desc = {
                    "id": metric_id,
                    "label": (
                        f"{subject} verify ({mode_raw.replace('_', ' ')}, "
                        f"audit {sub_raw.replace('_', ' ')})"
                    ),
                    "category": "verify",
                    "group": f"verify.{subject}.audit_{sub_raw}",
                    "unit": "ms",
                    "direction": "lower_is_better",
                    "deterministic": False,
                }
            else:
                desc = _verify_phase_desc(metric_id, subject, measure)
        else:
            desc = _verify_phase_desc(metric_id, subject, measure)
    elif category == "theory_elab":
        if parts[1] == "summary":
            desc = {
                "id": metric_id,
                "label": f"theory summary ({parts[2].replace('_', ' ')})",
                "category": "theory_elab",
                "group": "theory_elab.summary",
                "unit": "ms",
                "direction": "lower_is_better",
                "deterministic": False,
            }
        else:
            mod_name = parts[1].replace("_", ".")
            desc = {
                "id": metric_id,
                "label": f"{mod_name} (cold lean -j1)",
                "category": "theory_elab",
                "group": "theory_elab.module.cold_j1",
                "unit": "ms",
                "direction": "lower_is_better",
                "deterministic": False,
            }
    elif category == "memory_rss":
        target = parts[1]
        if target == "theory_elab":
            label = "theory_elab max module RSS"
            group = "memory_rss.theory_elab"
        elif target.startswith("theory_"):
            mod_name = target[len("theory_") :].replace("_", ".")
            label = f"{mod_name} peak RSS"
            group = "memory_rss.theory_elab"
        elif target.startswith("zerocopy_"):
            unit_name = target[len("zerocopy_") :]
            label = f"zerocopy {unit_name} peak RSS"
            group = "memory_rss.zerocopy_proofs"
        else:
            label = f"{target.replace('_', ' ')} ({parts[2].replace('_', ' ')})"
            group = f"memory_rss.{target}"
        desc = {
            "id": metric_id,
            "label": label,
            "category": "memory_rss",
            "group": group,
            "unit": "KiB",
            "direction": "lower_is_better",
            "deterministic": False,
        }
    elif category == "artifact_size":
        scope = parts[1]
        if scope == "module" and len(parts) >= 4:
            mod_name = parts[2].replace("_", ".")
            part_name = parts[3].removesuffix("_bytes").replace("_", ".")
            desc = {
                "id": metric_id,
                "label": f"{mod_name} .{part_name} size",
                "category": "artifact_size",
                "group": f"artifact_size.module.{parts[2]}",
                "unit": "B",
                "direction": "lower_is_better",
                "deterministic": True,
            }
        elif scope == "bundled_olean":
            part_name = parts[2].removesuffix("_bytes")
            desc = {
                "id": metric_id,
                "label": f"bundled .olean* ({part_name})",
                "category": "artifact_size",
                "group": "artifact_size.bundled_olean",
                "unit": "B",
                "direction": "lower_is_better",
                "deterministic": True,
            }
        else:
            name_part = parts[2] if len(parts) >= 3 else parts[1]
            desc = {
                "id": metric_id,
                "label": f"{scope} {name_part.removesuffix('_bytes')}",
                "category": "artifact_size",
                "group": f"artifact_size.{scope}",
                "unit": "B",
                "direction": "lower_is_better",
                "deterministic": True,
            }
    elif category == "differential_oracle":
        section = parts[1]
        measure = parts[2]
        if section == "mutants":
            lbl = measure.removesuffix("_pct").replace("_", " ")
            desc = {
                "id": metric_id,
                "label": f"differential oracle ({section} {lbl})",
                "category": "differential_oracle",
                "group": "differential_oracle.mutants",
                "unit": "%",
                "direction": "higher_is_better",
                "deterministic": True,
            }
        else:
            lower_measures = {
                "unsound_missed_fault_count",
                "value_mismatch_count",
                "unexpected_conservative_count",
                "leg_divergence_count",
                "unsound_accept_count",
                "authority_disagreement_count",
                "conservative_over_approx_count",
                "spurious_lean_ub_count",
                "admitted_authority_ub_count",
            }
            direction = (
                "lower_is_better"
                if measure in lower_measures
                else "higher_is_better"
            )
            desc = {
                "id": metric_id,
                "label": (
                    f"differential oracle ({section} "
                    f"{measure.replace('_', ' ')})"
                ),
                "category": "differential_oracle",
                "group": f"differential_oracle.{section}",
                "unit": "count",
                "direction": direction,
                "deterministic": True,
            }
    else:
        desc = _zerocopy_desc(metric_id, parts[1], parts[2])

    return _enrich_v1_descriptor(desc, parts)


def _verify_phase_desc(
    metric_id: str, subject: str, measure: str
) -> dict[str, Any]:
    if measure.endswith("_total_ms"):
        phase = "total"
    elif measure.endswith("_capture_ms"):
        phase = "capture"
    elif measure.endswith("_proof_audit_ms"):
        phase = "proof_audit"
    else:
        phase = measure
    mode = measure.removesuffix(f"_{phase}_ms").replace("_", " ")
    unit = "B" if measure.endswith("_bytes") else "ms"
    return {
        "id": metric_id,
        "label": f"{subject} verify ({mode}, {phase.replace('_', ' ')})",
        "category": "verify",
        "group": f"verify.{subject}.{phase}",
        "unit": unit,
        "direction": "lower_is_better",
        "deterministic": False,
    }


def _zerocopy_desc(
    metric_id: str, unit_name: str, measure: str
) -> dict[str, Any]:
    if measure in (
        "banned_proof_const_hits",
        "health_errors",
        "max_rec_depth_opt",
    ):
        return {
            "id": metric_id,
            "label": f"zerocopy {unit_name} {measure.replace('_', ' ')}",
            "category": "zerocopy_proofs",
            "group": f"zerocopy_proofs.{measure}",
            "unit": "count" if measure != "max_rec_depth_opt" else "depth",
            "direction": "lower_is_better",
            "deterministic": True,
        }
    if unit_name == "suite" and measure == "verified_units_count":
        return {
            "id": metric_id,
            "label": "zerocopy verified proof units",
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.suite.count",
            "unit": "count",
            "direction": "higher_is_better",
            "deterministic": True,
        }
    if unit_name == "suite" and measure == "verified_functions_count":
        return {
            "id": metric_id,
            "label": "zerocopy verified functions",
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.suite.count",
            "unit": "count",
            "direction": "higher_is_better",
            "deterministic": True,
        }
    if unit_name == "suite" and measure == "t_batch_ms_per_fn":
        return {
            "id": metric_id,
            "label": "zerocopy suite T_batch (capture included)",
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.suite.throughput",
            "unit": "ms/fn",
            "direction": "lower_is_better",
            "deterministic": False,
        }
    if unit_name == "suite" and measure == "t_proof_ms_per_fn":
        return {
            "id": metric_id,
            "label": "zerocopy suite T_proof (capture excluded)",
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.suite.throughput",
            "unit": "ms/fn",
            "direction": "lower_is_better",
            "deterministic": False,
        }
    if unit_name == "suite" and measure == "t_incr_ms":
        return {
            "id": metric_id,
            "label": "zerocopy suite T_incr (warm 1-unit)",
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.suite.t_incr",
            "unit": "ms",
            "direction": "lower_is_better",
            "deterministic": False,
        }
    if unit_name == "suite" and measure in (
        "proof_lines_count",
        "spec_lines_count",
    ):
        is_proof = measure == "proof_lines_count"
        return {
            "id": metric_id,
            "label": (
                "zerocopy suite authored proof lines"
                if is_proof
                else "zerocopy suite specification lines"
            ),
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.suite.loc",
            "unit": "count",
            "direction": "informational",
            "deterministic": True,
        }
    if unit_name == "suite" and measure in (
        "proof_to_rust_ratio",
        "spec_to_rust_ratio",
    ):
        is_proof = measure == "proof_to_rust_ratio"
        return {
            "id": metric_id,
            "label": (
                "zerocopy suite proof-to-Rust ratio (R)"
                if is_proof
                else "zerocopy suite spec-to-Rust ratio"
            ),
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.suite.ratio",
            "unit": "x",
            "direction": "lower_is_better" if is_proof else "informational",
            "deterministic": True,
        }
    if (
        unit_name == "suite"
        and measure.startswith("audit_")
        and measure.endswith("_ms")
    ):
        sub = measure.removeprefix("audit_").removesuffix("_ms")
        return {
            "id": metric_id,
            "label": f"zerocopy suite audit ({sub.replace('_', ' ')})",
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.suite.audit_phases",
            "unit": "ms",
            "direction": "lower_is_better",
            "deterministic": False,
        }
    if unit_name == "suite":
        phase = measure.removesuffix("_ms")
        label = (
            "zerocopy suite total time"
            if phase == "total"
            else f"zerocopy suite {phase.replace('_', ' ')} time"
        )
        return {
            "id": metric_id,
            "label": label,
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.suite.total",
            "unit": "ms",
            "direction": "lower_is_better",
            "deterministic": False,
        }
    if measure == "verified_functions_count":
        return {
            "id": metric_id,
            "label": f"zerocopy {unit_name} verified functions",
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.verified_functions_count",
            "unit": "count",
            "direction": "higher_is_better",
            "deterministic": True,
        }
    if measure in ("proof_lines_count", "spec_lines_count"):
        is_proof = measure == "proof_lines_count"
        return {
            "id": metric_id,
            "label": (
                f"zerocopy {unit_name} authored proof lines"
                if is_proof
                else f"zerocopy {unit_name} specification lines"
            ),
            "category": "zerocopy_proofs",
            "group": f"zerocopy_proofs.{measure}",
            "unit": "count",
            "direction": "lower_is_better" if is_proof else "informational",
            "deterministic": True,
        }
    if measure in ("proof_to_rust_ratio", "spec_to_rust_ratio"):
        is_proof = measure == "proof_to_rust_ratio"
        return {
            "id": metric_id,
            "label": (
                f"zerocopy {unit_name} proof-to-Rust ratio"
                if is_proof
                else f"zerocopy {unit_name} spec-to-Rust ratio"
            ),
            "category": "zerocopy_proofs",
            "group": f"zerocopy_proofs.{measure}",
            "unit": "x",
            "direction": "lower_is_better" if is_proof else "informational",
            "deterministic": True,
        }
    if measure.startswith("audit_") and measure.endswith("_ms"):
        sub = measure.removeprefix("audit_").removesuffix("_ms")
        return {
            "id": metric_id,
            "label": f"zerocopy {unit_name} audit ({sub.replace('_', ' ')})",
            "category": "zerocopy_proofs",
            "group": "zerocopy_proofs.audit_phases",
            "unit": "ms",
            "direction": "lower_is_better",
            "deterministic": False,
        }
    if measure.endswith("_bytes"):
        return {
            "id": metric_id,
            "label": f"zerocopy {unit_name} {measure.replace('_', ' ')}",
            "category": "zerocopy_proofs",
            "group": f"zerocopy_proofs.{measure}",
            "unit": "B",
            "direction": "lower_is_better",
            "deterministic": True,
        }
    phase = measure.removesuffix("_ms")
    return {
        "id": metric_id,
        "label": f"zerocopy {unit_name} ({phase.replace('_', ' ')})",
        "category": "zerocopy_proofs",
        "group": f"zerocopy_proofs.{phase}",
        "unit": "ms",
        "direction": "lower_is_better",
        "deterministic": False,
    }
