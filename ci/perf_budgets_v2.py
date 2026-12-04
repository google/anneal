#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Validator and economic gate evaluator for `anneal-perf-budgets/v2`.

Implements the unified Band-1 ceilings, Band-2 monotonic downward ratchets,
kernel-constant-prefix bans (`Lean.Grind`), cold-cache provenance checks, and
Step-2 two-track economic justification (`anneal-artifact-econ/v2`) alongside
static schema consistency checks against `ci/perf_budgets.json` (v1) and
`ci/failing_canaries.json`.
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import math
import os
from pathlib import Path
import re
import sys
import tempfile
from typing import Any, Iterable

_CI_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _CI_DIR.parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import anneal_ci_lib  # noqa: E402

BUDGETS_V2_SCHEMA = "anneal-perf-budgets/v2"
FAILING_CANARIES_SCHEMA = "anneal-failing-canaries/v1"
ECON_RECEIPT_SCHEMA = "anneal-artifact-econ/v2"
CUMULATIVE_LEDGER_SCHEMA = "anneal-cum-growth-ledger/v1"
_HEX_SHA_RE = re.compile(r"^[0-9a-fA-F]{7,40}$")
_VALID_CANARY_STATUSES = frozenset({"active", "pending_reproducer_pr", "retired"})

DEFAULT_BUDGETS_V2_PATH = _CI_DIR / "perf_budgets_v2.json"
DEFAULT_BUDGETS_V1_PATH = _CI_DIR / "perf_budgets.json"
DEFAULT_FAILING_CANARIES_PATH = _CI_DIR / "failing_canaries.json"

DEFAULT_ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
VALID_LEGACY_MODES = frozenset(
    {"base_relative_until_all_canonical_compliant", "unconditional"}
)

MIB = 1 << 20
KIB = 1 << 10

_REQUIRED_V2_TOP_KEYS = frozenset(
    {
        "schema",
        "rolling",
        "required_keys",
        "regression_control_units",
        "throughput_gates",
        "economics",
        "budgets",
        "ratchets",
    }
)

_REQUIRED_ECON_KEYS = frozenset(
    {
        "public_olean_weight",
        "private_olean_weight_pre_lock",
        "private_olean_weight_post_lock",
        "private_shipping_retired",
        "multi_call_unified",
        "gross_justification_threshold_bytes",
        "cumulative_unjustified_growth_bytes",
        "cumulative_unjustified_growth_cap_bytes",
        "conron_jobs",
        "conron_rss_deadband_pct",
        "conron_rss_deadband_min_mib",
        "concision_credit_metric",
        "banned_proof_const_prefixes",
        "track1_min_roi_compress",
        "track2_max_gross_cost_per_unblocked_canary",
        "track2_min_conron_drop_pct",
        "track2_min_conron_drop_mib",
        "track2_min_cliff_latency_drop_pct",
        "track2_cliff_max_proof_olean_bytes",
        "track2_cliff_max_ndjson_growth_ratio",
        "track2b_max_gross_cost_per_cliff",
        "track2_min_closure_drop_pct",
        "track2c_max_gross_cost",
        "track2c_registered_suites",
        "track2c_canonical_units",
        "auto_ratchet_tighten_trigger_pct",
        "auto_ratchet_headroom_pct",
        "justified_growth_repins_aggregate_ratchets",
        "band1_legacy_mode",
        "waiver_auto_retire_on_migration",
        "replay_min_interleaved_runs",
        "replay_warn_ratio",
        "replay_fail_ratio_isolated",
        "failing_canaries_registry",
        "failing_canaries_requires_codeowners_and_base_ci_proof",
        "pending_adoption_waivers",
    }
)

_UNIT_FROM_PROOF_RE = re.compile(r"^zerocopy_proofs\.([^.]+)\.")
_UNIT_FROM_RSS_RE = re.compile(
    r"^memory_rss\.zerocopy_(.+?)(?:_conron(?:_jobs\d+)?)?\.maxrss_kib$"
)
_AMBIGUOUS = object()


class ValidationError(ValueError):
    """Raised when v2 budgets, canaries, or receipt inputs fail validation."""


def _reject_nonfinite_json_const(token: str) -> Any:
    raise ValueError(f"non-finite JSON constant not allowed: {token!r}")


def _ensure_regular_json_file(path: Path, label: str) -> dict[str, Any]:
    anneal_ci_lib.ensure_not_symlink(path, label, exc_type=ValidationError)
    if not path.is_file():
        raise ValidationError(f"missing {label}: {path}")
    try:
        text = path.read_text(encoding="utf-8")
        data = json.loads(
            text,
            object_pairs_hook=anneal_ci_lib.reject_duplicate_json_keys,
            parse_constant=_reject_nonfinite_json_const,
        )
    except (OSError, UnicodeDecodeError, ValueError, json.JSONDecodeError) as exc:
        raise ValidationError(f"failed to parse {label} {path}: {exc}") from exc
    if not isinstance(data, dict):
        raise ValidationError(f"{label} must be a JSON object: {path}")
    return data


def _is_finite_num(value: Any) -> bool:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return False
    try:
        return math.isfinite(value)
    except OverflowError:
        return False


def _is_finite_nonneg_num(value: Any) -> bool:
    return _is_finite_num(value) and value >= 0


def _is_non_bool_int(value: Any) -> bool:
    if not isinstance(value, int) or isinstance(value, bool):
        return False
    try:
        return math.isfinite(value)
    except OverflowError:
        return False


def _normalize_unit_id(raw: str) -> str:
    """Normalize purely numeric unit IDs to 2 digits; keep full slugs intact."""
    s = raw.strip()
    if not s:
        return ""
    if s.isascii() and s.isdigit() and len(s) <= 6:
        return f"{int(s):02d}"
    return s.replace("-", "_")


def _is_bare_numeric_unit(norm_u: str) -> bool:
    return bool(norm_u) and norm_u.isascii() and norm_u.isdigit()


def _unit_numeric_prefix(norm_u: str) -> str | None:
    if not norm_u:
        return None
    head = norm_u.split("_", 1)[0]
    if head.isascii() and head.isdigit() and len(head) <= 6:
        return f"{int(head):02d}"
    return None


def _units_alias(u1: str, u2: str) -> bool:
    """True when `u1` and `u2` are equal or one is bare numeric matching prefix."""
    if not u1 or not u2:
        return False
    if u1 == u2:
        return True
    if _is_bare_numeric_unit(u1) and _unit_numeric_prefix(u2) == u1:
        return True
    if _is_bare_numeric_unit(u2) and _unit_numeric_prefix(u1) == u2:
        return True
    return False


def _unit_matches_tag_set(unit_id: str | None, tag_set: set[str]) -> bool:
    if not unit_id or not tag_set:
        return False
    if unit_id in tag_set:
        return True
    return any(_units_alias(unit_id, t) for t in tag_set)


def _find_unit_list_collisions(units: Iterable[str]) -> list[str]:
    """Return collision errors for duplicate or bare-vs-slug overlapping IDs."""
    seen: list[str] = []
    errors: list[str] = []
    for raw in units:
        if not isinstance(raw, str) or not raw:
            continue
        nu = _normalize_unit_id(raw)
        for prev in seen:
            if _units_alias(nu, prev):
                errors.append(f"{prev}=={nu}")
                break
        seen.append(nu)
    return errors


def unit_of_metric(key: str) -> str | None:
    """Extract the `zerocopy` unit identifier from a proof or RSS metric key."""
    m = _UNIT_FROM_PROOF_RE.match(key)
    if m:
        unit = m.group(1)
        return None if unit == "suite" else unit
    m2 = _UNIT_FROM_RSS_RE.match(key)
    if m2:
        return m2.group(1)
    return None


def find_banned_proof_consts(
    reached_consts: Iterable[str],
    banned_prefixes: Iterable[str],
) -> list[str]:
    """Return sorted reached kernel constants matching any banned prefix.

    Matches exact constant name `prefix` or any descendant `prefix.<...>` so
    tactic macro aliases cannot evade the check at the kernel-term boundary.
    """
    prefixes = tuple(p for p in banned_prefixes if isinstance(p, str) and p)
    if not prefixes:
        return []
    hits: set[str] = set()
    for const_name in reached_consts:
        if not isinstance(const_name, str) or not const_name:
            continue
        for prefix in prefixes:
            if const_name == prefix or const_name.startswith(prefix + "."):
                hits.add(const_name)
                break
    return sorted(hits)


def _validate_base_ci_receipt(
    receipt: Any,
    status: str,
    cid: str,
    *,
    repo_root: Path | None = _REPO_ROOT,
) -> list[str]:
    """Validate a canary `base_ci_receipt` object fail-closed."""
    issues: list[str] = []
    if not isinstance(receipt, dict):
        return [f"canary_invalid_receipt:{cid}"]
    verified = receipt.get("verified_failing_on_base")
    if not isinstance(verified, bool):
        return [f"canary_invalid_verified_flag:{cid}"]
    if verified:
        base_sha = receipt.get("base_sha")
        if not isinstance(base_sha, str) or not _HEX_SHA_RE.match(base_sha):
            issues.append(f"canary_invalid_base_sha:{cid}")
        ci_url = receipt.get("ci_run_url")
        ci_id = receipt.get("ci_run_id")
        has_url = isinstance(ci_url, str) and ci_url.startswith("https://")
        has_id = (
            (_is_non_bool_int(ci_id) and ci_id > 0)
            or (isinstance(ci_id, str) and bool(ci_id.strip()))
        )
        if not has_url and not has_id:
            issues.append(f"canary_missing_ci_run:{cid}")
        test_path = receipt.get("test_path")
        if not isinstance(test_path, str) or not test_path.strip():
            issues.append(f"canary_missing_test_path:{cid}")
        else:
            rel = Path(test_path)
            if rel.is_absolute() or ".." in rel.parts:
                issues.append(f"canary_unsafe_test_path:{cid}")
            elif repo_root is not None:
                resolved_root = repo_root.resolve()
                cand = (resolved_root / rel).resolve()
                try:
                    cand.relative_to(resolved_root)
                except ValueError:
                    issues.append(f"canary_escaping_test_path:{cid}")
                else:
                    if status != "retired" and not cand.is_file():
                        issues.append(f"canary_missing_test_file:{cid}:{test_path}")
    elif status == "active":
        issues.append(f"canary_active_without_base_ci_proof:{cid}")
    return issues


def validate_failing_canaries(
    data: dict[str, Any], *, repo_root: Path | None = _REPO_ROOT
) -> list[str]:
    """Return static validation findings for `ci/failing_canaries.json`."""
    findings: list[str] = []
    if not isinstance(data, dict) or data.get("schema") != FAILING_CANARIES_SCHEMA:
        return [
            f"unsupported_failing_canaries_schema:{data.get('schema')!r}"
            if isinstance(data, dict)
            else "failing_canaries_not_object"
        ]
    if data.get("requires_codeowners_and_base_ci_proof") is not True:
        findings.append("failing_canaries_must_require_codeowners_and_base_ci_proof")
    canaries = data.get("canaries")
    if not isinstance(canaries, list) or not canaries:
        findings.append("failing_canaries_empty")
    else:
        seen_ids: set[str] = set()
        for idx, item in enumerate(canaries):
            if not isinstance(item, dict):
                findings.append(f"canary_not_object:{idx}")
                continue
            cid = item.get("id")
            if not isinstance(cid, str) or not cid:
                findings.append(f"canary_missing_id:{idx}")
                continue
            if cid in seen_ids:
                findings.append(f"duplicate_failing_canary:{cid}")
            seen_ids.add(cid)
            raw_status = item.get("status", "active")
            if not isinstance(raw_status, str) or raw_status not in _VALID_CANARY_STATUSES:
                findings.append(f"canary_invalid_status:{cid}:{raw_status!r}")
                continue
            findings.extend(
                _validate_base_ci_receipt(
                    item.get("base_ci_receipt"),
                    raw_status,
                    cid,
                    repo_root=repo_root,
                )
            )
    cliffs = data.get("recursion_cliffs")
    if not isinstance(cliffs, list):
        findings.append("recursion_cliffs_not_list")
    else:
        seen_units: list[str] = []
        for idx, item in enumerate(cliffs):
            if not isinstance(item, dict):
                findings.append(f"recursion_cliff_not_object:{idx}")
                continue
            unit = item.get("unit")
            if not isinstance(unit, str) or not unit:
                findings.append(f"recursion_cliff_missing_unit:{idx}")
                continue
            norm_u = _normalize_unit_id(unit)
            if any(_units_alias(norm_u, prev) for prev in seen_units):
                findings.append(f"duplicate_recursion_cliff:{norm_u}")
            seen_units.append(norm_u)
            slug = item.get("slug")
            if (
                not isinstance(slug, str)
                or not slug.strip()
                or not _units_alias(_normalize_unit_id(slug), norm_u)
            ):
                findings.append(f"recursion_cliff_invalid_slug:{unit}:{slug!r}")
            c_status = item.get("status", "active")
            if c_status not in ("active", "retired"):
                findings.append(f"recursion_cliff_invalid_status:{unit}:{c_status!r}")
            base_d = item.get("baseline_max_rec_depth")
            tgt_d = item.get("target_max_rec_depth")
            if (
                not _is_non_bool_int(base_d)
                or not _is_non_bool_int(tgt_d)
                or base_d <= tgt_d
                or tgt_d <= 0
            ):
                findings.append(f"recursion_cliff_invalid_depths:{unit}")
    return findings


def load_failing_canaries(
    path: Path = DEFAULT_FAILING_CANARIES_PATH,
    *,
    repo_root: Path | None = _REPO_ROOT,
) -> dict[str, Any]:
    """Load and validate `ci/failing_canaries.json` fail-closed."""
    data = _ensure_regular_json_file(path, "failing canaries registry")
    findings = validate_failing_canaries(data, repo_root=repo_root)
    if findings:
        raise ValidationError(
            f"invalid failing canaries registry in {path}: {'; '.join(findings)}"
        )
    return data


def validate_canaries_cross_consistency(
    v2_cfg: dict[str, Any], canaries_cfg: dict[str, Any]
) -> list[str]:
    """Verify every `max_rec_depth_opt` legacy waiver has a registered cliff."""
    issues: list[str] = []
    cliffs_by_unit: dict[str, dict[str, Any]] = {}
    for item in canaries_cfg.get("recursion_cliffs", ()):
        if (
            isinstance(item, dict)
            and isinstance(item.get("unit"), str)
            and item.get("status", "active") == "active"
        ):
            cliffs_by_unit[_normalize_unit_id(item["unit"])] = item
    for rule in v2_cfg.get("budgets", ()):
        if not isinstance(rule, dict):
            continue
        if rule.get("pattern") != "zerocopy_proofs.*.max_rec_depth_opt":
            continue
        waived = rule.get("legacy_waived_units", ())
        rule_max = rule.get("max_value")
        if isinstance(waived, list):
            for u in waived:
                if not isinstance(u, str):
                    continue
                nu = _normalize_unit_id(u)
                cliff = cliffs_by_unit.get(nu)
                if cliff is None:
                    issues.append(f"unregistered_waived_cliff_unit:{nu}")
                elif _is_finite_nonneg_num(rule_max):
                    tgt = cliff.get("target_max_rec_depth")
                    if not _is_non_bool_int(tgt) or float(tgt) > float(rule_max):
                        issues.append(
                            f"waived_cliff_target_above_budget:{nu}:{tgt}>{rule_max}"
                        )
    return issues


def _rule_matches(rule: dict[str, Any], key: str) -> bool:
    if "metric" in rule:
        return isinstance(rule["metric"], str) and rule["metric"] == key
    if "pattern" in rule:
        return isinstance(rule["pattern"], str) and fnmatch.fnmatchcase(key, rule["pattern"])
    return False


def _static_band1_max_for_metric(
    budgets: list[dict[str, Any]], key: str
) -> float | None:
    """Return tightest non-exempted Band-1 `max_value` covering `key`, if any."""
    mx: float | None = None
    for rule in budgets:
        if not isinstance(rule, dict) or not _rule_matches(rule, key):
            continue
        if rule.get("severity") == "warn":
            continue
        ex = rule.get("ratcheted_exemptions")
        if isinstance(ex, (list, tuple, set)) and key in ex:
            continue
        if "max_value" not in rule or not _is_finite_nonneg_num(rule["max_value"]):
            continue
        val = float(rule["max_value"])
        gf = rule.get("grandfathered_public_evaluators", {})
        if isinstance(gf, dict) and key in gf and _is_finite_nonneg_num(gf[key]):
            val = float(gf[key])
        mx = val if mx is None else min(mx, val)
    return mx


def validate_budgets_v2(cfg: dict[str, Any]) -> list[str]:
    """Return static schema/consistency findings (empty list means clean)."""
    findings: list[str] = []
    if not isinstance(cfg, dict) or cfg.get("schema") != BUDGETS_V2_SCHEMA:
        findings.append(
            f"invalid_schema:{cfg.get('schema')!r}" if isinstance(cfg, dict) else "cfg_not_object"
        )
        return findings

    missing_top = _REQUIRED_V2_TOP_KEYS - set(cfg.keys())
    if missing_top:
        findings.append(f"missing_top_keys:{sorted(missing_top)}")
        return findings

    econ = cfg["economics"]
    if not isinstance(econ, dict):
        findings.append("economics_not_object")
        return findings
    missing_econ = _REQUIRED_ECON_KEYS - set(econ.keys())
    if missing_econ:
        findings.append(f"missing_econ_keys:{sorted(missing_econ)}")

    if econ.get("band1_legacy_mode") not in VALID_LEGACY_MODES:
        findings.append(f"invalid_band1_legacy_mode:{econ.get('band1_legacy_mode')!r}")
    if not anneal_ci_lib.is_exact_int(econ.get("conron_jobs"), 1):
        findings.append(f"invalid_conron_jobs:{econ.get('conron_jobs')!r}")
    prefixes = econ.get("banned_proof_const_prefixes")
    if (
        not isinstance(prefixes, list)
        or not all(isinstance(p, str) and p for p in prefixes)
        or "Lean.Grind" not in prefixes
    ):
        findings.append("missing_lean_grind_ban")
    if "allowed_axioms" in econ:
        ax_cfg = econ["allowed_axioms"]
        if (
            not isinstance(ax_cfg, list)
            or not ax_cfg
            or not all(isinstance(a, str) and a for a in ax_cfg)
            or (set(ax_cfg) - DEFAULT_ALLOWED_AXIOMS)
        ):
            findings.append(f"invalid_allowed_axioms:{ax_cfg!r}")
    if not isinstance(econ.get("multi_call_unified"), bool):
        findings.append("multi_call_unified_not_bool")
    for bkey in (
        "private_shipping_retired",
        "waiver_auto_retire_on_migration",
    ):
        if not isinstance(econ.get(bkey), bool):
            findings.append(f"invalid_econ_bool:{bkey}:{econ.get(bkey)!r}")
    if econ.get("failing_canaries_requires_codeowners_and_base_ci_proof") is not True:
        findings.append(
            "failing_canaries_codeowners_proof_required:"
            f"{econ.get('failing_canaries_requires_codeowners_and_base_ci_proof')!r}"
        )
    for pos_key in (
        "public_olean_weight",
        "private_olean_weight_pre_lock",
        "private_olean_weight_post_lock",
        "gross_justification_threshold_bytes",
        "cumulative_unjustified_growth_cap_bytes",
        "conron_rss_deadband_pct",
        "conron_rss_deadband_min_mib",
        "track1_min_roi_compress",
        "track2_max_gross_cost_per_unblocked_canary",
        "track2_min_conron_drop_pct",
        "track2_min_conron_drop_mib",
        "track2_min_cliff_latency_drop_pct",
        "track2_cliff_max_proof_olean_bytes",
        "track2_cliff_max_ndjson_growth_ratio",
        "track2b_max_gross_cost_per_cliff",
        "track2_min_closure_drop_pct",
        "track2c_max_gross_cost",
        "auto_ratchet_tighten_trigger_pct",
        "auto_ratchet_headroom_pct",
        "replay_warn_ratio",
        "replay_fail_ratio_isolated",
    ):
        v = econ.get(pos_key)
        if not _is_finite_nonneg_num(v) or float(v) <= 0.0:
            findings.append(f"invalid_{pos_key}:{v!r}")
    cum_g = econ.get("cumulative_unjustified_growth_bytes")
    if not _is_non_bool_int(cum_g) or cum_g < 0:
        findings.append(f"invalid_cumulative_unjustified_growth_bytes:{cum_g!r}")
    min_runs = econ.get("replay_min_interleaved_runs")
    if not _is_non_bool_int(min_runs) or min_runs < 1:
        findings.append(f"invalid_replay_min_interleaved_runs:{min_runs!r}")
    for skey in ("concision_credit_metric", "failing_canaries_registry"):
        if not isinstance(econ.get(skey), str) or not econ[skey]:
            findings.append(f"invalid_econ_str:{skey}")
    for lkey in (
        "track2c_registered_suites",
        "track2c_canonical_units",
        "justified_growth_repins_aggregate_ratchets",
    ):
        lv = econ.get(lkey)
        if not isinstance(lv, list) or not all(isinstance(x, str) and x for x in lv):
            findings.append(f"invalid_econ_list:{lkey}")
    if isinstance(econ.get("track2c_canonical_units"), list):
        for col in _find_unit_list_collisions(econ["track2c_canonical_units"]):
            findings.append(f"colliding_canonical_units:{col}")
    if not isinstance(econ.get("pending_adoption_waivers"), list):
        findings.append("invalid_pending_adoption_waivers")

    if not isinstance(cfg.get("rolling"), dict):
        findings.append("rolling_not_object")
    if not isinstance(cfg.get("throughput_gates"), dict):
        findings.append("throughput_gates_not_object")

    budgets = cfg["budgets"]
    ratchets = cfg["ratchets"]
    req_keys = cfg["required_keys"]
    ctrl_units = cfg["regression_control_units"]

    if not isinstance(budgets, list) or not budgets:
        findings.append("empty_budgets")
        return findings
    if not isinstance(ratchets, list) or not ratchets:
        findings.append("empty_ratchets")
        return findings
    if not isinstance(req_keys, list) or not req_keys or not all(
        isinstance(rk, str) and rk for rk in req_keys
    ):
        findings.append("invalid_required_keys")
    if not isinstance(ctrl_units, list) or not ctrl_units or not all(
        isinstance(u, str) and u for u in ctrl_units
    ):
        findings.append("invalid_regression_control_units")
    else:
        for col in _find_unit_list_collisions(ctrl_units):
            findings.append(f"colliding_control_units:{col}")

    exempted_metrics: set[str] = set()
    seen_budget_selectors: set[str] = set()
    dict_budgets: list[dict[str, Any]] = []
    optional_num_fields = (
        "max_value",
        "min_value",
        "warn_value",
        "v1_target_cap",
        "max_regression_vs_trailing_median",
        "window",
        "min_history",
        "min_count_value",
        "deadband_pct",
        "deadband_min_kib",
        "min_cold_cache_eviction_pct",
        "generated_obligation_max_value",
        "generated_obligation_warn_value",
        "generated_unit_max_value",
        "legacy_hard_max_value",
        "max_worsen_pct_when_above_cap",
    )
    for idx, rule in enumerate(budgets):
        if not isinstance(rule, dict):
            findings.append(f"budget_not_object:{idx}")
            continue
        dict_budgets.append(rule)
        has_metric = "metric" in rule
        has_pattern = "pattern" in rule
        if has_metric and has_pattern:
            findings.append(f"budget_ambiguous_selector:{idx}")
        if has_metric and (not isinstance(rule["metric"], str) or not rule["metric"]):
            findings.append(f"budget_invalid_metric:{idx}")
        elif has_metric and any(ch in rule["metric"] for ch in "*?["):
            findings.append(f"budget_metric_contains_glob:{idx}:{rule['metric']}")
        if has_pattern and (not isinstance(rule["pattern"], str) or not rule["pattern"]):
            findings.append(f"budget_invalid_pattern:{idx}")
        if not has_metric and not has_pattern:
            findings.append(f"budget_missing_selector:{idx}")
        selector = rule.get("metric") if has_metric else rule.get("pattern")
        if isinstance(selector, str) and selector:
            if selector in seen_budget_selectors:
                findings.append(f"duplicate_budget_selector:{selector}")
            seen_budget_selectors.add(selector)
        for bfield in optional_num_fields:
            if bfield in rule and not _is_finite_nonneg_num(rule[bfield]):
                findings.append(f"budget_invalid_{bfield}:{idx}")
        for bool_field in (
            "base_relative_when_legacy_debt",
            "auto_retire_waiver_on_migration",
        ):
            if bool_field in rule and not isinstance(rule[bool_field], bool):
                findings.append(f"budget_invalid_{bool_field}:{idx}")
        if "severity" in rule and rule["severity"] not in ("fail", "warn"):
            findings.append(f"budget_invalid_severity:{idx}")
        if "allowed_values" in rule:
            av = rule["allowed_values"]
            if not isinstance(av, list) or not av or not all(
                isinstance(x, str) and x for x in av
            ):
                findings.append(f"budget_invalid_allowed_values:{idx}")
        if "legacy_waived_units" in rule:
            lwu = rule["legacy_waived_units"]
            if not isinstance(lwu, list) or not all(
                isinstance(x, str) and x for x in lwu
            ):
                findings.append(f"budget_invalid_legacy_waived_units:{idx}")
            else:
                for col in _find_unit_list_collisions(lwu):
                    findings.append(f"budget_colliding_legacy_waived_units:{idx}:{col}")
        if "ratcheted_exemptions" in rule:
            ex_list = rule["ratcheted_exemptions"]
            if not isinstance(ex_list, list) or not all(
                isinstance(ex, str) and ex for ex in ex_list
            ):
                findings.append(f"budget_invalid_ratcheted_exemptions:{idx}")
            else:
                exempted_metrics.update(ex_list)
        if "grandfathered_public_evaluators" in rule:
            gf = rule["grandfathered_public_evaluators"]
            if not isinstance(gf, dict) or not all(
                isinstance(gk, str) and gk and _is_finite_nonneg_num(gv)
                for gk, gv in gf.items()
            ):
                findings.append(f"budget_invalid_grandfathered:{idx}")

    if isinstance(req_keys, list):
        for rk in req_keys:
            if isinstance(rk, str) and not any(_rule_matches(rule, rk) for rule in dict_budgets):
                findings.append(f"required_key_without_budget:{rk}")

    c4_rules = [
        r for r in dict_budgets if r.get("metric") == "memory_rss.batch_4way_cgroup.maxrss_kib"
    ]
    if len(c4_rules) != 1:
        findings.append("batch_4way_cgroup_ceiling_mismatch")
    else:
        c4_max = c4_rules[0].get("max_value")
        if (
            not _is_finite_nonneg_num(c4_max)
            or float(c4_max) <= 0.0
            or float(c4_max) > 4915200.0
            or c4_rules[0].get("severity", "fail") != "fail"
        ):
            findings.append("batch_4way_cgroup_ceiling_mismatch")
        if c4_rules[0].get("required_cache_state") != "cold":
            findings.append("batch_4way_cgroup_missing_cold_cache_state")

    # Validate ratchets: tolerance_pct == 0.0 and target <= current <= Band-1.
    ratchet_by_metric: dict[str, dict[str, Any]] = {}
    for idx, r in enumerate(ratchets):
        if not isinstance(r, dict):
            findings.append(f"ratchet_not_object:{idx}")
            continue
        m = r.get("metric")
        if not isinstance(m, str) or not m:
            findings.append(f"ratchet_missing_metric:{idx}")
            continue
        if m in ratchet_by_metric:
            findings.append(f"duplicate_ratchet:{m}")
        ratchet_by_metric[m] = r
        cur = r.get("current_cap")
        tgt = r.get("target_cap")
        tol = r.get("tolerance_pct")
        if (
            not _is_non_bool_int(cur)
            or cur < 0
            or not _is_non_bool_int(tgt)
            or tgt < 0
        ):
            findings.append(f"ratchet_invalid_caps:{m}")
            continue
        if tgt > cur:
            findings.append(f"ratchet_target_above_current:{m}")
        if not _is_finite_nonneg_num(tol) or float(tol) != 0.0:
            findings.append(f"ratchet_nonzero_tolerance:{m}:{tol!r}")
        for rbool in ("auto_tighten", "allow_justified_repin", "optional_until_emitted"):
            if rbool in r and not isinstance(r[rbool], bool):
                findings.append(f"ratchet_invalid_{rbool}:{m}")
        b1_max = _static_band1_max_for_metric(dict_budgets, m)
        if b1_max is not None and float(cur) > b1_max:
            findings.append(f"ratchet_above_band1:{m}:{cur}>{b1_max}")

    headroom_pct = econ.get("auto_ratchet_headroom_pct", 1.0)
    headroom_mult = (
        1.0 + float(headroom_pct) / 100.0
        if _is_finite_nonneg_num(headroom_pct)
        else 1.01
    )
    for m, r in sorted(ratchet_by_metric.items()):
        if "legacy_baseline_bytes" in r:
            lb = r.get("legacy_baseline_bytes")
            cur_m = r.get("current_cap")
            if not _is_non_bool_int(lb) or lb <= 0:
                findings.append(f"ratchet_invalid_legacy_baseline:{m}")
            elif _is_non_bool_int(cur_m) and cur_m > math.ceil(lb * headroom_mult):
                findings.append(
                    f"ratchet_cap_above_baseline_headroom:{m}:{cur_m}>{math.ceil(lb * headroom_mult)}"
                )
    for ex in sorted(exempted_metrics):
        if ex not in ratchet_by_metric:
            findings.append(f"unratcheted_exemption:{ex}")
            continue
        ex_r = ratchet_by_metric[ex]
        lb = ex_r.get("legacy_baseline_bytes")
        cur_ex = ex_r.get("current_cap")
        if not _is_non_bool_int(lb) or lb <= 0:
            findings.append(f"exemption_missing_legacy_baseline:{ex}")
        elif _is_non_bool_int(cur_ex) and cur_ex > math.ceil(lb * headroom_mult):
            findings.append(
                f"exemption_cap_above_baseline_headroom:{ex}:{cur_ex}>{math.ceil(lb * headroom_mult)}"
            )

    raw_repin = econ.get("justified_growth_repins_aggregate_ratchets", ())
    declared_repin = (
        {x for x in raw_repin if isinstance(x, str)}
        if isinstance(raw_repin, list)
        else set()
    )
    actual_repin = {
        m for m, r in ratchet_by_metric.items() if r.get("allow_justified_repin") is True
    }
    if declared_repin != actual_repin:
        findings.append(
            f"repin_set_mismatch:declared={sorted(declared_repin)}:actual={sorted(actual_repin)}"
        )

    return findings


def load_budgets_v2(path: Path = DEFAULT_BUDGETS_V2_PATH) -> dict[str, Any]:
    """Load and validate an `anneal-perf-budgets/v2` file fail-closed."""
    data = _ensure_regular_json_file(path, "v2 budgets file")
    findings = validate_budgets_v2(data)
    if findings:
        raise ValidationError(f"invalid v2 budgets in {path}: {'; '.join(findings)}")
    return data


def load_cumulative_ledger(path: Path) -> int:
    """Load an `anneal-cum-growth-ledger/v1` JSON file fail-closed."""
    data = _ensure_regular_json_file(path, "cumulative growth ledger")
    if data.get("schema") != CUMULATIVE_LEDGER_SCHEMA:
        raise ValidationError(
            f"unsupported cumulative ledger schema in {path}: {data.get('schema')!r}"
        )
    val = data.get("cumulative_unjustified_growth_bytes")
    if not _is_non_bool_int(val) or val < 0:
        raise ValidationError(
            f"invalid cumulative_unjustified_growth_bytes in {path}: {val!r}"
        )
    return val


def write_cumulative_ledger(path: Path, cumulative_bytes: int) -> None:
    """Atomically persist an `anneal-cum-growth-ledger/v1` file."""
    if not _is_non_bool_int(cumulative_bytes) or cumulative_bytes < 0:
        raise ValidationError(
            f"invalid cumulative_unjustified_growth_bytes to write: {cumulative_bytes!r}"
        )
    if path.is_symlink():
        raise ValidationError(f"refusing to write symlink ledger: {path}")
    parent = path.parent
    if not parent.is_dir():
        raise ValidationError(f"ledger parent directory does not exist: {parent}")
    payload = (
        json.dumps(
            {
                "schema": CUMULATIVE_LEDGER_SCHEMA,
                "cumulative_unjustified_growth_bytes": cumulative_bytes,
            },
            indent=2,
        )
        + "\n"
    )
    tmp_path: str | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            dir=parent,
            prefix=".cum_ledger_",
            suffix=".tmp",
            delete=False,
        ) as fh:
            tmp_path = fh.name
            fh.write(payload)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_path, path)
        tmp_path = None
    except OSError as exc:
        raise ValidationError(
            f"failed to write cumulative ledger {path}: {exc}"
        ) from exc
    finally:
        if tmp_path is not None:
            try:
                os.unlink(tmp_path)
            except OSError:
                pass


def check_v1_preservation(
    v1_cfg: dict[str, Any], v2_cfg: dict[str, Any]
) -> list[str]:
    """Verify v2 preserves live v1 budgets except documented recalibrations.

    Allowed documented transitions from v1 -> v2:
    1. `artifact_size.module.trustedboundary.olean_bytes`: recalibrated
       `24 MiB -> 25 MiB` (`26,214,400 B`) with `v1_target_cap == 25,165,824 B`
       and a non-repinnable Band-2 downward ratchet (`target_cap <= v1`).
    2. `artifact_size.bundled_olean.total_bytes`: disambiguated into
       `artifact_size.bundled_olean_public.total_bytes` (`<= 64 MiB`,
       non-repinnable), `artifact_size.bundled_olean.server_bytes`
       (`<= 6 MiB`), and `artifact_size.bundled_toolchain_raw.total_bytes`
       (transitional `<= 250 MiB` Band-1 cap with a zero-tolerance
       auto-tightening Band-2 ratchet targeting `<= 128 MiB`).
    3. `ratcheted_exemptions` on tightened v1 pattern rules (specifically
       `artifact_size.module.*.olean_private_bytes`, tightened `12 -> 6 MiB`
       for all new/compliant modules): pre-existing legacy-debt modules are
       governed by non-repinnable Band-2 downward ratchets anchored to
       `legacy_baseline_bytes` (`current_cap <= ceil(legacy_baseline * 1.01)`)
       with `target_cap <= v1`.
    4. `artifact_size.module.anneal_*.olean_bytes`: tightened `3 MiB -> 2 MiB`
       (with a `1 MiB` warn threshold and grandfathering for the two ISA
       decoders: `artifact_size.module.anneal_elfx86_prefixdecode.olean_bytes`
       at `3,145,728 B` / `3 MiB` and
       `artifact_size.module.anneal_elfaarch64_decode.olean_bytes` at
       `2,202,010 B` / `2.1 MiB`; latest `benchmark-data` shows all 60
       non-grandfathered `Anneal.*` public `.olean` files are `<= 1,981,120 B`).
    All remaining v1 budgets (including any grandfathered caps) must be
    preserved verbatim or tightened.
    """
    issues: list[str] = []
    v2_by_key = {
        (r.get("metric") or r.get("pattern")): r
        for r in v2_cfg.get("budgets", [])
        if isinstance(r, dict)
    }
    ratchets_by_metric = {
        r["metric"]: r
        for r in v2_cfg.get("ratchets", [])
        if isinstance(r, dict) and isinstance(r.get("metric"), str)
    }
    def _has_legacy_relax(rule: dict[str, Any]) -> bool:
        return (
            rule.get("base_relative_when_legacy_debt") is True
            or "legacy_hard_max_value" in rule
            or "max_worsen_pct_when_above_cap" in rule
            or "legacy_waived_units" in rule
        )

    for r1 in v1_cfg.get("budgets", []):
        if not isinstance(r1, dict):
            continue
        key = r1.get("metric") or r1.get("pattern")
        if key == "artifact_size.bundled_olean.total_bytes":
            pub = v2_by_key.get("artifact_size.bundled_olean_public.total_bytes")
            srv = v2_by_key.get("artifact_size.bundled_olean.server_bytes")
            raw = v2_by_key.get("artifact_size.bundled_toolchain_raw.total_bytes")
            if pub is None or raw is None or srv is None:
                issues.append("v1_bundled_total_split_incomplete")
            else:
                for sub_k, sub_r in (
                    ("artifact_size.bundled_olean_public.total_bytes", pub),
                    ("artifact_size.bundled_olean.server_bytes", srv),
                    ("artifact_size.bundled_toolchain_raw.total_bytes", raw),
                ):
                    if _has_legacy_relax(sub_r):
                        issues.append(f"v1_budget_legacy_relaxed:{sub_k}")
                if pub.get("severity", "fail") != "fail":
                    issues.append(
                        "v1_budget_severity_downgraded:artifact_size.bundled_olean_public.total_bytes"
                    )
                if srv.get("severity", "fail") != "fail":
                    issues.append(
                        "v1_budget_severity_downgraded:artifact_size.bundled_olean.server_bytes"
                    )
                if raw.get("severity", "fail") != "fail":
                    issues.append(
                        "v1_budget_severity_downgraded:artifact_size.bundled_toolchain_raw.total_bytes"
                    )
                pub_max = pub.get("max_value")
                if (
                    not _is_finite_nonneg_num(pub_max)
                    or float(pub_max) <= 0.0
                    or float(pub_max) > float(r1["max_value"])
                ):
                    issues.append("v1_bundled_public_loosened")
                srv_max = srv.get("max_value")
                if (
                    not _is_finite_nonneg_num(srv_max)
                    or float(srv_max) <= 0.0
                    or float(srv_max) > 6291456.0
                ):
                    issues.append(f"v1_bundled_server_unexpected_cap:{srv_max}")
                raw_max = raw.get("max_value")
                if (
                    not _is_finite_nonneg_num(raw_max)
                    or float(raw_max) <= 0.0
                    or float(raw_max) > 262144000.0
                ):
                    issues.append(f"v1_bundled_raw_unexpected_cap:{raw_max}")
            v2_econ = v2_cfg.get("economics", {})
            repins = (
                v2_econ.get("justified_growth_repins_aggregate_ratchets", ())
                if isinstance(v2_econ, dict)
                else ()
            )
            if isinstance(repins, list) and (
                "artifact_size.bundled_olean_public.total_bytes" in repins
            ):
                issues.append("v1_bundled_public_repinnable")
            raw_r = ratchets_by_metric.get(
                "artifact_size.bundled_toolchain_raw.total_bytes"
            )
            if raw_r is None:
                issues.append("v1_bundled_raw_missing_ratchet")
            else:
                r_tol = raw_r.get("tolerance_pct")
                r_cur = raw_r.get("current_cap")
                r_tgt = raw_r.get("target_cap")
                if (
                    not _is_finite_nonneg_num(r_tol)
                    or float(r_tol) != 0.0
                    or raw_r.get("auto_tighten") is not True
                ):
                    issues.append("v1_bundled_raw_ratchet_weakened")
                if (
                    not _is_non_bool_int(r_tgt)
                    or r_tgt <= 0
                    or r_tgt > 134217728
                ):
                    issues.append(f"v1_bundled_raw_target_above_128mib:{r_tgt}")
                raw_cap_lim = (
                    float(raw.get("max_value"))
                    if isinstance(raw, dict)
                    and _is_finite_nonneg_num(raw.get("max_value"))
                    else 262144000.0
                )
                if (
                    not _is_non_bool_int(r_cur)
                    or r_cur <= 0
                    or float(r_cur) > min(raw_cap_lim, 262144000.0)
                ):
                    issues.append(f"v1_bundled_raw_ratchet_cap_above_max:{r_cur}")
            continue
        r2 = v2_by_key.get(key)
        if r2 is None:
            issues.append(f"v1_budget_dropped:{key}")
            continue
        if (
            "pattern" in r1
            and isinstance(key, str)
            and any(ch in key for ch in "*?[")
            and "pattern" not in r2
        ):
            issues.append(f"v1_budget_selector_kind_changed:{key}")
        if r2.get("severity", "fail") != "fail":
            issues.append(f"v1_budget_severity_downgraded:{key}")
        if _has_legacy_relax(r2) and not _has_legacy_relax(r1):
            issues.append(f"v1_budget_legacy_relaxed:{key}")
        if key == "artifact_size.module.trustedboundary.olean_bytes":
            tb_v1_tgt = r2.get("v1_target_cap")
            if not _is_finite_nonneg_num(tb_v1_tgt) or float(tb_v1_tgt) > float(r1["max_value"]):
                issues.append("trustedboundary_missing_v1_target_cap")
            tb_max = r2.get("max_value")
            if (
                not _is_finite_nonneg_num(tb_max)
                or float(tb_max) <= 0.0
                or float(tb_max) > 26214400.0
            ):
                issues.append(f"trustedboundary_unexpected_cap:{tb_max}")
            tb_ratchet = ratchets_by_metric.get(key)
            if tb_ratchet is None:
                issues.append("trustedboundary_missing_ratchet")
            else:
                tgt = tb_ratchet.get("target_cap")
                if not _is_finite_nonneg_num(tgt) or float(tgt) > float(r1["max_value"]):
                    issues.append("trustedboundary_ratchet_target_above_v1")
                if tb_ratchet.get("allow_justified_repin") is not False:
                    issues.append("trustedboundary_ratchet_repinnable")
                if tb_ratchet.get("auto_tighten") is not True:
                    issues.append("trustedboundary_ratchet_not_auto_tighten")
            continue
        if "max_value" in r1:
            r2_max = r2.get("max_value")
            if not _is_finite_nonneg_num(r2_max) or float(r2_max) > float(r1["max_value"]):
                issues.append(
                    f"v1_budget_loosened:{key}:{r1['max_value']}->{r2_max}"
                )
            gf = r2.get("grandfathered_public_evaluators", {})
            if isinstance(gf, dict):
                for gk, gcap in sorted(gf.items()):
                    if not _is_finite_nonneg_num(gcap) or float(gcap) > float(r1["max_value"]):
                        issues.append(
                            f"v1_grandfathered_loosened:{gk}:{gcap}>{r1['max_value']}"
                        )
            ex_list = r2.get("ratcheted_exemptions", ())
            if isinstance(ex_list, list):
                if ex_list and key != "artifact_size.module.*.olean_private_bytes":
                    issues.append(f"v1_unexpected_ratcheted_exemptions:{key}")
                for ex in sorted(x for x in ex_list if isinstance(x, str)):
                    ex_r = ratchets_by_metric.get(ex)
                    if ex_r is None:
                        issues.append(f"v1_exemption_missing_ratchet:{ex}")
                    else:
                        if ex_r.get("allow_justified_repin") is not False:
                            issues.append(f"v1_exemption_ratchet_repinnable:{ex}")
                        if ex_r.get("auto_tighten") is not True:
                            issues.append(f"v1_exemption_ratchet_not_auto_tighten:{ex}")
                        ex_tgt = ex_r.get("target_cap")
                        if not _is_non_bool_int(ex_tgt) or float(ex_tgt) > float(
                            r1["max_value"]
                        ):
                            issues.append(
                                f"v1_exemption_target_above_v1:{ex}:{ex_tgt}>{r1['max_value']}"
                            )
                        ex_lb = ex_r.get("legacy_baseline_bytes")
                        ex_cur = ex_r.get("current_cap")
                        if not _is_non_bool_int(ex_lb) or ex_lb <= 0:
                            issues.append(f"v1_exemption_missing_baseline:{ex}")
                        elif not _is_non_bool_int(ex_cur) or ex_cur > math.ceil(
                            ex_lb * 1.01
                        ):
                            issues.append(
                                f"v1_exemption_cap_above_baseline:{ex}:{ex_cur}>{math.ceil(ex_lb * 1.01)}"
                            )
        if "min_value" in r1:
            r2_min = r2.get("min_value")
            if not _is_finite_nonneg_num(r2_min) or float(r2_min) < float(r1["min_value"]):
                issues.append(
                    f"v1_floor_loosened:{key}:{r1['min_value']}->{r2_min}"
                )
        if "max_regression_vs_trailing_median" in r1:
            v2_reg = r2.get("max_regression_vs_trailing_median")
            if (
                not _is_finite_nonneg_num(v2_reg)
                or float(v2_reg) > float(r1["max_regression_vs_trailing_median"])
            ):
                issues.append(f"v1_regression_rule_loosened:{key}")
        if "window" in r1 and r2.get("window") != r1["window"]:
            issues.append(f"v1_window_changed:{key}:{r1['window']}->{r2.get('window')}")
        if "min_count_metric" in r1 and r2.get("min_count_metric") != r1["min_count_metric"]:
            issues.append(
                f"v1_min_count_metric_changed:{key}:{r1['min_count_metric']}->{r2.get('min_count_metric')}"
            )
        for act_key in ("min_count_value", "min_history"):
            if act_key in r1:
                v2_act = r2.get(act_key)
                if not _is_finite_nonneg_num(v2_act) or float(v2_act) > float(r1[act_key]):
                    issues.append(
                        f"v1_{act_key}_loosened:{key}:{r1[act_key]}->{v2_act}"
                    )

    v1_rolling = v1_cfg.get("rolling")
    v2_rolling = v2_cfg.get("rolling")
    if isinstance(v1_rolling, dict):
        if not isinstance(v2_rolling, dict):
            issues.append("v1_rolling_missing")
        else:
            rolling_upper_keys = frozenset(
                {
                    "min_history",
                    "confirmed_z",
                    "spike_z",
                    "min_rel_delta",
                    "spike_min_rel_delta",
                    "severe_z",
                    "severe_rel_delta",
                    "mad_floor_rel",
                    "deterministic_rel_delta",
                    "deterministic_min_bytes",
                }
            )
            for rk, rv1 in sorted(v1_rolling.items()):
                rv2 = v2_rolling.get(rk)
                if rk in rolling_upper_keys:
                    if not _is_finite_nonneg_num(rv2) or float(rv2) > float(rv1):
                        issues.append(f"v1_rolling_loosened:{rk}:{rv1}->{rv2}")
                elif rv2 != rv1:
                    issues.append(f"v1_rolling_changed:{rk}:{rv1}->{rv2}")
    return issues


def _band1_bounds(
    budgets: list[dict[str, Any]],
    key: str,
    *,
    generated: bool = False,
) -> tuple[
    float | None,
    float | None,
    Any,
    list[str] | None,
    set[str] | None,
    float | None,
]:
    mn: float | None = None
    mx: float | None = None
    strict_mx: float | None = None
    legacy_mx: float | None = None
    legacy_mode: Any = False
    allowed_values: list[str] | None = None
    waived_units: set[str] | None = None

    for rule in budgets:
        if not isinstance(rule, dict) or not _rule_matches(rule, key):
            continue
        if rule.get("severity") == "warn":
            continue
        ex = rule.get("ratcheted_exemptions")
        if isinstance(ex, (list, tuple, set)) and key in ex:
            continue
        if "allowed_values" in rule and isinstance(rule["allowed_values"], list):
            if allowed_values is None:
                allowed_values = list(rule["allowed_values"])
            else:
                rule_allowed = set(rule["allowed_values"])
                allowed_values = [v for v in allowed_values if v in rule_allowed]
        if "legacy_waived_units" in rule and isinstance(
            rule["legacy_waived_units"], list
        ):
            if waived_units is None:
                waived_units = set()
            waived_units |= {
                _normalize_unit_id(u)
                for u in rule["legacy_waived_units"]
                if isinstance(u, str)
            }
        if "max_value" in rule:
            val = float(rule["max_value"])
            gf = rule.get("grandfathered_public_evaluators", {})
            if isinstance(gf, dict) and key in gf:
                val = float(gf[key])
            if generated and "generated_obligation_max_value" in rule:
                val = min(val, float(rule["generated_obligation_max_value"]))
            if generated and "generated_unit_max_value" in rule:
                val = min(val, float(rule["generated_unit_max_value"]))
            mx = val if mx is None else min(mx, val)
            if rule.get("base_relative_when_legacy_debt") is True:
                if "legacy_hard_max_value" in rule:
                    rule_leg: Any = (
                        "tree",
                        float(rule["legacy_hard_max_value"]),
                        float(rule.get("max_worsen_pct_when_above_cap", 10.0)),
                    )
                else:
                    rule_leg = True
            else:
                rule_leg = False
            if rule_leg is False:
                strict_mx = val if strict_mx is None else min(strict_mx, val)
            else:
                legacy_mx = val if legacy_mx is None else min(legacy_mx, val)
                if legacy_mode is False:
                    legacy_mode = rule_leg
                elif isinstance(legacy_mode, tuple) and isinstance(rule_leg, tuple):
                    legacy_mode = (
                        "tree",
                        min(legacy_mode[1], rule_leg[1]),
                        min(legacy_mode[2], rule_leg[2]),
                    )
                elif rule_leg is True:
                    legacy_mode = True
        if "min_value" in rule:
            val = float(rule["min_value"])
            mn = val if mn is None else max(mn, val)
    if strict_mx is not None and (legacy_mx is None or strict_mx <= legacy_mx):
        legacy_mode = False
    return mn, mx, legacy_mode, allowed_values, waived_units, strict_mx


def _validate_string_collection(
    pr: dict[str, Any], field: str
) -> tuple[list[str], str | None]:
    """Validate optional collection field in `pr` (rejects bare `str`/`None`)."""
    if field not in pr:
        return [], None
    raw = pr[field]
    if not isinstance(raw, (list, tuple, set)):
        return [], f"a:invalid_collection:{field}"
    out: list[str] = []
    for item in raw:
        if not isinstance(item, str) or not item:
            return [], f"a:invalid_collection_item:{field}"
        out.append(item)
    return out, None


def _effective_generated_units(
    before: dict[str, Any],
    after: dict[str, Any],
    declared_generated: set[str],
) -> set[str]:
    """Union declared `generated_units` with units newly appearing in `after`."""
    before_units: set[str] = set()
    for key in before:
        u = unit_of_metric(key)
        if u:
            before_units.add(_normalize_unit_id(u))
    effective = set(declared_generated)
    for key in after:
        u = unit_of_metric(key)
        if u:
            nu = _normalize_unit_id(u)
            if nu not in before_units:
                effective.add(nu)
    return effective


def evaluate_band1(
    pr: dict[str, Any],
    cfg: dict[str, Any],
    *,
    verified_cliffs: set[str] | None = None,
) -> list[str]:
    """Evaluate Band-1 ceilings, floors, and enum constraints on `pr['after']`."""
    budgets = cfg["budgets"]
    legacy_global = cfg["economics"]["band1_legacy_mode"]
    allow_legacy_rel = legacy_global == "base_relative_until_all_canonical_compliant"
    gen_list, gen_err = _validate_string_collection(pr, "generated_units")
    mod_list, mod_err = _validate_string_collection(pr, "modified_units")
    if gen_err or mod_err:
        return [e for e in (gen_err, mod_err) if e]
    before = pr.get("before")
    after = pr.get("after")
    if not isinstance(before, dict) or not isinstance(after, dict):
        return ["band1:before_or_after_not_object"]
    generated_units = _effective_generated_units(
        before, after, {_normalize_unit_id(u) for u in gen_list}
    )
    modified_units = {_normalize_unit_id(u) for u in mod_list}
    cliff_exempt = verified_cliffs or set()

    failures: list[str] = []
    for key, val in sorted(after.items()):
        unit = unit_of_metric(key)
        norm_unit = _normalize_unit_id(unit) if unit else None
        is_gen = _unit_matches_tag_set(norm_unit, generated_units)
        mn, mx, leg, allowed, waived, strict_mx = _band1_bounds(
            budgets, key, generated=is_gen
        )
        base_val = before.get(key)

        if allowed is not None:
            if val not in allowed:
                failures.append(f"band1:{key}={val!r} not in {allowed!r}")
            continue

        if mn is None and mx is None:
            continue

        if not _is_finite_nonneg_num(val):
            failures.append(f"band1:invalid_numeric:{key}={val!r}")
            continue
        fval = float(val)

        if mx is not None and fval > mx:
            # Verified Track-2b cliff migrations have an explicit 1.30x NDJSON
            # budget already cross-checked in `evaluate_track2_with_cliffs`.
            if (
                key.startswith("zerocopy_proofs.")
                and key.endswith(".ndjson_bytes")
                and norm_unit is not None
                and norm_unit in cliff_exempt
            ):
                continue
            exempt = False
            if strict_mx is not None and fval > strict_mx:
                exempt = False
            elif allow_legacy_rel and leg and base_val is not None and not is_gen:
                if _is_finite_nonneg_num(base_val):
                    fbase = float(base_val)
                    waiver_ok = (waived is None) or _unit_matches_tag_set(
                        norm_unit, waived
                    )
                    is_mod = _unit_matches_tag_set(norm_unit, modified_units)
                    if waiver_ok and fbase > mx:
                        if is_mod:
                            # Modified legacy-debt units may stay non-regressing
                            # on size/ratio metrics, but modified units with
                            # ProofHealth errors must reach 0 (`exempt=False`).
                            exempt = (
                                False
                                if key.endswith(".health_errors")
                                else fval <= fbase
                            )
                        elif isinstance(leg, tuple):
                            _, hard, worsen_pct = leg
                            if fbase > hard:
                                exempt = fval <= fbase
                            else:
                                exempt = fval <= hard and fval <= fbase * (
                                    1.0 + worsen_pct / 100.0
                                )
                        else:
                            exempt = fval <= fbase
            if not exempt:
                eff_cap = (
                    strict_mx if (strict_mx is not None and fval > strict_mx) else mx
                )
                failures.append(f"band1:{key}={fval}>{eff_cap}")
        if mn is not None and fval < mn:
            failures.append(f"band1:{key}={fval}<{mn}")
    return failures


def _module_name_to_slug(name: str) -> str:
    """Normalize a Lean module name (`Anneal.Foo.Bar`) to metric slug form."""
    return name.strip().lower().replace(".", "_")


def _validate_and_compute_gross(
    pr: dict[str, Any],
    *,
    before: dict[str, Any] | None = None,
    after: dict[str, Any] | None = None,
) -> tuple[int, int, int, int, list[str], dict[str, int], dict[str, int]]:
    """Validate module maps and compute gross additions with telemetry checks."""
    errors: list[str] = []
    raw_before = pr.get("modules_before", {})
    raw_after = pr.get("modules_after", {})
    raw_lineage = pr.get("module_split_lineage", {})

    if not isinstance(raw_before, dict):
        errors.append("a:invalid_modules_before")
        raw_before = {}
    if not isinstance(raw_after, dict):
        errors.append("a:invalid_modules_after")
        raw_after = {}
    if not isinstance(raw_lineage, dict):
        errors.append("a:invalid_module_split_lineage")
        raw_lineage = {}

    def _extract_sizes(
        table: dict[str, Any], mod: str, side: str
    ) -> tuple[int, int]:
        entry = table.get(mod)
        if entry is None:
            return 0, 0
        if not isinstance(entry, dict):
            errors.append(f"a:invalid_module_entry:{side}:{mod}")
            return 0, 0
        pub = entry.get("pub", 0)
        priv = entry.get("priv", 0)
        if not _is_non_bool_int(pub) or pub < 0:
            errors.append(f"a:invalid_module_bytes:{side}:{mod}.pub")
            pub = 0
        if not _is_non_bool_int(priv) or priv < 0:
            errors.append(f"a:invalid_module_bytes:{side}:{mod}.priv")
            priv = 0
        return pub, priv

    parsed_before: dict[str, tuple[int, int]] = {}
    parsed_after: dict[str, tuple[int, int]] = {}
    seen_slugs: dict[str, str] = {}
    all_mods = sorted(set(raw_before) | set(raw_after))
    for mod in all_mods:
        if not isinstance(mod, str) or not mod:
            errors.append("a:invalid_module_name")
            continue
        mslug = _module_name_to_slug(mod)
        if mslug in seen_slugs and seen_slugs[mslug] != mod:
            errors.append(f"a:duplicate_module_slug:{mslug}")
        else:
            seen_slugs[mslug] = mod
        parsed_before[mod] = _extract_sizes(raw_before, mod, "before")
        parsed_after[mod] = _extract_sizes(raw_after, mod, "after")

    # Extract per-slug module telemetry when `before`/`after` are available so
    # `module_split_lineage` cannot launder unverified shrink across modules.
    has_tel = isinstance(before, dict) and isinstance(after, dict)
    tel_pub_b: dict[str, int] = {}
    tel_pub_a: dict[str, int] = {}
    tel_priv_b: dict[str, int] = {}
    tel_priv_a: dict[str, int] = {}
    remaining_tel_src_shrink: dict[str, dict[str, int]] = {}
    if has_tel:
        assert before is not None and after is not None
        raw_rem_mods = pr.get("removed_modules", ())
        rem_mods: set[str] = (
            {m for m in raw_rem_mods if isinstance(m, str) and m}
            if isinstance(raw_rem_mods, (list, tuple, set))
            else set()
        )
        raw_rem_units = pr.get("removed_units", ())
        rem_units: set[str] = (
            {_normalize_unit_id(u) for u in raw_rem_units if isinstance(u, str) and u}
            if isinstance(raw_rem_units, (list, tuple, set))
            else set()
        )
        tel_slugs: set[str] = set()
        for tbl, pub_dst, priv_dst in (
            (before, tel_pub_b, tel_priv_b),
            (after, tel_pub_a, tel_priv_a),
        ):
            for mk, mv in tbl.items():
                if not mk.startswith("artifact_size.module."):
                    continue
                if not _is_finite_nonneg_num(mv):
                    continue
                if mk.endswith(".olean_bytes"):
                    slug = mk[len("artifact_size.module.") : -len(".olean_bytes")]
                    pub_dst[slug] = math.ceil(float(mv))
                    tel_slugs.add(slug)
                elif mk.endswith(".olean_private_bytes"):
                    slug = mk[
                        len("artifact_size.module.") : -len(".olean_private_bytes")
                    ]
                    priv_dst[slug] = math.ceil(float(mv))
                    tel_slugs.add(slug)
        for slug in tel_slugs:
            pub_mk = f"artifact_size.module.{slug}.olean_bytes"
            priv_mk = f"artifact_size.module.{slug}.olean_private_bytes"
            pb = tel_pub_b.get(slug, 0)
            if slug in tel_pub_a:
                pa = tel_pub_a[slug]
            elif slug in tel_pub_b and _is_metric_verifiably_removed(
                pub_mk, rem_units, rem_mods, raw_after, after
            ):
                pa = 0
            else:
                pa = pb
            vb = tel_priv_b.get(slug, 0)
            if slug in tel_priv_a:
                va = tel_priv_a[slug]
            elif slug in tel_priv_b and _is_metric_verifiably_removed(
                priv_mk, rem_units, rem_mods, raw_after, after
            ):
                va = 0
            else:
                va = vb
            remaining_tel_src_shrink[slug] = {
                "pub": max(0, pb - pa),
                "priv": max(0, vb - va),
            }

    remaining_src_shrink: dict[str, dict[str, int]] = {}
    for mod, (bp, bv) in parsed_before.items():
        ap, av = parsed_after.get(mod, (0, 0))
        remaining_src_shrink[mod] = {
            "pub": max(0, bp - ap),
            "priv": max(0, bv - av),
        }

    raw_pub = 0
    raw_priv = 0
    gross_pub = 0
    gross_priv = 0
    decl_pub_by_slug: dict[str, int] = {}
    decl_priv_by_slug: dict[str, int] = {}
    for mod in sorted(parsed_before):
        bp, bv = parsed_before[mod]
        ap, av = parsed_after[mod]
        add_pub = max(0, ap - bp)
        add_priv = max(0, av - bv)
        raw_pub += add_pub
        raw_priv += add_priv
        dst_slug = _module_name_to_slug(mod)
        decl_pub_by_slug[dst_slug] = decl_pub_by_slug.get(dst_slug, 0) + add_pub
        decl_priv_by_slug[dst_slug] = decl_priv_by_slug.get(dst_slug, 0) + add_priv

        if mod in raw_lineage:
            lin = raw_lineage[mod]
            if not isinstance(lin, dict):
                errors.append(f"a:invalid_lineage:{mod}")
            else:
                ov = lin.get("overlap", 0.0)
                src = lin.get("from")
                if not _is_finite_nonneg_num(ov) or float(ov) > 1.0 or not isinstance(src, str):
                    errors.append(f"a:invalid_lineage:{mod}")
                elif float(ov) >= 0.80 and src in remaining_src_shrink and src != mod:
                    cand_pub = min(add_pub, remaining_src_shrink[src]["pub"])
                    cand_priv = min(add_priv, remaining_src_shrink[src]["priv"])
                    if cand_pub > 0 or cand_priv > 0:
                        credit_ok = True
                        src_slug = _module_name_to_slug(src)
                        if has_tel:
                            assert after is not None
                            if (
                                bp > 0
                                or bv > 0
                                or tel_pub_b.get(dst_slug, 0) > 0
                                or tel_priv_b.get(dst_slug, 0) > 0
                            ):
                                errors.append(f"a:unverified_lineage_nonnew:{mod}")
                                credit_ok = False
                            ov_key = f"module_split_overlap.{dst_slug}.from.{src_slug}"
                            ov_tel = after.get(ov_key)
                            if (
                                not _is_finite_nonneg_num(ov_tel)
                                or float(ov_tel) < 0.80
                                or float(ov_tel) > 1.0
                                or float(ov) > float(ov_tel) + 0.01
                            ):
                                errors.append(
                                    f"a:unverified_lineage_overlap:{mod}<-{src}"
                                )
                                credit_ok = False
                            tel_dst_pub_add = max(
                                0,
                                tel_pub_a.get(dst_slug, 0)
                                - tel_pub_b.get(dst_slug, 0),
                            )
                            tel_dst_priv_add = max(
                                0,
                                tel_priv_a.get(dst_slug, 0)
                                - tel_priv_b.get(dst_slug, 0),
                            )
                            tel_src_rem = remaining_tel_src_shrink.get(
                                src_slug, {"pub": 0, "priv": 0}
                            )
                            if (
                                cand_pub > tel_dst_pub_add
                                or cand_priv > tel_dst_priv_add
                                or cand_pub > tel_src_rem["pub"]
                                or cand_priv > tel_src_rem["priv"]
                            ):
                                errors.append(
                                    f"a:unverified_lineage_telemetry:{mod}<-{src}"
                                )
                                credit_ok = False
                            if credit_ok:
                                tel_src_rem["pub"] -= cand_pub
                                tel_src_rem["priv"] -= cand_priv
                        if credit_ok:
                            remaining_src_shrink[src]["pub"] -= cand_pub
                            remaining_src_shrink[src]["priv"] -= cand_priv
                            add_pub -= cand_pub
                            add_priv -= cand_priv

        gross_pub += add_pub
        gross_priv += add_priv
    return (
        raw_pub,
        raw_priv,
        gross_pub,
        gross_priv,
        errors,
        decl_pub_by_slug,
        decl_priv_by_slug,
    )


def compute_gross_producer_bytes(pr: dict[str, Any]) -> tuple[int, int]:
    """Compute gross per-module `(pub_bytes, priv_bytes)` additions."""
    _, _, gp, gv, _, _, _ = _validate_and_compute_gross(pr)
    return gp, gv


def _compute_gross_cost_checked(
    pr: dict[str, Any], econ: dict[str, Any]
) -> tuple[float, int, list[str]]:
    """Compute normalized gross producer marginal cost using cfg policy only.

    Binds per-module `(pub, priv)` deltas module-by-module against trusted
    `before`/`after` telemetry (requiring verified telemetry overlap and shrink
    for `module_split_lineage` credit) and bounds post-credit `(gp, gv)` against
    aggregate public/raw/server deltas, rejecting non-integer byte metrics.
    """
    before = pr.get("before")
    after = pr.get("after")
    (
        raw_pub,
        raw_priv,
        gp,
        gv,
        errors,
        decl_pub_by_slug,
        decl_priv_by_slug,
    ) = _validate_and_compute_gross(
        pr,
        before=before if isinstance(before, dict) else None,
        after=after if isinstance(after, dict) else None,
    )
    if isinstance(before, dict) and isinstance(after, dict):
        # Reject non-integer `artifact_size.*_bytes` telemetry fail-closed so
        # float-encoded byte metrics can never bypass under-reporting checks.
        for side_name, tbl in (("before", before), ("after", after)):
            for mk, mv in sorted(tbl.items()):
                if mk.startswith("artifact_size.") and mk.endswith("_bytes"):
                    if not _is_non_bool_int(mv) or mv < 0:
                        errors.append(f"a:invalid_byte_metric:{side_name}:{mk}={mv!r}")

        # 1. Aggregate public `.olean` delta (covering Anneal.* and Trusted.*).
        agg_pub_delta = 0
        for pub_key in (
            "artifact_size.bundled_olean.anneal_public_bytes",
            "artifact_size.bundled_olean_public.total_bytes",
        ):
            if pub_key in after and pub_key not in before:
                errors.append(f"a:missing_before_aggregate:{pub_key}")
                continue
            pb_v = before.get(pub_key)
            pa_v = after.get(pub_key)
            if _is_finite_nonneg_num(pb_v) and _is_finite_nonneg_num(pa_v):
                agg_pub_delta = max(agg_pub_delta, math.ceil(max(0.0, float(pa_v) - float(pb_v))))

        # 2. Per-module public & private positive deltas bound module-by-module
        # so real module growth cannot be hidden behind an unrelated split.
        for mk, mv_a in sorted(after.items()):
            if not mk.startswith("artifact_size.module."):
                continue
            mv_b = before.get(mk, 0)
            if not _is_finite_nonneg_num(mv_a) or not _is_finite_nonneg_num(mv_b):
                continue
            delta = math.ceil(max(0.0, float(mv_a) - float(mv_b)))
            if delta <= 0:
                continue
            if mk.endswith(".olean_bytes"):
                slug = mk[len("artifact_size.module.") : -len(".olean_bytes")]
                decl = decl_pub_by_slug.get(slug, 0)
                if decl < delta:
                    errors.append(
                        f"a:gross_pub_underreported:{slug}:{decl}<{delta}"
                    )
                    gp += delta - decl
            elif mk.endswith(".olean_private_bytes"):
                slug = mk[
                    len("artifact_size.module.") : -len(".olean_private_bytes")
                ]
                decl = decl_priv_by_slug.get(slug, 0)
                if decl < delta:
                    errors.append(
                        f"a:gross_priv_underreported:{slug}:{decl}<{delta}"
                    )
                    gv += delta - decl

        # Aggregate public net growth bounds post-credit `gp`.
        if gp < agg_pub_delta:
            errors.append(f"a:gross_pub_underreported:{gp}<{agg_pub_delta}")
            gp = agg_pub_delta

        # 3. Bundled `.olean.server` growth is priced directly into gross
        # bytes and dC, and full raw toolchain delta bounds `gp + gv + srv`.
        raw_key = "artifact_size.bundled_toolchain_raw.total_bytes"
        if raw_key in after and raw_key not in before:
            errors.append(f"a:missing_before_aggregate:{raw_key}")
        raw_b = before.get(raw_key)
        raw_a = after.get(raw_key)
        srv_key = "artifact_size.bundled_olean.server_bytes"
        has_srv_b = srv_key in before
        has_srv_a = srv_key in after
        srv_delta = 0
        if has_srv_a and not has_srv_b:
            errors.append("a:missing_before_server_bytes")
        elif has_srv_b and not has_srv_a:
            errors.append(f"a:missing_after_aggregate:{srv_key}")
        elif has_srv_b and has_srv_a:
            srv_b = before[srv_key]
            srv_a = after[srv_key]
            if _is_finite_nonneg_num(srv_b) and _is_finite_nonneg_num(srv_a):
                srv_delta = math.ceil(max(0.0, float(srv_a) - float(srv_b)))
        if _is_finite_nonneg_num(raw_b) and _is_finite_nonneg_num(raw_a):
            raw_delta = math.ceil(max(0.0, float(raw_a) - float(raw_b)))
            if gp + gv + srv_delta < raw_delta:
                errors.append(
                    f"a:gross_total_underreported:{gp + gv + srv_delta}<{raw_delta}"
                )
                gv += raw_delta - (gp + gv + srv_delta)

        # 4. Aggregate private `.olean.private` delta (`raw - pub - srv` and
        # explicit `bundled_olean.private_bytes` when present) bounds `gv`
        # independently of public shrink so private bloat cannot be laundered.
        agg_priv_delta = 0
        pub_tot_b = before.get("artifact_size.bundled_olean_public.total_bytes")
        pub_tot_a = after.get("artifact_size.bundled_olean_public.total_bytes")
        srv_b_val = before.get("artifact_size.bundled_olean.server_bytes")
        srv_a_val = after.get("artifact_size.bundled_olean.server_bytes")
        if all(
            _is_finite_nonneg_num(x)
            for x in (raw_b, raw_a, pub_tot_b, pub_tot_a, srv_b_val, srv_a_val)
        ):
            priv_b = float(raw_b) - float(pub_tot_b) - float(srv_b_val)
            priv_a = float(raw_a) - float(pub_tot_a) - float(srv_a_val)
            agg_priv_delta = max(agg_priv_delta, math.ceil(max(0.0, priv_a - priv_b)))
        priv_key = "artifact_size.bundled_olean.private_bytes"
        if priv_key in after:
            if priv_key not in before:
                errors.append(f"a:missing_before_aggregate:{priv_key}")
            else:
                pb_p = before[priv_key]
                pa_p = after[priv_key]
                if _is_finite_nonneg_num(pb_p) and _is_finite_nonneg_num(pa_p):
                    agg_priv_delta = max(
                        agg_priv_delta, math.ceil(max(0.0, float(pa_p) - float(pb_p)))
                    )
        if gv < agg_priv_delta:
            errors.append(f"a:gross_priv_underreported:{gv}<{agg_priv_delta}")
            gv = agg_priv_delta

        # 5. Compressed prefix NDJSON cache growth is priced directly into
        # gross bytes and dC so aggregate ratchet repins cannot occur for free.
        pref_delta = 0
        pref_key = "artifact_size.prefix_ndjson_zst_bytes"
        if pref_key in after:
            if pref_key not in before:
                errors.append(f"a:missing_before_aggregate:{pref_key}")
            else:
                pb_pr = before[pref_key]
                pa_pr = after[pref_key]
                if _is_finite_nonneg_num(pb_pr) and _is_finite_nonneg_num(pa_pr):
                    pref_delta = math.ceil(max(0.0, float(pa_pr) - float(pb_pr)))
    else:
        srv_delta = 0
        pref_delta = 0

    # Control-plane policy comes strictly from `econ`, never from `pr`.
    retired = bool(econ["private_shipping_retired"])
    alpha_priv = float(
        econ["private_olean_weight_post_lock"]
        if retired
        else econ["private_olean_weight_pre_lock"]
    )
    pub_w = float(econ["public_olean_weight"])

    def _checked_dt(field: str, telemetry_keys: tuple[str, ...]) -> float:
        if field not in pr:
            errors.append(f"a:missing_{field}")
            d_t = 0.0
        elif not _is_finite_num(pr[field]):
            errors.append(f"a:invalid_dt:{field}")
            d_t = 0.0
        else:
            d_t = max(0.0, float(pr[field]))
        if isinstance(before, dict) and isinstance(after, dict):
            for tkey in telemetry_keys:
                in_b = tkey in before
                in_a = tkey in after
                if in_a and not in_b:
                    errors.append(f"a:missing_before_timing:{tkey}")
                elif in_b and not in_a:
                    errors.append(f"a:missing_after_timing:{tkey}")
                elif in_b and in_a:
                    tb, ta = before[tkey], after[tkey]
                    if not _is_finite_nonneg_num(tb) or not _is_finite_nonneg_num(ta):
                        errors.append(f"a:invalid_timing_telemetry:{tkey}")
                    else:
                        actual_dt = max(0.0, float(ta) - float(tb))
                        if d_t < actual_dt - 0.5:
                            errors.append(
                                f"a:dt_telemetry_mismatch:{field}:"
                                f"declared={d_t:.3f}:actual={actual_dt:.3f}"
                            )
                            d_t = actual_dt
        return d_t

    d_t_pre = _checked_dt(
        "dT_prebuild_s", ("prebuild.wall_s", "prebuild.duration_s")
    )
    d_t_aud = _checked_dt(
        "dT_repo_audit_s", ("repo_audit.wall_s", "repo_audit.duration_s")
    )

    cost = (
        pub_w * (gp / MIB)
        + alpha_priv * (gv / MIB)
        + 1.0 * (srv_delta / MIB)
        + 1.0 * (pref_delta / MIB)
        + 0.25 * d_t_pre
        + 0.05 * d_t_aud
    )
    return cost, gp + gv + srv_delta + pref_delta, errors


def compute_gross_cost(
    pr: dict[str, Any], econ: dict[str, Any]
) -> tuple[float, int]:
    """Compute normalized gross producer marginal cost `dC` and gross bytes."""
    cost, tot, _ = _compute_gross_cost_checked(pr, econ)
    return cost, tot


def _normalize_customer_unit_id(unit: str) -> str:
    """Normalize customer unit keys (`u08`, `08`, `08_byte_slice_...` -> `08`)."""
    stripped = unit[1:] if len(unit) >= 2 and unit[0] in ("u", "U") and unit[1].isdigit() else unit
    return _normalize_unit_id(stripped)


def _compute_track1_benefit_checked(
    pr: dict[str, Any], econ: dict[str, Any]
) -> tuple[float, list[str]]:
    """Validate `customer` entries against trusted telemetry & compute Track 1."""
    if "customer" not in pr:
        return 0.0, []
    customer = pr["customer"]
    if not isinstance(customer, dict):
        return 0.0, ["a:invalid_customer"]
    before = pr.get("before")
    after = pr.get("after")
    if not isinstance(before, dict) or not isinstance(after, dict):
        return 0.0, ["a:before_or_after_not_object"]
    deadband_pct = float(econ["conron_rss_deadband_pct"]) / 100.0
    deadband_min_mib = float(econ["conron_rss_deadband_min_mib"])
    cfg_weights = econ.get("customer_unit_weights", {})
    if not isinstance(cfg_weights, dict):
        cfg_weights = {}
    norm_cfg_weights: dict[str, Any] = {}
    for wk, wv in cfg_weights.items():
        if isinstance(wk, str) and wk:
            norm_cfg_weights[_normalize_customer_unit_id(wk)] = wv
    errors: list[str] = []
    seen_norm_units: set[str] = set()
    seen_resolved_units: set[str] = set()
    total = 0.0
    for unit, c in sorted(customer.items()):
        if not isinstance(unit, str) or not unit:
            errors.append(f"a:invalid_customer_unit:{unit!r}")
            continue
        norm_u = _normalize_customer_unit_id(unit)
        if _unit_matches_tag_set(norm_u, seen_norm_units):
            errors.append(f"a:duplicate_customer_unit:{unit}:{norm_u}")
            continue
        seen_norm_units.add(norm_u)
        if not isinstance(c, dict):
            errors.append(f"a:invalid_customer_entry:{unit}")
            continue
        if "w" in c:
            errors.append(f"a:untrusted_customer_weight:{unit}")
            continue
        raw_dr = c.get("dR_conron_mib", 0.0)
        has_rb = "R_before_mib" in c and c["R_before_mib"] is not None
        raw_rb = c.get("R_before_mib", 0.0)
        raw_elab = c.get("dR_elab_mib", 0.0)
        raw_nd = c.get("dN_ndjson_mib", 0.0)
        raw_tok = c.get("dTok", 0.0)
        raw_tw = c.get("tree_worsen_pct", 0.0)
        if not all(
            _is_finite_num(x)
            for x in (raw_dr, raw_rb, raw_elab, raw_nd, raw_tok, raw_tw)
        ) or float(raw_rb) < 0.0:
            errors.append(f"a:invalid_customer_metrics:{unit}")
            continue
        raw_health_inc = c.get("health_adv_increase", False)
        raw_sha_chg = c.get("ndjson_sha_changed", False)
        if not isinstance(raw_health_inc, bool) or not isinstance(raw_sha_chg, bool):
            errors.append(f"a:invalid_customer_bool:{unit}")
            continue

        # 1. Cross-check `--jobs=1` conron RSS against `before`/`after`.
        d_r = float(raw_dr)
        r_before = float(raw_rb)
        if d_r < 0.0:
            if not has_rb:
                errors.append(f"a:missing_customer_r_before:{unit}")
                continue
            if r_before < -d_r:
                errors.append(f"a:impossible_rss_reduction:{unit}")
                continue
        rss_b, rss_bu = _lookup_unit_jobs1_rss_with_unit(before, norm_u)
        rss_a, rss_au = _lookup_unit_jobs1_rss_with_unit(after, norm_u)
        if rss_b is _AMBIGUOUS or rss_a is _AMBIGUOUS:
            errors.append(f"a:ambiguous_customer_telemetry:{unit}:conron_rss")
            continue
        if _is_finite_nonneg_num(rss_b) and not _is_finite_nonneg_num(rss_a):
            errors.append(f"a:missing_after_customer_telemetry:{unit}:conron_rss")
            continue
        has_rss_tel = _is_finite_nonneg_num(rss_b) and _is_finite_nonneg_num(rss_a)
        if "dR_conron_mib" in c or d_r != 0.0:
            if not has_rss_tel:
                errors.append(f"a:missing_customer_telemetry:{unit}:conron_rss")
                continue
            actual_rb = float(rss_b) / 1024.0
            actual_dr = (float(rss_a) - float(rss_b)) / 1024.0
            if abs(d_r - actual_dr) > 2.0 or (has_rb and abs(r_before - actual_rb) > 2.0):
                errors.append(f"a:customer_telemetry_mismatch:{unit}:dR_conron_mib")
                continue
            r_before = actual_rb
            d_r = max(d_r, actual_dr) if d_r >= 0.0 else actual_dr
        elif has_rss_tel:
            actual_rb = float(rss_b) / 1024.0
            actual_dr = (float(rss_a) - float(rss_b)) / 1024.0
            if actual_dr > 0.0:
                r_before = actual_rb
                d_r = actual_dr
        deadband = max(deadband_pct * r_before, deadband_min_mib)
        d_r_eff = 0.0 if abs(d_r) < deadband else d_r

        # 2. Cross-check NDJSON bytes against `before`/`after`. Derive any
        # regression from telemetry even when `dN_ndjson_mib` is omitted.
        d_nd = float(raw_nd)
        nd_b, nd_bu = _lookup_unit_metric_with_unit(before, norm_u, "ndjson_bytes")
        nd_a, nd_au = _lookup_unit_metric_with_unit(after, norm_u, "ndjson_bytes")
        if nd_b is _AMBIGUOUS or nd_a is _AMBIGUOUS:
            errors.append(f"a:ambiguous_customer_telemetry:{unit}:ndjson_bytes")
            continue
        if _is_finite_nonneg_num(nd_b) and not _is_finite_nonneg_num(nd_a):
            errors.append(f"a:missing_after_customer_telemetry:{unit}:ndjson_bytes")
            continue
        has_nd_tel = _is_finite_nonneg_num(nd_b) and _is_finite_nonneg_num(nd_a)
        if "dN_ndjson_mib" in c or d_nd != 0.0:
            if not has_nd_tel:
                errors.append(f"a:missing_customer_telemetry:{unit}:ndjson_bytes")
                continue
            actual_dn = (float(nd_a) - float(nd_b)) / MIB
            if abs(d_nd - actual_dn) > 0.25:
                errors.append(f"a:customer_telemetry_mismatch:{unit}:dN_ndjson_mib")
                continue
            d_nd = max(d_nd, actual_dn) if d_nd >= 0.0 else actual_dn
        elif has_nd_tel:
            actual_dn = (float(nd_a) - float(nd_b)) / MIB
            if actual_dn > 0.0:
                d_nd = actual_dn

        # 3. Cross-check elaboration RSS (`dR_elab_mib`): zero credit without
        # matching trusted telemetry; derive regressions from telemetry when
        # present and preserve positive bloat penalties.
        d_elab = float(raw_elab)
        elab_b, elab_bu = _lookup_unit_metric_with_unit(before, norm_u, "elab_maxrss_kib")
        elab_a, elab_au = _lookup_unit_metric_with_unit(after, norm_u, "elab_maxrss_kib")
        if elab_b is _AMBIGUOUS or elab_a is _AMBIGUOUS:
            errors.append(f"a:ambiguous_customer_telemetry:{unit}:elab_maxrss_kib")
            continue
        if _is_finite_nonneg_num(elab_b) and not _is_finite_nonneg_num(elab_a):
            errors.append(
                f"a:missing_after_customer_telemetry:{unit}:elab_maxrss_kib"
            )
            continue
        has_elab_tel = _is_finite_nonneg_num(elab_b) and _is_finite_nonneg_num(elab_a)
        if d_elab < 0.0:
            if not has_elab_tel:
                errors.append(f"a:unverified_customer_elab_rss:{unit}")
                continue
            actual_elab = (float(elab_a) - float(elab_b)) / 1024.0
            if abs(d_elab - actual_elab) > 2.0:
                errors.append(f"a:customer_telemetry_mismatch:{unit}:dR_elab_mib")
                continue
            d_elab = actual_elab
        elif has_elab_tel:
            actual_elab = (float(elab_a) - float(elab_b)) / 1024.0
            if "dR_elab_mib" in c and abs(d_elab - actual_elab) > 2.0:
                errors.append(f"a:customer_telemetry_mismatch:{unit}:dR_elab_mib")
                continue
            d_elab = max(d_elab, actual_elab)

        # 4. Cross-check `tree_to_dag_ratio` against `before`/`after`.
        tree_term = 0.0
        eff_tree_worsen = float(raw_tw)
        tr_b, tr_bu = _lookup_unit_metric_with_unit(before, norm_u, "tree_to_dag_ratio")
        tr_a, tr_au = _lookup_unit_metric_with_unit(after, norm_u, "tree_to_dag_ratio")
        if tr_b is _AMBIGUOUS or tr_a is _AMBIGUOUS:
            errors.append(f"a:ambiguous_customer_telemetry:{unit}:tree_to_dag_ratio")
            continue
        if _is_finite_nonneg_num(tr_b) and not _is_finite_nonneg_num(tr_a):
            errors.append(
                f"a:missing_after_customer_telemetry:{unit}:tree_to_dag_ratio"
            )
            continue
        has_tb = "tree_before" in c and c["tree_before"] is not None
        has_ta = "tree_after" in c and c["tree_after"] is not None
        if has_tb or has_ta:
            t_b = c.get("tree_before")
            t_a = c.get("tree_after")
            if (
                not _is_finite_nonneg_num(t_b)
                or not _is_finite_nonneg_num(t_a)
                or float(t_b) <= 0.0
                or float(t_a) <= 0.0
            ):
                errors.append(f"a:invalid_customer_tree:{unit}")
                continue
            if (
                not _is_finite_nonneg_num(tr_b)
                or not _is_finite_nonneg_num(tr_a)
                or float(tr_b) <= 0.0
                or float(tr_a) <= 0.0
            ):
                errors.append(f"a:missing_customer_telemetry:{unit}:tree_to_dag_ratio")
                continue
            if (
                abs(float(t_b) - float(tr_b)) > max(0.5, 0.02 * float(tr_b))
                or abs(float(t_a) - float(tr_a)) > max(0.5, 0.02 * float(tr_a))
            ):
                errors.append(f"a:customer_telemetry_mismatch:{unit}:tree_to_dag_ratio")
                continue
            tree_term = math.log10(float(tr_b) / float(tr_a))
            actual_tw = 100.0 * (float(tr_a) - float(tr_b)) / float(tr_b)
            eff_tree_worsen = max(eff_tree_worsen, actual_tw)
        elif (
            _is_finite_nonneg_num(tr_b)
            and _is_finite_nonneg_num(tr_a)
            and float(tr_b) > 0.0
        ):
            actual_tw = 100.0 * (float(tr_a) - float(tr_b)) / float(tr_b)
            eff_tree_worsen = max(eff_tree_worsen, actual_tw)
            if float(tr_a) > float(tr_b):
                tree_term = math.log10(float(tr_b) / float(tr_a))

        # 5. Concision token credit (`dTok < 0`): requires trusted token and
        # NDJSON SHA-256 telemetry (no credit without telemetry); preserve
        # positive `dTok > 0` bloat penalties unconditionally.
        d_tok = float(raw_tok)
        tok_b, tok_bu = _lookup_unit_metric_with_unit(before, norm_u, "lean_tokens")
        tok_a, tok_au = _lookup_unit_metric_with_unit(after, norm_u, "lean_tokens")
        sha_b, sha_bu = _lookup_unit_metric_with_unit(before, norm_u, "ndjson_sha256")
        sha_a, sha_au = _lookup_unit_metric_with_unit(after, norm_u, "ndjson_sha256")
        if tok_b is _AMBIGUOUS or tok_a is _AMBIGUOUS:
            errors.append(f"a:ambiguous_customer_telemetry:{unit}:lean_tokens")
            continue
        if _is_finite_nonneg_num(tok_b) and not _is_finite_nonneg_num(tok_a):
            errors.append(f"a:missing_after_customer_telemetry:{unit}:lean_tokens")
            continue
        if sha_b is _AMBIGUOUS or sha_a is _AMBIGUOUS:
            errors.append(f"a:ambiguous_customer_telemetry:{unit}:ndjson_sha256")
            continue
        has_tok_tel = _is_finite_nonneg_num(tok_b) and _is_finite_nonneg_num(tok_a)
        if d_tok < 0.0:
            has_sha_tel = (
                isinstance(sha_b, str)
                and bool(sha_b)
                and isinstance(sha_a, str)
                and bool(sha_a)
            )
            if has_tok_tel:
                actual_dtok = float(tok_a) - float(tok_b)
                if abs(d_tok - actual_dtok) > max(5.0, 0.01 * abs(actual_dtok)):
                    errors.append(f"a:customer_telemetry_mismatch:{unit}:dTok")
                    continue
                d_tok = actual_dtok
            tok_credited = (
                has_tok_tel
                and has_sha_tel
                and sha_a != sha_b
                and (not raw_health_inc)
                and eff_tree_worsen <= 25.0
                and raw_sha_chg
            )
            if not tok_credited:
                d_tok = 0.0
        elif has_tok_tel:
            actual_dtok = float(tok_a) - float(tok_b)
            if "dTok" in c and abs(d_tok - actual_dtok) > max(
                5.0, 0.01 * abs(actual_dtok)
            ):
                errors.append(f"a:customer_telemetry_mismatch:{unit}:dTok")
                continue
            d_tok = max(d_tok, actual_dtok)

        # Deduplicate against the resolved telemetry unit key so non-transitive
        # invented slugs (`06_clone_1`..`06_clone_N`) cannot double-count bare
        # `06` telemetry or evade configured weights on the canonical unit.
        resolved_units = {
            ru
            for ru in (
                rss_bu, rss_au, nd_bu, nd_au, elab_bu, elab_au,
                tr_bu, tr_au, tok_bu, tok_au, sha_bu, sha_au,
            )
            if ru is not None
        }
        if len(resolved_units) > 1:
            errors.append(
                "a:ambiguous_customer_telemetry:"
                f"{unit}:multiple_units:{','.join(sorted(resolved_units))}"
            )
            continue
        if any(_unit_matches_tag_set(ru, seen_resolved_units) for ru in resolved_units):
            errors.append(
                f"a:duplicate_customer_unit:{unit}:{','.join(sorted(resolved_units))}"
            )
            continue
        seen_resolved_units.update(resolved_units)
        raw_w: Any = None
        for cand_w in (unit, norm_u, *sorted(resolved_units)):
            if cand_w in cfg_weights:
                raw_w = cfg_weights[cand_w]
                break
            if cand_w in norm_cfg_weights:
                raw_w = norm_cfg_weights[cand_w]
                break
        if raw_w is None:
            raw_w = 1.0
        if not _is_finite_nonneg_num(raw_w):
            errors.append(f"a:invalid_cfg_weight:{unit}")
            continue
        w = float(raw_w)

        total += w * (
            2.0 * (-d_r_eff) / 256.0
            + 1.5 * (-d_elab) / 128.0
            + 0.5 * (-d_nd) / 10.0
            + 0.5 * tree_term
            + 0.5 * (-d_tok) / 2500.0
        )

    # Anti-cherry-picking: when `customer` claims Track-1 benefit, inspect all
    # units present in `before`/`after` telemetry and veto/penalize any
    # unlisted unit that regressed on RSS, NDJSON, tree/DAG ratio, or tokens.
    if seen_norm_units:
        raw_removed_u = pr.get("removed_units", ())
        removed_u_set = (
            {
                _normalize_unit_id(u)
                for u in raw_removed_u
                if isinstance(u, str) and u
            }
            if isinstance(raw_removed_u, list)
            else set()
        )
        after_units: set[str] = set()
        for key in after:
            u = unit_of_metric(key)
            if u:
                after_units.add(_normalize_unit_id(u))
        all_units: set[str] = set(after_units)
        for key in before:
            u = unit_of_metric(key)
            if u:
                all_units.add(_normalize_unit_id(u))
        for norm_u in sorted(
            u
            for u in all_units
            if not _unit_matches_tag_set(u, seen_resolved_units)
        ):
            if _unit_matches_tag_set(norm_u, removed_u_set) and not _unit_matches_tag_set(
                norm_u, after_units
            ):
                continue
            regressed = False
            u_pen = 0.0
            rss_b = _lookup_unit_jobs1_rss(before, norm_u)
            rss_a = _lookup_unit_jobs1_rss(after, norm_u)
            if rss_b is _AMBIGUOUS or rss_a is _AMBIGUOUS:
                errors.append(f"a:ambiguous_customer_telemetry:{norm_u}:conron_rss")
                continue
            if _is_finite_nonneg_num(rss_b) and not _is_finite_nonneg_num(rss_a):
                errors.append(
                    f"a:missing_after_customer_telemetry:{norm_u}:conron_rss"
                )
                continue
            if _is_finite_nonneg_num(rss_b) and _is_finite_nonneg_num(rss_a):
                rb_mib = float(rss_b) / 1024.0
                dr_mib = (float(rss_a) - float(rss_b)) / 1024.0
                db = max(deadband_pct * rb_mib, deadband_min_mib)
                if dr_mib >= db:
                    regressed = True
                    u_pen += 2.0 * (-dr_mib) / 256.0
            elab_b = _lookup_unit_metric(before, norm_u, "elab_maxrss_kib")
            elab_a = _lookup_unit_metric(after, norm_u, "elab_maxrss_kib")
            if elab_b is _AMBIGUOUS or elab_a is _AMBIGUOUS:
                errors.append(
                    f"a:ambiguous_customer_telemetry:{norm_u}:elab_maxrss_kib"
                )
                continue
            if _is_finite_nonneg_num(elab_b) and not _is_finite_nonneg_num(elab_a):
                errors.append(
                    f"a:missing_after_customer_telemetry:{norm_u}:elab_maxrss_kib"
                )
                continue
            if _is_finite_nonneg_num(elab_b) and _is_finite_nonneg_num(elab_a):
                de_mib = (float(elab_a) - float(elab_b)) / 1024.0
                if de_mib > 2.0:
                    regressed = True
                    u_pen += 1.5 * (-de_mib) / 128.0
            nd_b = _lookup_unit_metric(before, norm_u, "ndjson_bytes")
            nd_a = _lookup_unit_metric(after, norm_u, "ndjson_bytes")
            if nd_b is _AMBIGUOUS or nd_a is _AMBIGUOUS:
                errors.append(f"a:ambiguous_customer_telemetry:{norm_u}:ndjson_bytes")
                continue
            if _is_finite_nonneg_num(nd_b) and not _is_finite_nonneg_num(nd_a):
                errors.append(
                    f"a:missing_after_customer_telemetry:{norm_u}:ndjson_bytes"
                )
                continue
            if _is_finite_nonneg_num(nd_b) and _is_finite_nonneg_num(nd_a):
                dn_mib = (float(nd_a) - float(nd_b)) / MIB
                if dn_mib > 0.25:
                    regressed = True
                    u_pen += 0.5 * (-dn_mib) / 10.0
            tr_b = _lookup_unit_metric(before, norm_u, "tree_to_dag_ratio")
            tr_a = _lookup_unit_metric(after, norm_u, "tree_to_dag_ratio")
            if tr_b is _AMBIGUOUS or tr_a is _AMBIGUOUS:
                errors.append(
                    f"a:ambiguous_customer_telemetry:{norm_u}:tree_to_dag_ratio"
                )
                continue
            if _is_finite_nonneg_num(tr_b) and not _is_finite_nonneg_num(tr_a):
                errors.append(
                    f"a:missing_after_customer_telemetry:{norm_u}:tree_to_dag_ratio"
                )
                continue
            if (
                _is_finite_nonneg_num(tr_b)
                and _is_finite_nonneg_num(tr_a)
                and float(tr_b) > 0.0
                and float(tr_a) - float(tr_b) > max(0.5, 0.01 * float(tr_b))
            ):
                regressed = True
                u_pen += 0.5 * math.log10(float(tr_b) / float(tr_a))
            tok_b = _lookup_unit_metric(before, norm_u, "lean_tokens")
            tok_a = _lookup_unit_metric(after, norm_u, "lean_tokens")
            if tok_b is _AMBIGUOUS or tok_a is _AMBIGUOUS:
                errors.append(
                    f"a:ambiguous_customer_telemetry:{norm_u}:lean_tokens"
                )
                continue
            if _is_finite_nonneg_num(tok_b) and not _is_finite_nonneg_num(tok_a):
                errors.append(
                    f"a:missing_after_customer_telemetry:{norm_u}:lean_tokens"
                )
                continue
            if _is_finite_nonneg_num(tok_b) and _is_finite_nonneg_num(tok_a):
                d_tok_u = float(tok_a) - float(tok_b)
                if d_tok_u > 5.0:
                    regressed = True
                    u_pen += 0.5 * (-d_tok_u) / 2500.0
            if regressed:
                errors.append(f"a:omitted_regressed_customer_unit:{norm_u}")
                w_u = cfg_weights.get(norm_u, norm_cfg_weights.get(norm_u, 1.0))
                if _is_finite_nonneg_num(w_u):
                    total += float(w_u) * u_pen
    return total, errors


def compute_track1_benefit(pr: dict[str, Any], econ: dict[str, Any]) -> float:
    """Compute Track-1 weighted customer compression benefit."""
    total, _ = _compute_track1_benefit_checked(pr, econ)
    return total


def _lookup_unit_metric_with_unit(
    metrics: dict[str, Any], norm_unit: str, suffix: str
) -> tuple[Any, str | None]:
    """Look up unique `zerocopy_proofs.<unit>.<suffix>` and its resolved unit.

    Distinct full slugs sharing a numeric prefix (e.g.
    `05_layout_add_scaled_metadata` vs `05_sharded_tryfrombytes`) never
    collide. Bare numeric unit IDs (`06`) collide symmetrically with any slug
    sharing that prefix, falling back to prefix matching only when unique.
    """
    exact: list[tuple[Any, str]] = []
    bare_aliases: list[tuple[Any, str]] = []
    pref_matches: list[tuple[Any, str]] = []
    target_bare = _is_bare_numeric_unit(norm_unit)
    target_pref = _unit_numeric_prefix(norm_unit)
    for key, val in metrics.items():
        if key.startswith("zerocopy_proofs.") and key.endswith("." + suffix):
            u = unit_of_metric(key)
            if u is None:
                continue
            nu = _normalize_unit_id(u)
            if nu == norm_unit:
                exact.append((val, nu))
            elif target_pref is not None:
                if target_bare and _unit_numeric_prefix(nu) == target_pref:
                    pref_matches.append((val, nu))
                elif (not target_bare) and _is_bare_numeric_unit(nu) and nu == target_pref:
                    bare_aliases.append((val, nu))
    if exact:
        if len(exact) + len(bare_aliases) + len(pref_matches) > 1:
            return _AMBIGUOUS, None
        return exact[0]
    fallback = pref_matches if target_bare else bare_aliases
    if not fallback:
        return None, None
    if len(fallback) > 1:
        return _AMBIGUOUS, None
    return fallback[0]


def _lookup_unit_metric(
    metrics: dict[str, Any], norm_unit: str, suffix: str
) -> Any:
    """Look up unique `zerocopy_proofs.<unit>.<suffix>`; flag ambiguity."""
    val, _ = _lookup_unit_metric_with_unit(metrics, norm_unit, suffix)
    return val


def _lookup_unit_jobs1_rss_with_unit(
    metrics: dict[str, Any], norm_unit: str
) -> tuple[Any, str | None]:
    """Look up unique `memory_rss.zerocopy_<unit>_conron_jobs1.maxrss_kib`."""
    exact: list[tuple[Any, str]] = []
    bare_aliases: list[tuple[Any, str]] = []
    pref_matches: list[tuple[Any, str]] = []
    target_bare = _is_bare_numeric_unit(norm_unit)
    target_pref = _unit_numeric_prefix(norm_unit)
    for key, val in metrics.items():
        if key.startswith("memory_rss.zerocopy_") and key.endswith("_conron_jobs1.maxrss_kib"):
            u = unit_of_metric(key)
            if u is None:
                continue
            nu = _normalize_unit_id(u)
            if nu == norm_unit:
                exact.append((val, nu))
            elif target_pref is not None:
                if target_bare and _unit_numeric_prefix(nu) == target_pref:
                    pref_matches.append((val, nu))
                elif (not target_bare) and _is_bare_numeric_unit(nu) and nu == target_pref:
                    bare_aliases.append((val, nu))
    if exact:
        if len(exact) + len(bare_aliases) + len(pref_matches) > 1:
            return _AMBIGUOUS, None
        return exact[0]
    fallback = pref_matches if target_bare else bare_aliases
    if not fallback:
        return None, None
    if len(fallback) > 1:
        return _AMBIGUOUS, None
    return fallback[0]


def _lookup_unit_jobs1_rss(metrics: dict[str, Any], norm_unit: str) -> Any:
    """Look up unique `memory_rss.zerocopy_<unit>_conron_jobs1.maxrss_kib`."""
    val, _ = _lookup_unit_jobs1_rss_with_unit(metrics, norm_unit)
    return val


def _canary_retired_in_head(
    head_canaries_cfg: dict[str, Any], cid: str
) -> bool:
    """Return True iff `cid` is absent or marked `status == 'retired'` in head."""
    for item in head_canaries_cfg.get("canaries", ()):
        if isinstance(item, dict) and item.get("id") == cid:
            return item.get("status") == "retired"
    return True


def evaluate_track2_with_cliffs(
    pr: dict[str, Any],
    econ: dict[str, Any],
    *,
    gross_cost: float,
    canaries_cfg: dict[str, Any] | None = None,
    head_canaries_cfg: dict[str, Any] | None = None,
    allowed_axioms: set[str] | None = None,
) -> tuple[str | None, set[str]]:
    """Return `(track_label, verified_cliff_units)` for Track-2 qualification.

    Cross-checks Track-2a, Track-2b, and Track-2c claims fail-closed against
    trusted base registries (`canaries_cfg`, `econ`) and `before`/`after`
    telemetry (`fail -> pass` + retirement for 2a; `rec_before > target`,
    `rec_after <= target`, actual NDJSON ratio `<= 1.30x`, `--jobs=1` RSS
    non-regression, and `health_errors == 0` for 2b; cfg-owned canonical unit
    or registered suite plus actual telemetry drop and RSS/axiom
    non-regression for 2c).
    """
    t2 = pr.get("track2")
    if not isinstance(t2, dict) or not t2:
        return None, set()

    before = pr.get("before")
    after = pr.get("after")
    if not isinstance(before, dict) or not isinstance(after, dict):
        return None, set()

    reg_canaries: set[str] = set()
    for c in (canaries_cfg or {}).get("canaries", ()):
        if not isinstance(c, dict):
            continue
        cid = c.get("id")
        if not isinstance(cid, str) or not cid:
            continue
        status = c.get("status", "active")
        receipt = c.get("base_ci_receipt")
        if (
            status == "active"
            and isinstance(receipt, dict)
            and receipt.get("verified_failing_on_base") is True
            and not _validate_base_ci_receipt(receipt, status, cid, repo_root=None)
        ):
            reg_canaries.add(cid)
    cliff_targets: dict[str, int] = {}
    cliff_slugs: dict[str, str] = {}
    for c in (canaries_cfg or {}).get("recursion_cliffs", ()):
        if not isinstance(c, dict) or c.get("status", "active") != "active":
            continue
        u = c.get("unit")
        tgt = c.get("target_max_rec_depth", 512)
        if isinstance(u, str) and u and _is_non_bool_int(tgt) and tgt > 0:
            nu = _normalize_unit_id(u)
            cliff_targets[nu] = tgt
            sl = c.get("slug")
            if isinstance(sl, str) and sl:
                cliff_slugs[nu] = _normalize_unit_id(sl)
    reg_suites = set(econ.get("track2c_registered_suites", ()))
    reg_canonical_units = {
        _normalize_unit_id(u)
        for u in econ.get("track2c_canonical_units", ())
        if isinstance(u, str) and u
    }

    cliffs = t2.get("cliffs")
    if cliffs is None and isinstance(t2.get("cliff"), dict):
        cliffs = [t2["cliff"]]
    verified_cliff_keys: set[str] = set()
    verified_cliffs: set[str] = set()
    if isinstance(cliffs, list):
        max_nd_ratio = float(econ["track2_cliff_max_ndjson_growth_ratio"])
        min_drop = float(econ["track2_min_cliff_latency_drop_pct"])
        max_olean = int(econ["track2_cliff_max_proof_olean_bytes"])
        for cl in cliffs:
            if not isinstance(cl, dict):
                continue
            raw_u = cl.get("unit", "")
            if not isinstance(raw_u, str) or not raw_u:
                continue
            unit = _normalize_customer_unit_id(raw_u)
            matched_cliff_key: str | None = None
            if unit in cliff_targets:
                matched_cliff_key = unit
            else:
                matches = [
                    ck
                    for ck in cliff_targets
                    if (
                        (ck in cliff_slugs and unit == cliff_slugs[ck])
                        or (ck not in cliff_slugs and _units_alias(unit, ck))
                    )
                ]
                if len(matches) == 1:
                    matched_cliff_key = matches[0]
            if matched_cliff_key is None:
                continue
            lookup_u = (
                cliff_slugs[matched_cliff_key]
                if unit == matched_cliff_key and matched_cliff_key in cliff_slugs
                else unit
            )
            c_drop = cl.get("compile_drop_pct")
            r_drop = cl.get("replay_drop_pct")
            p_olean = cl.get("proof_olean_bytes")
            nd_ratio = cl.get("ndjson_ratio")
            if (
                not _is_finite_nonneg_num(c_drop)
                or not _is_finite_nonneg_num(r_drop)
                or not _is_non_bool_int(p_olean)
                or p_olean < 0
                or not _is_finite_nonneg_num(nd_ratio)
            ):
                continue
            if not (
                min(float(c_drop), float(r_drop)) >= min_drop
                and cl.get("jobs1_rss_nonregress") is True
                and cl.get("noncomputable") is True
                and p_olean <= max_olean
                and float(nd_ratio) <= max_nd_ratio
            ):
                continue
            # Fail-closed cross-check against `before`/`after` telemetry.
            rec_before = _lookup_unit_metric(before, lookup_u, "max_rec_depth_opt")
            rec_after = _lookup_unit_metric(after, lookup_u, "max_rec_depth_opt")
            if (
                rec_before is _AMBIGUOUS
                or rec_after is _AMBIGUOUS
                or not _is_finite_nonneg_num(rec_before)
                or not _is_finite_nonneg_num(rec_after)
                or float(rec_before) <= cliff_targets[matched_cliff_key]
                or float(rec_after) > cliff_targets[matched_cliff_key]
            ):
                continue
            nd_before = _lookup_unit_metric(before, lookup_u, "ndjson_bytes")
            nd_after, nd_after_unit = _lookup_unit_metric_with_unit(
                after, lookup_u, "ndjson_bytes"
            )
            if (
                nd_before is _AMBIGUOUS
                or nd_after is _AMBIGUOUS
                or nd_after_unit is None
                or not _is_finite_nonneg_num(nd_before)
                or not _is_finite_nonneg_num(nd_after)
                or float(nd_before) <= 0.0
            ):
                continue
            actual_nd_ratio = float(nd_after) / float(nd_before)
            if actual_nd_ratio > max_nd_ratio or abs(float(nd_ratio) - actual_nd_ratio) > 0.02:
                continue
            rss_before = _lookup_unit_jobs1_rss(before, lookup_u)
            rss_after = _lookup_unit_jobs1_rss(after, lookup_u)
            if (
                rss_before is _AMBIGUOUS
                or rss_after is _AMBIGUOUS
                or not _is_finite_nonneg_num(rss_before)
                or not _is_finite_nonneg_num(rss_after)
                or float(rss_after) > float(rss_before)
            ):
                continue
            h_after = _lookup_unit_metric(after, lookup_u, "health_errors")
            if h_after is _AMBIGUOUS or not _is_non_bool_int(h_after) or h_after != 0:
                continue
            comp_b = _lookup_unit_metric(before, lookup_u, "compile_ms")
            comp_a = _lookup_unit_metric(after, lookup_u, "compile_ms")
            if (
                comp_b is _AMBIGUOUS
                or comp_a is _AMBIGUOUS
                or not _is_finite_nonneg_num(comp_b)
                or not _is_finite_nonneg_num(comp_a)
                or float(comp_b) <= 0.0
            ):
                continue
            actual_c_drop = 100.0 * (float(comp_b) - float(comp_a)) / float(comp_b)
            if actual_c_drop < min_drop or abs(float(c_drop) - actual_c_drop) > 2.0:
                continue
            rep_b = _lookup_unit_metric(before, lookup_u, "replay_ms")
            rep_a = _lookup_unit_metric(after, lookup_u, "replay_ms")
            if (
                rep_b is _AMBIGUOUS
                or rep_a is _AMBIGUOUS
                or not _is_finite_nonneg_num(rep_b)
                or not _is_finite_nonneg_num(rep_a)
                or float(rep_b) <= 0.0
            ):
                continue
            actual_r_drop = 100.0 * (float(rep_b) - float(rep_a)) / float(rep_b)
            if actual_r_drop < min_drop or abs(float(r_drop) - actual_r_drop) > 2.0:
                continue
            olean_a = _lookup_unit_metric(after, lookup_u, "proof_olean_bytes")
            if (
                olean_a is _AMBIGUOUS
                or not _is_non_bool_int(olean_a)
                or olean_a < 0
                or olean_a > max_olean
                or abs(int(p_olean) - olean_a) > 4096
            ):
                continue
            verified_cliff_keys.add(matched_cliff_key)
            verified_cliffs.add(nd_after_unit)

    t2b_ok = (
        len(verified_cliff_keys) >= 1
        and gross_cost
        <= float(econ["track2b_max_gross_cost_per_cliff"]) * len(verified_cliff_keys)
    )
    exempt_cliffs = verified_cliffs if t2b_ok else set()

    # Track 2a: base-registered failing-canary unlock.
    # Require active verified canary, trusted `fail -> pass` telemetry, and
    # same-PR retirement (`canaries_retired`) so IDs cannot be reused.
    unblocked = t2.get("canaries_unblocked")
    raw_retired = pr.get("canaries_retired", ())
    retired_set = (
        {x for x in raw_retired if isinstance(x, str) and x}
        if isinstance(raw_retired, (list, tuple, set))
        else set()
    )
    if isinstance(unblocked, list) and unblocked:
        verified_canaries: set[str] = set()
        for cid in unblocked:
            if not isinstance(cid, str) or cid not in reg_canaries:
                continue
            if cid not in retired_set:
                continue
            if head_canaries_cfg is not None and not _canary_retired_in_head(
                head_canaries_cfg, cid
            ):
                continue
            status_key = f"failing_canary.{cid}.status"
            if before.get(status_key) == "fail" and after.get(status_key) == "pass":
                verified_canaries.add(cid)
        k = len(verified_canaries)
        if k >= 1 and gross_cost <= float(
            econ["track2_max_gross_cost_per_unblocked_canary"]
        ) * k:
            return "2a", exempt_cliffs

    # Track 2b: base-registered recursion-cliff removal with bounded gross cost.
    if t2b_ok:
        return "2b", verified_cliffs

    # Track 2c: bounded closure / replay / axiom efficiency on a cfg-registered
    # canonical unit or suite, cross-checked against `before`/`after`.
    ce = t2.get("closure")
    if isinstance(ce, dict) and gross_cost <= float(econ["track2c_max_gross_cost"]):
        suite = ce.get("suite")
        raw_unit = ce.get("unit")
        norm_c_unit = (
            _normalize_unit_id(raw_unit)
            if isinstance(raw_unit, str) and raw_unit
            else ""
        )
        is_suite = isinstance(suite, str) and suite in reg_suites
        is_unit = bool(norm_c_unit) and norm_c_unit in reg_canonical_units
        if (
            (is_suite or is_unit)
            and ce.get("jobs1_rss_nonregress") is True
            and ce.get("axioms_nonregress") is True
        ):
            # Axiom non-regression check against PR axioms.
            ax_set_ok = True
            raw_used = pr.get("used_axioms")
            if isinstance(raw_used, (list, tuple, set)) and all(
                isinstance(x, str) for x in raw_used
            ):
                eff_allowed = (
                    allowed_axioms
                    if allowed_axioms is not None
                    else set(DEFAULT_ALLOWED_AXIOMS)
                )
                if set(raw_used) - eff_allowed:
                    ax_set_ok = False
                raw_prev_ax = pr.get("before_used_axioms")
                if isinstance(raw_prev_ax, (list, tuple, set)) and all(
                    isinstance(x, str) for x in raw_prev_ax
                ):
                    if set(raw_used) - set(raw_prev_ax):
                        ax_set_ok = False
                else:
                    ax_set_ok = False
            else:
                ax_set_ok = False

            if ax_set_ok:
                if is_unit:
                    nd_b = _lookup_unit_metric(before, norm_c_unit, "ndjson_bytes")
                    nd_a = _lookup_unit_metric(after, norm_c_unit, "ndjson_bytes")
                    tr_b = _lookup_unit_metric(before, norm_c_unit, "tree_to_dag_ratio")
                    tr_a = _lookup_unit_metric(after, norm_c_unit, "tree_to_dag_ratio")
                    rss_b = _lookup_unit_jobs1_rss(before, norm_c_unit)
                    rss_a = _lookup_unit_jobs1_rss(after, norm_c_unit)
                else:
                    assert isinstance(suite, str)
                    nd_b = before.get(f"suite.{suite}.ndjson_bytes")
                    nd_a = after.get(f"suite.{suite}.ndjson_bytes")
                    tr_b = before.get(f"suite.{suite}.tree_to_dag_ratio")
                    tr_a = after.get(f"suite.{suite}.tree_to_dag_ratio")
                    rss_b = before.get(f"suite.{suite}.conron_jobs1.maxrss_kib")
                    rss_a = after.get(f"suite.{suite}.conron_jobs1.maxrss_kib")

                rss_ok = (
                    rss_b is not _AMBIGUOUS
                    and rss_a is not _AMBIGUOUS
                    and _is_finite_nonneg_num(rss_b)
                    and _is_finite_nonneg_num(rss_a)
                    and float(rss_b) > 0.0
                    and float(rss_a) <= float(rss_b)
                )
                if rss_ok:
                    nd_amb = nd_b is _AMBIGUOUS or nd_a is _AMBIGUOUS
                    tr_amb = tr_b is _AMBIGUOUS or tr_a is _AMBIGUOUS
                    nd_pair_ok = (
                        not nd_amb
                        and _is_finite_nonneg_num(nd_b)
                        and _is_finite_nonneg_num(nd_a)
                        and float(nd_b) > 0.0
                    )
                    tr_pair_ok = (
                        not tr_amb
                        and _is_finite_nonneg_num(tr_b)
                        and _is_finite_nonneg_num(tr_a)
                        and float(tr_b) > 0.0
                    )
                    nd_nonregress = not nd_amb and (
                        (nd_b is None and nd_a is None)
                        or (nd_pair_ok and float(nd_a) <= float(nd_b))
                    )
                    tr_nonregress = not tr_amb and (
                        (tr_b is None and tr_a is None)
                        or (tr_pair_ok and float(tr_a) <= float(tr_b))
                    )
                    if nd_nonregress and tr_nonregress:
                        actual_nd_drop = (
                            100.0 * (float(nd_b) - float(nd_a)) / float(nd_b)
                            if nd_pair_ok
                            else 0.0
                        )
                        actual_tr_drop = (
                            100.0 * (float(tr_b) - float(tr_a)) / float(tr_b)
                            if tr_pair_ok
                            else 0.0
                        )
                        actual_cr_pct = (
                            100.0 * (float(rss_b) - float(rss_a)) / float(rss_b)
                        )
                        actual_cr_mib = (float(rss_b) - float(rss_a)) / 1024.0
                        if max(actual_nd_drop, actual_tr_drop) >= float(
                            econ["track2_min_closure_drop_pct"]
                        ) or (
                            actual_cr_pct >= float(econ["track2_min_conron_drop_pct"])
                            and actual_cr_mib >= float(econ["track2_min_conron_drop_mib"])
                        ):
                            return "2c", set()

    return None, set()


def evaluate_track2(
    pr: dict[str, Any],
    econ: dict[str, Any],
    *,
    gross_cost: float,
    canaries_cfg: dict[str, Any] | None = None,
    head_canaries_cfg: dict[str, Any] | None = None,
    allowed_axioms: set[str] | None = None,
) -> str | None:
    """Return `'2a'`, `'2b'`, `'2c'`, or `None` for Track-2 qualification."""
    track, _ = evaluate_track2_with_cliffs(
        pr,
        econ,
        gross_cost=gross_cost,
        canaries_cfg=canaries_cfg,
        head_canaries_cfg=head_canaries_cfg,
        allowed_axioms=allowed_axioms,
    )
    return track


def _has_registered_waiver(
    pr: dict[str, Any], econ: dict[str, Any]
) -> bool:
    """Return True iff `pr['pending_adoption_waiver']` matches an active waiver."""
    claimed = pr.get("pending_adoption_waiver")
    if not claimed or isinstance(claimed, bool):
        return False
    claim_id = claimed.get("id") if isinstance(claimed, dict) else claimed
    if not isinstance(claim_id, str) or not claim_id:
        return False
    registered = econ.get("pending_adoption_waivers")
    if not isinstance(registered, list) or not registered:
        return False
    for entry in registered:
        if isinstance(entry, str) and entry == claim_id:
            return True
        if isinstance(entry, dict) and entry.get("id") == claim_id:
            if entry.get("active", True) is True:
                return True
    return False


def _budget_rule_prop(
    budgets: list[dict[str, Any]], key: str, field: str, default: Any
) -> Any:
    """Return the tightest matching rule property for `key` (order-independent)."""
    vals = [
        rule[field]
        for rule in budgets
        if isinstance(rule, dict) and _rule_matches(rule, key) and field in rule
    ]
    if not vals:
        return default
    if field in _BUDGET_UPPER_FIELDS or field in ("min_count_value", "min_history"):
        nums = [float(v) for v in vals if _is_finite_nonneg_num(v)]
        return min(nums) if nums else vals[0]
    if field in _BUDGET_LOWER_FIELDS:
        nums = [float(v) for v in vals if _is_finite_nonneg_num(v)]
        return max(nums) if nums else vals[0]
    if field == "allowed_values":
        lists = [v for v in vals if isinstance(v, list)]
        if not lists:
            return vals[0]
        out = list(lists[0])
        for extra in lists[1:]:
            s = set(extra)
            out = [x for x in out if x in s]
        return out
    return vals[0]


_ECON_UPPER_KEYS = frozenset(
    {
        "gross_justification_threshold_bytes",
        "cumulative_unjustified_growth_cap_bytes",
        "track2_max_gross_cost_per_unblocked_canary",
        "track2b_max_gross_cost_per_cliff",
        "track2c_max_gross_cost",
        "auto_ratchet_headroom_pct",
        "auto_ratchet_tighten_trigger_pct",
        "replay_fail_ratio_isolated",
        "replay_warn_ratio",
        "track2_cliff_max_proof_olean_bytes",
        "track2_cliff_max_ndjson_growth_ratio",
    }
)
_ECON_LOWER_KEYS = frozenset(
    {
        "track1_min_roi_compress",
        "track2_min_conron_drop_pct",
        "track2_min_conron_drop_mib",
        "track2_min_cliff_latency_drop_pct",
        "track2_min_closure_drop_pct",
        "replay_min_interleaved_runs",
        "public_olean_weight",
        "private_olean_weight_pre_lock",
        "private_olean_weight_post_lock",
    }
)
_BUDGET_UPPER_FIELDS = frozenset(
    {
        "max_value",
        "warn_value",
        "v1_target_cap",
        "generated_obligation_max_value",
        "generated_obligation_warn_value",
        "generated_unit_max_value",
        "legacy_hard_max_value",
        "max_worsen_pct_when_above_cap",
        "max_regression_vs_trailing_median",
        "deadband_pct",
        "deadband_min_kib",
    }
)
_BUDGET_LOWER_FIELDS = frozenset(
    {
        "min_value",
        "min_cold_cache_eviction_pct",
    }
)
# Effective defaults used when a budget rule omits the field. Adding one of
# these fields in a PR head with a looser value than its implicit default is a
# loosening, not a tightening.
_BUDGET_IMPLICIT_UPPER_DEFAULTS: dict[str, float] = {
    "max_worsen_pct_when_above_cap": 10.0,
    "deadband_pct": 0.0,
    "deadband_min_kib": 0.0,
}
_BUDGET_IMPLICIT_LOWER_DEFAULTS: dict[str, float] = {
    "min_cold_cache_eviction_pct": 95.0,
}
_BUDGET_FALLBACK_UPPER_BASE: dict[str, tuple[str, ...]] = {
    "generated_obligation_max_value": ("max_value",),
    "generated_unit_max_value": ("max_value",),
    "generated_obligation_warn_value": ("warn_value", "max_value"),
}
_BUDGET_DOC_FIELDS = frozenset({"description", "recalibration_note"})
_HEAD_ONLY_BUDGET_ALLOWED_FIELDS = (
    frozenset(
        {
            "metric",
            "pattern",
            "unit",
            "window",
            "severity",
            "max_value",
            "warn_value",
            "v1_target_cap",
            "generated_obligation_max_value",
            "generated_obligation_warn_value",
            "generated_unit_max_value",
            "max_regression_vs_trailing_median",
            "min_value",
        }
    )
    | _BUDGET_DOC_FIELDS
)
_HEAD_ONLY_BUDGET_NUMERIC_FIELDS = frozenset(
    {
        "window",
        "max_value",
        "warn_value",
        "v1_target_cap",
        "generated_obligation_max_value",
        "generated_obligation_warn_value",
        "generated_unit_max_value",
        "max_regression_vs_trailing_median",
        "min_value",
    }
)


def _waiver_id_set(waivers: Any) -> set[str] | None:
    if not isinstance(waivers, list):
        return None
    out: set[str] = set()
    for entry in waivers:
        if isinstance(entry, str) and entry:
            out.add(entry)
        elif isinstance(entry, dict) and isinstance(entry.get("id"), str) and entry["id"]:
            if entry.get("active", True) is True:
                out.add(entry["id"])
        else:
            return None
    return out


def _is_metric_verifiably_removed(
    metric: str,
    removed_units: set[str],
    removed_modules: set[str],
    modules_after_raw: Any,
    after: dict[str, Any],
) -> bool:
    """Return True iff `metric` belongs to a declared-removed unit or module."""
    b_unit = unit_of_metric(metric)
    if b_unit is not None:
        norm_u = _normalize_unit_id(b_unit)
        if _unit_matches_tag_set(norm_u, removed_units):
            unit_still_in_after = any(
                (au := unit_of_metric(k)) is not None
                and _unit_matches_tag_set(_normalize_unit_id(au), {norm_u})
                for k in after
            )
            if not unit_still_in_after:
                return True
    if metric.startswith("artifact_size.module.") and removed_modules:
        if not isinstance(modules_after_raw, dict):
            return False
        parts = metric.split(".")
        mod_slug = parts[2] if len(parts) >= 4 else ""
        if not mod_slug:
            return False
        mod_declared = (
            metric in removed_modules
            or mod_slug in removed_modules
            or any(rm.lower().replace(".", "_") == mod_slug for rm in removed_modules)
        )
        if mod_declared:
            still_present = any(
                isinstance(mname, str)
                and mname.lower().replace(".", "_") == mod_slug
                and isinstance(msizes, dict)
                and (
                    (_is_non_bool_int(msizes.get("pub", 0)) and msizes.get("pub", 0) > 0)
                    or (_is_non_bool_int(msizes.get("priv", 0)) and msizes.get("priv", 0) > 0)
                )
                for mname, msizes in modules_after_raw.items()
            )
            mod_prefix = f"artifact_size.module.{mod_slug}."
            still_in_after = any(
                k.startswith(mod_prefix)
                and _is_finite_nonneg_num(v)
                and float(v) > 0.0
                for k, v in after.items()
            )
            if not still_present and not still_in_after:
                return True
    return False


def diff_budgets_v2(
    base_cfg: dict[str, Any],
    head_cfg: dict[str, Any],
    *,
    allowed_removed_ratchets: set[str] | None = None,
) -> tuple[dict[str, Any], dict[str, int], list[str]]:
    """Fail-closed base->head diff of Band-1 rules, ratchets, and policy."""
    budget_loosenings: dict[str, Any] = {}
    ratchet_caps: dict[str, int] = {}
    policy_vetoes: list[str] = []

    known_top = {
        "budgets",
        "ratchets",
        "economics",
        "required_keys",
        "regression_control_units",
    }
    for tk in sorted((set(base_cfg) | set(head_cfg)) - known_top):
        if base_cfg.get(tk) != head_cfg.get(tk):
            policy_vetoes.append(f"g:head_top_level_changed:{tk}")

    base_req = set(base_cfg.get("required_keys", ()))
    head_req = set(head_cfg.get("required_keys", ()))
    for dropped in sorted(base_req - head_req):
        policy_vetoes.append(f"g:head_dropped_required_key:{dropped}")

    base_ctrl = {_normalize_unit_id(u) for u in base_cfg.get("regression_control_units", ())}
    head_ctrl = {_normalize_unit_id(u) for u in head_cfg.get("regression_control_units", ())}
    for dropped in sorted(base_ctrl - head_ctrl):
        policy_vetoes.append(f"g:head_dropped_control_unit:{dropped}")

    b_econ = base_cfg.get("economics", {})
    h_econ = head_cfg.get("economics", {})
    if not isinstance(b_econ, dict) or not isinstance(h_econ, dict):
        policy_vetoes.append("g:head_econ_not_object")
    else:
        for ek in sorted(set(b_econ) | set(h_econ)):
            if ek == "cumulative_unjustified_growth_bytes":
                # Enforced directly in `evaluate_pr` against gross bytes.
                continue
            bv = b_econ.get(ek)
            hv = h_econ.get(ek)
            if bv == hv:
                continue
            if ek in _ECON_UPPER_KEYS:
                if not (_is_finite_nonneg_num(bv) and _is_finite_nonneg_num(hv)) or float(hv) > float(bv):
                    policy_vetoes.append(f"g:head_econ_loosened:{ek}:{bv}->{hv}")
            elif ek in _ECON_LOWER_KEYS:
                if not (_is_finite_nonneg_num(bv) and _is_finite_nonneg_num(hv)) or float(hv) < float(bv):
                    policy_vetoes.append(f"g:head_econ_loosened:{ek}:{bv}->{hv}")
            elif ek == "band1_legacy_mode":
                if not (
                    bv == "base_relative_until_all_canonical_compliant"
                    and hv == "unconditional"
                ):
                    policy_vetoes.append(f"g:head_econ_loosened:{ek}:{bv}->{hv}")
            elif ek == "banned_proof_const_prefixes":
                if not isinstance(bv, list) or not isinstance(hv, list) or (set(bv) - set(hv)):
                    policy_vetoes.append(f"g:head_banned_prefix_dropped:{ek}")
            elif ek == "allowed_axioms":
                b_ax = set(bv) if isinstance(bv, list) else set(DEFAULT_ALLOWED_AXIOMS)
                if (
                    not isinstance(hv, list)
                    or not all(isinstance(x, str) for x in hv)
                    or (set(hv) - b_ax)
                ):
                    policy_vetoes.append(f"g:head_allowed_axioms_widened:{hv!r}")
            elif ek in (
                "justified_growth_repins_aggregate_ratchets",
                "track2c_registered_suites",
            ):
                if not isinstance(bv, list) or not isinstance(hv, list) or (set(hv) - set(bv)):
                    policy_vetoes.append(f"g:head_econ_set_expanded:{ek}")
            elif ek == "track2c_canonical_units":
                b_can = {_normalize_unit_id(u) for u in bv} if isinstance(bv, list) else set()
                h_can = {_normalize_unit_id(u) for u in hv} if isinstance(hv, list) else set()
                if not isinstance(hv, list) or (h_can - b_can):
                    policy_vetoes.append(f"g:head_canonical_units_expanded:{sorted(h_can - b_can)}")
            elif ek == "pending_adoption_waivers":
                b_ids = _waiver_id_set(bv)
                h_ids = _waiver_id_set(hv)
                if b_ids is None or h_ids is None or (h_ids - b_ids):
                    policy_vetoes.append(
                        f"g:head_waivers_added:{sorted(h_ids - b_ids) if (b_ids is not None and h_ids is not None) else 'invalid'}"
                    )
            else:
                # Fail closed on any immutable or unrecognized economics key
                # (including `private_shipping_retired`, `multi_call_unified`,
                # `conron_jobs`, `waiver_auto_retire_on_migration`, etc.).
                policy_vetoes.append(f"g:head_econ_changed:{ek}:{bv!r}->{hv!r}")

    head_by_key: dict[str, dict[str, Any]] = {}
    for hr in head_cfg.get("budgets", ()):
        if not isinstance(hr, dict):
            policy_vetoes.append("g:head_budget_not_object")
            continue
        if "metric" in hr and "pattern" in hr:
            policy_vetoes.append(f"g:head_budget_ambiguous_selector:{hr.get('metric')!r}")
            continue
        hkey = hr.get("metric") or hr.get("pattern")
        if not isinstance(hkey, str) or not hkey:
            policy_vetoes.append("g:head_budget_missing_selector")
            continue
        if hkey in head_by_key:
            policy_vetoes.append(f"g:head_duplicate_budget_selector:{hkey}")
            continue
        head_by_key[hkey] = hr

    base_budget_keys: set[str] = set()
    for br in base_cfg.get("budgets", ()):
        if not isinstance(br, dict):
            continue
        key = br.get("metric") or br.get("pattern")
        if not isinstance(key, str):
            continue
        base_budget_keys.add(key)
        hr = head_by_key.get(key)
        if hr is None:
            budget_loosenings[key] = "dropped"
            continue
        for bf in sorted(set(br) | set(hr)):
            if bf in _BUDGET_DOC_FIELDS:
                continue
            bv = br.get(bf)
            hv = hr.get(bf)
            if bv == hv:
                continue
            if bf in _BUDGET_UPPER_FIELDS:
                # Adding `legacy_hard_max_value` weakens a strict rule.
                if bf == "legacy_hard_max_value" and bf not in br:
                    budget_loosenings[f"{key}.{bf}"] = hv
                elif bf not in br:
                    # Adding a new upper bound is tightening only if numeric
                    # and not looser than any implicit default or parent bound.
                    if not _is_finite_nonneg_num(hv):
                        budget_loosenings[f"{key}.{bf}"] = hv
                    else:
                        eff_upper: float | None = _BUDGET_IMPLICIT_UPPER_DEFAULTS.get(bf)
                        if eff_upper is None and bf in _BUDGET_FALLBACK_UPPER_BASE:
                            for parent_f in _BUDGET_FALLBACK_UPPER_BASE[bf]:
                                pv = br.get(parent_f)
                                if _is_finite_nonneg_num(pv):
                                    eff_upper = float(pv)
                                    break
                        if eff_upper is not None and float(hv) > eff_upper:
                            budget_loosenings[f"{key}.{bf}"] = hv
                elif bf not in hr or not _is_finite_nonneg_num(hv) or float(hv) > float(bv):
                    budget_loosenings[f"{key}.{bf}"] = hv
            elif bf in _BUDGET_LOWER_FIELDS:
                if bf not in br:
                    if not _is_finite_nonneg_num(hv):
                        budget_loosenings[f"{key}.{bf}"] = hv
                    else:
                        eff_lower = _BUDGET_IMPLICIT_LOWER_DEFAULTS.get(bf)
                        if eff_lower is not None and float(hv) < eff_lower:
                            budget_loosenings[f"{key}.{bf}"] = hv
                elif bf not in hr or not _is_finite_nonneg_num(hv) or float(hv) < float(bv):
                    budget_loosenings[f"{key}.{bf}"] = hv
            elif bf == "allowed_values":
                ba = set(bv) if isinstance(bv, list) else set()
                ha = set(hv) if isinstance(hv, list) else set()
                if bf not in br or not ha or (ha - ba):
                    budget_loosenings[f"{key}.{bf}"] = hv
            elif bf == "legacy_waived_units":
                b_w = {_normalize_unit_id(u) for u in bv} if isinstance(bv, list) else set()
                h_w = {_normalize_unit_id(u) for u in hv} if isinstance(hv, list) else set()
                if not isinstance(hv, list) or (h_w - b_w):
                    budget_loosenings[f"{key}.{bf}"] = sorted(h_w - b_w) if isinstance(hv, list) else hv
            elif bf == "ratcheted_exemptions":
                b_e = set(bv) if isinstance(bv, list) else set()
                h_e = set(hv) if isinstance(hv, list) else set()
                if not isinstance(hv, list) or (h_e - b_e):
                    budget_loosenings[f"{key}.{bf}"] = sorted(h_e - b_e) if isinstance(hv, list) else hv
            elif bf == "grandfathered_public_evaluators":
                b_gf = bv if isinstance(bv, dict) else {}
                if not isinstance(hv, dict):
                    budget_loosenings[f"{key}.{bf}"] = hv
                else:
                    for gk, gv in hv.items():
                        if gk not in b_gf or not _is_finite_nonneg_num(gv) or float(gv) > float(b_gf[gk]):
                            budget_loosenings[f"{key}.grandfathered.{gk}"] = gv
            elif bf == "base_relative_when_legacy_debt":
                if not (bv is True and (hv is False or bf not in hr)):
                    budget_loosenings[f"{key}.{bf}"] = hv
            elif bf == "auto_retire_waiver_on_migration":
                if not (hv is True):
                    budget_loosenings[f"{key}.{bf}"] = hv
            elif bf == "severity":
                if not (bv == "warn" and hv == "fail"):
                    budget_loosenings[f"{key}.{bf}"] = hv
            else:
                # Fail closed on any unrecognized or immutable budget field
                # (including gate-activation thresholds like `window`,
                # `min_history`, and `min_count_value`).
                budget_loosenings[f"{key}.{bf}"] = hv

    # Inspect head-only budget rules: only strictly tightening numeric bounds
    # are permitted (no legacy flags, exemptions, waivers, or enum overrides).
    for hkey in sorted(set(head_by_key) - base_budget_keys):
        hr = head_by_key[hkey]
        for hf, hv in sorted(hr.items()):
            if hf not in _HEAD_ONLY_BUDGET_ALLOWED_FIELDS:
                budget_loosenings[f"{hkey}.{hf}"] = hv
            elif hf == "severity" and hv != "fail":
                budget_loosenings[f"{hkey}.severity"] = hv
            elif hf in _HEAD_ONLY_BUDGET_NUMERIC_FIELDS and not _is_finite_nonneg_num(hv):
                budget_loosenings[f"{hkey}.{hf}"] = hv
        if not any(
            bf in hr and _is_finite_nonneg_num(hr[bf])
            for bf in ("max_value", "min_value", "max_regression_vs_trailing_median")
        ):
            budget_loosenings[f"{hkey}.missing_numeric_bound"] = True

    head_ratchets: dict[str, dict[str, Any]] = {}
    for hr in head_cfg.get("ratchets", ()):
        if not isinstance(hr, dict) or not isinstance(hr.get("metric"), str) or not hr["metric"]:
            policy_vetoes.append("g:head_ratchet_invalid_entry")
            continue
        hm = hr["metric"]
        if hm in head_ratchets:
            policy_vetoes.append(f"g:head_duplicate_ratchet:{hm}")
            continue
        head_ratchets[hm] = hr

    head_exempted: set[str] = set()
    for hr_b in head_cfg.get("budgets", ()):
        if isinstance(hr_b, dict) and isinstance(hr_b.get("ratcheted_exemptions"), list):
            head_exempted.update(
                x for x in hr_b["ratcheted_exemptions"] if isinstance(x, str)
            )
    allowed_drop_r = allowed_removed_ratchets or set()
    base_ratchet_keys: set[str] = set()
    for br in base_cfg.get("ratchets", ()):
        if not isinstance(br, dict) or not isinstance(br.get("metric"), str):
            continue
        m = br["metric"]
        base_ratchet_keys.add(m)
        hr = head_ratchets.get(m)
        if hr is None:
            if (
                m in allowed_drop_r
                and br.get("allow_justified_repin") is not True
                and m not in head_exempted
            ):
                continue
            policy_vetoes.append(f"g:ratchet_dropped:{m}")
            continue
        for rf in sorted(set(br) | set(hr)):
            bv = br.get(rf)
            hv = hr.get(rf)
            if bv == hv:
                continue
            if rf == "current_cap":
                if _is_non_bool_int(hv):
                    ratchet_caps[m] = hv
                else:
                    policy_vetoes.append(f"g:ratchet_invalid_cap:{m}:{hv!r}")
            elif rf in ("target_cap", "legacy_baseline_bytes", "tolerance_pct"):
                if (
                    rf not in br
                    or rf not in hr
                    or not _is_finite_nonneg_num(hv)
                    or float(hv) > float(bv)
                ):
                    policy_vetoes.append(f"g:ratchet_field_loosened:{m}:{rf}:{bv}->{hv}")
            elif rf == "allow_justified_repin":
                if not (bv is True and hv is False):
                    policy_vetoes.append(f"g:ratchet_repin_enabled:{m}")
            elif rf == "auto_tighten":
                if not (hv is True):
                    policy_vetoes.append(f"g:ratchet_auto_tighten_disabled:{m}")
            elif rf == "optional_until_emitted":
                if not (bv is True and (hv is False or rf not in hr)):
                    policy_vetoes.append(f"g:ratchet_made_optional:{m}")
            else:
                policy_vetoes.append(f"g:ratchet_field_changed:{m}:{rf}")

    # Head-only ratchets must be strictly tightening and non-repinnable.
    for hm in sorted(set(head_ratchets) - base_ratchet_keys):
        hr = head_ratchets[hm]
        cur = hr.get("current_cap")
        tgt = hr.get("target_cap")
        tol = hr.get("tolerance_pct")
        if (
            not _is_non_bool_int(cur)
            or cur < 0
            or not _is_non_bool_int(tgt)
            or tgt < 0
            or tgt > cur
            or not _is_finite_nonneg_num(tol)
            or float(tol) != 0.0
            or hr.get("allow_justified_repin") is True
            or hr.get("auto_tighten") is False
            or hr.get("optional_until_emitted") is True
        ):
            policy_vetoes.append(f"g:head_ratchet_loosened:{hm}")

    return budget_loosenings, ratchet_caps, policy_vetoes


def diff_failing_canaries(
    base_canaries: dict[str, Any],
    head_canaries: dict[str, Any],
    *,
    cleared_cliff_units: set[str] | None = None,
) -> list[str]:
    """Fail-closed base->head diff of `failing_canaries.json`.

    Allows only monotonic retirements (`pending_reproducer_pr -> retired`,
    `active -> retired`) or canary removal; vetoes new/flipped `active`
    canaries, edited `base_ci_receipt` blocks, unmigrated cliff retirements
    or drops, reactivated cliffs, raised cliff targets, and new cliffs.
    """
    vetoes: list[str] = []
    if not isinstance(head_canaries, dict):
        return ["h:head_canaries_not_object"]
    if head_canaries.get("requires_codeowners_and_base_ci_proof") is not True:
        vetoes.append("h:head_canaries_codeowners_disabled")

    base_c_map: dict[str, dict[str, Any]] = {}
    for bc in base_canaries.get("canaries", ()):
        if isinstance(bc, dict) and isinstance(bc.get("id"), str) and bc["id"]:
            base_c_map[bc["id"]] = bc

    head_c_map: dict[str, dict[str, Any]] = {}
    for hc in head_canaries.get("canaries", ()):
        if not isinstance(hc, dict) or not isinstance(hc.get("id"), str) or not hc["id"]:
            vetoes.append("h:head_canary_invalid_entry")
            continue
        cid = hc["id"]
        if cid in head_c_map:
            vetoes.append(f"h:head_duplicate_canary:{cid}")
            continue
        head_c_map[cid] = hc

    for cid, bc in sorted(base_c_map.items()):
        hc = head_c_map.get(cid)
        if hc is None:
            # Removing a canary entry is strictly tighter (cannot unlock 2a).
            continue
        bst = bc.get("status", "active")
        hst = hc.get("status", "active")
        if hst != bst and (bst, hst) not in (
            ("pending_reproducer_pr", "retired"),
            ("active", "retired"),
        ):
            vetoes.append(f"h:canary_status_loosened:{cid}:{bst}->{hst}")
        if hc.get("base_ci_receipt") != bc.get("base_ci_receipt"):
            vetoes.append(f"h:canary_receipt_edited:{cid}")

    for cid, hc in sorted(head_c_map.items()):
        if cid in base_c_map:
            continue
        hst = hc.get("status", "active")
        rec = hc.get("base_ci_receipt")
        if hst == "active" or (
            isinstance(rec, dict) and rec.get("verified_failing_on_base") is True
        ):
            vetoes.append(f"h:canary_new_active:{cid}")

    cleared = cleared_cliff_units or set()
    base_cl_map: dict[str, dict[str, Any]] = {}
    for bcl in base_canaries.get("recursion_cliffs", ()):
        if isinstance(bcl, dict) and isinstance(bcl.get("unit"), str) and bcl["unit"]:
            base_cl_map[_normalize_unit_id(bcl["unit"])] = bcl

    head_cl_map: dict[str, dict[str, Any]] = {}
    for hcl in head_canaries.get("recursion_cliffs", ()):
        if (
            not isinstance(hcl, dict)
            or not isinstance(hcl.get("unit"), str)
            or not hcl["unit"]
        ):
            vetoes.append("h:head_cliff_invalid_entry")
            continue
        nu = _normalize_unit_id(hcl["unit"])
        if nu in head_cl_map:
            vetoes.append(f"h:head_duplicate_cliff:{nu}")
            continue
        head_cl_map[nu] = hcl

    for nu, bcl in sorted(base_cl_map.items()):
        bst = bcl.get("status", "active")
        hcl = head_cl_map.get(nu)
        if hcl is None:
            if bst != "retired" and nu not in cleared:
                vetoes.append(f"h:cliff_dropped_without_migration:{nu}")
            continue
        hst = hcl.get("status", "active")
        if bst == "retired" and hst != "retired":
            vetoes.append(f"h:cliff_reactivated:{nu}")
        elif bst == "active" and hst == "retired" and nu not in cleared:
            vetoes.append(f"h:cliff_retired_without_migration:{nu}")
        bt = bcl.get("target_max_rec_depth")
        ht = hcl.get("target_max_rec_depth")
        if _is_non_bool_int(bt) and (not _is_non_bool_int(ht) or ht > bt):
            vetoes.append(f"h:cliff_target_loosened:{nu}:{bt}->{ht}")
        bslug = bcl.get("slug")
        hslug = hcl.get("slug")
        if bslug != hslug:
            vetoes.append(f"h:cliff_slug_changed:{nu}:{bslug!r}->{hslug!r}")
        bb = bcl.get("baseline_max_rec_depth")
        hb = hcl.get("baseline_max_rec_depth")
        if bb != hb:
            vetoes.append(f"h:cliff_baseline_changed:{nu}:{bb!r}->{hb!r}")

    for nu in sorted(set(head_cl_map) - set(base_cl_map)):
        vetoes.append(f"h:cliff_added:{nu}")

    return vetoes


def evaluate_pr(
    pr: dict[str, Any],
    cfg: dict[str, Any],
    *,
    canaries_cfg: dict[str, Any] | None = None,
    head_cfg: dict[str, Any] | None = None,
    head_canaries_cfg: dict[str, Any] | None = None,
    ledger_cumulative_bytes: int | None = None,
) -> dict[str, Any]:
    """Evaluate a PR telemetry delta against `anneal-perf-budgets/v2`.

    Control-plane policy knobs (`multi_call_unified`,
    `private_shipping_retired`, `cumulative_unjustified_growth_bytes`,
    `allowed_axioms`) and registries (`cfg`, `canaries_cfg`) MUST be loaded
    from the trusted base ref (never overridden by the PR head). When
    `head_cfg` is provided, Band-1 loosenings and ratchet cap edits are derived
    from the real base-to-head diff instead of trusting PR-declared
    `budget_edits`/`ratchet_edits`. When `head_canaries_cfg` is provided, every
    `canaries_retired` id is cross-checked as retired in the PR head registry.
    """
    econ = cfg["economics"]
    budgets = cfg["budgets"]
    ratchets = cfg["ratchets"]
    after = pr.get("after")
    before = pr.get("before")
    if not isinstance(after, dict) or not isinstance(before, dict):
        return {
            "schema": ECON_RECEIPT_SCHEMA,
            "verdict": "veto",
            "veto": ["a:before_or_after_not_object"],
            "fail": [],
            "track": None,
            "roi": 0.0,
            "dC": 0.0,
            "gross_bytes": 0,
        }

    veto: list[str] = []
    fail: list[str] = []

    gen_list, gen_err = _validate_string_collection(pr, "generated_units")
    if "generated_units" not in pr:
        veto.append("a:missing_generated_units")
    elif gen_err:
        veto.append(gen_err)
    mod_list, mod_err = _validate_string_collection(pr, "modified_units")
    if "modified_units" not in pr:
        veto.append("a:missing_modified_units")
    elif mod_err:
        veto.append(mod_err)
    modified_units = {_normalize_unit_id(u) for u in mod_list}
    reached_list, reached_err = _validate_string_collection(pr, "reached_proof_consts")
    if "reached_proof_consts" not in pr:
        veto.append("a:missing_reached_proof_consts")
    elif reached_err:
        veto.append(reached_err)
    used_axioms_list, axioms_err = _validate_string_collection(pr, "used_axioms")
    if "used_axioms" not in pr:
        veto.append("a:missing_used_axioms")
    elif axioms_err:
        veto.append(axioms_err)
    retired_list, ret_err = _validate_string_collection(pr, "canaries_retired")
    if ret_err:
        veto.append(ret_err)
    elif retired_list and head_canaries_cfg is not None:
        for cid in retired_list:
            if not _canary_retired_in_head(head_canaries_cfg, cid):
                veto.append(f"a:canary_not_retired_in_head:{cid}")

    removed_units_list, rem_u_err = _validate_string_collection(pr, "removed_units")
    if rem_u_err:
        veto.append(rem_u_err)
    removed_mods_list, rem_m_err = _validate_string_collection(pr, "removed_modules")
    if rem_m_err:
        veto.append(rem_m_err)
    removed_units = {_normalize_unit_id(u) for u in removed_units_list}
    removed_modules = {m.strip() for m in removed_mods_list}

    generated_units = _effective_generated_units(
        before, after, {_normalize_unit_id(u) for u in gen_list}
    )
    control_units = {
        _normalize_unit_id(u) for u in cfg.get("regression_control_units", ())
    }

    # Step 1(a): inspectSource, Lean.Grind, axioms, ProofHealth, required_keys.
    if "inspect_errors" not in pr:
        veto.append("a:missing_inspect_errors")
    else:
        raw_insp = pr["inspect_errors"]
        if not _is_non_bool_int(raw_insp) or raw_insp != 0:
            veto.append("a:inspectSource")

    banned_prefixes = econ.get("banned_proof_const_prefixes", ("Lean.Grind",))
    banned_hits = find_banned_proof_consts(reached_list, banned_prefixes)
    raw_banned = after.get("zerocopy_proofs.suite.banned_proof_const_hits", 0)
    if not _is_non_bool_int(raw_banned) or raw_banned < 0:
        veto.append(f"a:invalid_banned_const_hits:{raw_banned!r}")
    elif banned_hits or raw_banned > 0:
        veto.append(
            f"a:banned_proof_const:{banned_hits[0] if banned_hits else raw_banned}"
        )

    cfg_axioms = econ.get("allowed_axioms")
    allowed_axioms = (
        set(cfg_axioms)
        if isinstance(cfg_axioms, list) and all(isinstance(a, str) for a in cfg_axioms)
        else set(DEFAULT_ALLOWED_AXIOMS)
    )
    used_axioms = set(used_axioms_list)
    if used_axioms - allowed_axioms:
        veto.append(f"a:axiom_ceiling:{sorted(used_axioms - allowed_axioms)}")

    raw_ha_valid: int | None = None
    if "health_before" not in pr or "health_after" not in pr:
        veto.append("a:missing_proof_health")
    else:
        raw_ha = pr["health_after"]
        raw_hb = pr["health_before"]
        raw_hmod = pr.get("health_files_modified", True)
        if (
            not _is_non_bool_int(raw_ha)
            or not _is_non_bool_int(raw_hb)
            or raw_ha < 0
            or raw_hb < 0
            or not isinstance(raw_hmod, bool)
        ):
            veto.append("a:ProofHealth_invalid")
        else:
            raw_ha_valid = raw_ha
            if raw_ha > raw_hb or (raw_ha > 0 and raw_hmod):
                veto.append("a:ProofHealth")

    # Cross-check per-unit `zerocopy_proofs.*.health_errors` telemetry against
    # `before`, `modified_units`/`generated_units`, and summary `health_after`.
    sum_he_after = 0
    for k, v in sorted(after.items()):
        if not (k.startswith("zerocopy_proofs.") and k.endswith(".health_errors")):
            continue
        if not _is_non_bool_int(v) or v < 0:
            veto.append(f"a:ProofHealth_invalid:{k}={v!r}")
            continue
        sum_he_after += v
        u_he = unit_of_metric(k)
        nu_he = _normalize_unit_id(u_he) if u_he else None
        b_he = (
            _lookup_unit_metric(before, nu_he, "health_errors")
            if nu_he
            else before.get(k)
        )
        if b_he is _AMBIGUOUS:
            veto.append(f"a:ProofHealth_ambiguous:{k}")
            continue
        is_mod_or_gen = _unit_matches_tag_set(
            nu_he, modified_units
        ) or _unit_matches_tag_set(nu_he, generated_units)
        if b_he is None:
            if v > 0:
                veto.append(f"a:ProofHealth:{k}={v}")
        elif not _is_non_bool_int(b_he) or b_he < 0:
            veto.append(f"a:ProofHealth_invalid_before:{k}={b_he!r}")
        elif v > b_he:
            veto.append(f"a:ProofHealth:{k}:{b_he}->{v}")
        elif v > 0 and is_mod_or_gen:
            veto.append(f"a:ProofHealth:{k}={v}:modified")
    if raw_ha_valid is not None and raw_ha_valid < sum_he_after:
        veto.append(f"a:ProofHealth_underreported:{raw_ha_valid}<{sum_he_after}")

    # Control-plane knob read exclusively from trusted `cfg`.
    multi_call_unified = bool(econ.get("multi_call_unified", False))
    for rk in cfg["required_keys"]:
        if rk not in after:
            if (
                rk == "artifact_size.inspector.anneal_lean_worker_bin_bytes"
                and not multi_call_unified
                and _is_finite_nonneg_num(
                    after.get("artifact_size.inspector.probe_session_bin_bytes")
                )
                and _is_finite_nonneg_num(
                    after.get("artifact_size.inspector.warm_worker_bin_bytes")
                )
            ):
                continue
            veto.append(f"a:missing_required:{rk}")
            continue
        allowed_vals = _budget_rule_prop(budgets, rk, "allowed_values", None)
        if allowed_vals is not None:
            if not isinstance(after[rk], str) or after[rk] not in allowed_vals:
                veto.append(f"a:invalid_required_enum:{rk}={after[rk]!r}")
        elif not _is_finite_nonneg_num(after[rk]):
            veto.append(f"a:invalid_required_value:{rk}={after[rk]!r}")

    # Step 1(b): memory ceilings, jobs=1, cold-cache provenance, maxRecDepth.
    allow_legacy_rel = (
        econ["band1_legacy_mode"] == "base_relative_until_all_canonical_compliant"
    )
    conron_jobs_map = pr.get("conron_jobs", {})
    if not isinstance(conron_jobs_map, dict):
        conron_jobs_map = {}
    for k, v in sorted(after.items()):
        if k.startswith("memory_rss.zerocopy_") and "conron" in k:
            if not k.endswith("_conron_jobs1.maxrss_kib") or not anneal_ci_lib.is_exact_int(
                conron_jobs_map.get(k), 1
            ):
                veto.append(f"b:non_jobs1:{k}")
            elif not _is_finite_nonneg_num(v):
                veto.append(f"b:invalid_jobs1_rss:{k}={v!r}")
            else:
                jobs1_max = float(
                    _budget_rule_prop(budgets, k, "max_value", 786432)
                )
                jobs1_allow_leg = allow_legacy_rel and bool(
                    _budget_rule_prop(
                        budgets, k, "base_relative_when_legacy_debt", False
                    )
                )
                fval = float(v)
                bval = before.get(k)
                if fval > jobs1_max:
                    legacy_ok = (
                        jobs1_allow_leg
                        and _is_finite_nonneg_num(bval)
                        and float(bval) > jobs1_max
                        and fval <= float(bval)
                    )
                    if not legacy_ok:
                        veto.append(f"b:jobs1_breach:{k}")

    for k in (
        "memory_rss.session_conron.maxrss_kib",
        "memory_rss.batch_4way_cgroup.maxrss_kib",
        "memory_rss.warm_worker_base.maxrss_kib",
        "memory_rss.probe_session.maxrss_kib",
    ):
        lim_raw = _budget_rule_prop(budgets, k, "max_value", None)
        if lim_raw is not None and k in after:
            lim = float(lim_raw)
            if not _is_finite_nonneg_num(after[k]):
                veto.append(f"b:invalid_mem:{k}={after[k]!r}")
            elif float(after[k]) > lim:
                veto.append(f"b:{k}>{lim:g}")

    cache_state = after.get("memory_rss.batch_4way_cgroup.cache_state")
    allowed_cache_states = _budget_rule_prop(
        budgets, "memory_rss.batch_4way_cgroup.cache_state", "allowed_values", ["cold"]
    )
    if cache_state is not None and cache_state not in allowed_cache_states:
        veto.append(f"b:batch_4way_cache_state:{cache_state!r}")

    if (
        "memory_rss.batch_4way_cgroup.maxrss_kib" in after
        and pr.get("cold_cache_basis") != "fresh_boot"
    ):
        min_evict = float(
            _budget_rule_prop(
                budgets,
                "memory_rss.batch_4way_cgroup.maxrss_kib",
                "min_cold_cache_eviction_pct",
                95.0,
            )
        )
        eviction_pct = pr.get("cold_cache_eviction_pct")
        if eviction_pct is None:
            veto.append("b:cold_cache_eviction_pct_missing")
        elif (
            not _is_finite_nonneg_num(eviction_pct)
            or float(eviction_pct) < min_evict
            or float(eviction_pct) > 100.0
        ):
            veto.append(
                f"b:cold_cache_eviction_pct:{eviction_pct!r}:expected=[{min_evict},100]"
            )

    if "max_rec_depth_increase" not in pr:
        veto.append("a:missing_max_rec_depth_increase")
    elif not isinstance(pr["max_rec_depth_increase"], bool):
        veto.append("a:invalid_max_rec_depth_increase")
    elif pr["max_rec_depth_increase"]:
        veto.append("b:maxRecDepth")

    # Step 1(c): tree_to_dag_ratio (bounds derived from `cfg['budgets']`).
    for k, v in sorted(after.items()):
        if not k.endswith(".tree_to_dag_ratio"):
            continue
        if not _is_finite_nonneg_num(v):
            veto.append(f"c:invalid_tree:{k}={v!r}")
            continue
        unit = unit_of_metric(k)
        norm_unit = _normalize_unit_id(unit) if unit else None
        is_gen = _unit_matches_tag_set(norm_unit, generated_units)
        _, tree_bound, tree_leg, _, _, tree_strict = _band1_bounds(
            budgets, k, generated=is_gen
        )
        if tree_bound is None:
            continue
        fval = float(v)
        bval = before.get(k)
        if is_gen:
            if fval > tree_bound:
                veto.append(f"c:generated_tree:{k}={fval}")
        elif tree_strict is not None and fval > tree_strict:
            veto.append(f"c:tree_new>{tree_strict:g}:{k}")
        elif (
            not allow_legacy_rel
            or not tree_leg
            or not _is_finite_nonneg_num(bval)
            or float(bval) <= tree_bound
        ):
            if fval > tree_bound:
                veto.append(f"c:tree_new>{tree_bound:g}:{k}")
        else:
            fb = float(bval)
            if isinstance(tree_leg, tuple):
                _, tree_hard, worsen_pct = tree_leg
                if fb > tree_hard:
                    if fval > fb:
                        veto.append(f"c:tree_worsen_above_{tree_hard:g}:{k}")
                elif fval > fb * (1.0 + worsen_pct / 100.0) or fval > tree_hard:
                    veto.append(f"c:tree_worsen:{k}")
            elif fval > fb:
                veto.append(f"c:tree_worsen:{k}")

    # Step 2 economic metrics (needed for verified Track-2b cliffs & Step 1(g)).
    gross_cost, total_gross_bytes, gross_errs = _compute_gross_cost_checked(pr, econ)
    veto.extend(gross_errs)
    t1_benefit, cust_errs = _compute_track1_benefit_checked(pr, econ)
    veto.extend(cust_errs)
    roi = t1_benefit / max(gross_cost, 0.25)
    qual_t1 = (
        not cust_errs
        and roi >= float(econ["track1_min_roi_compress"])
        and isinstance(pr.get("customer"), dict)
        and bool(pr["customer"])
    )
    qual_t2, verified_cliffs = evaluate_track2_with_cliffs(
        pr,
        econ,
        gross_cost=gross_cost,
        canaries_cfg=canaries_cfg,
        head_canaries_cfg=head_canaries_cfg,
        allowed_axioms=allowed_axioms,
    )
    has_waiver = _has_registered_waiver(pr, econ)
    qualifies = qual_t1 or bool(qual_t2) or has_waiver

    # Step 1(d): NDJSON caps & regression-control units (only verified cliffs).
    # Require every control unit present in `before` to have a unique `after`
    # NDJSON metric compared against its normalized-unit baseline.
    for cu in sorted(control_units):
        b_nd = _lookup_unit_metric(before, cu, "ndjson_bytes")
        a_nd = _lookup_unit_metric(after, cu, "ndjson_bytes")
        if b_nd is _AMBIGUOUS or a_nd is _AMBIGUOUS:
            veto.append(f"d:ambiguous_control_ndjson:{cu}")
            continue
        if b_nd is not None and (
            not _is_finite_nonneg_num(b_nd) or float(b_nd) <= 0.0
        ):
            veto.append(f"d:invalid_control_baseline:{cu}={b_nd!r}")
            continue
        if b_nd is not None and a_nd is None:
            veto.append(f"d:missing_control_ndjson:{cu}")
            continue
        if a_nd is not None and b_nd is None:
            veto.append(f"d:missing_control_baseline:{cu}")
            continue
        if a_nd is not None and not _is_finite_nonneg_num(a_nd):
            veto.append(f"d:invalid_control_ndjson:{cu}={a_nd!r}")
            continue
        if (
            b_nd is not None
            and a_nd is not None
            and cu not in verified_cliffs
            and float(a_nd) > float(b_nd) * 1.02
        ):
            veto.append(f"d:control_growth:{cu}")

    for k, v in sorted(after.items()):
        if k.startswith("zerocopy_proofs.") and k.endswith(".ndjson_bytes"):
            if not _is_finite_nonneg_num(v):
                veto.append(f"d:invalid_ndjson:{k}={v!r}")
                continue
            unit = unit_of_metric(k)
            norm_unit = _normalize_unit_id(unit) if unit else None
            is_gen = _unit_matches_tag_set(norm_unit, generated_units)
            _, capv, nd_leg, _, _, nd_strict = _band1_bounds(
                budgets, k, generated=is_gen
            )
            if capv is None:
                continue
            fval = float(v)
            bval = (
                _lookup_unit_metric(before, norm_unit, "ndjson_bytes")
                if norm_unit
                else before.get(k)
            )
            if bval is _AMBIGUOUS:
                veto.append(f"d:ambiguous_ndjson_baseline:{k}")
                continue
            is_cliff = norm_unit is not None and norm_unit in verified_cliffs
            legacy_ok = (
                not is_gen
                and allow_legacy_rel
                and bool(nd_leg)
                and (nd_strict is None or fval <= nd_strict)
                and _is_finite_nonneg_num(bval)
                and float(bval) > capv
                and fval <= float(bval)
            )
            if fval > capv and not is_cliff and not legacy_ok:
                veto.append(f"d:ndjson_cap:{k}")
        elif k.startswith("zerocopy_proofs.") and k.endswith(".ndjson_bytes_per_fn"):
            if not _is_finite_nonneg_num(v):
                veto.append(f"d:invalid_per_fn:{k}={v!r}")
                continue
            unit = unit_of_metric(k)
            norm_unit = _normalize_unit_id(unit) if unit else None
            is_gen = _unit_matches_tag_set(norm_unit, generated_units)
            _, capv, _, _, _, _ = _band1_bounds(budgets, k, generated=is_gen)
            if capv is not None and float(v) > capv:
                veto.append(f"d:per_fn:{k}")

    if "safety_doc_loss" not in pr:
        veto.append("a:missing_safety_doc_loss")
    elif not isinstance(pr["safety_doc_loss"], bool):
        veto.append("a:invalid_safety_doc_loss")
    elif pr["safety_doc_loss"]:
        veto.append("d:safety_doc")

    # Step 1(e): isolated replay ratio (fail-closed: must be present).
    if "replay_ratio" not in pr or pr["replay_ratio"] is None:
        veto.append("e:missing_replay")
    else:
        raw_rr = pr["replay_ratio"]
        min_runs = int(econ["replay_min_interleaved_runs"])
        raw_runs = pr.get("replay_runs")
        if not _is_non_bool_int(raw_runs) or raw_runs < min_runs:
            veto.append(f"e:replay_insufficient_runs:{raw_runs!r}<{min_runs}")
        if not _is_finite_nonneg_num(raw_rr):
            veto.append(f"e:replay_invalid:{raw_rr!r}")
        elif float(raw_rr) > float(econ["replay_fail_ratio_isolated"]):
            veto.append("e:replay")

    # Step 1(f): negative controls & verified units floor.
    if "negctl_false_pass" not in pr:
        veto.append("a:missing_negctl_false_pass")
    elif not isinstance(pr["negctl_false_pass"], bool):
        veto.append("a:invalid_negctl_false_pass")
    elif pr["negctl_false_pass"]:
        veto.append("f:negctl")
    if "zerocopy_proofs.suite.verified_units_count" in after:
        v_cnt = after["zerocopy_proofs.suite.verified_units_count"]
        min_units = int(
            _budget_rule_prop(
                budgets, "zerocopy_proofs.suite.verified_units_count", "min_value", 5
            )
        )
        if not _is_non_bool_int(v_cnt) or v_cnt < min_units:
            veto.append(f"f:verified_units<{min_units}")

    # Step 1(g): Band-2 downward ratchets (single-1% headroom, tolerance 0.0).
    ratchet_edits = pr.get("ratchet_edits", {})
    if not isinstance(ratchet_edits, dict):
        veto.append("g:invalid_ratchet_edits")
        ratchet_edits = {}
    else:
        ratchet_edits = dict(ratchet_edits)
    budget_edits = pr.get("budget_edits", {})
    if isinstance(budget_edits, dict):
        budget_edits = dict(budget_edits)
    else:
        veto.append("g:invalid_budget_edits")
        budget_edits = {}

    modules_after_raw = pr.get("modules_after")
    base_required_set = set(cfg.get("required_keys", ()))
    allowed_removed_ratchets = {
        r["metric"]
        for r in ratchets
        if r["metric"] not in after
        and r["metric"] not in base_required_set
        and r.get("allow_justified_repin") is not True
        and _is_metric_verifiably_removed(
            r["metric"], removed_units, removed_modules, modules_after_raw, after
        )
    }

    if head_cfg is not None:
        head_budget_loosen, head_ratchet_edits, head_policy_vetoes = diff_budgets_v2(
            cfg, head_cfg, allowed_removed_ratchets=allowed_removed_ratchets
        )
        veto.extend(head_policy_vetoes)
        budget_edits.update(head_budget_loosen)
        if "ratchet_edits" in pr and isinstance(pr["ratchet_edits"], dict):
            for hm, hcap in sorted(head_ratchet_edits.items()):
                if hm in pr["ratchet_edits"] and pr["ratchet_edits"][hm] != hcap:
                    veto.append(f"g:ratchet_edits_head_mismatch:{hm}")
            for pm, pcap in sorted(pr["ratchet_edits"].items()):
                base_r_cap = next(
                    (int(r["current_cap"]) for r in ratchets if r["metric"] == pm),
                    None,
                )
                head_eff = head_ratchet_edits.get(pm, base_r_cap)
                if head_eff is not None and pcap != head_eff:
                    veto.append(f"g:ratchet_edits_head_mismatch:{pm}")
        ratchet_edits = dict(head_ratchet_edits)
    else:
        head_policy_vetoes = []
    headroom_factor = 1.0 + float(econ["auto_ratchet_headroom_pct"]) / 100.0
    trigger_factor = 1.0 - float(econ["auto_ratchet_tighten_trigger_pct"]) / 100.0
    pre_unif_optional = frozenset(
        {"artifact_size.inspector.anneal_lean_worker_bin_bytes"}
    )
    post_unif_optional = frozenset(
        {
            "artifact_size.inspector.probe_session_bin_bytes",
            "artifact_size.inspector.warm_worker_bin_bytes",
        }
    )
    optional_ratchets = post_unif_optional if multi_call_unified else pre_unif_optional

    # Fail closed on Band-1-governed or Track-1 telemetry metrics present in
    # `before` that disappear from `after`, unless explicitly declared in
    # `removed_units` or `removed_modules` (cross-checked absent in
    # `after`/`modules_after`) or inactive under `multi_call_unified`.
    _track1_tel_suffixes = (
        ".elab_maxrss_kib",
        ".lean_tokens",
        ".ndjson_sha256",
    )
    for bkey in sorted(before):
        if bkey in after:
            continue
        if bkey in optional_ratchets:
            continue
        mn_b, mx_b, _, allowed_b, _, _ = _band1_bounds(budgets, bkey)
        is_track1_tel = bkey.startswith("zerocopy_proofs.") and bkey.endswith(
            _track1_tel_suffixes
        )
        if mn_b is None and mx_b is None and allowed_b is None and not is_track1_tel:
            continue
        if _is_metric_verifiably_removed(
            bkey, removed_units, removed_modules, modules_after_raw, after
        ):
            continue
        veto.append(f"a:metric_dropped:{bkey}")
    for r in ratchets:
        metric = r["metric"]
        cur = int(r["current_cap"])
        tgt = int(r["target_cap"])
        tol = float(r["tolerance_pct"])
        raw_new_cap = ratchet_edits.get(metric, cur)
        if not _is_non_bool_int(raw_new_cap) or raw_new_cap < 0:
            veto.append(f"g:invalid_ratchet_edit:{metric}={raw_new_cap!r}")
            continue
        new_cap = raw_new_cap
        meas = after.get(metric)
        if meas is None:
            is_unemitted_opt = (
                bool(r.get("optional_until_emitted", False))
                and metric not in before
            )
            if (
                metric not in optional_ratchets
                and not is_unemitted_opt
                and metric not in allowed_removed_ratchets
            ):
                veto.append(f"g:missing_ratchet_metric:{metric}")
        elif not _is_finite_nonneg_num(meas):
            veto.append(f"g:invalid_ratchet_meas:{metric}={meas!r}")
            meas = None
        if new_cap > cur:
            before_meas = before.get(metric)
            if not r.get("allow_justified_repin", False):
                veto.append(f"g:nonrepinnable_raised:{metric}")
            elif not qualifies or meas is None:
                veto.append(f"g:unqualified_repin:{metric}")
            elif (
                total_gross_bytes <= 0
                or not _is_finite_nonneg_num(before_meas)
                or float(meas) <= float(before_meas)
            ):
                veto.append(f"g:repin_without_priced_growth:{metric}")
            else:
                max_repin = math.ceil(float(meas) * headroom_factor)
                b1_max = _static_band1_max_for_metric(budgets, metric)
                if b1_max is not None:
                    max_repin = min(max_repin, int(b1_max))
                if new_cap > max_repin:
                    veto.append(f"g:unqualified_repin:{metric}")
        if meas is not None:
            fmeas = float(meas)
            if fmeas > new_cap * (1.0 + tol / 100.0):
                veto.append(f"g:ratchet_exceeded:{metric}")
            if r.get("auto_tighten", True) and fmeas <= cur * trigger_factor:
                want_cap = max(tgt, math.ceil(fmeas * headroom_factor))
                if want_cap < cur and new_cap > want_cap:
                    veto.append(f"g:untightened:{metric}:want={want_cap}:got={new_cap}")

    for k in sorted(budget_edits):
        veto.append(f"g:band1_loosened:{k}")

    # Step 1(h): legacy waiver retirement (both explicit flag and telemetry-
    # derived auto-retire check when `head_cfg` is provided).
    if "waiver_cleared_not_retired" not in pr:
        veto.append("a:missing_waiver_cleared_not_retired")
    elif not isinstance(pr["waiver_cleared_not_retired"], bool):
        veto.append("a:invalid_waiver_cleared_not_retired")
    elif pr["waiver_cleared_not_retired"]:
        veto.append("h:waiver")

    if head_cfg is not None and not head_policy_vetoes:
        head_waived_units: set[str] = set()
        for hr in head_cfg.get("budgets", ()):
            if (
                isinstance(hr, dict)
                and hr.get("pattern") == "zerocopy_proofs.*.max_rec_depth_opt"
                and isinstance(hr.get("legacy_waived_units"), list)
            ):
                head_waived_units |= {
                    _normalize_unit_id(u)
                    for u in hr["legacy_waived_units"]
                    if isinstance(u, str)
                }
        head_active_cliffs: set[str] = set()
        if head_canaries_cfg is not None:
            for c in head_canaries_cfg.get("recursion_cliffs", ()):
                if (
                    isinstance(c, dict)
                    and isinstance(c.get("unit"), str)
                    and c.get("status", "active") == "active"
                ):
                    head_active_cliffs.add(_normalize_unit_id(c["unit"]))
        for br in budgets:
            if (
                not isinstance(br, dict)
                or br.get("pattern") != "zerocopy_proofs.*.max_rec_depth_opt"
            ):
                continue
            auto_retire = bool(
                econ.get("waiver_auto_retire_on_migration", False)
                or br.get("auto_retire_waiver_on_migration", False)
            )
            if not auto_retire:
                continue
            target_depth = br.get("max_value")
            if not _is_finite_nonneg_num(target_depth):
                continue
            for wu in br.get("legacy_waived_units", ()):
                if not isinstance(wu, str):
                    continue
                nu = _normalize_unit_id(wu)
                rec_a = _lookup_unit_metric(after, nu, "max_rec_depth_opt")
                if rec_a is _AMBIGUOUS:
                    veto.append(f"h:ambiguous_waiver_metric:{nu}")
                elif (
                    _is_finite_nonneg_num(rec_a)
                    and float(rec_a) <= float(target_depth)
                ):
                    if nu in head_waived_units:
                        veto.append(f"h:waiver_unretired_in_head:{nu}")
                    if head_canaries_cfg is None:
                        veto.append(f"h:missing_head_canaries:{nu}")
                    elif nu in head_active_cliffs:
                        veto.append(f"h:cliff_unretired_in_head:{nu}")

    # Fail-closed base->head diff & cross-consistency check for head canaries.
    if canaries_cfg is not None and head_canaries_cfg is not None:
        cleared_cliffs: set[str] = set()
        for cl in canaries_cfg.get("recursion_cliffs", ()):
            if (
                not isinstance(cl, dict)
                or not isinstance(cl.get("unit"), str)
                or cl.get("status", "active") != "active"
            ):
                continue
            nu = _normalize_unit_id(cl["unit"])
            t_depth = cl.get("target_max_rec_depth", 512)
            rec_a = _lookup_unit_metric(after, nu, "max_rec_depth_opt")
            if rec_a is _AMBIGUOUS:
                veto.append(f"h:ambiguous_cliff_metric:{nu}")
            elif (
                _is_finite_nonneg_num(rec_a)
                and _is_finite_nonneg_num(t_depth)
                and float(rec_a) <= float(t_depth)
            ):
                cleared_cliffs.add(nu)
            elif _unit_matches_tag_set(nu, removed_units) and not any(
                (au := unit_of_metric(k)) is not None
                and _unit_matches_tag_set(_normalize_unit_id(au), {nu})
                for k in after
            ):
                cleared_cliffs.add(nu)
        veto.extend(
            diff_failing_canaries(
                canaries_cfg,
                head_canaries_cfg,
                cleared_cliff_units=cleared_cliffs,
            )
        )
    if head_cfg is not None and head_canaries_cfg is not None:
        for iss in validate_canaries_cross_consistency(head_cfg, head_canaries_cfg):
            veto.append(f"h:head_cross_consistency:{iss}")

    # Band-1 ceilings & floors (sharing verified Track-2b cliff exemptions).
    base_band1 = evaluate_band1(pr, cfg, verified_cliffs=verified_cliffs)
    fail.extend(base_band1)

    # Enforce tightenings introduced by `head_cfg` against this PR's own
    # `after` telemetry so a passing PR cannot land caps/ratchets/required_keys
    # that immediately break every subsequent PR on the new base. Subtract
    # failures already reported by `cfg` so ordinary Band-1 breaches stay
    # `fail` rather than being mislabeled as head-tightening vetoes.
    if head_cfg is not None and not head_policy_vetoes:
        base_band1_set = set(base_band1)
        for hf in evaluate_band1(pr, head_cfg, verified_cliffs=verified_cliffs):
            if hf not in base_band1_set:
                veto.append(f"g:head_tightening_violated_by_after:{hf}")
        base_req_set = set(cfg.get("required_keys", ()))
        head_budgets = head_cfg.get("budgets", ())
        for rk in head_cfg.get("required_keys", ()):
            if not isinstance(rk, str) or rk in base_req_set:
                continue
            if rk not in after:
                veto.append(f"g:head_tightening_violated_by_after:required_key:{rk}")
                continue
            allowed_vals = _budget_rule_prop(head_budgets, rk, "allowed_values", None)
            if allowed_vals is not None:
                if not isinstance(after[rk], str) or after[rk] not in allowed_vals:
                    veto.append(
                        f"g:head_tightening_violated_by_after:required_key:{rk}"
                    )
            elif not _is_finite_nonneg_num(after[rk]):
                veto.append(f"g:head_tightening_violated_by_after:required_key:{rk}")
        head_econ_self = head_cfg.get("economics", {})
        head_trigger_pct = (
            float(head_econ_self["auto_ratchet_tighten_trigger_pct"])
            if isinstance(head_econ_self, dict)
            and _is_finite_nonneg_num(
                head_econ_self.get("auto_ratchet_tighten_trigger_pct")
            )
            else float(econ["auto_ratchet_tighten_trigger_pct"])
        )
        head_headroom_pct = (
            float(head_econ_self["auto_ratchet_headroom_pct"])
            if isinstance(head_econ_self, dict)
            and _is_finite_nonneg_num(
                head_econ_self.get("auto_ratchet_headroom_pct")
            )
            else float(econ["auto_ratchet_headroom_pct"])
        )
        head_trigger_factor = 1.0 - head_trigger_pct / 100.0
        head_headroom_factor = 1.0 + head_headroom_pct / 100.0
        ratchet_policy_tightened = (
            head_trigger_factor > trigger_factor
            or head_headroom_factor < headroom_factor
        )
        base_ratchet_by_metric = {r["metric"]: r for r in ratchets}
        for hr in head_cfg.get("ratchets", ()):
            if not isinstance(hr, dict) or not isinstance(hr.get("metric"), str):
                continue
            hm = hr["metric"]
            br = base_ratchet_by_metric.get(hm)
            is_new_ratchet = br is None
            became_mandatory = (
                br is not None
                and bool(br.get("optional_until_emitted", False))
                and not bool(hr.get("optional_until_emitted", False))
            )
            became_auto_tighten = (
                br is not None
                and not bool(br.get("auto_tighten", True))
                and bool(hr.get("auto_tighten", True))
            )
            target_lowered = (
                br is not None
                and _is_non_bool_int(hr.get("target_cap"))
                and _is_non_bool_int(br.get("target_cap"))
                and hr["target_cap"] < br["target_cap"]
            )
            if not (
                is_new_ratchet
                or became_mandatory
                or became_auto_tighten
                or target_lowered
                or ratchet_policy_tightened
            ):
                continue
            if hm in optional_ratchets or hm in allowed_removed_ratchets:
                continue
            if (
                bool(hr.get("optional_until_emitted", False))
                and hm not in before
                and hm not in after
            ):
                continue
            hcur = hr.get("current_cap")
            htgt = hr.get("target_cap")
            if not _is_non_bool_int(hcur) or not _is_non_bool_int(htgt):
                continue
            hmeas = after.get(hm)
            if hmeas is None or not _is_finite_nonneg_num(hmeas):
                veto.append(
                    f"g:head_tightening_violated_by_after:ratchet_missing:{hm}"
                )
                continue
            fhmeas = float(hmeas)
            if fhmeas > hcur:
                veto.append(
                    f"g:head_tightening_violated_by_after:ratchet_exceeded:{hm}"
                )
            elif hr.get("auto_tighten", True) and fhmeas <= hcur * head_trigger_factor:
                want_hcap = max(htgt, math.ceil(fhmeas * head_headroom_factor))
                if want_hcap < hcur:
                    veto.append(
                        f"g:head_tightening_violated_by_after:ratchet_untightened:{hm}"
                    )
        # Also self-check tightened `banned_proof_const_prefixes`, narrowed
        # `allowed_axioms`, tightened replay bounds, added control units, and
        # raised `min_cold_cache_eviction_pct` against this PR's own telemetry.
        if isinstance(head_econ_self, dict):
            base_min_runs = int(econ["replay_min_interleaved_runs"])
            head_min_runs = head_econ_self.get(
                "replay_min_interleaved_runs", base_min_runs
            )
            if _is_non_bool_int(head_min_runs) and head_min_runs > base_min_runs:
                r_runs_self = pr.get("replay_runs")
                if not _is_non_bool_int(r_runs_self) or r_runs_self < head_min_runs:
                    veto.append(
                        "g:head_tightening_violated_by_after:"
                        f"replay_runs:{r_runs_self!r}<{head_min_runs}"
                    )
            base_fail_ratio = float(econ["replay_fail_ratio_isolated"])
            head_fail_ratio = head_econ_self.get(
                "replay_fail_ratio_isolated", base_fail_ratio
            )
            if (
                _is_finite_nonneg_num(head_fail_ratio)
                and float(head_fail_ratio) < base_fail_ratio
            ):
                r_ratio_self = pr.get("replay_ratio")
                if (
                    not _is_finite_nonneg_num(r_ratio_self)
                    or float(r_ratio_self) > float(head_fail_ratio)
                ):
                    veto.append(
                        "g:head_tightening_violated_by_after:"
                        f"replay_ratio:{r_ratio_self!r}>{head_fail_ratio}"
                    )
            base_banned_set = {
                p
                for p in econ.get("banned_proof_const_prefixes", ())
                if isinstance(p, str) and p
            }
            head_banned_raw = head_econ_self.get("banned_proof_const_prefixes", ())
            if isinstance(head_banned_raw, list):
                added_banned = [
                    p
                    for p in head_banned_raw
                    if isinstance(p, str) and p and p not in base_banned_set
                ]
                if added_banned and reached_list:
                    new_banned_hits = find_banned_proof_consts(
                        reached_list, added_banned
                    )
                    if new_banned_hits:
                        veto.append(
                            "g:head_tightening_violated_by_after:"
                            f"banned_proof_const:{','.join(new_banned_hits)}"
                        )
            head_cfg_ax = head_econ_self.get("allowed_axioms")
            head_allowed_ax = (
                set(head_cfg_ax)
                if isinstance(head_cfg_ax, list)
                and all(isinstance(a, str) for a in head_cfg_ax)
                else set(DEFAULT_ALLOWED_AXIOMS)
            )
            if head_allowed_ax < allowed_axioms:
                new_bad_ax = sorted(used_axioms - head_allowed_ax)
                if new_bad_ax:
                    veto.append(
                        "g:head_tightening_violated_by_after:"
                        f"allowed_axioms:{','.join(new_bad_ax)}"
                    )
        base_ctrl_set = {
            _normalize_unit_id(u)
            for u in cfg.get("regression_control_units", ())
            if isinstance(u, str) and u
        }
        head_ctrl_set = {
            _normalize_unit_id(u)
            for u in head_cfg.get("regression_control_units", ())
            if isinstance(u, str) and u
        }
        for hcu in sorted(head_ctrl_set - base_ctrl_set):
            hb_nd = _lookup_unit_metric(before, hcu, "ndjson_bytes")
            ha_nd = _lookup_unit_metric(after, hcu, "ndjson_bytes")
            if hb_nd is _AMBIGUOUS or ha_nd is _AMBIGUOUS:
                veto.append(
                    f"g:head_tightening_violated_by_after:control_ambiguous:{hcu}"
                )
            elif hb_nd is not None and (
                not _is_finite_nonneg_num(hb_nd) or float(hb_nd) <= 0.0
            ):
                veto.append(
                    f"g:head_tightening_violated_by_after:control_invalid_baseline:{hcu}"
                )
            elif hb_nd is not None and ha_nd is None:
                veto.append(
                    f"g:head_tightening_violated_by_after:control_missing:{hcu}"
                )
            elif ha_nd is not None and hb_nd is None:
                veto.append(
                    f"g:head_tightening_violated_by_after:control_missing_baseline:{hcu}"
                )
            elif ha_nd is not None and not _is_finite_nonneg_num(ha_nd):
                veto.append(
                    f"g:head_tightening_violated_by_after:control_invalid:{hcu}"
                )
            elif (
                hb_nd is not None
                and ha_nd is not None
                and hcu not in verified_cliffs
                and float(ha_nd) > float(hb_nd) * 1.02
            ):
                veto.append(
                    f"g:head_tightening_violated_by_after:control_growth:{hcu}"
                )
        if (
            "memory_rss.batch_4way_cgroup.maxrss_kib" in after
            and pr.get("cold_cache_basis") != "fresh_boot"
        ):
            base_min_evict = float(
                _budget_rule_prop(
                    budgets,
                    "memory_rss.batch_4way_cgroup.maxrss_kib",
                    "min_cold_cache_eviction_pct",
                    95.0,
                )
            )
            head_min_evict = float(
                _budget_rule_prop(
                    head_budgets,
                    "memory_rss.batch_4way_cgroup.maxrss_kib",
                    "min_cold_cache_eviction_pct",
                    95.0,
                )
            )
            ev_pct = pr.get("cold_cache_eviction_pct")
            if head_min_evict > base_min_evict and (
                not _is_finite_nonneg_num(ev_pct)
                or float(ev_pct) < head_min_evict
            ):
                veto.append(
                    "g:head_tightening_violated_by_after:"
                    f"cold_cache_eviction_pct:{ev_pct!r}<{head_min_evict}"
                )

    # Step 2: Economic justification threshold (unconditional when gross > 0).
    # In post-merge CI ledger mode (`ledger_cumulative_bytes` passed via
    # `--cumulative-ledger`), the external ledger owns accumulation across
    # merges (updated via `--write-ledger` on merge) so PR heads need not edit
    # CODEOWNERS-gated `perf_budgets_v2.json`. In standalone mode (no external
    # ledger), any PR with unqualified gross growth > 0 must conservatively
    # advance `head_cum >= next_cum` so repeated `<256 KiB` growth cannot evade
    # `cumulative_unjustified_growth_cap_bytes`. Pure-shrink PRs (zero gross
    # growth and verified aggregate raw-bundle reduction without public/prefix
    # growth) credit `verified_net_shrink` back against the counter, providing
    # a sanctioned telemetry-backed decay/reset path in both modes.
    track: str | None = None
    unjust_threshold = int(econ["gross_justification_threshold_bytes"])
    json_cum_base = int(econ["cumulative_unjustified_growth_bytes"])
    if ledger_cumulative_bytes is not None:
        if not _is_non_bool_int(ledger_cumulative_bytes) or ledger_cumulative_bytes < 0:
            veto.append(
                f"a:invalid_ledger_cumulative_bytes:{ledger_cumulative_bytes!r}"
            )
            cum_base = json_cum_base
        else:
            cum_base = max(json_cum_base, ledger_cumulative_bytes)
    else:
        cum_base = json_cum_base
    cum_cap = int(econ["cumulative_unjustified_growth_cap_bytes"])
    if total_gross_bytes > unjust_threshold or (
        total_gross_bytes > 0 and cum_base + total_gross_bytes > cum_cap
    ):
        track = "1" if qual_t1 else (qual_t2 or ("waiver" if has_waiver else None))
        if track is None:
            fail.append(
                f"step2:unqualified gross={total_gross_bytes} dC={gross_cost:.3f} roi={roi:.3f}"
            )
    verified_net_shrink = 0
    if total_gross_bytes == 0 and not gross_errs:
        raw_b = before.get("artifact_size.bundled_toolchain_raw.total_bytes")
        raw_a = after.get("artifact_size.bundled_toolchain_raw.total_bytes")
        pub_b = before.get("artifact_size.bundled_olean_public.total_bytes")
        pub_a = after.get("artifact_size.bundled_olean_public.total_bytes")
        pref_b = before.get("artifact_size.prefix_ndjson_zst_bytes")
        pref_a = after.get("artifact_size.prefix_ndjson_zst_bytes")
        srv_b = before.get("artifact_size.bundled_olean.server_bytes")
        srv_a = after.get("artifact_size.bundled_olean.server_bytes")
        pub_non_grow = (
            not (_is_finite_nonneg_num(pub_b) and _is_finite_nonneg_num(pub_a))
            or float(pub_a) <= float(pub_b)
        )
        pref_non_grow = (
            not (_is_finite_nonneg_num(pref_b) and _is_finite_nonneg_num(pref_a))
            or float(pref_a) <= float(pref_b)
        )
        srv_non_grow = (
            not (_is_finite_nonneg_num(srv_b) and _is_finite_nonneg_num(srv_a))
            or float(srv_a) <= float(srv_b)
        )
        if (
            _is_finite_nonneg_num(raw_b)
            and _is_finite_nonneg_num(raw_a)
            and pub_non_grow
            and pref_non_grow
            and srv_non_grow
        ):
            net_drop = float(raw_b) - float(raw_a)
            if net_drop > 0.0:
                verified_net_shrink = math.floor(net_drop)
    if total_gross_bytes > 0 and not qualifies:
        next_cum = cum_base + total_gross_bytes
    elif total_gross_bytes == 0 and verified_net_shrink > 0:
        next_cum = max(0, cum_base - verified_net_shrink)
    else:
        next_cum = cum_base
    if head_cfg is not None:
        head_econ = head_cfg.get("economics", {})
        head_cum = (
            head_econ.get("cumulative_unjustified_growth_bytes")
            if isinstance(head_econ, dict)
            else None
        )
        min_head_cum = max(0, json_cum_base - verified_net_shrink)
        if not _is_non_bool_int(head_cum) or head_cum < 0:
            veto.append(f"g:invalid_head_cumulative_counter:{head_cum!r}")
        elif head_cum < min_head_cum:
            veto.append(
                f"g:cumulative_counter_reset:min={min_head_cum}:head={head_cum}"
            )
        elif ledger_cumulative_bytes is None and head_cum < next_cum:
            veto.append(
                f"g:cumulative_counter_underreported:want>={next_cum}:got={head_cum}"
            )
        elif (
            ledger_cumulative_bytes is not None
            and head_cum > json_cum_base
            and head_cum < next_cum
        ):
            veto.append(
                f"g:cumulative_counter_underreported:want>={next_cum}:got={head_cum}"
            )

    verdict = "veto" if veto else ("fail" if fail else "pass")
    return {
        "schema": ECON_RECEIPT_SCHEMA,
        "verdict": verdict,
        "veto": veto,
        "fail": fail,
        "track": track,
        "roi": round(roi, 3),
        "dC": round(gross_cost, 3),
        "gross_bytes": total_gross_bytes,
        "next_cumulative_unjustified_growth_bytes": next_cum,
    }


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Validate anneal-perf-budgets/v2 and evaluate PR economic receipts."
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_val = sub.add_parser("validate-schema", help="Validate v2 budgets and canaries.")
    p_val.add_argument("--budgets", type=Path, default=DEFAULT_BUDGETS_V2_PATH)
    p_val.add_argument("--canaries", type=Path, default=DEFAULT_FAILING_CANARIES_PATH)
    p_val.add_argument("--v1-budgets", type=Path, default=None)
    p_val.add_argument("--skip-v1-check", action="store_true", default=False)
    p_val.add_argument("--json", action="store_true")

    p_eval = sub.add_parser(
        "evaluate-pr",
        help=(
            "Evaluate one PR JSON payload against trusted base-ref budgets "
            "and failing-canaries registries (CI must pass base-ref files)."
        ),
    )
    p_eval.add_argument("pr_json", type=Path)
    p_eval.add_argument(
        "--base-budgets",
        type=Path,
        required=True,
        help="Path to trusted base-ref perf_budgets_v2.json (no PR-head default).",
    )
    p_eval.add_argument(
        "--head-budgets",
        type=Path,
        required=True,
        help="Path to PR-head perf_budgets_v2.json to diff real budget/ratchet edits.",
    )
    p_eval.add_argument(
        "--base-canaries",
        type=Path,
        required=True,
        help="Path to trusted base-ref failing_canaries.json (no PR-head default).",
    )
    p_eval.add_argument(
        "--head-canaries",
        type=Path,
        required=True,
        help="Path to PR-head failing_canaries.json (required for retirement checks).",
    )
    p_eval.add_argument(
        "--head-root",
        type=Path,
        required=True,
        help="PR-head checkout root for validating --head-canaries test_path existence.",
    )
    p_eval.add_argument(
        "--cumulative-ledger",
        type=Path,
        default=None,
        help="Optional external anneal-cum-growth-ledger/v1 JSON file for cumulative growth.",
    )
    p_eval.add_argument(
        "--write-ledger",
        type=Path,
        default=None,
        help="Optional output path to atomically persist updated cumulative ledger on pass.",
    )
    p_eval.add_argument("--json", action="store_true")
    return parser


def main(argv: list[str] | None = None) -> int:
    ns = build_parser().parse_args(argv)
    try:
        if ns.cmd == "validate-schema":
            v2_cfg = load_budgets_v2(ns.budgets)
            canaries_cfg = load_failing_canaries(ns.canaries)
            cross_issues = validate_canaries_cross_consistency(v2_cfg, canaries_cfg)
            v1_issues: list[str] = []
            if not ns.skip_v1_check:
                if ns.v1_budgets is not None:
                    v1_cfg = _ensure_regular_json_file(ns.v1_budgets, "v1 budgets file")
                    v1_issues = check_v1_preservation(v1_cfg, v2_cfg)
                elif DEFAULT_BUDGETS_V1_PATH.exists() or DEFAULT_BUDGETS_V1_PATH.is_symlink():
                    v1_cfg = _ensure_regular_json_file(
                        DEFAULT_BUDGETS_V1_PATH, "v1 budgets file"
                    )
                    v1_issues = check_v1_preservation(v1_cfg, v2_cfg)
            payload = {
                "ok": not v1_issues and not cross_issues,
                "schema": v2_cfg["schema"],
                "budgets_count": len(v2_cfg["budgets"]),
                "ratchets_count": len(v2_cfg["ratchets"]),
                "canaries_count": len(canaries_cfg["canaries"]),
                "recursion_cliffs_count": len(canaries_cfg["recursion_cliffs"]),
                "v1_preservation_issues": v1_issues,
                "cross_registry_issues": cross_issues,
            }
            if ns.json:
                print(json.dumps(payload, indent=2))
            else:
                status = "OK" if payload["ok"] else "FAILED"
                print(
                    f"perf_budgets_v2 ({status}): {payload['budgets_count']} budgets, "
                    f"{payload['ratchets_count']} ratchets, "
                    f"{payload['canaries_count']} canaries, "
                    f"{payload['recursion_cliffs_count']} cliffs"
                )
                for iss in v1_issues:
                    print(f"  v1 preservation issue: {iss}", file=sys.stderr)
                for iss in cross_issues:
                    print(f"  cross-registry issue: {iss}", file=sys.stderr)
            return 0 if payload["ok"] else 1

        if ns.cmd == "evaluate-pr":
            v2_cfg = load_budgets_v2(ns.base_budgets)
            head_v2_cfg = load_budgets_v2(ns.head_budgets)
            # Validate `--base-canaries` structurally without checking its
            # historical `test_path` against the PR head tree (Track-2a PRs
            # may move or rename a reproducer while retiring the canary).
            # Validate `--head-canaries` against `--head-root` when provided
            # (never against the base-ref script's own `_REPO_ROOT`).
            if ns.head_root is not None and not ns.head_root.is_dir():
                raise ValidationError(f"head_root_not_directory:{ns.head_root}")
            if (
                ns.write_ledger is not None
                and ns.cumulative_ledger is None
                and (ns.write_ledger.exists() or ns.write_ledger.is_symlink())
            ):
                raise ValidationError(
                    "write_ledger_refuses_overwrite_without_cumulative_ledger:"
                    f"{ns.write_ledger}"
                )
            canaries_cfg = load_failing_canaries(ns.base_canaries, repo_root=None)
            head_canaries_cfg = load_failing_canaries(
                ns.head_canaries, repo_root=ns.head_root
            )
            pr_data = _ensure_regular_json_file(ns.pr_json, "PR telemetry JSON")
            ledger_cum = (
                load_cumulative_ledger(ns.cumulative_ledger)
                if ns.cumulative_ledger is not None
                else None
            )
            res = evaluate_pr(
                pr_data,
                v2_cfg,
                canaries_cfg=canaries_cfg,
                head_cfg=head_v2_cfg,
                head_canaries_cfg=head_canaries_cfg,
                ledger_cumulative_bytes=ledger_cum,
            )
            if ns.write_ledger is not None and res["verdict"] == "pass":
                write_cumulative_ledger(
                    ns.write_ledger,
                    int(res["next_cumulative_unjustified_growth_bytes"]),
                )
            if ns.json:
                print(json.dumps(res, indent=2))
            else:
                print(
                    f"verdict={res['verdict']} track={res['track']} "
                    f"dC={res['dC']} roi={res['roi']} gross_bytes={res['gross_bytes']}"
                )
                for item in res["veto"] + res["fail"]:
                    print(f"  - {item}", file=sys.stderr)
            return 0 if res["verdict"] == "pass" else 1
    except ValidationError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    return 1


if __name__ == "__main__":
    sys.exit(main())
