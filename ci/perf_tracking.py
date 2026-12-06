#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Collect, validate, check, and analyze Anneal performance telemetry."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import fnmatch
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import time
import tomllib
from typing import Any, Mapping

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import anneal_ci_lib  # noqa: E402
import legacy_v1_descriptors  # noqa: E402
import perf_changepoints  # noqa: E402
import prebuild_bundled_oleans  # noqa: E402
import verify_zerocopy  # noqa: E402

RECORD_SCHEMA = "anneal-perf-record/v1"
RECORD_SCHEMA_V2 = "anneal-perf-record/v2"
SUPPORTED_RECORD_SCHEMAS = (RECORD_SCHEMA, RECORD_SCHEMA_V2)
BUDGETS_SCHEMA = "anneal-perf-budgets/v1"
BUDGETS_SCHEMA_V2 = "anneal-perf-budgets/v2"
SUPPORTED_BUDGETS_SCHEMAS = (BUDGETS_SCHEMA, BUDGETS_SCHEMA_V2)
SUITES_SCHEMA = "anneal-bench-suites/v1"

ALLOWED_TOP_LEVEL_KEYS = frozenset(
    {"schema", "commit", "environment", "sampling", "metrics"}
)
REQUIRED_V2_TOP_LEVEL_KEYS = frozenset(
    {
        "schema",
        "zone",
        "commit",
        "environment",
        "sampling",
        "suites_run",
        "metrics",
    }
)
ALLOWED_V2_TOP_LEVEL_KEYS = REQUIRED_V2_TOP_LEVEL_KEYS | frozenset(
    {"metric_descriptors", "receipt_refs"}
)
REQUIRED_COMMIT_KEYS = frozenset(
    {"sha", "short_sha", "timestamp", "unix_ts", "subject", "branch"}
)
REQUIRED_ENV_KEYS = frozenset(
    {
        "profile",
        "os",
        "arch",
        "cpu_model",
        "vcpu_count",
        "ram_total_kib",
        "lean_version",
        "rustc_version",
    }
)
REQUIRED_V2_ENV_KEYS = REQUIRED_ENV_KEYS | frozenset(
    {"runner_class", "target_pins"}
)
ALLOWED_V2_ENV_KEYS = REQUIRED_V2_ENV_KEYS | frozenset(
    {"cache_state", "meter_digest"}
)
REQUIRED_SAMPLING_KEYS = frozenset({"verify_repeats", "aggregation"})
ALLOWED_SAMPLING_KEYS = REQUIRED_SAMPLING_KEYS | frozenset({"rss_method"})

VALID_SIGNAL_CLASSES = frozenset(
    {
        "deterministic_exact",
        "deterministic_counter",
        "low_variance_artifact_bytes",
        "low_variance_memory",
        "noisy_wall_clock",
    }
)
VALID_DIRECTIONS = frozenset(
    {"lower_is_better", "higher_is_better", "informational"}
)
VALID_DISPLAY_TIERS = frozenset({"primary", "secondary"})

SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
METRIC_ID_RE = re.compile(r"^[a-z0-9_]+(\.[a-z0-9_-]+){2,}$")
LEGACY_TWO_PART_METRIC_IDS = frozenset(
    {
        "artifact_size.prefix_ndjson_zst_bytes",
        "theory_preflight.syntax_kind_errors",
    }
)


def is_valid_metric_id(metric_id: Any) -> bool:
    """Validate canonical dot-separated ASCII metric IDs and legacy keys."""
    if not isinstance(metric_id, str):
        return False
    return bool(METRIC_ID_RE.match(metric_id)) or metric_id in LEGACY_TWO_PART_METRIC_IDS
TARGET_CRATE_NAME_RE = re.compile(r"^[a-z0-9_]+$")
TIME_RSS_RE = re.compile(r"__ANNEAL_TIME_MAXRSS_KIB__=(\d+)")
DEFAULT_ZEROCOPY_FETCH_CMD = (
    "python3 -I -B ci/scripts/fetch_zerocopy_dogfood.py "
    "ci/pins/zerocopy-dogfood.json <dst> "
    "(then pass --target-crate zerocopy=<dst>/zerocopy)"
)

COLLECTABLE_CATEGORIES = (
    "verify",
    "theory_elab",
    "memory_rss",
    "artifact_size",
    "zerocopy_proofs",
)
RENDER_ONLY_CATEGORIES = (
    # Schema- and dashboard-supported via `perf_tracking.validate_record`,
    # `analyze`, and `render_perf_dashboard.py` when callers invoke
    # `ci/check_mir_differential.py --perf-record-out` with Git or explicit
    # commit metadata; neither collected by `collect_record` / `anneal-perf.yml`
    # nor uploaded from `.git`-less `ci-core` `anneal-ws-test` runs unless
    # scheduled explicitly via `--suite` / `--cadence`.
    "differential_oracle",
)
CATEGORIES = (*COLLECTABLE_CATEGORIES, *RENDER_ONLY_CATEGORIES)
ALLOWED_CATEGORIES = frozenset(CATEGORIES)
ALLOWED_COLLECTABLE_CATEGORIES = frozenset(COLLECTABLE_CATEGORIES)
DEFAULT_TIME_BIN = Path("/usr/bin/time")

DEFAULT_ROLLING_POLICY: dict[str, Any] = {
    "window": 25,
    "min_history": 5,
    "confirmed_z": 3.5,
    "spike_z": 4.0,
    "min_rel_delta": 0.08,
    "spike_min_rel_delta": 0.10,
    "severe_z": 6.0,
    "severe_rel_delta": 0.20,
    "mad_floor_rel": 0.015,
    "deterministic_rel_delta": 0.05,
    "deterministic_min_bytes": 4096,
    "low_variance_artifact_bytes_tolerance": 1024,
    "fdr_q": 0.05,
    "episode_gap_commits": 10,
    "cp_mad_dedup_obs": 3,
    "w_ediv": 250,
}

DEFAULT_BUDGETS_PATH = _CI_DIR / "perf_budgets.json"
DEFAULT_SUITES_PATH = _CI_DIR / "bench" / "suites.toml"

LEAN_BASE_COMPILE_FLAGS = [
    "-j1",
    "-M2048",
    "-t0",
    "-DElab.async=false",
    "-Ddebug.skipKernelTC=false",
]

THEORY_COMPILE_FLAGS = [
    *LEAN_BASE_COMPILE_FLAGS,
    "-DwarningAsError=true",
]

# NDJSON comparator sub-timings emitted by `cargo-anneal` in
# `receipt["audit"]["timingMs"]` (matching `NDJSON_TIMING_FIELDS` in
# `trusted/cargo-anneal/src/core/inspect/schema.rs`), mapped to canonical
# snake_case metric slugs.
AUDIT_TIMING_MS_KEYS = legacy_v1_descriptors.AUDIT_TIMING_MS_KEYS
_AUDIT_TIMING_SLUGS = frozenset(slug for _, slug in AUDIT_TIMING_MS_KEYS)

_SUITES_CACHE: dict[Path, tuple[int, int, dict[str, Any]]] = {}
# Keyed by `id(cfg)`; each entry also holds a strong reference to `cfg` so a
# reused address from a garbage-collected manifest never yields a stale hit.
_DESCRIPTOR_CACHE: dict[tuple[int, str], tuple[Any, dict[str, Any]]] = {}


class ValidationError(ValueError):
    """Raised when telemetry or budget inputs violate schema invariants."""


class DuplicateMetricOwnershipError(ValidationError):
    """Raised when >=2 active suites claim the same metric ID."""


class TargetCrateMissingError(RuntimeError):
    """Raised when an explicit pinned target crate checkout is missing."""


def parse_target_crate_specs(raw_specs: list[str] | None) -> dict[str, str]:
    """Parse repeatable `--target-crate <name>=<dir>` CLI arguments."""
    out: dict[str, str] = {}
    for raw in raw_specs or ():
        if "=" not in raw:
            raise ValidationError(
                f"invalid --target-crate {raw!r}; expected <name>=<dir>"
            )
        name, dir_str = raw.split("=", 1)
        if not TARGET_CRATE_NAME_RE.match(name) or not dir_str.strip():
            raise ValidationError(
                f"invalid --target-crate {raw!r}; expected <name>=<dir>"
            )
        if name in out:
            raise ValidationError(f"duplicate --target-crate {name!r}")
        out[name] = dir_str
    return out


def resolve_target_crate(
    name: str,
    target_crates: Mapping[str, str | Path] | None = None,
    *,
    env: Mapping[str, str] | None = None,
) -> Path:
    """Resolve an external target crate directory fail-closed without fallbacks.

    Explicit `--target-crate` entries take precedence; environment fallbacks
    (`ANNEAL_TARGET_CRATE_<NAME>` / `ANNEAL_ZEROCOPY_ROOT` for `zerocopy`) apply
    only when no `--target-crate` mappings were supplied. Ambient sibling
    directories (`../zerocopy`) and legacy system directories are never used.
    """
    env_map = os.environ if env is None else env
    explicit = dict(target_crates or {})
    raw: str | Path | None = explicit.get(name)
    if raw is None and not explicit:
        raw = env_map.get(f"ANNEAL_TARGET_CRATE_{name.upper()}")
        if raw is None and name == "zerocopy":
            raw = env_map.get("ANNEAL_ZEROCOPY_ROOT")
    if raw is None or (isinstance(raw, str) and not raw.strip()):
        raise TargetCrateMissingError(
            f"target crate {name!r} not supplied (--target-crate {name}=<dir>); "
            f"fetch with: {DEFAULT_ZEROCOPY_FETCH_CMD}"
        )
    crate_dir = Path(raw)
    for probe in (
        crate_dir,
        crate_dir / "proofs",
        crate_dir / "src",
        crate_dir / "src" / "lib.rs",
    ):
        if probe.is_symlink():
            raise TargetCrateMissingError(
                f"symlink disallowed in proofs/src for target crate {name!r}: "
                f"{probe}"
            )
    proofs_dir = crate_dir / "proofs"
    lib_rs = crate_dir / "src" / "lib.rs"
    if not proofs_dir.is_dir():
        raise TargetCrateMissingError(
            f"target crate {name!r} missing {proofs_dir}; "
            f"fetch with: {DEFAULT_ZEROCOPY_FETCH_CMD}"
        )
    if not lib_rs.is_file():
        raise TargetCrateMissingError(
            f"target crate {name!r} missing {lib_rs}; "
            f"fetch with: {DEFAULT_ZEROCOPY_FETCH_CMD}"
        )
    return crate_dir.resolve(strict=True)


@dataclass(frozen=True)
class SubprocessMeasurement:
    """Result and isolated resource accounting for one subprocess run."""

    returncode: int
    stdout: str
    stderr: str
    elapsed_ms: float
    maxrss_kib: int
    rss_method: str


def ensure_not_symlink(path: Path, label: str = "path") -> None:
    """Reject symlink inputs/outputs fail-closed."""
    anneal_ci_lib.ensure_not_symlink(path, label, exc_type=ValidationError)


def _is_non_bool_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _is_finite_nonneg_number(value: Any) -> bool:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return False
    return math.isfinite(value) and value >= 0


def load_suites_manifest(
    path: Path | None = None,
    *,
    allow_non_z2: bool = False,
) -> dict[str, Any]:
    """Load and validate `ci/bench/suites.toml` with stat cache."""
    target = DEFAULT_SUITES_PATH if path is None else path
    ensure_not_symlink(target, "suites manifest")
    if not target.is_file():
        raise ValidationError(f"missing suites manifest: {target}")
    resolved = target.resolve(strict=True)
    st = resolved.stat()
    if not allow_non_z2:
        cached = _SUITES_CACHE.get(resolved)
        if cached is not None and cached[0] == st.st_mtime_ns and cached[1] == st.st_size:
            return cached[2]

    try:
        data = tomllib.loads(resolved.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise ValidationError(f"invalid suites manifest {target}: {exc}") from exc

    if not isinstance(data, dict) or data.get("schema") != SUITES_SCHEMA:
        raise ValidationError(f"unsupported suites schema in {target}")
    subsystems = data.get("subsystems")
    suites = data.get("suites")
    if not isinstance(subsystems, dict) or not subsystems:
        raise ValidationError(f"missing subsystems in {target}")
    if not isinstance(suites, dict) or not suites:
        raise ValidationError(f"missing suites in {target}")

    seen_aliases: dict[str, str] = {}
    root_prefixes: set[str] = set()
    for suite_id, sdef in suites.items():
        validate_suite_id(suite_id)
        if not isinstance(sdef, dict):
            raise ValidationError(f"suites.{suite_id} must be a table")
        zone = sdef.get("zone")
        if zone != "z2-public" and not allow_non_z2:
            raise ValidationError(
                f"suites.{suite_id}.zone must be 'z2-public', got {zone!r}"
            )
        sub_id = sdef.get("subsystem")
        if not isinstance(sub_id, str) or sub_id not in subsystems:
            raise ValidationError(
                f"suites.{suite_id}.subsystem {sub_id!r} not in [subsystems]"
            )
        if "timeout_secs" in sdef:
            t_val = sdef["timeout_secs"]
            if (
                not _is_finite_nonneg_number(t_val)
                or float(t_val) <= 0.0
            ):
                raise ValidationError(
                    f"suites.{suite_id}.timeout_secs must be positive number, got {t_val!r}"
                )
        for pfx in sdef.get("metric_prefixes", ()):
            if not isinstance(pfx, str) or "{" in pfx or "}" in pfx:
                raise ValidationError(
                    f"invalid metric_prefixes entry in suites.{suite_id}: {pfx!r}"
                )
            root = pfx.split(".", 1)[0].strip()
            if root:
                root_prefixes.add(root)
        for idx, tpl in enumerate(sdef.get("metric_templates", ())):
            if not isinstance(tpl, dict) or not isinstance(tpl.get("pattern"), str):
                raise ValidationError(
                    f"suites.{suite_id}.metric_templates[{idx}] needs pattern"
                )
            pat = tpl["pattern"]
            if "{" in pat or "}" in pat:
                raise ValidationError(
                    f"brace globs forbidden in suites.{suite_id}: {pat!r}"
                )
            if "." in pat and not pat.startswith("*"):
                root_prefixes.add(pat.split(".", 1)[0])
            direction = tpl.get("direction", "lower_is_better")
            if direction not in VALID_DIRECTIONS:
                raise ValidationError(
                    f"invalid direction {direction!r} in suites.{suite_id}"
                )
            sig = tpl.get("signal_class")
            if sig is not None and sig not in VALID_SIGNAL_CLASSES:
                raise ValidationError(
                    f"invalid signal_class {sig!r} in suites.{suite_id}"
                )
            tier = tpl.get("display_tier", "secondary")
            if tier not in VALID_DISPLAY_TIERS:
                raise ValidationError(
                    f"invalid display_tier {tier!r} in suites.{suite_id}"
                )
        for alias in sdef.get("aliases", ()):
            old_id = alias.get("old_id") if isinstance(alias, dict) else None
            new_id = alias.get("new_id") if isinstance(alias, dict) else None
            if not isinstance(old_id, str) or not isinstance(new_id, str):
                raise ValidationError(f"invalid alias in suites.{suite_id}: {alias!r}")
            owner = seen_aliases.get(old_id)
            if owner is not None and owner != suite_id:
                raise DuplicateMetricOwnershipError(
                    f"alias {old_id!r} claimed by both {owner!r} and {suite_id!r}"
                )
            seen_aliases[old_id] = suite_id

    # Strict 1:1 ownership: no two suites may claim the same or nested metric
    # prefix, or the same metric template pattern. Without this check the
    # conflict only surfaces later as a runtime `DuplicateMetricOwnershipError`.
    prefix_owner: dict[str, str] = {}
    pattern_owner: dict[str, str] = {}
    for suite_id, sdef in suites.items():
        if sdef.get("retired"):
            continue
        for pfx in sdef.get("metric_prefixes", ()):
            for other_pfx, other_sid in prefix_owner.items():
                if other_sid != suite_id and (
                    pfx.startswith(other_pfx) or other_pfx.startswith(pfx)
                ):
                    raise DuplicateMetricOwnershipError(
                        f"metric prefix {pfx!r} of suite {suite_id!r} overlaps "
                        f"{other_pfx!r} of suite {other_sid!r}"
                    )
            prefix_owner[pfx] = suite_id
        for tpl in sdef.get("metric_templates", ()):
            if tpl.get("retired"):
                continue
            pat = tpl["pattern"]
            other_sid = pattern_owner.get(pat)
            if other_sid is not None and other_sid != suite_id:
                raise DuplicateMetricOwnershipError(
                    f"metric template {pat!r} claimed by both {other_sid!r} "
                    f"and {suite_id!r}"
                )
            pattern_owner[pat] = suite_id

    out = {
        "schema": SUITES_SCHEMA,
        "subsystems": subsystems,
        "suites": suites,
        "root_prefixes": frozenset(root_prefixes),
    }
    if not allow_non_z2:
        _SUITES_CACHE[resolved] = (st.st_mtime_ns, st.st_size, out)
    return out


def resolve_suites_cfg(
    explicit_path: Path | None = None,
    *,
    anneal_root: Path | None = None,
) -> dict[str, Any] | None:
    """Load explicit suites manifest fail-closed, or default manifest if present."""
    if explicit_path is not None:
        return load_suites_manifest(explicit_path)
    if anneal_root is not None:
        root_path = anneal_root / "ci" / "bench" / "suites.toml"
        if root_path.exists() or root_path.is_symlink():
            return load_suites_manifest(root_path)
    if DEFAULT_SUITES_PATH.exists() or DEFAULT_SUITES_PATH.is_symlink():
        return load_suites_manifest(DEFAULT_SUITES_PATH)
    return None


def allowed_metric_prefixes(suites_cfg: dict[str, Any] | None = None) -> frozenset[str]:
    """Return allowed metric root categories from v1 and active `suites.toml`."""
    cfg = resolve_suites_cfg() if suites_cfg is None else suites_cfg
    if cfg and "root_prefixes" in cfg:
        return ALLOWED_CATEGORIES | frozenset(cfg["root_prefixes"])
    return ALLOWED_CATEGORIES


def _resolve_suite_match(
    metric_id: str,
    suites_cfg: dict[str, Any],
) -> tuple[str, dict[str, Any], dict[str, Any]] | None:
    active_matches: list[tuple[str, dict[str, Any], dict[str, Any]]] = []
    retired_matches: list[tuple[str, dict[str, Any], dict[str, Any]]] = []
    for suite_id, sdef in suites_cfg.get("suites", {}).items():
        suite_retired = bool(sdef.get("retired"))
        for tpl in sdef.get("metric_templates", ()):
            if not fnmatch.fnmatchcase(metric_id, tpl["pattern"]):
                continue
            if suite_retired or tpl.get("retired"):
                retired_matches.append((suite_id, sdef, tpl))
            else:
                active_matches.append((suite_id, sdef, tpl))
                break
    if active_matches:
        if len(active_matches) > 1:
            owners = ", ".join(s for s, _, _ in active_matches)
            raise DuplicateMetricOwnershipError(
                f"metric {metric_id!r} matched multiple active suites: {owners}"
            )
        return active_matches[0]
    if retired_matches:
        return retired_matches[0]
    return None


def _default_group_for_metric(metric_id: str) -> str:
    parts = metric_id.split(".")
    return ".".join(parts[:2]) if len(parts) >= 2 else metric_id


def _format_human_label(metric_id: str) -> str:
    return metric_id.replace(".", " ").replace("_", " ")


def _descriptor_from_suite_template(
    metric_id: str,
    suite_id: str,
    sdef: dict[str, Any],
    tpl: dict[str, Any],
) -> dict[str, Any]:
    legacy = legacy_v1_descriptors.describe_legacy_v1_metric(metric_id)
    unit = str(tpl["unit"])
    direction = str(tpl.get("direction", "lower_is_better"))
    deterministic = bool(tpl.get("deterministic", False))
    sig = tpl.get("signal_class")
    if sig is None:
        sig = "deterministic_exact" if deterministic else "noisy_wall_clock"
    tier = str(tpl.get("display_tier", "secondary"))
    group = str(tpl.get("group") or (legacy["group"] if legacy else _default_group_for_metric(metric_id)))
    if group.endswith("*"):
        group = _default_group_for_metric(metric_id)
    label = legacy["label"] if legacy else _format_human_label(metric_id)
    desc: dict[str, Any] = {
        "id": metric_id,
        "label": label,
        "category": legacy["category"] if legacy else metric_id.split(".", 1)[0],
        "suite": suite_id,
        "subsystem": str(sdef["subsystem"]),
        "group": group,
        "unit": unit,
        "direction": direction,
        "deterministic": deterministic,
        "signal_class": str(sig),
        "display_tier": tier,
        "zone": str(sdef.get("zone", "z2-public")),
    }
    if "workload_normalized_by" in tpl:
        desc["workload_normalized_by"] = str(tpl["workload_normalized_by"])
    if sdef.get("retired") or tpl.get("retired"):
        desc["retired"] = True
    return desc


_MANIFEST_SEMANTIC_DESCRIPTOR_KEYS = frozenset(
    {
        "unit",
        "direction",
        "signal_class",
        "deterministic",
        "zone",
        "category",
        "suite",
        "subsystem",
        "workload_normalized_by",
    }
)


def describe_metric(
    metric_id: str,
    *,
    suites_cfg: dict[str, Any] | None = None,
    record_descriptors: Mapping[str, Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Resolve canonical `MetricDescriptor`, active `suites.toml` over v1."""
    if not is_valid_metric_id(metric_id):
        raise ValidationError(f"invalid metric ID: {metric_id!r}")
    cfg = resolve_suites_cfg() if suites_cfg is None else suites_cfg
    cache_key = (id(cfg), metric_id)
    if not record_descriptors:
        cached_entry = _DESCRIPTOR_CACHE.get(cache_key)
        if cached_entry is not None and cached_entry[0] is cfg:
            return dict(cached_entry[1])
    category = metric_id.split(".", 1)[0]
    if category not in allowed_metric_prefixes(cfg):
        raise ValidationError(f"unknown category in metric ID: {metric_id!r}")

    base: dict[str, Any] | None = None
    if cfg is not None:
        hit = _resolve_suite_match(metric_id, cfg)
        if hit is not None:
            base = _descriptor_from_suite_template(metric_id, *hit)

    if base is None:
        base = legacy_v1_descriptors.describe_legacy_v1_metric(metric_id)

    if record_descriptors and metric_id in record_descriptors:
        raw_explicit = dict(record_descriptors[metric_id])
        if base is not None:
            merged = dict(base)
            # Manifest/legacy definitions stay authoritative for semantic
            # fields; record descriptors may only supply display metadata.
            for k, v in raw_explicit.items():
                if k not in _MANIFEST_SEMANTIC_DESCRIPTOR_KEYS:
                    merged[k] = v
        else:
            matched_suite: str | None = None
            matched_subsys: str | None = None
            if cfg is not None:
                for sid, sdef in cfg.get("suites", {}).items():
                    if any(
                        metric_id.startswith(str(pfx))
                        for pfx in sdef.get("metric_prefixes", ())
                    ):
                        matched_suite = sid
                        matched_subsys = str(sdef.get("subsystem") or "")
                        break
            merged = {
                "id": metric_id,
                "category": category,
                "label": _format_human_label(metric_id),
                "group": _default_group_for_metric(metric_id),
                "suite": matched_suite or category,
                "subsystem": matched_subsys or "verify_pipeline",
                "zone": "z2-public",
            }
            merged.update(raw_explicit)
        merged["id"] = metric_id
        merged.setdefault("category", category)
        merged.setdefault("label", _format_human_label(metric_id))
        merged.setdefault("group", _default_group_for_metric(metric_id))
        merged.setdefault("suite", category)
        merged.setdefault("subsystem", "verify_pipeline")
        sig_cls = str(merged.get("signal_class", "noisy_wall_clock"))
        merged.setdefault(
            "deterministic",
            sig_cls in ("deterministic_exact", "deterministic_counter"),
        )
        merged.setdefault("zone", "z2-public")
        return merged

    if base is None:
        raise ValidationError(f"unregistered metric ID: {metric_id!r}")
    if len(_DESCRIPTOR_CACHE) > 20000:
        _DESCRIPTOR_CACHE.clear()
    _DESCRIPTOR_CACHE[cache_key] = (cfg, base)
    return dict(base)


def _is_enum_metric(
    metric_id: str,
    *,
    record: Mapping[str, Any] | None = None,
    suites_cfg: dict[str, Any] | None = None,
) -> bool:
    descs = (record or {}).get("metric_descriptors")
    if isinstance(descs, Mapping) and metric_id in descs:
        entry = descs[metric_id]
        if isinstance(entry, Mapping) and entry.get("unit") == "enum":
            return True
    try:
        return describe_metric(metric_id, suites_cfg=suites_cfg).get("unit") == "enum"
    except DuplicateMetricOwnershipError:
        raise
    except ValidationError:
        return False


def _validate_commit_and_sampling(record: dict[str, Any]) -> None:
    commit = record["commit"]
    if not isinstance(commit, dict):
        raise ValidationError("commit must be an object")
    c_keys = set(commit.keys())
    if c_keys != REQUIRED_COMMIT_KEYS:
        raise ValidationError(
            f"commit keys mismatch: {sorted(c_keys)} vs {sorted(REQUIRED_COMMIT_KEYS)}"
        )
    if not isinstance(commit["sha"], str) or not SHA40_RE.match(commit["sha"]):
        raise ValidationError(f"invalid 40-hex commit.sha: {commit['sha']!r}")
    for str_k in ("short_sha", "timestamp", "subject", "branch"):
        if not isinstance(commit[str_k], str) or not commit[str_k]:
            if str_k == "subject" and isinstance(commit[str_k], str):
                continue
            raise ValidationError(f"commit.{str_k} must be a non-empty string")
    if not _is_non_bool_int(commit["unix_ts"]) or commit["unix_ts"] < 0:
        raise ValidationError(f"invalid commit.unix_ts: {commit['unix_ts']!r}")

    sampling = record["sampling"]
    if not isinstance(sampling, dict):
        raise ValidationError("sampling must be an object")
    s_keys = set(sampling.keys())
    if not REQUIRED_SAMPLING_KEYS.issubset(s_keys) or (s_keys - ALLOWED_SAMPLING_KEYS):
        raise ValidationError(f"invalid sampling keys: {sorted(s_keys)}")
    if not _is_non_bool_int(sampling["verify_repeats"]) or sampling["verify_repeats"] < 1:
        raise ValidationError(
            f"invalid sampling.verify_repeats: {sampling['verify_repeats']!r}"
        )
    if not isinstance(sampling["aggregation"], str) or not sampling["aggregation"]:
        raise ValidationError("sampling.aggregation must be a non-empty string")
    if "rss_method" in sampling and sampling["rss_method"] not in (
        "usr_bin_time",
        "fallback_wait4",
    ):
        raise ValidationError(f"invalid sampling.rss_method: {sampling['rss_method']!r}")


PROFILE_NAME_RE = re.compile(r"^[A-Za-z0-9._-]+$")
SUITE_ID_RE = re.compile(r"^[a-z][a-z0-9_]*$")


def validate_profile_name(profile: Any) -> str:
    """Validate an `environment.profile` slug safe for path joins."""
    if (
        not isinstance(profile, str)
        or not profile
        or profile in (".", "..")
        or not PROFILE_NAME_RE.fullmatch(profile)
    ):
        raise ValidationError(f"invalid environment.profile: {profile!r}")
    return profile


def validate_suite_id(suite_id: Any) -> str:
    """Validate a suite identifier safe for path joins."""
    if not isinstance(suite_id, str) or not SUITE_ID_RE.fullmatch(suite_id):
        raise ValidationError(f"invalid suite identifier: {suite_id!r}")
    return suite_id


def _validate_environment(env: Any, *, is_v2: bool) -> None:
    if not isinstance(env, dict):
        raise ValidationError("environment must be an object")
    e_keys = set(env.keys())
    if not is_v2:
        if e_keys != REQUIRED_ENV_KEYS:
            raise ValidationError(
                f"environment keys mismatch: {sorted(e_keys)} vs {sorted(REQUIRED_ENV_KEYS)}"
            )
    else:
        missing = REQUIRED_V2_ENV_KEYS - e_keys
        unknown = e_keys - ALLOWED_V2_ENV_KEYS
        if missing or unknown:
            raise ValidationError(
                f"v2 environment keys invalid (missing={sorted(missing)}, unknown={sorted(unknown)})"
            )
    for str_k in (
        "profile",
        "os",
        "arch",
        "cpu_model",
        "lean_version",
        "rustc_version",
    ):
        if not isinstance(env[str_k], str) or not env[str_k]:
            raise ValidationError(f"environment.{str_k} must be a non-empty string")
    validate_profile_name(env["profile"])
    if not _is_non_bool_int(env["vcpu_count"]) or env["vcpu_count"] < 1:
        raise ValidationError(f"invalid environment.vcpu_count: {env['vcpu_count']!r}")
    if not _is_non_bool_int(env["ram_total_kib"]) or env["ram_total_kib"] < 0:
        raise ValidationError(
            f"invalid environment.ram_total_kib: {env['ram_total_kib']!r}"
        )
    if is_v2:
        if not isinstance(env["runner_class"], str) or not env["runner_class"]:
            raise ValidationError("environment.runner_class must be non-empty string")
        pins = env["target_pins"]
        if not isinstance(pins, dict) or not all(
            isinstance(k, str) and k and isinstance(v, str) and v
            for k, v in pins.items()
        ):
            raise ValidationError(f"invalid environment.target_pins: {pins!r}")


def validate_record(
    record: Any,
    *,
    suites_cfg: dict[str, Any] | None = None,
    _validated_ids: set[str] | None = None,
) -> dict[str, Any]:
    """Validate one `anneal-perf-record/v1` or `v2` object fail-closed."""
    if not isinstance(record, dict):
        raise ValidationError("record must be a JSON object")

    schema = record.get("schema")
    if schema not in SUPPORTED_RECORD_SCHEMAS:
        raise ValidationError(
            f"unsupported schema {schema!r} (expected one of {SUPPORTED_RECORD_SCHEMAS!r})"
        )
    is_v2 = schema == RECORD_SCHEMA_V2
    keys = set(record.keys())
    if not is_v2:
        unknown = keys - ALLOWED_TOP_LEVEL_KEYS
        missing = ALLOWED_TOP_LEVEL_KEYS - keys
    else:
        unknown = keys - ALLOWED_V2_TOP_LEVEL_KEYS
        missing = REQUIRED_V2_TOP_LEVEL_KEYS - keys
    if unknown:
        raise ValidationError(f"unknown top-level keys: {sorted(unknown)}")
    if missing:
        raise ValidationError(f"missing top-level keys: {sorted(missing)}")

    if is_v2:
        if record.get("zone") != "z2-public":
            raise ValidationError(
                f"v2 record zone must be 'z2-public', got {record.get('zone')!r}"
            )
        suites_run = record.get("suites_run")
        if (
            not isinstance(suites_run, list)
            or not suites_run
            or not all(isinstance(s, str) and s for s in suites_run)
        ):
            raise ValidationError("v2 suites_run must be a non-empty list of strings")
        for s in suites_run:
            validate_suite_id(s)

    _validate_commit_and_sampling(record)
    _validate_environment(record["environment"], is_v2=is_v2)

    if is_v2 and "metric_descriptors" in record:
        descs = record["metric_descriptors"]
        if not isinstance(descs, dict):
            raise ValidationError("metric_descriptors must be an object")
        for mid, entry in descs.items():
            if not is_valid_metric_id(mid):
                raise ValidationError(f"invalid descriptor metric ID: {mid!r}")
            if not isinstance(entry, dict) or not entry.get("unit"):
                raise ValidationError(f"descriptor for {mid!r} needs unit")
            if entry.get("direction") not in VALID_DIRECTIONS:
                raise ValidationError(
                    f"invalid descriptor direction for {mid!r}: {entry.get('direction')!r}"
                )
            if entry.get("signal_class") not in VALID_SIGNAL_CLASSES:
                raise ValidationError(
                    f"invalid descriptor signal_class for {mid!r}: {entry.get('signal_class')!r}"
                )
            if entry.get("display_tier") not in VALID_DISPLAY_TIERS:
                raise ValidationError(
                    f"invalid descriptor display_tier for {mid!r}: {entry.get('display_tier')!r}"
                )
            if "suite" in entry and entry["suite"] is not None:
                validate_suite_id(entry["suite"])
            if "zone" in entry and entry["zone"] != "z2-public":
                raise ValidationError(
                    f"invalid descriptor zone for {mid!r}: {entry['zone']!r}"
                )
            cfg_for_desc = resolve_suites_cfg() if suites_cfg is None else suites_cfg
            hit = (
                _resolve_suite_match(mid, cfg_for_desc)
                if cfg_for_desc is not None
                else None
            )
            if hit is not None:
                base_desc = _descriptor_from_suite_template(mid, *hit)
                for skey in (
                    "unit",
                    "direction",
                    "signal_class",
                    "deterministic",
                    "zone",
                ):
                    if skey in entry and entry[skey] != base_desc.get(skey):
                        raise ValidationError(
                            f"record descriptor for {mid!r} "
                            f"conflicts with manifest {skey}: "
                            f"{entry[skey]!r} != {base_desc.get(skey)!r}"
                        )
    if is_v2 and "receipt_refs" in record and not isinstance(record["receipt_refs"], dict):
        raise ValidationError("receipt_refs must be an object")

    metrics = record["metrics"]
    if not isinstance(metrics, dict) or not metrics:
        raise ValidationError("metrics must be a non-empty object")
    cfg = resolve_suites_cfg() if suites_cfg is None else suites_cfg
    allowed_prefixes = allowed_metric_prefixes(cfg)
    for metric_id, val in metrics.items():
        if _validated_ids is None or metric_id not in _validated_ids:
            if not is_valid_metric_id(metric_id):
                raise ValidationError(f"invalid metric ID: {metric_id!r}")
            category = metric_id.split(".", 1)[0]
            if category not in allowed_prefixes:
                raise ValidationError(
                    f"unknown metric category {category!r} in {metric_id!r}"
                )
            if _validated_ids is not None:
                _validated_ids.add(metric_id)
        if _is_enum_metric(metric_id, record=record, suites_cfg=cfg):
            if is_v2 and isinstance(val, str) and val:
                continue
            raise ValidationError(
                f"enum metric {metric_id!r} requires non-empty v2 string, "
                f"got {val!r}"
            )
        if _is_finite_nonneg_number(val):
            continue
        raise ValidationError(
            f"metric {metric_id!r} must be finite non-negative number, got {val!r}"
        )
    return record


def upcast_v1_record(
    record: Mapping[str, Any],
    *,
    suites_cfg: dict[str, Any] | None = None,
    _validated_ids: set[str] | None = None,
    _v1_suite_cache: dict[str, str] | None = None,
    _copy_v2: bool = True,
) -> dict[str, Any]:
    """Losslessly upcast an `anneal-perf-record/v1` object to `v2` in memory."""
    validate_record(
        dict(record), suites_cfg=suites_cfg, _validated_ids=_validated_ids
    )
    if record["schema"] == RECORD_SCHEMA_V2:
        return json.loads(json.dumps(record)) if _copy_v2 else dict(record)

    cfg = resolve_suites_cfg() if suites_cfg is None else suites_cfg
    suites_seen: list[str] = []
    seen_set: set[str] = set()
    for metric_id in sorted(record["metrics"]):
        suite_id = _v1_suite_cache.get(metric_id) if _v1_suite_cache is not None else None
        if suite_id is None:
            desc = describe_metric(metric_id, suites_cfg=cfg)
            suite_id = str(desc.get("suite") or desc["category"])
            if _v1_suite_cache is not None:
                _v1_suite_cache[metric_id] = suite_id
        if suite_id not in seen_set:
            seen_set.add(suite_id)
            suites_seen.append(suite_id)

    env = dict(record["environment"])
    env["runner_class"] = "shared_cloud"
    env["target_pins"] = {}
    upcasted = {
        "schema": RECORD_SCHEMA_V2,
        "zone": "z2-public",
        "commit": dict(record["commit"]),
        "environment": env,
        "sampling": dict(record["sampling"]),
        "suites_run": suites_seen or ["verify_scalar"],
        "metrics": dict(record["metrics"]),
        "receipt_refs": {
            "provenance_tag": "migrated_v1",
            "upcast_from": RECORD_SCHEMA,
        },
    }
    return upcasted


def load_record(
    path: Path,
    *,
    suites_cfg: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Read and validate one JSON telemetry record."""
    ensure_not_symlink(path, "record file")
    try:
        raw = path.read_text(encoding="utf-8")
        data = json.loads(raw)
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValidationError(f"cannot parse record {path}: {exc}") from exc
    return validate_record(data, suites_cfg=suites_cfg)


def load_records_jsonl(
    path: Path,
    *,
    suites_cfg: dict[str, Any] | None = None,
) -> list[dict[str, Any]]:
    """Read and validate all non-empty lines of a JSONL telemetry log."""
    ensure_not_symlink(path, "records JSONL")
    if not path.exists():
        return []
    records: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for lineno, line in enumerate(
        path.read_text(encoding="utf-8").splitlines(), start=1
    ):
        stripped = line.strip()
        if not stripped:
            continue
        try:
            obj = json.loads(stripped)
            records.append(
                validate_record(obj, suites_cfg=suites_cfg, _validated_ids=seen_ids)
            )
        except (json.JSONDecodeError, ValidationError) as exc:
            raise ValidationError(f"{path}:{lineno}: {exc}") from exc
    return records


def load_budgets(
    path: Path,
    *,
    suites_cfg: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Read and validate `anneal-perf-budgets/v1` or `v2` JSON."""
    ensure_not_symlink(path, "budgets file")
    if not path.is_file():
        raise ValidationError(f"missing budgets file: {path}")
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.get("schema") not in SUPPORTED_BUDGETS_SCHEMAS:
        raise ValidationError(f"unsupported budgets schema in {path}")
    rolling = dict(DEFAULT_ROLLING_POLICY)
    raw_rolling = data.get("rolling", {})
    if not isinstance(raw_rolling, dict):
        raise ValidationError("budgets.rolling must be an object")
    rolling.update(raw_rolling)

    cfg = resolve_suites_cfg() if suites_cfg is None else suites_cfg
    allowed_prefixes = allowed_metric_prefixes(cfg)

    budgets = data.get("budgets", [])
    if not isinstance(budgets, list):
        raise ValidationError("budgets.budgets must be a list")
    for idx, rule in enumerate(budgets):
        if not isinstance(rule, dict):
            raise ValidationError(f"budgets[{idx}] must be an object")
        if not rule.get("metric") and not rule.get("pattern"):
            raise ValidationError(f"budgets[{idx}] needs metric or pattern")
        for bound in ("max_value", "min_value", "max_regression_vs_trailing_median"):
            if bound in rule and not _is_finite_nonneg_number(rule[bound]):
                raise ValidationError(f"budgets[{idx}].{bound} invalid: {rule[bound]!r}")
        if "allowed_values" in rule:
            allowed_vals = rule["allowed_values"]
            if (
                not isinstance(allowed_vals, list)
                or not allowed_vals
                or not all(isinstance(v, str) and v for v in allowed_vals)
            ):
                raise ValidationError(
                    f"budgets[{idx}].allowed_values invalid: {allowed_vals!r}"
                )
        for int_key in ("window", "min_history"):
            if int_key in rule and (
                not _is_non_bool_int(rule[int_key]) or rule[int_key] < 1
            ):
                raise ValidationError(
                    f"budgets[{idx}].{int_key} must be an int >= 1: {rule[int_key]!r}"
                )
        has_cnt_metric = "min_count_metric" in rule
        has_cnt_val = "min_count_value" in rule
        if has_cnt_metric != has_cnt_val:
            raise ValidationError(
                f"budgets[{idx}] must specify both min_count_metric and min_count_value"
            )
        if has_cnt_metric:
            cnt_m = rule["min_count_metric"]
            if (
                not is_valid_metric_id(cnt_m)
                or cnt_m.split(".", 1)[0] not in allowed_prefixes
            ):
                raise ValidationError(
                    f"budgets[{idx}].min_count_metric invalid: {cnt_m!r}"
                )
            if not _is_finite_nonneg_number(rule["min_count_value"]):
                raise ValidationError(
                    f"budgets[{idx}].min_count_value invalid: {rule['min_count_value']!r}"
                )

    ratchets = data.get("ratchets", [])
    if not isinstance(ratchets, list):
        raise ValidationError("budgets.ratchets must be a list")
    for idx, ratchet in enumerate(ratchets):
        if not isinstance(ratchet, dict):
            raise ValidationError(f"ratchets[{idx}] must be an object")
        r_metric = ratchet.get("metric")
        if not is_valid_metric_id(r_metric):
            raise ValidationError(f"ratchets[{idx}].metric invalid: {r_metric!r}")
        if not _is_finite_nonneg_number(ratchet.get("current_cap")):
            raise ValidationError(f"ratchets[{idx}].current_cap invalid")
        if not _is_finite_nonneg_number(ratchet.get("target_cap")):
            raise ValidationError(f"ratchets[{idx}].target_cap invalid")
        if "tolerance_pct" not in ratchet or not _is_finite_nonneg_number(
            ratchet.get("tolerance_pct")
        ):
            raise ValidationError(
                f"ratchets[{idx}].tolerance_pct must be numeric >= 0 (no silent default)"
            )

    out = dict(data)
    out["schema"] = str(data["schema"])
    out["rolling"] = rolling
    out["budgets"] = budgets
    out["ratchets"] = ratchets
    return out


def resolve_budgets_cfg(
    explicit_path: Path | None,
    *,
    anneal_root: Path | None = None,
    suites_cfg: dict[str, Any] | None = None,
) -> dict[str, Any] | None:
    """Load explicit `--budgets` fail-closed, or default budgets if present."""
    if explicit_path is not None:
        return load_budgets(explicit_path, suites_cfg=suites_cfg)
    if anneal_root is not None:
        root_path = anneal_root / "ci" / "perf_budgets.json"
        if root_path.exists() or root_path.is_symlink():
            # Validate against the same checkout's suites manifest.
            cfg = (
                suites_cfg
                if suites_cfg is not None
                else resolve_suites_cfg(anneal_root=anneal_root)
            )
            return load_budgets(root_path, suites_cfg=cfg)
    if DEFAULT_BUDGETS_PATH.exists() or DEFAULT_BUDGETS_PATH.is_symlink():
        return load_budgets(DEFAULT_BUDGETS_PATH, suites_cfg=suites_cfg)
    return None


def _run_fork_wait4(
    cmd: list[str],
    *,
    cwd: Path | None,
    env: dict[str, str],
    timeout: float,
) -> SubprocessMeasurement:
    """Fallback isolated child runner when `/usr/bin/time` is unavailable."""
    with tempfile.TemporaryDirectory(prefix="anneal-wait4-") as tmp_dir:
        tmp = Path(tmp_dir)
        out_path = tmp / "stdout.txt"
        err_path = tmp / "stderr.txt"
        started = time.monotonic()
        with out_path.open("w+b") as out_f, err_path.open("w+b") as err_f:
            pid = os.fork()
            if pid == 0:
                try:
                    if cwd is not None:
                        os.chdir(str(cwd))
                    os.dup2(out_f.fileno(), 1)
                    os.dup2(err_f.fileno(), 2)
                    os.execvpe(cmd[0], cmd, env)
                except BaseException as exc:
                    os.write(2, f"exec failed: {exc}\n".encode("utf-8"))
                    os._exit(127)
            deadline = started + timeout
            status = 0
            rusage = None
            while True:
                waited_pid, status, rusage = os.wait4(pid, os.WNOHANG)
                if waited_pid == pid:
                    break
                if time.monotonic() >= deadline:
                    os.kill(pid, 9)
                    _, status, rusage = os.wait4(pid, 0)
                    raise subprocess.TimeoutExpired(cmd, timeout)
                time.sleep(0.01)
        elapsed_ms = (time.monotonic() - started) * 1000.0
        returncode = os.waitstatus_to_exitcode(status)
        assert rusage is not None
        raw_rss = int(rusage.ru_maxrss)
        maxrss_kib = raw_rss // 1024 if sys.platform == "darwin" else raw_rss
        return SubprocessMeasurement(
            returncode=returncode,
            stdout=out_path.read_text(encoding="utf-8", errors="replace"),
            stderr=err_path.read_text(encoding="utf-8", errors="replace"),
            elapsed_ms=elapsed_ms,
            maxrss_kib=max(0, maxrss_kib),
            rss_method="fallback_wait4",
        )


def run_measured_subprocess(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: float = 600.0,
    time_bin: Path | None = DEFAULT_TIME_BIN,
) -> SubprocessMeasurement:
    """Run `cmd` with fresh-`exec` `/usr/bin/time` RSS isolation on Linux.

    Using `/usr/bin/time` avoids `posix_spawn(CLONE_VM)` `exec_mm_put_old`
    contaminating small child `ru_maxrss` with the Python parent's RSS.
    """
    effective_env = os.environ.copy() if env is None else dict(env)
    use_time = (
        time_bin is not None
        and sys.platform.startswith("linux")
        and time_bin.is_file()
        and os.access(time_bin, os.X_OK)
    )
    if not use_time:
        return _run_fork_wait4(cmd, cwd=cwd, env=effective_env, timeout=timeout)

    with tempfile.TemporaryDirectory(prefix="anneal-time-") as tmp_dir:
        rss_path = Path(tmp_dir) / "maxrss.txt"
        wrapped = [
            str(time_bin),
            "-f",
            "__ANNEAL_TIME_MAXRSS_KIB__=%M",
            "-o",
            str(rss_path),
            "--",
            *cmd,
        ]
        started = time.monotonic()
        proc = subprocess.run(
            wrapped,
            cwd=cwd,
            env=effective_env,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        elapsed_ms = (time.monotonic() - started) * 1000.0
        rss_text = (
            rss_path.read_text(encoding="utf-8", errors="replace")
            if rss_path.is_file()
            else ""
        )
        match = TIME_RSS_RE.search(rss_text)
        if not match:
            raise RuntimeError(
                f"missing /usr/bin/time maxrss output for {cmd!r}: {rss_text!r}"
            )
        return SubprocessMeasurement(
            returncode=proc.returncode,
            stdout=proc.stdout,
            stderr=proc.stderr,
            elapsed_ms=elapsed_ms,
            maxrss_kib=int(match.group(1)),
            rss_method="usr_bin_time",
        )


def _atomic_write_text(path: Path, text: str) -> None:
    anneal_ci_lib.atomic_write_text(path, text, exc_type=ValidationError)


def _read_linux_cpu_model() -> str:
    cpuinfo = Path("/proc/cpuinfo")
    if cpuinfo.is_file():
        for line in cpuinfo.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.lower().startswith("model name"):
                _, _, value = line.partition(":")
                cleaned = " ".join(value.split())
                if cleaned:
                    return cleaned
    return platform.processor() or platform.machine() or "unknown"


def _read_linux_ram_kib() -> int:
    meminfo = Path("/proc/meminfo")
    if meminfo.is_file():
        for line in meminfo.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.startswith("MemTotal:"):
                parts = line.split()
                if len(parts) >= 2 and parts[1].isdigit():
                    return int(parts[1])
    return 0


def _read_git_commit_metadata(repo_root: Path, branch_override: str | None) -> dict[str, Any]:
    fmt = "%H%x00%ct%x00%cI%x00%s"
    out = subprocess.check_output(
        ["git", "-C", str(repo_root), "show", "-s", f"--format={fmt}", "HEAD"],
        text=True,
    )
    sha, unix_str, iso_ts, subject = out.rstrip("\n").split("\x00", 3)
    if branch_override:
        branch = branch_override
    else:
        branch_out = subprocess.check_output(
            ["git", "-C", str(repo_root), "rev-parse", "--abbrev-ref", "HEAD"],
            text=True,
        ).strip()
        branch = branch_out or "HEAD"
    # Normalize ISO timestamp to UTC Z when offset is +00:00 or preserve ISO.
    if iso_ts.endswith("+00:00"):
        iso_ts = iso_ts[:-6] + "Z"
    return {
        "sha": sha,
        "short_sha": sha[:12],
        "timestamp": iso_ts,
        "unix_ts": int(unix_str),
        "subject": subject,
        "branch": branch,
    }


def _read_tool_version(cmd: list[str], fallback: str) -> str:
    try:
        out = subprocess.check_output(cmd, text=True, stderr=subprocess.STDOUT).strip()
        first = out.splitlines()[0].strip() if out else ""
        return first or fallback
    except Exception:
        return fallback


def _discover_tools(
    anneal_root: Path,
    *,
    cli: Path | None,
    capture: Path | None,
    sysroot: Path | None,
    lean: Path | None,
    auditor: Path | None,
    install_root: Path | None,
    target_dir: Path | None,
) -> dict[str, Path | None]:
    tools = anneal_ci_lib.discover_tools(
        anneal_root,
        cli=cli,
        capture=capture,
        sysroot=sysroot,
        lean=lean,
        auditor=auditor,
        install_root=install_root,
        target_dir=target_dir,
    )
    if install_root is not None:
        tools["install_root"] = install_root.resolve(strict=True)
    return tools


def _find_scalar_fixture(anneal_root: Path) -> Path:
    for rel in (
        "trusted/cargo-anneal/tests/fixtures/scalar",
        "trusted/cargo-anneal/assets/scalar",
    ):
        cand = anneal_root / rel
        if (cand / "request.json").is_file():
            return cand
    raise RuntimeError(f"scalar fixture not found under {anneal_root}")


def _stage_scalar_fixture(fixture_dir: Path, dst: Path) -> None:
    dst.mkdir(parents=True, exist_ok=True)
    for name in ("lib.rs", "Spec.lean", "Proof.lean", "request.json"):
        src = fixture_dir / name
        if src.is_file():
            shutil.copyfile(src, dst / name)


def _run_cargo_anneal_verify(
    *,
    cli: Path,
    request_path: Path,
    cwd: Path,
    capture: Path | None,
    sysroot: Path | None,
    lean: Path | None,
    xdg_cache_home: Path,
    extra_flags: list[str],
    artifacts_dir: Path | None,
    timeout: float,
    time_bin: Path | None,
) -> tuple[dict[str, Any], SubprocessMeasurement]:
    cmd = anneal_ci_lib.build_cargo_anneal_verify_cmd(
        cli=cli,
        request_path=request_path,
        capture=capture,
        sysroot=sysroot,
        lean=lean,
        artifacts_dir=artifacts_dir,
        extra_flags=extra_flags,
    )
    env = anneal_ci_lib.strip_actions_env(os.environ, include_oidc=True)
    env["XDG_CACHE_HOME"] = str(xdg_cache_home)
    meas = run_measured_subprocess(
        cmd, cwd=cwd, env=env, timeout=timeout, time_bin=time_bin
    )
    if meas.returncode != 0:
        raise RuntimeError(
            f"cargo-anneal verify failed (rc={meas.returncode}) for {cmd!r}:\n"
            f"stdout:\n{meas.stdout}\nstderr:\n{meas.stderr}"
        )
    receipt = json.loads(meas.stdout)
    if receipt.get("status") != "selected_unit_verified":
        raise RuntimeError(
            f"unexpected verification status {receipt.get('status')!r}: {receipt}"
        )
    return receipt, meas


def _discover_prebuilt_dir(lean_bin: Path | None) -> Path | None:
    """Return sibling `share/anneal/prebuilt` when `lean_bin` lives inside an installed bundle."""
    if lean_bin is None:
        return None
    lean_prefix_cand = lean_bin.resolve(strict=True).parent.parent
    prebuilt_cand = lean_prefix_cand.parent / "share/anneal/prebuilt"
    if (prebuilt_cand / "manifest.json").is_file():
        return prebuilt_cand
    return None


def extract_audit_timing_ms(receipt: dict[str, Any]) -> dict[str, float]:
    """Extract NDJSON comparator sub-timings from `receipt["audit"]["timingMs"]`."""
    audit = receipt.get("audit")
    if not isinstance(audit, dict):
        return {}
    timing_ms = audit.get("timingMs")
    if timing_ms is None:
        return {}
    if not isinstance(timing_ms, dict):
        raise ValidationError(f"receipt audit.timingMs must be an object, got {timing_ms!r}")
    out: dict[str, float] = {}
    for raw_key, slug in AUDIT_TIMING_MS_KEYS:
        if raw_key not in timing_ms:
            continue
        val = timing_ms[raw_key]
        if not _is_finite_nonneg_number(val):
            raise ValidationError(
                f"invalid receipt audit.timingMs.{raw_key}: {val!r}"
            )
        out[slug] = round(float(val), 3)
    return out


def _match_lean_char_literal(text: str, i: int) -> int | None:
    """If `text[i]` starts a Lean 4 character literal, return the end index."""
    n = len(text)
    if i >= n or text[i] != "'":
        return None
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in ("_", "'")):
        return None
    if i + 2 >= n or text[i + 1] == "\n":
        return None
    if text[i + 1] == "\\":
        # Escaped char literal: `\'`, `\"`, `\\`, `\n`, `\xHH`, `\uHHHH`.
        if i + 3 < n and text[i + 2] != "\n" and text[i + 3] == "'":
            return i + 4
        if (
            i + 5 < n
            and text[i + 2] == "x"
            and all(c in "0123456789abcdefABCDEF" for c in text[i + 3 : i + 5])
            and text[i + 5] == "'"
        ):
            return i + 6
        if (
            i + 7 < n
            and text[i + 2] == "u"
            and all(c in "0123456789abcdefABCDEF" for c in text[i + 3 : i + 7])
            and text[i + 7] == "'"
        ):
            return i + 8
        return None
    if text[i + 1] != "'" and text[i + 2] == "'":
        return i + 3
    return None


def _match_rust_char_literal(text: str, i: int) -> int | None:
    """If `text[i]` starts a Rust char literal (not a lifetime), return end index."""
    n = len(text)
    if i >= n or text[i] != "'":
        return None
    if i + 2 >= n or text[i + 1] == "\n":
        return None
    if text[i + 1] == "\\":
        # Simple escapes (`\'`, `\"`, `\\`, `\n`, `\0`, ...), `\xHH`, `\u{...}`.
        if i + 3 < n and text[i + 2] != "\n" and text[i + 3] == "'":
            return i + 4
        if (
            i + 5 < n
            and text[i + 2] == "x"
            and all(c in "0123456789abcdefABCDEF" for c in text[i + 3 : i + 5])
            and text[i + 5] == "'"
        ):
            return i + 6
        if i + 5 < n and text[i + 2 : i + 4] == "u{":
            close = text.find("}", i + 4)
            if (
                close > i + 4
                and close + 1 < n
                and text[close + 1] == "'"
                and all(
                    c in "0123456789abcdefABCDEF_" for c in text[i + 4 : close]
                )
            ):
                return close + 2
        return None
    if text[i + 1] != "'" and text[i + 2] == "'":
        return i + 3
    return None


def count_lean_code_lines(text: str) -> int:
    """Count non-blank, non-comment lines in Lean 4 source (`D4` counting rule).

    Strips `--` line comments and nested `/- ... -/` block/doc comments while
    preserving normal strings, raw (`r#"..."#`) strings, and character literals
    so comment/quote markers inside literals are handled accurately.
    """
    code_lines = 0
    has_code = False
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    raw_hashes: int | None = None

    while i < n:
        ch = text[i]
        if ch == "\n":
            if has_code:
                code_lines += 1
                has_code = False
            i += 1
            continue
        if raw_hashes is not None:
            has_code = True
            if ch == '"' and text[i + 1 : i + 1 + raw_hashes] == "#" * raw_hashes:
                i += 1 + raw_hashes
                raw_hashes = None
                continue
            i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                if text[i + 1] == "\n":
                    has_code = True
                    code_lines += 1
                    has_code = False
                else:
                    has_code = True
                i += 2
                continue
            has_code = True
            if ch == '"':
                in_string = False
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and i + 1 < n and text[i + 1] == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and i + 1 < n and text[i + 1] == "/":
                block_depth -= 1
                i += 2
            else:
                i += 1
            continue
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            nl = text.find("\n", i + 2)
            if nl < 0:
                break
            i = nl
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "r" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in ("_", "'"))):
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j > i + 1 and j < n and text[j] == '"':
                raw_hashes = j - (i + 1)
                has_code = True
                i = j + 1
                continue
        if ch == "'":
            end = _match_lean_char_literal(text, i)
            if end is not None:
                has_code = True
                i = end
                continue
        if ch == '"':
            in_string = True
            has_code = True
            i += 1
            continue
        if not ch.isspace():
            has_code = True
        i += 1

    if has_code:
        code_lines += 1
    return code_lines


def count_rust_code_lines(text: str) -> int:
    """Count non-blank, non-comment lines in Rust source (`D4` counting rule).

    Strips `//` line comments and nested `/* ... */` block/doc comments while
    respecting char/byte-char literals, normal strings, and raw (`r#"..."#`,
    `br#"..."#`, `cr#"..."#`) string literals.
    """
    code_lines = 0
    has_code = False
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    raw_hashes: int | None = None

    while i < n:
        ch = text[i]
        if ch == "\n":
            if has_code:
                code_lines += 1
                has_code = False
            i += 1
            continue
        if raw_hashes is not None:
            has_code = True
            if ch == '"' and text[i + 1 : i + 1 + raw_hashes] == "#" * raw_hashes:
                i += 1 + raw_hashes
                raw_hashes = None
                continue
            i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                has_code = True
                if text[i + 1] == "\n":
                    code_lines += 1
                    has_code = False
                i += 2
                continue
            has_code = True
            if ch == '"':
                in_string = False
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and i + 1 < n and text[i + 1] == "*":
                block_depth += 1
                i += 2
            elif ch == "*" and i + 1 < n and text[i + 1] == "/":
                block_depth -= 1
                i += 2
            else:
                i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            nl = text.find("\n", i + 2)
            if nl < 0:
                break
            i = nl
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            block_depth = 1
            i += 2
            continue
        # Raw strings: `r"..."`, `r#"..."#`, `br"..."`, `br#"..."#`,
        # `cr#"..."#`.
        if i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_"):
            raw_start: int | None = None
            if ch == "r":
                raw_start = i + 1
            elif ch in ("b", "c") and i + 1 < n and text[i + 1] == "r":
                raw_start = i + 2
            if raw_start is not None:
                j = raw_start
                while j < n and text[j] == "#":
                    j += 1
                if j < n and text[j] == '"':
                    raw_hashes = j - raw_start
                    has_code = True
                    i = j + 1
                    continue
            # Byte character literal: `b'...'`.
            if ch == "b" and i + 1 < n and text[i + 1] == "'":
                end = _match_rust_char_literal(text, i + 1)
                if end is not None:
                    has_code = True
                    i = end
                    continue
        if ch == "'":
            end = _match_rust_char_literal(text, i)
            if end is not None:
                has_code = True
                i = end
                continue
        if ch == '"':
            in_string = True
            has_code = True
            i += 1
            continue
        if not ch.isspace():
            has_code = True
        i += 1

    if has_code:
        code_lines += 1
    return code_lines


def count_unit_lean_lines(
    unit_dir: Path,
    request: dict[str, Any],
    *,
    generated_paths: set[Path] | None = None,
) -> tuple[int, int]:
    """Count authored `Proof*` and `Spec*` code lines for one proof unit.

    Implements the proof-ratio numerator rule: non-blank, non-comment lines in
    `role == "proof"` sources, excluding any path in `generated_paths` (CI
    byte-for-byte regenerated files). `role == "specification"` lines are
    returned separately for reporting without gating.
    """
    proof_cfg = request.get("proof")
    if not isinstance(proof_cfg, dict):
        return 0, 0
    sources = proof_cfg.get("sources")
    if not isinstance(sources, list):
        return 0, 0
    source_root = unit_dir / str(proof_cfg.get("source_root", "."))
    resolved_generated = (
        {p.resolve() for p in generated_paths} if generated_paths else set()
    )
    proof_lines = 0
    spec_lines = 0
    for entry in sources:
        if not isinstance(entry, dict):
            continue
        rel = entry.get("path")
        role = entry.get("role")
        if not isinstance(rel, str) or role not in ("proof", "specification"):
            continue
        src_path = source_root / rel
        ensure_not_symlink(src_path, f"unit source {rel}")
        if not src_path.is_file():
            continue
        if role == "proof" and src_path.resolve() in resolved_generated:
            continue
        count = count_lean_code_lines(src_path.read_text(encoding="utf-8"))
        if role == "proof":
            proof_lines += count
        else:
            spec_lines += count
    return proof_lines, spec_lines


def compute_proof_ratios(
    *,
    authored_proof_lines: int,
    spec_lines: int,
    verified_rust_lines: int,
) -> tuple[float, float]:
    """Compute `(proof_to_rust_ratio, spec_to_rust_ratio)` per the D4(A) rule."""
    for label, val in (
        ("authored_proof_lines", authored_proof_lines),
        ("spec_lines", spec_lines),
        ("verified_rust_lines", verified_rust_lines),
    ):
        if not _is_non_bool_int(val) or val < 0:
            raise ValidationError(f"{label} must be a non-negative integer, got {val!r}")
    if verified_rust_lines == 0:
        raise ValidationError("verified_rust_lines must be > 0 to compute proof ratio")
    return (
        round(authored_proof_lines / verified_rust_lines, 4),
        round(spec_lines / verified_rust_lines, 4),
    )


def collect_verify_scalar(
    *,
    anneal_root: Path,
    tools: dict[str, Path | None],
    verify_repeats: int,
    cold_no_cache_repeats: int,
    timeout: float,
    time_bin: Path | None,
) -> tuple[dict[str, float | int], set[str]]:
    """Collect `verify.scalar.*` and `memory_rss.verify_scalar.*` metrics."""
    cli = tools["cli"]
    if cli is None:
        raise RuntimeError("missing cargo-anneal binary for `verify` collection")
    fixture_dir = _find_scalar_fixture(anneal_root)
    metrics: dict[str, float | int] = {}
    rss_methods: set[str] = set()

    lean_bin = tools["lean"]
    prebuilt_dir = _discover_prebuilt_dir(lean_bin)

    with tempfile.TemporaryDirectory(prefix="anneal-perf-verify-") as tmp_str:
        tmp = Path(tmp_str)
        warm_xdg = tmp / "warm-xdg"
        warm_xdg.mkdir(parents=True)

        # Prime warm_xdg once outside measured repeats without `--prebuilt-dir`
        # so warm_disk populates `$XDG_CACHE_HOME/anneal/olean-cache` cleanly
        # (`--lean` never probes above its prefix for prebuilts).
        prime_dir = tmp / "prime-work"
        _stage_scalar_fixture(fixture_dir, prime_dir)
        _run_cargo_anneal_verify(
            cli=cli,
            request_path=prime_dir / "request.json",
            cwd=prime_dir,
            capture=tools["capture"],
            sysroot=tools["sysroot"],
            lean=lean_bin,
            xdg_cache_home=warm_xdg,
            extra_flags=[],
            artifacts_dir=None,
            timeout=timeout,
            time_bin=time_bin,
        )

        modes: list[tuple[str, int, list[str], Path | None, Path | None]] = [
            ("cold_no_cache", cold_no_cache_repeats, ["--no-cache"], None, lean_bin),
        ]
        if prebuilt_dir is not None:
            modes.append(
                (
                    "cold_prebuilt",
                    verify_repeats,
                    ["--no-rebuild-bundled", "--prebuilt-dir", str(prebuilt_dir)],
                    None,
                    lean_bin,
                )
            )
        modes.append(
            ("warm_disk", verify_repeats, ["--no-rebuild-bundled"], warm_xdg, lean_bin)
        )
        for mode_name, repeats, flags, fixed_xdg, mode_lean in modes:
            if repeats <= 0:
                continue
            totals: list[float] = []
            captures: list[float] = []
            proof_audits: list[float] = []
            rss_vals: list[int] = []
            audit_sub_samples: dict[str, list[float]] = {}
            for rep in range(repeats):
                work_dir = tmp / f"{mode_name}-{rep}"
                _stage_scalar_fixture(fixture_dir, work_dir)
                if fixed_xdg is None:
                    xdg = tmp / f"xdg-{mode_name}-{rep}"
                    xdg.mkdir(parents=True)
                else:
                    xdg = fixed_xdg
                receipt, meas = _run_cargo_anneal_verify(
                    cli=cli,
                    request_path=work_dir / "request.json",
                    cwd=work_dir,
                    capture=tools["capture"],
                    sysroot=tools["sysroot"],
                    lean=mode_lean,
                    xdg_cache_home=xdg,
                    extra_flags=flags,
                    artifacts_dir=None,
                    timeout=timeout,
                    time_bin=time_bin,
                )
                rss_methods.add(meas.rss_method)
                t = receipt.get("timing_ms", {})
                totals.append(float(t.get("total", meas.elapsed_ms)))
                captures.append(float(t.get("capture", 0.0)))
                proof_audits.append(float(t.get("proof_and_audit", 0.0)))
                rss_vals.append(int(meas.maxrss_kib))
                for sub_slug, sub_val in extract_audit_timing_ms(receipt).items():
                    audit_sub_samples.setdefault(sub_slug, []).append(sub_val)

            metrics[f"verify.scalar.{mode_name}_total_ms"] = round(
                float(statistics.median(totals)), 3
            )
            metrics[f"verify.scalar.{mode_name}_capture_ms"] = round(
                float(statistics.median(captures)), 3
            )
            metrics[f"verify.scalar.{mode_name}_proof_audit_ms"] = round(
                float(statistics.median(proof_audits)), 3
            )
            metrics[f"memory_rss.verify_scalar.{mode_name}_maxrss_kib"] = int(
                statistics.median(rss_vals)
            )
            for sub_slug, samples in sorted(audit_sub_samples.items()):
                metrics[f"verify.scalar.{mode_name}_audit_{sub_slug}_ms"] = round(
                    float(statistics.median(samples)), 3
                )

    # Record F_1 (1-function scalar wall time, capture included; prebuilt when
    # available, matching cold-crate + toolchain-archive regime, else warm_disk)
    # and T_incr (warm incremental 1-function wall time).
    if "verify.scalar.cold_prebuilt_total_ms" in metrics:
        metrics["verify.scalar.f1_total_ms"] = metrics[
            "verify.scalar.cold_prebuilt_total_ms"
        ]
    elif "verify.scalar.warm_disk_total_ms" in metrics:
        metrics["verify.scalar.f1_total_ms"] = metrics[
            "verify.scalar.warm_disk_total_ms"
        ]
    if "verify.scalar.warm_disk_total_ms" in metrics:
        metrics["verify.scalar.t_incr_ms"] = metrics[
            "verify.scalar.warm_disk_total_ms"
        ]

    # Scalar fixture proof/spec/Rust code lines and D4(A) ratio.
    scalar_proof = fixture_dir / "Proof.lean"
    scalar_spec = fixture_dir / "Spec.lean"
    scalar_rust = fixture_dir / "lib.rs"
    if scalar_proof.is_file() and scalar_spec.is_file() and scalar_rust.is_file():
        proof_loc = count_lean_code_lines(scalar_proof.read_text(encoding="utf-8"))
        spec_loc = count_lean_code_lines(scalar_spec.read_text(encoding="utf-8"))
        rust_loc = count_rust_code_lines(scalar_rust.read_text(encoding="utf-8"))
        metrics["verify.scalar.proof_lines_count"] = proof_loc
        metrics["verify.scalar.spec_lines_count"] = spec_loc
        metrics["verify.scalar.rust_lines_count"] = rust_loc
        if rust_loc > 0:
            proof_ratio, spec_ratio = compute_proof_ratios(
                authored_proof_lines=proof_loc,
                spec_lines=spec_loc,
                verified_rust_lines=rust_loc,
            )
            metrics["verify.scalar.proof_to_rust_ratio"] = proof_ratio
            metrics["verify.scalar.spec_to_rust_ratio"] = spec_ratio

    return metrics, rss_methods


def _lean_subprocess_env(lean_path: str | None = None) -> dict[str, str]:
    env: dict[str, str] = {}
    for k in (
        "HOME",
        "TMPDIR",
        "LANG",
        "LC_ALL",
        "LEAN_SYSROOT",
        "LD_LIBRARY_PATH",
        "DYLD_LIBRARY_PATH",
    ):
        if k in os.environ:
            env[k] = os.environ[k]
    env["PATH"] = os.environ.get("PATH", "/usr/bin:/bin")
    if lean_path is not None:
        env["LEAN_PATH"] = lean_path
    return env


def collect_theory_and_oleans(
    *,
    anneal_root: Path,
    lean_bin: Path,
    selected_modules: list[str] | None,
    timeout: float,
    time_bin: Path | None,
) -> tuple[dict[str, float | int], set[str]]:
    """Collect cold per-module `lean -j1` timings, RSS, and `.olean*` sizes."""
    lean_exec = lean_bin.resolve(strict=True)
    prefix_out = subprocess.check_output(
        [str(lean_exec), "--print-prefix"], text=True
    ).strip()
    lean_prefix = Path(prefix_out).resolve(strict=True)

    foundation_lock = json.loads(
        (anneal_root / "trusted/lean/foundation-lock.json").read_text(encoding="utf-8")
    )
    prebuild_bundled_oleans.parse_and_verify_library_lock(
        anneal_root / "trusted/audit/library-lock.json",
        lean_prefix,
        jobs=4,
    )
    foundation_graph: dict[str, list[dict[str, Any]]] = dict(foundation_lock["graph"])
    sysroot_graph: dict[str, list[dict[str, Any]]] = dict(foundation_graph)

    foundation_mods = set(foundation_lock["modules"].keys())
    _, path_shas = prebuild_bundled_oleans.compute_sysroot_manifest(
        lean_prefix / "lib/lean",
        jobs=4,
    )

    bundled_sources: dict[str, Path] = {}
    bundled_sources.update(prebuild_bundled_oleans.load_trusted_module_sources(anneal_root))
    bundled_sources.update(prebuild_bundled_oleans.load_theory_module_sources(anneal_root))

    inspector_src = anneal_root / "trusted/audit/TrustedBoundary.lean"
    if not inspector_src.is_file():
        raise RuntimeError(f"missing inspector source: {inspector_src}")

    if selected_modules:
        unknown = [
            m
            for m in selected_modules
            if m != "TrustedBoundary" and m not in bundled_sources
        ]
        if unknown:
            raise RuntimeError(f"unknown --modules selection: {unknown}")
        record_set = set(selected_modules)
    else:
        record_set = set(bundled_sources.keys()) | {"TrustedBoundary"}

    metrics: dict[str, float | int] = {}
    rss_methods: set[str] = set()
    mod_durations: dict[str, float] = {}
    mod_deps: dict[str, list[str]] = {}
    mod_rss: dict[str, int] = {}
    sum_public = 0
    sum_anneal_public = 0
    sum_server = 0
    sum_private = 0

    with tempfile.TemporaryDirectory(prefix="anneal-perf-lean-") as tmp_str:
        tmp = Path(tmp_str)
        out_dir = tmp / "out"
        control_dir = tmp / "control"
        setup_dir = tmp / "setups"
        out_dir.mkdir(parents=True)
        control_dir.mkdir(parents=True)
        setup_dir.mkdir(parents=True)

        staged_inspector = control_dir / "TrustedBoundary.lean"
        staged_inspector.write_bytes(inspector_src.read_bytes())
        entry_file = control_dir / "TrustedBoundaryEntry.lean"
        entry_file.write_text("import TrustedBoundary\n", encoding="utf-8")

        inspector_out = out_dir / "TrustedBoundary.olean"
        ins_meas = run_measured_subprocess(
            [
                str(lean_exec),
                *LEAN_BASE_COMPILE_FLAGS,
                "-R",
                str(control_dir),
                "-o",
                str(inspector_out),
                str(staged_inspector),
            ],
            cwd=tmp,
            env=_lean_subprocess_env(str(lean_prefix / "lib/lean")),
            timeout=timeout,
            time_bin=time_bin,
        )
        if ins_meas.returncode != 0:
            raise RuntimeError(
                f"failed compiling TrustedBoundary.lean (rc={ins_meas.returncode}):\n"
                f"stdout:\n{ins_meas.stdout}\nstderr:\n{ins_meas.stderr}"
            )
        rss_methods.add(ins_meas.rss_method)

        if "TrustedBoundary" in record_set:
            mod_durations["TrustedBoundary"] = round(ins_meas.elapsed_ms, 3)
            mod_deps["TrustedBoundary"] = []
            mod_rss["TrustedBoundary"] = ins_meas.maxrss_kib
            metrics["theory_elab.trustedboundary.cold_j1_ms"] = round(
                ins_meas.elapsed_ms, 3
            )
            metrics["memory_rss.theory_trustedboundary.cold_j1_maxrss_kib"] = (
                ins_meas.maxrss_kib
            )
            for ext, suffix_key in (
                ("olean", "olean_bytes"),
                ("olean.server", "olean_server_bytes"),
                ("olean.private", "olean_private_bytes"),
            ):
                p = out_dir / f"TrustedBoundary.{ext}"
                if p.is_file():
                    sz = p.stat().st_size
                    metrics[f"artifact_size.module.trustedboundary.{suffix_key}"] = sz
                    if ext == "olean":
                        sum_public += sz
                    elif ext == "olean.server":
                        sum_server += sz
                    else:
                        sum_private += sz

        # Discover exact module DAG if any bundled Trusted.*/Anneal.* modules
        # are selected.
        needed_bundled = {m for m in record_set if m != "TrustedBoundary"}
        if needed_bundled:
            shutil.copyfile(inspector_out, control_dir / "TrustedBoundary.olean")
            headers_req = tmp / "headers.req.json"
            headers_res = tmp / "headers.res.json"
            headers_req.write_text(
                json.dumps(
                    {
                        "mode": "headers",
                        "sysroot": str(lean_prefix),
                        "foundation": sorted(foundation_mods),
                        "sources": [
                            [m, str(bundled_sources[m])]
                            for m in sorted(bundled_sources)
                        ],
                    }
                ),
                encoding="utf-8",
            )
            headers_proc = subprocess.run(
                [
                    str(lean_exec),
                    "-j1",
                    "-M2048",
                    "--run",
                    str(entry_file),
                    str(headers_req),
                    str(headers_res),
                ],
                cwd=tmp,
                env=_lean_subprocess_env(
                    os.pathsep.join([str(control_dir), str(lean_prefix / "lib/lean")])
                ),
                capture_output=True,
                text=True,
                timeout=timeout,
                check=False,
            )
            if headers_proc.returncode != 0:
                raise RuntimeError(
                    f"TrustedBoundary headers failed (rc={headers_proc.returncode}):\n"
                    f"stdout:\n{headers_proc.stdout}\nstderr:\n{headers_proc.stderr}"
                )
            parsed_headers = json.loads(headers_res.read_text(encoding="utf-8"))
            if not parsed_headers.get("ok"):
                raise RuntimeError(
                    f"TrustedBoundary headers error: {parsed_headers}"
                )

            bundled_edges: dict[str, list[dict[str, Any]]] = {}
            resolve_roots: set[str] = set()
            for item in parsed_headers["result"]["headers"]:
                mod = item["module"]
                bundled_edges[mod] = item["imports"]
                for edge in item["imports"]:
                    dep = edge["module"]
                    if dep in bundled_sources or dep in sysroot_graph:
                        continue
                    if not prebuild_bundled_oleans.is_allowed_pinned_library_module(dep):
                        raise RuntimeError(
                            f"bundled module {mod} imports disallowed external module {dep}"
                        )
                    resolve_roots.add(dep)

            if resolve_roots:
                resolve_req = tmp / "resolve.req.json"
                resolve_res = tmp / "resolve.res.json"
                resolve_req.write_text(
                    json.dumps(
                        {
                            "mode": "resolve-imports",
                            "sysroot": str(lean_prefix),
                            "modules": sorted(resolve_roots),
                        }
                    ),
                    encoding="utf-8",
                )
                resolve_proc = subprocess.run(
                    [
                        str(lean_exec),
                        "-j1",
                        "-M2048",
                        "--run",
                        str(entry_file),
                        str(resolve_req),
                        str(resolve_res),
                    ],
                    cwd=tmp,
                    env=_lean_subprocess_env(
                        os.pathsep.join([str(control_dir), str(lean_prefix / "lib/lean")])
                    ),
                    capture_output=True,
                    text=True,
                    timeout=timeout,
                    check=False,
                )
                if resolve_proc.returncode != 0:
                    raise RuntimeError(
                        f"TrustedBoundary resolve-imports failed (rc={resolve_proc.returncode}):\n"
                        f"stdout:\n{resolve_proc.stdout}\nstderr:\n{resolve_proc.stderr}"
                    )
                parsed_resolve = json.loads(resolve_res.read_text(encoding="utf-8"))
                if not parsed_resolve.get("ok"):
                    raise RuntimeError(
                        f"TrustedBoundary resolve-imports error: {parsed_resolve}"
                    )
                resolved_graph = parsed_resolve["result"]["graph"]
                prebuild_bundled_oleans.validate_resolved_library_graph(
                    resolved_graph, resolve_roots, foundation_graph
                )
                sysroot_graph.update(resolved_graph)

            for mod, edges in bundled_edges.items():
                for edge in edges:
                    dep = edge["module"]
                    if dep not in bundled_sources and dep not in sysroot_graph:
                        raise RuntimeError(
                            f"bundled module {mod} imports unresolved external module {dep}"
                        )

            sysroot_mods = foundation_mods | set(sysroot_graph.keys())
            sysroot_arts, _ = prebuild_bundled_oleans.collect_sysroot_artifacts(
                lean_prefix / "lib/lean",
                sysroot_mods,
                path_shas,
            )

            # Compute transitive bundled closure needed for `needed_bundled`.
            compile_set: set[str] = set()
            stack = list(needed_bundled)
            while stack:
                mod = stack.pop()
                if mod in compile_set:
                    continue
                compile_set.add(mod)
                for edge in bundled_edges[mod]:
                    dep = edge["module"]
                    if dep in bundled_sources and dep not in compile_set:
                        stack.append(dep)

            full_graph = dict(sysroot_graph)
            full_graph.update(bundled_edges)
            full_arts = dict(sysroot_arts)

            pending = set(compile_set)
            while pending:
                ready = sorted(
                    m
                    for m in pending
                    if all(
                        e["module"] not in pending for e in bundled_edges[m]
                    )
                )
                if not ready:
                    raise RuntimeError(
                        f"dependency cycle across bundled modules: {sorted(pending)}"
                    )
                for mod in ready:
                    pending.remove(mod)
                    edges = bundled_edges[mod]
                    closure = prebuild_bundled_oleans.transitive_closure(
                        full_graph, edges
                    )
                    import_arts = {dep: full_arts[dep] for dep in closure}
                    src_path = bundled_sources[mod]
                    src_bytes = src_path.read_bytes()
                    is_mod = prebuild_bundled_oleans.source_starts_with_module_keyword(
                        src_bytes
                    )
                    setup_path = setup_dir / f"{mod}.setup.json"
                    setup_path.write_text(
                        json.dumps(
                            {
                                "name": mod,
                                "isModule": is_mod,
                                "imports": edges,
                                "importArts": import_arts,
                                "dynlibs": [],
                                "plugins": [],
                                "options": {},
                            }
                        ),
                        encoding="utf-8",
                    )
                    out_olean = out_dir / "lib" / f"{mod.replace('.', '/')}.olean"
                    out_olean.parent.mkdir(parents=True, exist_ok=True)
                    is_theory = mod == "Anneal" or mod.startswith("Anneal.")
                    compile_flags = (
                        THEORY_COMPILE_FLAGS if is_theory else LEAN_BASE_COMPILE_FLAGS
                    )
                    meas = run_measured_subprocess(
                        [
                            str(lean_exec),
                            *compile_flags,
                            "--setup",
                            str(setup_path),
                            "-o",
                            str(out_olean),
                            str(src_path),
                        ],
                        cwd=tmp,
                        env=_lean_subprocess_env(),
                        timeout=timeout,
                        time_bin=time_bin,
                    )
                    if meas.returncode != 0:
                        raise RuntimeError(
                            f"failed compiling {mod} (rc={meas.returncode}):\n"
                            f"stdout:\n{meas.stdout}\nstderr:\n{meas.stderr}"
                        )
                    rss_methods.add(meas.rss_method)

                    rel_stem = f"lib/{mod.replace('.', '/')}"
                    oleans: list[str] = []
                    part_sizes: dict[str, int] = {}
                    for ext in prebuild_bundled_oleans.OLEAN_PARTS:
                        part_file = out_dir / f"{rel_stem}.{ext}"
                        if part_file.is_file():
                            oleans.append(str(part_file))
                            part_sizes[ext] = part_file.stat().st_size
                    if not oleans:
                        raise RuntimeError(f"missing .olean output for {mod}")
                    full_arts[mod] = [oleans, []]

                    if mod in record_set:
                        slug = mod.replace(".", "_").lower()
                        dur = round(meas.elapsed_ms, 3)
                        mod_durations[mod] = dur
                        mod_rss[mod] = meas.maxrss_kib
                        mod_deps[mod] = [
                            e["module"]
                            for e in edges
                            if e["module"] in record_set
                        ]
                        metrics[f"theory_elab.{slug}.cold_j1_ms"] = dur
                        metrics[f"memory_rss.theory_{slug}.cold_j1_maxrss_kib"] = (
                            meas.maxrss_kib
                        )
                        for ext, suffix_key in (
                            ("olean", "olean_bytes"),
                            ("olean.server", "olean_server_bytes"),
                            ("olean.private", "olean_private_bytes"),
                        ):
                            if ext in part_sizes:
                                sz = part_sizes[ext]
                                metrics[
                                    f"artifact_size.module.{slug}.{suffix_key}"
                                ] = sz
                                if ext == "olean":
                                    sum_public += sz
                                    if is_theory:
                                        sum_anneal_public += sz
                                elif ext == "olean.server":
                                    sum_server += sz
                                else:
                                    sum_private += sz

    if mod_durations:
        finish: dict[str, float] = {}
        for mod in mod_durations:
            # Topological order guaranteed by `ready` loop; recurse defensively.
            def _finish(name: str) -> float:
                if name in finish:
                    return finish[name]
                dep_max = max((_finish(d) for d in mod_deps.get(name, ())), default=0.0)
                val = mod_durations[name] + dep_max
                finish[name] = val
                return val

            _finish(mod)
        metrics["theory_elab.summary.critical_path_ms"] = round(
            max(finish.values()), 3
        )
        metrics["theory_elab.summary.total_cpu_ms"] = round(
            sum(mod_durations.values()), 3
        )
        metrics["theory_elab.summary.slowest_module_ms"] = round(
            max(mod_durations.values()), 3
        )
        metrics["memory_rss.theory_elab.max_module_maxrss_kib"] = max(mod_rss.values())
        raw_total = sum_public + sum_server + sum_private
        metrics["artifact_size.bundled_olean.public_bytes"] = sum_public
        metrics["artifact_size.bundled_olean_public.total_bytes"] = sum_public
        metrics["artifact_size.bundled_olean.anneal_public_bytes"] = sum_anneal_public
        metrics["artifact_size.bundled_olean.server_bytes"] = sum_server
        metrics["artifact_size.bundled_olean.private_bytes"] = sum_private
        metrics["artifact_size.bundled_olean.total_bytes"] = raw_total
        metrics["artifact_size.bundled_toolchain_raw.total_bytes"] = raw_total

    return metrics, rss_methods


def collect_binary_and_archive_sizes(
    *,
    tools: dict[str, Path | None],
    omnibus_archive: Path | None,
) -> dict[str, int]:
    """Collect exact `st_size` byte footprints for binaries and archives."""
    metrics: dict[str, int] = {}
    for tool_key, metric_id in (
        ("cli", "artifact_size.bin.cargo_anneal_bytes"),
        ("capture", "artifact_size.bin.anneal_rustc_capture_bytes"),
        ("auditor", "artifact_size.bin.anneal_audit_bytes"),
    ):
        path = tools.get(tool_key)
        if path is not None and path.is_file():
            metrics[metric_id] = path.stat().st_size
    if omnibus_archive is not None:
        resolved = omnibus_archive.resolve(strict=True)
        if resolved.is_file():
            metrics["artifact_size.archive.omnibus_tar_zst_bytes"] = (
                resolved.stat().st_size
            )
    return metrics


def collect_zerocopy_proofs(
    *,
    target_crate_root: Path | None = None,
    target_crates: Mapping[str, str | Path] | None = None,
    tools: dict[str, Path | None],
    timeout: float,
    time_bin: Path | None,
    measure_incremental: bool = True,
    generated_paths: set[Path] | None = None,
    rust_lines_by_unit: dict[str, int] | None = None,
    selected_units: set[str] | list[str] | tuple[str, ...] | None = None,
) -> tuple[dict[str, float | int], set[str]]:
    """Verify external `zerocopy` proofs against unmodified `zerocopy/src/`."""
    for req in ("cli", "capture", "sysroot", "lean"):
        if tools.get(req) is None:
            raise RuntimeError(
                f"missing `{req}` tool for `zerocopy_proofs` collection"
            )
    resolved_crates = (
        {"zerocopy": target_crate_root}
        if target_crate_root is not None
        else target_crates
    )
    zc_root = resolve_target_crate("zerocopy", resolved_crates)
    units = verify_zerocopy.discover_units(
        zc_root / "proofs",
        zc_root / "src",
        repo_root=zc_root.parent,
    )
    if selected_units is not None:
        sel_set = set(selected_units)
        units = [(u, r) for (u, r) in units if u.name in sel_set]
        if not units:
            raise RuntimeError(
                f"no zerocopy proof units matched {sorted(sel_set)}"
            )
    metrics: dict[str, float | int] = {}
    rss_methods: set[str] = set()
    suite_started = time.monotonic()
    verified_count = 0
    verified_functions_total = 0
    suite_total_sum_ms = 0.0
    suite_capture_sum_ms = 0.0
    suite_proof_audit_sum_ms = 0.0
    suite_audit_sub_sums: dict[str, float] = {}
    suite_proof_lines = 0
    suite_spec_lines = 0
    suite_rust_lines = 0
    all_units_have_rust_lines = True
    incr_candidate: tuple[int, str, Path, dict[str, Any]] | None = None

    prebuilt_dir = _discover_prebuilt_dir(tools["lean"])
    prebuilt_flags = ["--prebuilt-dir", str(prebuilt_dir)] if prebuilt_dir is not None else []

    with tempfile.TemporaryDirectory(prefix="anneal-perf-zc-") as tmp_str:
        tmp = Path(tmp_str)
        xdg = tmp / "xdg"
        xdg.mkdir(parents=True)
        env = os.environ.copy()
        env["XDG_CACHE_HOME"] = str(xdg)
        for unit_dir, request in units:
            meas, receipt = anneal_ci_lib.run_cargo_anneal_verify(
                cli=tools["cli"],
                request_path=unit_dir / "request.json",
                cwd=unit_dir,
                capture=tools["capture"],
                sysroot=tools["sysroot"],
                lean=tools["lean"],
                artifacts_dir=tmp / unit_dir.name,
                extra_flags=prebuilt_flags,
                env=env,
                timeout=timeout,
                runner=lambda cmd, cwd, env, timeout: run_measured_subprocess(
                    cmd, cwd=cwd, env=env, timeout=timeout, time_bin=time_bin
                ),
                label=unit_dir.name,
            )
            rss_methods.add(meas.rss_method)
            receipt = verify_zerocopy.validate_unit_receipt(
                unit_dir,
                meas.returncode,
                receipt,
                request,
                capture=tools["capture"],
                sysroot=tools["sysroot"],
                timeout=timeout,
            )
            verified_count += 1
            selected = receipt.get("selected", [])
            fn_count = len(selected) if isinstance(selected, list) else 0
            verified_functions_total += fn_count

            t = receipt.get("timing_ms", {})
            unit_total_ms = float(t.get("total", meas.elapsed_ms))
            unit_capture_ms = float(t.get("capture", 0.0))
            if "proof_and_audit" in t:
                unit_proof_audit_ms = float(t["proof_and_audit"])
            else:
                unit_proof_audit_ms = max(0.0, unit_total_ms - unit_capture_ms)
            suite_total_sum_ms += unit_total_ms
            suite_capture_sum_ms += unit_capture_ms
            suite_proof_audit_sum_ms += unit_proof_audit_ms

            unit_slug = re.sub(r"[^a-z0-9_-]+", "_", unit_dir.name.lower()).strip("_") or "unit"
            metrics[f"zerocopy_proofs.{unit_slug}.total_ms"] = round(unit_total_ms, 3)
            metrics[f"zerocopy_proofs.{unit_slug}.capture_ms"] = round(
                unit_capture_ms, 3
            )
            metrics[f"zerocopy_proofs.{unit_slug}.proof_audit_ms"] = round(
                unit_proof_audit_ms, 3
            )
            metrics[f"zerocopy_proofs.{unit_slug}.verified_functions_count"] = fn_count
            metrics[f"memory_rss.zerocopy_{unit_slug}.maxrss_kib"] = meas.maxrss_kib

            for sub_slug, sub_val in extract_audit_timing_ms(receipt).items():
                metrics[f"zerocopy_proofs.{unit_slug}.audit_{sub_slug}_ms"] = sub_val
                suite_audit_sub_sums[sub_slug] = (
                    suite_audit_sub_sums.get(sub_slug, 0.0) + sub_val
                )

            proof_loc, spec_loc = count_unit_lean_lines(
                unit_dir, request, generated_paths=generated_paths
            )
            suite_proof_lines += proof_loc
            suite_spec_lines += spec_loc
            metrics[f"zerocopy_proofs.{unit_slug}.proof_lines_count"] = proof_loc
            metrics[f"zerocopy_proofs.{unit_slug}.spec_lines_count"] = spec_loc

            unit_rust_loc: int | None = None
            if rust_lines_by_unit is not None and unit_dir.name in rust_lines_by_unit:
                unit_rust_loc = rust_lines_by_unit[unit_dir.name]
            if unit_rust_loc is not None and unit_rust_loc > 0:
                p_ratio, s_ratio = compute_proof_ratios(
                    authored_proof_lines=proof_loc,
                    spec_lines=spec_loc,
                    verified_rust_lines=unit_rust_loc,
                )
                metrics[f"zerocopy_proofs.{unit_slug}.proof_to_rust_ratio"] = p_ratio
                metrics[f"zerocopy_proofs.{unit_slug}.spec_to_rust_ratio"] = s_ratio
                suite_rust_lines += unit_rust_loc
            else:
                all_units_have_rust_lines = False

            cand_key = (fn_count if fn_count > 0 else 10**9, unit_dir.name)
            if incr_candidate is None or cand_key < incr_candidate[:2]:
                incr_candidate = (cand_key[0], cand_key[1], unit_dir, request)

        suite_elapsed_ms = (time.monotonic() - suite_started) * 1000.0

        # Measure T_incr (warm incremental 1-unit time) against the warmed XDG
        # cache by re-verifying the smallest verified unit once after the suite.
        if measure_incremental and incr_candidate is not None:
            _, _, incr_unit_dir, incr_request = incr_candidate
            incr_meas, incr_receipt = anneal_ci_lib.run_cargo_anneal_verify(
                cli=tools["cli"],
                request_path=incr_unit_dir / "request.json",
                cwd=incr_unit_dir,
                capture=tools["capture"],
                sysroot=tools["sysroot"],
                lean=tools["lean"],
                artifacts_dir=tmp / f"{incr_unit_dir.name}-incr",
                extra_flags=prebuilt_flags,
                env=env,
                timeout=timeout,
                runner=lambda cmd, cwd, env, timeout: run_measured_subprocess(
                    cmd, cwd=cwd, env=env, timeout=timeout, time_bin=time_bin
                ),
                label=f"{incr_unit_dir.name} (warm incr)",
            )
            rss_methods.add(incr_meas.rss_method)
            incr_receipt = verify_zerocopy.validate_unit_receipt(
                incr_unit_dir,
                incr_meas.returncode,
                incr_receipt,
                incr_request,
                capture=tools["capture"],
                sysroot=tools["sysroot"],
                timeout=timeout,
            )
            incr_t = incr_receipt.get("timing_ms", {})
            metrics["zerocopy_proofs.suite.t_incr_ms"] = round(
                float(incr_t.get("total", incr_meas.elapsed_ms)), 3
            )

    metrics["zerocopy_proofs.suite.total_ms"] = round(suite_elapsed_ms, 3)
    metrics["zerocopy_proofs.suite.capture_ms"] = round(suite_capture_sum_ms, 3)
    metrics["zerocopy_proofs.suite.proof_audit_ms"] = round(
        suite_proof_audit_sum_ms, 3
    )
    metrics["zerocopy_proofs.suite.verified_units_count"] = verified_count
    metrics["zerocopy_proofs.suite.verified_functions_count"] = verified_functions_total
    if verified_functions_total > 0:
        metrics["zerocopy_proofs.suite.t_batch_ms_per_fn"] = round(
            suite_total_sum_ms / verified_functions_total, 3
        )
        metrics["zerocopy_proofs.suite.t_proof_ms_per_fn"] = round(
            suite_proof_audit_sum_ms / verified_functions_total, 3
        )
    for sub_slug, sub_total in sorted(suite_audit_sub_sums.items()):
        metrics[f"zerocopy_proofs.suite.audit_{sub_slug}_ms"] = round(sub_total, 3)
    metrics["zerocopy_proofs.suite.proof_lines_count"] = suite_proof_lines
    metrics["zerocopy_proofs.suite.spec_lines_count"] = suite_spec_lines
    if verified_count > 0 and all_units_have_rust_lines and suite_rust_lines > 0:
        suite_p_ratio, suite_s_ratio = compute_proof_ratios(
            authored_proof_lines=suite_proof_lines,
            spec_lines=suite_spec_lines,
            verified_rust_lines=suite_rust_lines,
        )
        metrics["zerocopy_proofs.suite.proof_to_rust_ratio"] = suite_p_ratio
        metrics["zerocopy_proofs.suite.spec_to_rust_ratio"] = suite_s_ratio
    return metrics, rss_methods


def _read_target_pins(anneal_root: Path) -> dict[str, str]:
    """Read pinned target crate revisions from `ci/pins/*.json`."""
    pins_dir = anneal_root / "ci" / "pins"
    if not pins_dir.is_dir():
        return {}
    out: dict[str, str] = {}
    for pin_file in sorted(pins_dir.glob("*.json")):
        if pin_file.is_symlink() or not pin_file.is_file():
            continue
        try:
            data = json.loads(pin_file.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        rev = data.get("revision")
        if not isinstance(rev, str) or not rev:
            continue
        stem = pin_file.stem
        crate_name = "zerocopy" if stem == "zerocopy-dogfood" else stem.replace("-", "_")
        out[crate_name] = rev[:12]
    return out


_ALLOWED_PYTHON_PATHS: frozenset[str] = frozenset({
    "/usr/bin/python3",
    "/usr/local/bin/python3",
})


def _is_allowed_python_token(tok0: str) -> bool:
    """Return True iff `tok0` names `python3`, `sys.executable`, or a system python3."""
    if tok0 == "python3":
        return True
    if sys.executable and tok0 == sys.executable:
        return True
    if tok0 in _ALLOWED_PYTHON_PATHS:
        cand = Path(tok0)
        if not cand.is_symlink():
            return cand.is_file()
        try:
            resolved = cand.resolve(strict=True)
        except OSError:
            return False
        return (
            resolved.parent in {Path("/usr/bin"), Path("/usr/local/bin")}
            and resolved.name.startswith("python3")
            and resolved.is_file()
        )
    return False


def validate_exec_adapter_command(
    adapter: str,
    repo_root: Path,
    *,
    suite_id: str = "<unknown>",
) -> list[str]:
    """Validate an `exec:` adapter command strictly inside `repo_root/ci/`."""
    if not adapter.startswith("exec:"):
        raise ValidationError(
            f"adapter in suite {suite_id!r} must start with 'exec:'"
        )
    cmd_tpl = adapter[len("exec:") :].strip()
    if not cmd_tpl:
        raise ValidationError(f"empty exec adapter in suite {suite_id!r}")
    try:
        tokens = shlex.split(cmd_tpl)
    except ValueError as exc:
        raise ValidationError(
            f"malformed exec adapter command in suite {suite_id!r}: {exc}"
        ) from exc
    if not tokens:
        raise ValidationError(f"empty exec adapter in suite {suite_id!r}")

    repo_abs = repo_root.resolve(strict=True)
    ci_abs = (repo_abs / "ci").resolve(strict=True)
    tok0 = tokens[0]
    tok0_path = Path(tok0)
    is_python = _is_allowed_python_token(tok0)
    if is_python:
        idx = 1
        while idx < len(tokens) and tokens[idx].startswith("-"):
            flag = tokens[idx]
            if flag not in ("-I", "-B"):
                raise ValidationError(
                    f"disallowed python flag {flag!r} in exec adapter of "
                    f"suite {suite_id!r}; only -I and -B are permitted"
                )
            idx += 1
        if idx >= len(tokens):
            raise ValidationError(
                f"python3 exec adapter in suite {suite_id!r} requires a script path in ci/"
            )
        script_tok = tokens[idx]
        if script_tok == "-" or Path(script_tok).is_absolute():
            raise ValidationError(
                f"exec adapter script {script_tok!r} in suite {suite_id!r} must be relative inside ci/"
            )
        script_cand = repo_abs / script_tok
        ensure_not_symlink(script_cand, f"adapter script {script_tok}")
        try:
            script_abs = script_cand.resolve(strict=True)
        except OSError as exc:
            raise ValidationError(
                f"missing exec adapter script {script_tok!r} in suite {suite_id!r}"
            ) from exc
        if (
            not script_abs.is_relative_to(ci_abs)
            or not script_abs.is_file()
            or script_abs.suffix != ".py"
        ):
            raise ValidationError(
                f"exec adapter script {script_tok!r} in suite {suite_id!r} "
                "must be an existing regular .py file inside ci/"
            )
    else:
        if tok0_path.is_absolute() or "/" not in tok0:
            raise ValidationError(
                f"exec adapter command {tok0!r} in suite {suite_id!r} must "
                "use python3 (-I/-B) or a relative script inside ci/"
            )
        script_cand = repo_abs / tok0
        ensure_not_symlink(script_cand, f"adapter script {tok0}")
        try:
            script_abs = script_cand.resolve(strict=True)
        except OSError as exc:
            raise ValidationError(
                f"missing exec adapter script {tok0!r} in suite {suite_id!r}"
            ) from exc
        if not script_abs.is_relative_to(ci_abs) or not script_abs.is_file():
            raise ValidationError(
                f"exec adapter script {tok0!r} in suite {suite_id!r} "
                "must be an existing regular file inside ci/"
            )
    return tokens


def _run_exec_adapter(
    suite_id: str,
    sdef: Mapping[str, Any],
    *,
    anneal_root: Path,
    git_repo: Path,
    smoke: bool,
    tools: Mapping[str, Path | None],
    timeout: float,
    commit_meta: Mapping[str, Any] | None = None,
) -> tuple[dict[str, Any], dict[str, dict[str, Any]], dict[str, Any]]:
    """Run an `exec:<cmd>` adapter safely and return `(metrics, descs, receipt_refs)`."""
    adapter = str(sdef["adapter"])
    base_tokens = validate_exec_adapter_command(
        adapter, anneal_root, suite_id=suite_id
    )
    if base_tokens and _is_allowed_python_token(base_tokens[0]) and sys.executable:
        base_tokens = [sys.executable, *base_tokens[1:]]
    cmd_tpl = adapter[len("exec:") :].strip()
    env = anneal_ci_lib.strip_actions_env(os.environ, include_oidc=True)
    if tools.get("capture") is not None:
        env["ANNEAL_CAPTURE"] = str(tools["capture"])
        env["ANNEAL_CAPTURE_BIN"] = str(tools["capture"])
    if tools.get("lean") is not None:
        env["ANNEAL_LEAN"] = str(tools["lean"])
        env["ANNEAL_LEAN_BIN"] = str(tools["lean"])
    if tools.get("sysroot") is not None:
        env["ANNEAL_SYSROOT"] = str(tools["sysroot"])
    if tools.get("install_root") is not None:
        env["ANNEAL_TEST_INSTALL_ROOT"] = str(tools["install_root"])
    env["ANNEAL_GIT_REPO"] = str(git_repo)

    with tempfile.TemporaryDirectory(prefix=f"anneal-adapter-{suite_id}-") as tmp_str:
        out_json = Path(tmp_str) / "adapter_out.json"
        tokens = [
            str(out_json) if tok == "{out_json}" else tok
            for tok in base_tokens
        ]
        if "{out_json}" not in cmd_tpl and str(out_json) not in tokens:
            tokens.extend(["--out-json", str(out_json)])
        if suite_id == "differential_oracle":
            diff_bin = anneal_root / "target" / "release" / "anneal-diff"
            if diff_bin.is_file() and "--anneal-diff-bin" not in tokens:
                tokens.extend(["--anneal-diff-bin", str(diff_bin)])
            if commit_meta is not None:
                if "--commit-sha" not in tokens and "--commit-unix-ts" not in tokens:
                    tokens.extend(
                        [
                            "--commit-sha",
                            str(commit_meta["sha"]),
                            "--commit-unix-ts",
                            str(commit_meta["unix_ts"]),
                        ]
                    )
                if "--branch" not in tokens and commit_meta.get("branch"):
                    tokens.extend(["--branch", str(commit_meta["branch"])])
        if smoke:
            tokens.extend(str(a) for a in sdef.get("smoke_args", ()))
        suite_timeout = sdef.get("timeout_secs")
        eff_timeout = (
            max(float(timeout), float(suite_timeout))
            if (
                suite_timeout is not None
                and _is_finite_nonneg_number(suite_timeout)
                and float(suite_timeout) > 0.0
            )
            else float(timeout)
        )
        timed_out = False
        os_error = False
        returncode: int | None = None
        out_bytes = b""
        err_bytes = b""
        try:
            proc = subprocess.Popen(
                tokens,
                cwd=anneal_root,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                start_new_session=True,
            )
        except OSError as exc:
            os_error = True
            err_bytes = str(exc).encode("utf-8", errors="replace")
            proc = None
        if proc is not None:
            try:
                out_bytes, err_bytes = proc.communicate(timeout=eff_timeout)
                returncode = proc.returncode
            except subprocess.TimeoutExpired as exc:
                timed_out = True
                if isinstance(exc.stdout, bytes):
                    out_bytes = exc.stdout
                if isinstance(exc.stderr, bytes):
                    err_bytes = exc.stderr
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    tail_out, tail_err = proc.communicate(timeout=2.0)
                    out_bytes += tail_out or b""
                    err_bytes += tail_err or b""
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    tail_out, tail_err = proc.communicate()
                    out_bytes += tail_out or b""
                    err_bytes += tail_err or b""
            except OSError as exc:
                os_error = True
                err_bytes += str(exc).encode("utf-8", errors="replace")

        def _emit_diag(status_label: str) -> None:
            out_txt = out_bytes.decode("utf-8", errors="replace")[-4096:]
            err_txt = err_bytes.decode("utf-8", errors="replace")[-4096:]
            if out_txt or err_txt:
                print(
                    f"::group::Perf suite adapter output ({suite_id}, "
                    f"status={status_label}, rc={returncode})",
                    file=sys.stderr,
                )
                if out_txt:
                    print(f"[stdout tail]\n{out_txt}", file=sys.stderr)
                if err_txt:
                    print(f"[stderr tail]\n{err_txt}", file=sys.stderr)
                print("::endgroup::", file=sys.stderr)

        status_meta: dict[str, Any] = {
            "status": (
                "adapter_error"
                if os_error
                else (
                    "timeout"
                    if timed_out
                    else ("ok" if returncode == 0 else "nonzero_exit")
                )
            ),
            "returncode": returncode,
            "timeout_secs": eff_timeout,
        }
        if status_meta["status"] != "ok":
            _emit_diag(status_meta["status"])
        if os_error:
            status_meta["error"] = "spawn_failed"
            return {}, {}, status_meta
        if out_json.is_symlink():
            status_meta["error"] = "symlink_output"
            if status_meta["status"] == "ok":
                _emit_diag("invalid_output")
            return {}, {}, status_meta
        if not out_json.is_file():
            if status_meta["status"] == "ok":
                status_meta["status"] = "missing_output"
                _emit_diag("missing_output")
            status_meta["error"] = "missing_output"
            return {}, {}, status_meta
        try:
            payload = json.loads(out_json.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            if status_meta["status"] == "ok":
                status_meta["status"] = "invalid_output"
                _emit_diag("invalid_output")
            status_meta["error"] = "invalid_json"
            return {}, {}, status_meta

    if not isinstance(payload, dict):
        if status_meta["status"] == "ok":
            status_meta["status"] = "invalid_output"
        status_meta["error"] = "non_object_output"
        return {}, {}, status_meta
    schema = payload.get("schema")
    if schema in SUPPORTED_RECORD_SCHEMAS:
        raw_m = payload.get("metrics")
        raw_d = payload.get("metric_descriptors")
        raw_r = payload.get("receipt_refs")
        if not isinstance(raw_m, dict):
            if status_meta["status"] == "ok":
                status_meta["status"] = "invalid_output"
            status_meta["error"] = "invalid_metrics"
            return {}, {}, status_meta
        metrics = dict(raw_m)
        descs = dict(raw_d) if isinstance(raw_d, dict) else {}
        refs = dict(raw_r) if isinstance(raw_r, dict) else {}
        refs.update(status_meta)
        return metrics, descs, refs
    if schema == "anneal-bench-adapter-output/v1" or "metrics" in payload:
        raw_m = payload.get("metrics")
        raw_d = payload.get("descriptors")
        raw_r = payload.get("receipt_ref")
        if not isinstance(raw_m, dict):
            if status_meta["status"] == "ok":
                status_meta["status"] = "invalid_output"
            status_meta["error"] = "invalid_metrics"
            return {}, {}, status_meta
        metrics = dict(raw_m)
        descs = dict(raw_d) if isinstance(raw_d, dict) else {}
        merged_refs = dict(raw_r) if isinstance(raw_r, dict) else {}
        merged_refs.update(status_meta)
        return metrics, descs, merged_refs
    if status_meta["status"] == "ok":
        status_meta["status"] = "invalid_output"
    status_meta["error"] = "unsupported_schema"
    return {}, {}, status_meta


def _validate_exec_adapter_payload(
    suite_id: str,
    sdef: Mapping[str, Any],
    adapter_metrics: Mapping[str, Any],
    adapter_descs: Mapping[str, Any],
    *,
    suites_cfg: dict[str, Any],
) -> None:
    """Validate one exec-adapter's metrics and descriptors in isolation."""
    if adapter_descs:
        for mid, entry in adapter_descs.items():
            if not is_valid_metric_id(mid):
                raise ValidationError(f"invalid descriptor metric ID: {mid!r}")
            if not isinstance(entry, dict) or not entry.get("unit"):
                raise ValidationError(f"descriptor for {mid!r} needs unit")
            if entry.get("direction") not in VALID_DIRECTIONS:
                raise ValidationError(
                    f"invalid descriptor direction for {mid!r}: {entry.get('direction')!r}"
                )
            if entry.get("signal_class") not in VALID_SIGNAL_CLASSES:
                raise ValidationError(
                    f"invalid descriptor signal_class for {mid!r}: {entry.get('signal_class')!r}"
                )
            if entry.get("display_tier") not in VALID_DISPLAY_TIERS:
                raise ValidationError(
                    f"invalid descriptor display_tier for {mid!r}: {entry.get('display_tier')!r}"
                )
            if "suite" in entry and entry["suite"] is not None:
                validate_suite_id(entry["suite"])
            if "zone" in entry and entry["zone"] != "z2-public":
                raise ValidationError(
                    f"invalid descriptor zone for {mid!r}: {entry['zone']!r}"
                )
            hit = _resolve_suite_match(mid, suites_cfg)
            if hit is not None:
                base_desc = _descriptor_from_suite_template(mid, *hit)
                for skey in (
                    "unit",
                    "direction",
                    "signal_class",
                    "deterministic",
                    "zone",
                ):
                    if skey in entry and entry[skey] != base_desc.get(skey):
                        raise ValidationError(
                            f"suite {suite_id!r} descriptor for {mid!r} "
                            f"conflicts with manifest {skey}: "
                            f"{entry[skey]!r} != {base_desc.get(skey)!r}"
                        )
    allowed_prefixes = allowed_metric_prefixes(suites_cfg)
    owned_prefixes = tuple(
        str(p) for p in sdef.get("metric_prefixes", ()) if isinstance(p, str) and p
    )
    stub_rec: dict[str, Any] = {"metric_descriptors": dict(adapter_descs)}
    for metric_id, val in adapter_metrics.items():
        if not is_valid_metric_id(metric_id):
            raise ValidationError(
                f"suite {suite_id!r} emitted invalid metric ID: {metric_id!r}"
            )
        category = metric_id.split(".", 1)[0]
        if category not in allowed_prefixes:
            raise ValidationError(
                f"suite {suite_id!r} emitted unknown category {category!r}"
            )
        if owned_prefixes and not any(
            metric_id.startswith(p) for p in owned_prefixes
        ):
            raise ValidationError(
                f"suite {suite_id!r} emitted out-of-prefix metric {metric_id!r}"
            )
        if _is_enum_metric(metric_id, record=stub_rec, suites_cfg=suites_cfg):
            if not (isinstance(val, str) and val):
                raise ValidationError(
                    f"suite {suite_id!r} enum metric {metric_id!r} invalid: {val!r}"
                )
        elif not _is_finite_nonneg_number(val):
            raise ValidationError(
                f"suite {suite_id!r} metric {metric_id!r} invalid value: {val!r}"
            )
        describe_metric(
            metric_id,
            suites_cfg=suites_cfg,
            record_descriptors=adapter_descs or None,
        )


def collect_record(
    *,
    anneal_root: Path,
    git_repo: Path | None = None,
    target_crates: Mapping[str, str | Path] | None = None,
    profile: str,
    categories: set[str] | None = None,
    modules: list[str] | None = None,
    suites: list[str] | None = None,
    cadence: str | None = None,
    smoke: bool = False,
    verify_repeats: int = 3,
    cold_no_cache_repeats: int = 1,
    tools: dict[str, Path | None] | None = None,
    omnibus_archive: Path | None = None,
    branch_override: str | None = None,
    timeout: float = 600.0,
    time_bin: Path | None = DEFAULT_TIME_BIN,
    suites_cfg: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Collect one complete validated `anneal-perf-record/v2` object."""
    effective_cats = set(COLLECTABLE_CATEGORIES) if categories is None else set(categories)
    zerocopy_root: Path | None = None
    if suites is None and cadence is None:
        _validate_collect_categories(effective_cats)
        if "zerocopy_proofs" in effective_cats:
            zerocopy_root = resolve_target_crate("zerocopy", target_crates)
    resolved_git_repo = anneal_root if git_repo is None else git_repo
    commit_meta = _read_git_commit_metadata(resolved_git_repo, branch_override)
    resolved_tools = tools or {}
    cfg = (
        resolve_suites_cfg(anneal_root=anneal_root)
        if suites_cfg is None
        else suites_cfg
    )

    metrics: dict[str, Any] = {}
    metric_descriptors: dict[str, dict[str, Any]] = {}
    receipt_refs: dict[str, Any] = {"provenance_tag": "real_measurement"}
    rss_methods: set[str] = set()
    suites_run: list[str] = []

    selected_suites: list[str] = []
    if suites is not None or cadence is not None:
        if cfg is None:
            raise ValidationError("suites manifest missing for --suite/--cadence collection")
        all_suites = cfg["suites"]
        if suites is not None:
            for sid in suites:
                if sid not in all_suites:
                    raise ValidationError(f"unknown suite {sid!r}")
                selected_suites.append(sid)
        else:
            for sid, sdef in all_suites.items():
                if (
                    cadence in sdef.get("cadence", ())
                    and sdef.get("adapter") != "manual:external"
                    and not sdef.get("retired")
                ):
                    selected_suites.append(sid)
        if not selected_suites:
            raise ValidationError("no runnable suites matched selection")
    elif cfg is not None:
        # Derive suites_run labels matching selected legacy categories.
        cat_to_suite = {
            "verify": "verify_scalar",
            "zerocopy_proofs": "zerocopy_proofs",
            "theory_elab": "theory_elab",
            "artifact_size": "artifact_footprints",
        }
        selected_suites = [
            cat_to_suite[c] for c in COLLECTABLE_CATEGORIES if c in effective_cats and c in cat_to_suite
        ]

    if suites is not None or cadence is not None:
        assert cfg is not None
        for sid in selected_suites:
            sdef = cfg["suites"][sid]
            adapter = str(sdef.get("adapter", ""))
            if adapter == "builtin:collect_verify_scalar":
                v_rep = 1 if smoke else verify_repeats
                c_rep = 0 if smoke else cold_no_cache_repeats
                v_m, v_rss = collect_verify_scalar(
                    anneal_root=anneal_root,
                    tools=resolved_tools,
                    verify_repeats=v_rep,
                    cold_no_cache_repeats=c_rep,
                    timeout=timeout,
                    time_bin=time_bin,
                )
                metrics.update(v_m)
                rss_methods.update(v_rss)
            elif adapter == "builtin:collect_theory_and_oleans":
                if resolved_tools.get("lean") is None:
                    raise RuntimeError("missing `--lean` executable for theory_elab")
                sel_mods = ["Trusted"] if smoke and modules is None else modules
                t_m, t_rss = collect_theory_and_oleans(
                    anneal_root=anneal_root,
                    lean_bin=resolved_tools["lean"],
                    selected_modules=sel_mods,
                    timeout=timeout,
                    time_bin=time_bin,
                )
                metrics.update(t_m)
                rss_methods.update(t_rss)
            elif adapter == "builtin:collect_binary_and_archive_sizes":
                metrics.update(
                    collect_binary_and_archive_sizes(
                        tools=resolved_tools, omnibus_archive=omnibus_archive
                    )
                )
            elif adapter == "builtin:collect_zerocopy_proofs":
                unit_filter: list[str] | None = None
                if smoke:
                    smoke_toks = [str(a) for a in sdef.get("smoke_args", ())]
                    parsed_units: list[str] = []
                    u_idx = 0
                    while u_idx < len(smoke_toks):
                        tok = smoke_toks[u_idx]
                        if tok == "--unit" and u_idx + 1 < len(smoke_toks):
                            parsed_units.append(smoke_toks[u_idx + 1])
                            u_idx += 2
                        elif tok.startswith("--unit="):
                            parsed_units.append(tok.split("=", 1)[1])
                            u_idx += 1
                        else:
                            u_idx += 1
                    unit_filter = parsed_units or ["01_usize_pointer_metadata"]
                z_m, z_rss = collect_zerocopy_proofs(
                    target_crates=target_crates,
                    tools=resolved_tools,
                    timeout=timeout,
                    time_bin=time_bin,
                    selected_units=unit_filter,
                )
                metrics.update(z_m)
                rss_methods.update(z_rss)
            elif adapter.startswith("exec:"):
                e_m, e_descs, e_refs = _run_exec_adapter(
                    sid,
                    sdef,
                    anneal_root=anneal_root,
                    git_repo=resolved_git_repo,
                    smoke=smoke,
                    tools=resolved_tools,
                    timeout=timeout,
                    commit_meta=commit_meta,
                )
                if e_m or e_descs:
                    try:
                        _validate_exec_adapter_payload(
                            sid, sdef, e_m, e_descs, suites_cfg=cfg
                        )
                    except ValidationError:
                        e_m = {}
                        e_descs = {}
                        e_refs = dict(e_refs)
                        e_refs["status"] = "invalid_output"
                        e_refs["error"] = "invalid_adapter_payload"
                metrics.update(e_m)
                metric_descriptors.update(e_descs)
                if e_refs:
                    receipt_refs.setdefault("adapters", {})[sid] = dict(e_refs)
                    if e_refs.get("status") != "ok":
                        print(
                            f"::warning title=Perf suite adapter failure::"
                            f"suite={sid} status={e_refs.get('status')} "
                            f"returncode={e_refs.get('returncode')} "
                            f"error={e_refs.get('error', 'none')}",
                            file=sys.stderr,
                        )
                if e_m or e_refs.get("status") == "ok":
                    suites_run.append(sid)
                continue
            else:
                raise ValidationError(
                    f"suite {sid!r} adapter {adapter!r} cannot run via collect"
                )
            suites_run.append(sid)
    else:
        if "verify" in effective_cats:
            v_metrics, v_rss = collect_verify_scalar(
                anneal_root=anneal_root,
                tools=resolved_tools,
                verify_repeats=verify_repeats,
                cold_no_cache_repeats=cold_no_cache_repeats,
                timeout=timeout,
                time_bin=time_bin,
            )
            metrics.update(v_metrics)
            rss_methods.update(v_rss)

        if "theory_elab" in effective_cats or (
            "artifact_size" in effective_cats and resolved_tools.get("lean") is not None
        ):
            if resolved_tools.get("lean") is None:
                raise RuntimeError("missing `--lean` executable for theory_elab")
            t_metrics, t_rss = collect_theory_and_oleans(
                anneal_root=anneal_root,
                lean_bin=resolved_tools["lean"],
                selected_modules=modules,
                timeout=timeout,
                time_bin=time_bin,
            )
            for k, v in t_metrics.items():
                cat = k.split(".", 1)[0]
                if cat in effective_cats:
                    metrics[k] = v
            if "theory_elab" in effective_cats or "memory_rss" in effective_cats:
                rss_methods.update(t_rss)

        if "artifact_size" in effective_cats:
            metrics.update(
                collect_binary_and_archive_sizes(
                    tools=resolved_tools, omnibus_archive=omnibus_archive
                )
            )

        if "zerocopy_proofs" in effective_cats:
            z_metrics, z_rss = collect_zerocopy_proofs(
                target_crate_root=zerocopy_root,
                target_crates=target_crates,
                tools=resolved_tools,
                timeout=timeout,
                time_bin=time_bin,
            )
            for k, v in z_metrics.items():
                cat = k.split(".", 1)[0]
                if cat in effective_cats:
                    metrics[k] = v
            rss_methods.update(z_rss)
        suites_run = selected_suites or [
            c for c in sorted(effective_cats) if c != "memory_rss"
        ]

    if not metrics:
        raise RuntimeError("collected zero metrics")

    lean_ver = "unknown"
    if resolved_tools.get("lean") is not None:
        raw_lean = _read_tool_version([str(resolved_tools["lean"]), "--version"], "unknown")
        m = re.search(r"version\s+([0-9]+\.[0-9]+\.[0-9]+[^\s,]*)", raw_lean)
        lean_ver = m.group(1) if m else raw_lean

    rustc_ver = "unknown"
    if resolved_tools.get("sysroot") is not None:
        rustc_bin = resolved_tools["sysroot"] / "bin/rustc"
        if rustc_bin.is_file():
            rustc_ver = _read_tool_version([str(rustc_bin), "--version"], "unknown")
    if rustc_ver == "unknown":
        rustc_ver = _read_tool_version(
            ["rustup", "run", "nightly-2026-05-31", "rustc", "--version"], "unknown"
        )

    rss_method = "fallback_wait4" if "fallback_wait4" in rss_methods else "usr_bin_time"
    record: dict[str, Any] = {
        "schema": RECORD_SCHEMA_V2,
        "zone": "z2-public",
        "commit": commit_meta,
        "environment": {
            "profile": profile,
            "runner_class": "shared_cloud",
            "os": platform.system() or "Linux",
            "arch": platform.machine() or "x86_64",
            "cpu_model": _read_linux_cpu_model(),
            "vcpu_count": max(1, os.cpu_count() or 1),
            "ram_total_kib": _read_linux_ram_kib(),
            "lean_version": lean_ver,
            "rustc_version": rustc_ver,
            "target_pins": _read_target_pins(anneal_root),
        },
        "sampling": {
            "verify_repeats": max(1, verify_repeats),
            "aggregation": "median",
            "rss_method": rss_method,
        },
        "suites_run": suites_run or ["verify_scalar"],
        "metrics": dict(sorted(metrics.items())),
        "receipt_refs": receipt_refs,
    }
    if metric_descriptors:
        record["metric_descriptors"] = dict(sorted(metric_descriptors.items()))
    return validate_record(record, suites_cfg=cfg)


def _rule_matches_metric(rule: dict[str, Any], metric_id: str) -> bool:
    if "metric" in rule:
        return metric_id == rule["metric"]
    return fnmatch.fnmatchcase(metric_id, rule["pattern"])


def _has_budget_or_ratchet(
    budgets_cfg: dict[str, Any] | None,
    metric_id: str,
    *,
    exact_only: bool = False,
) -> bool:
    if budgets_cfg is None:
        return False
    for rule in budgets_cfg.get("budgets", ()):
        if exact_only:
            if rule.get("metric") == metric_id:
                return True
        elif _rule_matches_metric(rule, metric_id):
            return True
    for ratchet in budgets_cfg.get("ratchets", ()):
        if ratchet.get("metric") == metric_id:
            return True
    return False


def _rule_skips_max_value_for_metric(
    rule: Mapping[str, Any], metric_id: str
) -> bool:
    """Return True if Band-1 `max_value` is waived by `ratcheted_exemptions` or unit waiver."""
    exemptions = rule.get("ratcheted_exemptions")
    if isinstance(exemptions, (list, tuple, set, frozenset)) and metric_id in exemptions:
        return True
    waived = rule.get("legacy_waived_units")
    if isinstance(waived, (list, tuple, set, frozenset)):
        parts = metric_id.split(".")
        if len(parts) >= 3 and parts[0] == "zerocopy_proofs":
            unit_slug = parts[1]
            if any(
                unit_slug == str(w) or unit_slug.startswith(f"{w}_")
                for w in waived
            ):
                return True
    return False


def budget_bounds_for_metric(
    budgets_cfg: dict[str, Any], metric_id: str
) -> tuple[float | None, float | None]:
    """Return tightest `(budget_min, budget_max)` matching `metric_id`."""
    min_val: float | None = None
    max_val: float | None = None
    for rule in budgets_cfg.get("budgets", ()):
        if not _rule_matches_metric(rule, metric_id):
            continue
        if "max_value" in rule and not _rule_skips_max_value_for_metric(
            rule, metric_id
        ):
            gf = rule.get("grandfathered_public_evaluators")
            if isinstance(gf, Mapping) and metric_id in gf:
                v = float(gf[metric_id])
            else:
                v = float(rule["max_value"])
            max_val = v if max_val is None else min(max_val, v)
        if "min_value" in rule:
            v = float(rule["min_value"])
            min_val = v if min_val is None else max(min_val, v)
    return min_val, max_val


def ratchet_bound_for_metric(
    budgets_cfg: dict[str, Any] | None, metric_id: str
) -> dict[str, Any] | None:
    """Return Band-2 downward ratchet entry matching `metric_id`, if any."""
    if budgets_cfg is None:
        return None
    for ratchet in budgets_cfg.get("ratchets", ()):
        if ratchet.get("metric") == metric_id:
            cap = float(ratchet["current_cap"])
            tol_pct = float(ratchet["tolerance_pct"])
            return {
                "metric": metric_id,
                "current_cap": cap,
                "target_cap": float(ratchet["target_cap"]),
                "tolerance_pct": tol_pct,
                "effective_cap": cap * (1.0 + tol_pct / 100.0),
                "debt_metric": bool(ratchet.get("debt_metric", False)),
            }
    return None


def regression_rules_for_metric(
    budgets_cfg: dict[str, Any], metric_id: str
) -> list[dict[str, Any]]:
    """Return all budget rules defining `max_regression_vs_trailing_median` for `metric_id`."""
    return [
        rule
        for rule in budgets_cfg.get("budgets", ())
        if _rule_matches_metric(rule, metric_id)
        and "max_regression_vs_trailing_median" in rule
    ]


def _allowed_values_for_metric(
    budgets_cfg: dict[str, Any], metric_id: str
) -> list[str] | None:
    for rule in budgets_cfg.get("budgets", ()):
        if _rule_matches_metric(rule, metric_id) and "allowed_values" in rule:
            return list(rule["allowed_values"])
    return None


def evaluate_budgets_with_diagnostics(
    record: dict[str, Any],
    budgets_cfg: dict[str, Any],
    *,
    history: list[dict[str, Any]] | None = None,
    suites_cfg: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Evaluate Band-1/2 ceilings, enum bounds, ratchets, and regression rules."""
    validate_record(record, suites_cfg=suites_cfg)
    rolling = dict(DEFAULT_ROLLING_POLICY)
    rolling.update(budgets_cfg.get("rolling", {}))

    same_sku_history: list[dict[str, Any]] = []
    if history is not None:
        target_profile = record["environment"]["profile"]
        target_cpu = record["environment"]["cpu_model"]
        # Filter (rather than breaking on the first mismatch) to records with
        # the same profile and CPU model: hosted CI runners alternate CPU SKUs
        # frequently, so requiring contiguity would starve same-SKU baselines.
        same_sku_history = [
            r
            for r in history
            if r["environment"]["profile"] == target_profile
            and r["environment"]["cpu_model"] == target_cpu
            and r["commit"]["sha"] != record["commit"]["sha"]
        ]

    violations: list[dict[str, Any]] = []
    skipped_regression_gates: list[dict[str, Any]] = []
    for metric_id, raw_val in sorted(record["metrics"].items()):
        allowed_vals = _allowed_values_for_metric(budgets_cfg, metric_id)
        if allowed_vals is not None:
            if not isinstance(raw_val, str) or raw_val not in allowed_vals:
                violations.append(
                    {
                        "metric": metric_id,
                        "kind": "allowed_values",
                        "value": raw_val,
                        "limit": allowed_vals,
                    }
                )
            continue
        if isinstance(raw_val, str):
            continue

        val = float(raw_val)
        min_val, max_val = budget_bounds_for_metric(budgets_cfg, metric_id)
        if max_val is not None and val > max_val:
            violations.append(
                {
                    "metric": metric_id,
                    "kind": "max_value",
                    "value": val,
                    "limit": max_val,
                }
            )
        if min_val is not None and val < min_val:
            violations.append(
                {
                    "metric": metric_id,
                    "kind": "min_value",
                    "value": val,
                    "limit": min_val,
                }
            )
        ratchet = ratchet_bound_for_metric(budgets_cfg, metric_id)
        if ratchet is not None and val > ratchet["effective_cap"] + 1.0e-12:
            violations.append(
                {
                    "metric": metric_id,
                    "kind": "ratchet_cap",
                    "value": val,
                    "limit": ratchet["effective_cap"],
                    "current_cap": ratchet["current_cap"],
                    "target_cap": ratchet["target_cap"],
                    "tolerance_pct": ratchet["tolerance_pct"],
                }
            )

        for rule in regression_rules_for_metric(budgets_cfg, metric_id):
            rule_window = int(rule.get("window", rolling["window"]))
            rule_min_history = int(rule.get("min_history", rolling["min_history"]))
            if history is None:
                skipped_regression_gates.append(
                    {
                        "metric": metric_id,
                        "kind": "max_regression_vs_trailing_median",
                        "reason": "no_history",
                        "history_count": 0,
                        "min_history": rule_min_history,
                    }
                )
                continue
            cnt_metric = rule.get("min_count_metric")
            min_cnt_val = rule.get("min_count_value")
            if cnt_metric is not None and min_cnt_val is not None:
                if cnt_metric not in record["metrics"]:
                    skipped_regression_gates.append(
                        {
                            "metric": metric_id,
                            "kind": "max_regression_vs_trailing_median",
                            "reason": "missing_min_count_metric",
                            "count_metric": cnt_metric,
                            "min_count_value": float(min_cnt_val),
                        }
                    )
                    continue
                if float(record["metrics"][cnt_metric]) < float(min_cnt_val):
                    skipped_regression_gates.append(
                        {
                            "metric": metric_id,
                            "kind": "max_regression_vs_trailing_median",
                            "reason": "below_min_count",
                            "count_metric": cnt_metric,
                            "count_value": float(record["metrics"][cnt_metric]),
                            "min_count_value": float(min_cnt_val),
                        }
                    )
                    continue
            max_rel = float(rule["max_regression_vs_trailing_median"])
            eligible_hist = same_sku_history
            if cnt_metric is not None and min_cnt_val is not None:
                eligible_hist = [
                    r
                    for r in eligible_hist
                    if cnt_metric in r["metrics"]
                    and float(r["metrics"][cnt_metric]) >= float(min_cnt_val)
                ]
            trailing_vals = [
                float(r["metrics"][metric_id])
                for r in eligible_hist
                if metric_id in r["metrics"]
            ][-rule_window:]
            if len(trailing_vals) < rule_min_history:
                skipped_regression_gates.append(
                    {
                        "metric": metric_id,
                        "kind": "max_regression_vs_trailing_median",
                        "reason": "insufficient_history",
                        "history_count": len(trailing_vals),
                        "min_history": rule_min_history,
                    }
                )
                continue
            baseline = float(statistics.median(trailing_vals))
            if baseline == 0.0:
                if val > 0.0:
                    violations.append(
                        {
                            "metric": metric_id,
                            "kind": "max_regression_vs_trailing_median",
                            "value": val,
                            "limit": 0.0,
                            "baseline": 0.0,
                            "max_rel_delta": max_rel,
                            "rel_delta": None,
                            "history_count": len(trailing_vals),
                        }
                    )
            else:
                rel_delta = (val - baseline) / baseline
                if rel_delta > max_rel + 1.0e-12:
                    violations.append(
                        {
                            "metric": metric_id,
                            "kind": "max_regression_vs_trailing_median",
                            "value": val,
                            "limit": round(baseline * (1.0 + max_rel), 6),
                            "baseline": round(baseline, 6),
                            "max_rel_delta": max_rel,
                            "rel_delta": round(rel_delta, 6),
                            "history_count": len(trailing_vals),
                        }
                    )

    raw_refs = record.get("receipt_refs")
    adapters = raw_refs.get("adapters") if isinstance(raw_refs, dict) else None
    if isinstance(adapters, dict):
        for suite_id, info in sorted(adapters.items()):
            if not isinstance(info, dict):
                continue
            status = info.get("status")
            if status is not None and status != "ok":
                violations.append(
                    {
                        "metric": f"adapter.{suite_id}",
                        "kind": "adapter_failure",
                        "value": str(status),
                        "limit": "ok",
                        "returncode": info.get("returncode"),
                        "error": info.get("error"),
                    }
                )
    return violations, skipped_regression_gates


def evaluate_budgets(
    record: dict[str, Any],
    budgets_cfg: dict[str, Any],
    *,
    history: list[dict[str, Any]] | None = None,
    suites_cfg: dict[str, Any] | None = None,
) -> list[dict[str, Any]]:
    """Evaluate Tier A ceilings/floors, ratchets, and regression rules."""
    violations, _ = evaluate_budgets_with_diagnostics(
        record, budgets_cfg, history=history, suites_cfg=suites_cfg
    )
    return violations


def append_record(records_path: Path, record: dict[str, Any]) -> list[dict[str, Any]]:
    """Idempotently upsert `(commit.sha, environment.profile)` in `records.jsonl`."""
    validate_record(record)
    ensure_not_symlink(records_path, "records file")
    existing = load_records_jsonl(records_path)
    key = (record["commit"]["sha"], record["environment"]["profile"])

    updated: list[dict[str, Any]] = []
    replaced = False
    for item in existing:
        item_key = (item["commit"]["sha"], item["environment"]["profile"])
        if item_key == key:
            if not replaced:
                updated.append(record)
                replaced = True
        else:
            updated.append(item)
    if not replaced:
        updated.append(record)

    updated.sort(key=lambda r: (r["commit"]["unix_ts"], r["commit"]["sha"]))
    lines = "".join(
        json.dumps(r, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n"
        for r in updated
    )
    _atomic_write_text(records_path, lines)
    return updated


def compute_geomean_ratio(
    baseline: dict[str, Any],
    current: dict[str, Any],
    metric_ids: list[str] | None = None,
) -> float | None:
    """Compute inversion-symmetric `exp(mean(ln(current[m] / baseline[m])))`."""
    keys = sorted(metric_ids) if metric_ids is not None else sorted(
        set(baseline.keys()) & set(current.keys())
    )
    log_ratios: list[float] = []
    for k in keys:
        if k not in baseline or k not in current:
            continue
        raw_a = baseline[k]
        raw_b = current[k]
        if isinstance(raw_a, str) or isinstance(raw_b, str):
            continue
        a = float(raw_a)
        b = float(raw_b)
        if a > 0.0 and b > 0.0 and math.isfinite(a) and math.isfinite(b):
            log_ratios.append(math.log(b / a))
    if not log_ratios:
        return None
    return round(math.exp(sum(log_ratios) / len(log_ratios)), 6)


def _bh_fdr_mask(
    p_values: list[float],
    q: float,
    *,
    total_tests: int | None = None,
) -> list[bool]:
    """Return Benjamini-Hochberg acceptance mask at FDR `q`."""
    n_cands = len(p_values)
    if n_cands == 0:
        return []
    m = max(n_cands, int(total_tests)) if total_tests is not None else n_cands
    order = sorted(range(n_cands), key=lambda idx: p_values[idx])
    k_max = -1
    for rank, orig_idx in enumerate(order, start=1):
        if p_values[orig_idx] <= (rank / m) * q:
            k_max = rank
    passed = [False] * n_cands
    if k_max > 0:
        for rank in range(k_max):
            passed[order[rank]] = True
    return passed


def _merge_spotlight_changepoints(
    per_sku_cps: dict[tuple[str, str], list[dict[str, Any]]],
    descriptors: dict[str, dict[str, Any]],
    commits_meta: list[dict[str, Any]],
    *,
    gap_commits: int = 10,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Merge finalized per-SKU E-Divisive CPs into one event per `(metric, span)`."""
    by_metric: dict[str, list[dict[str, Any]]] = {}
    for (metric_id, sku), cps in per_sku_cps.items():
        for cp in cps:
            if cp.get("status") != "finalized":
                continue
            by_metric.setdefault(metric_id, []).append({**cp, "sku": sku})

    regressions: list[dict[str, Any]] = []
    improvements: list[dict[str, Any]] = []
    for metric_id, items in sorted(by_metric.items()):
        desc = descriptors[metric_id]
        if desc.get("signal_class") in (
            "deterministic_exact",
            "low_variance_artifact_bytes",
            "deterministic_counter",
        ) or desc.get("workload_normalized_by"):
            continue
        items.sort(key=lambda item: int(item["global_index"]))

        def _delta_sign(val: float) -> int:
            return 1 if val > 0.0 else (-1 if val < 0.0 else 0)

        clusters: list[list[dict[str, Any]]] = []
        for item in items:
            g_idx = int(item["global_index"])
            lo = int(item["suspect_lo_global"])
            hi = int(item["suspect_hi_global"])
            sku = str(item["sku"])
            sign = _delta_sign(float(item["rel_delta"]))
            merged = False
            for cluster in reversed(clusters):
                if _delta_sign(float(cluster[0]["rel_delta"])) != sign:
                    continue
                if any(str(c["sku"]) == sku for c in cluster):
                    continue
                c_lo = min(int(c["suspect_lo_global"]) for c in cluster)
                c_hi = max(int(c["suspect_hi_global"]) for c in cluster)
                c_max_g = max(int(c["global_index"]) for c in cluster)
                overlaps = not (hi < c_lo or lo > c_hi)
                near = abs(g_idx - c_max_g) <= gap_commits
                if overlaps or near:
                    cluster.append(item)
                    merged = True
                    break
            if not merged:
                clusters.append([item])

        for cluster in clusters:
            anchor = min(cluster, key=lambda c: (float(c["p_value"]), int(c["global_index"])))
            det_idx = int(anchor["global_index"])
            lo_idx = min(int(c["suspect_lo_global"]) for c in cluster)
            hi_idx = max(int(c["suspect_hi_global"]) for c in cluster)
            rel_deltas = [float(c["rel_delta"]) for c in cluster]
            med_rel = float(statistics.median(rel_deltas))
            is_regression = (
                (desc["direction"] == "lower_is_better" and med_rel > 0.0)
                or (desc["direction"] == "higher_is_better" and med_rel < 0.0)
            )
            skus = sorted({str(c["sku"]) for c in cluster})
            event = {
                "kind": "changepoint",
                "metric": metric_id,
                "suite": desc.get("suite"),
                "subsystem": desc.get("subsystem"),
                "signal_class": desc.get("signal_class"),
                "direction": "regression" if is_regression else "improvement",
                "severity": "error" if is_regression else "info",
                "commit_index": det_idx,
                "detected_sha": commits_meta[det_idx]["sha"],
                "short_sha": commits_meta[det_idx]["short"],
                "suspect_lo_global": lo_idx,
                "suspect_hi_global": hi_idx,
                "suspect_lo_sha": commits_meta[lo_idx]["sha"],
                "suspect_hi_sha": commits_meta[hi_idx]["sha"],
                "suspect_range_note": (
                    "approximate suspect range — noisy shared-cloud estimate, not an exact CI"
                ),
                "skus": skus,
                "before_median": round(
                    float(statistics.median(float(c["before_median"]) for c in cluster)),
                    4,
                ),
                "after_median": round(
                    float(statistics.median(float(c["after_median"]) for c in cluster)),
                    4,
                ),
                "rel_delta": round(med_rel, 4),
                "p_value": round(min(float(c["p_value"]) for c in cluster), 5),
                "status": "finalized",
            }
            if is_regression:
                regressions.append(event)
            elif desc["direction"] != "informational":
                improvements.append(event)
    return regressions, improvements


def _coalesce_mad_episodes(
    mad_anomalies: list[dict[str, Any]],
    commits_meta: list[dict[str, Any]],
    descriptors: dict[str, dict[str, Any]],
    *,
    gap_commits: int = 10,
) -> list[dict[str, Any]]:
    """Coalesce consecutive per-metric MAD regressions within `<= gap_commits`."""
    by_metric: dict[str, list[dict[str, Any]]] = {}
    for anom in mad_anomalies:
        if anom.get("kind") != "confirmed_regression":
            continue
        if anom.get("status") == "artifact_bytes_delta" or "z_score" not in anom:
            continue
        if not anom.get("spotlight_eligible", True):
            continue
        if anom.get("deduped_by_cp"):
            continue
        by_metric.setdefault(anom["metric"], []).append(anom)

    episodes: list[dict[str, Any]] = []
    for metric_id, items in sorted(by_metric.items()):
        items.sort(key=lambda a: int(a["commit_index"]))
        desc = descriptors[metric_id]
        groups: list[list[dict[str, Any]]] = []
        for item in items:
            if groups and int(item["commit_index"]) - int(groups[-1][-1]["commit_index"]) <= gap_commits:
                groups[-1].append(item)
            else:
                groups.append([item])
        for grp in groups:
            first_idx = int(grp[0]["commit_index"])
            last_idx = int(grp[-1]["commit_index"])
            peak = max(grp, key=lambda a: float(a.get("z_score", 0.0)))
            episodes.append(
                {
                    "kind": "mad_episode",
                    "metric": metric_id,
                    "suite": desc.get("suite"),
                    "subsystem": desc.get("subsystem"),
                    "severity": "error",
                    "start_index": first_idx,
                    "start_sha": commits_meta[first_idx]["sha"],
                    "latest_index": last_idx,
                    "commit_index": last_idx,
                    "sha": commits_meta[last_idx]["sha"],
                    "short_sha": commits_meta[last_idx]["short"],
                    "alert_count": len(grp),
                    "peak_z": float(peak.get("z_score", 0.0)),
                    "rel_delta": float(peak.get("rel_delta", 0.0)),
                    "baseline": peak.get("baseline"),
                    "value": peak.get("value"),
                }
            )
    return episodes


def _fast_median(vals: list[float]) -> float:
    n = len(vals)
    s = sorted(vals)
    mid = n >> 1
    if n & 1:
        return float(s[mid])
    return 0.5 * (float(s[mid - 1]) + float(s[mid]))


def analyze_history(
    records: list[dict[str, Any]],
    budgets_cfg: dict[str, Any] | None = None,
    *,
    profile: str | None = None,
    prior_cp_state: dict[str, Any] | None = None,
    include_secondary_changepoints: bool = False,
    suites_cfg: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Run E-Divisive + per-SKU re-baselined Median/MAD + Band-1/2 analysis."""
    empty_cp_state = {"schema": "anneal-perf-cp-state/v1", "series": {}}
    if not records:
        return {
            "profile": profile or "",
            "commits": [],
            "anomalies": [],
            "latest_anomalies": [],
            "category_geomean_vs_prev": {},
            "category_geomean_vs_baseline": {},
            "subsystem_geomean_vs_baseline": {},
            "latest_budget_violations": [],
            "changepoints": {},
            "next_cp_state": empty_cp_state,
            "spotlight_events": [],
            "spotlight_improvements": [],
            "mad_episodes": [],
            "annotations": [],
            "rolling_baselines": {},
            "latest_observations": {},
            "descriptors": {},
        }

    cfg = resolve_suites_cfg() if suites_cfg is None else suites_cfg
    rolling = dict(DEFAULT_ROLLING_POLICY)
    if budgets_cfg is not None:
        rolling.update(budgets_cfg.get("rolling", {}))

    target_profile = profile or records[-1]["environment"]["profile"]
    filtered = [
        r for r in records if r["environment"]["profile"] == target_profile
    ]
    if not filtered:
        return {
            "profile": target_profile,
            "commits": [],
            "anomalies": [],
            "latest_anomalies": [],
            "category_geomean_vs_prev": {},
            "category_geomean_vs_baseline": {},
            "subsystem_geomean_vs_baseline": {},
            "latest_budget_violations": [],
            "changepoints": {},
            "next_cp_state": empty_cp_state,
            "spotlight_events": [],
            "spotlight_improvements": [],
            "mad_episodes": [],
            "annotations": [],
            "rolling_baselines": {},
            "latest_observations": {},
            "descriptors": {},
        }

    window = int(rolling["window"])
    min_history = int(rolling["min_history"])
    confirmed_z = float(rolling["confirmed_z"])
    spike_z = float(rolling["spike_z"])
    min_rel_delta = float(rolling["min_rel_delta"])
    spike_min_rel_delta = float(rolling.get("spike_min_rel_delta", 0.10))
    severe_z = float(rolling["severe_z"])
    severe_rel_delta = float(rolling["severe_rel_delta"])
    mad_floor_rel = float(rolling["mad_floor_rel"])
    det_rel_delta = float(rolling["deterministic_rel_delta"])
    det_min_bytes = int(rolling["deterministic_min_bytes"])
    artifact_bytes_tol = int(
        rolling.get("low_variance_artifact_bytes_tolerance", 1024)
    )
    fdr_q = float(rolling.get("fdr_q", 0.05))
    episode_gap = int(rolling.get("episode_gap_commits", 10))
    dedup_obs = int(rolling.get("cp_mad_dedup_obs", 3))
    w_ediv = int(rolling.get("w_ediv", perf_changepoints.W_EDIV_DEFAULT))

    merged_rec_descs: dict[str, dict[str, Any]] = {}
    commits_meta: list[dict[str, Any]] = []
    annotations: list[dict[str, Any]] = []
    for idx, rec in enumerate(filtered):
        if isinstance(rec.get("metric_descriptors"), Mapping):
            for k, v in rec["metric_descriptors"].items():
                merged_rec_descs[k] = dict(v)
        env = rec["environment"]
        cpu_model = env["cpu_model"]
        prev_env = filtered[idx - 1]["environment"] if idx > 0 else env
        hw_changed = idx > 0 and cpu_model != prev_env["cpu_model"]
        commits_meta.append(
            {
                "sha": rec["commit"]["sha"],
                "short": rec["commit"]["short_sha"],
                "ts": rec["commit"]["unix_ts"],
                "timestamp": rec["commit"]["timestamp"],
                "subject": rec["commit"]["subject"],
                "cpu_model": cpu_model,
                "lean_version": env["lean_version"],
                "rustc_version": env["rustc_version"],
                "target_pins": env.get("target_pins", {}),
                "hw_changed": hw_changed,
            }
        )
        if idx > 0:
            for field, ann_kind in (
                ("cpu_model", "cpu_model_switch"),
                ("lean_version", "lean_version_roll"),
                ("rustc_version", "rustc_version_roll"),
                ("meter_digest", "meter_digest_roll"),
            ):
                if env.get(field) != prev_env.get(field) and env.get(field):
                    annotations.append(
                        {
                            "commit_index": idx,
                            "sha": rec["commit"]["sha"],
                            "kind": ann_kind,
                            "detail": f"{prev_env.get(field)} -> {env.get(field)}",
                        }
                    )
            if env.get("target_pins", {}) != prev_env.get("target_pins", {}):
                annotations.append(
                    {
                        "commit_index": idx,
                        "sha": rec["commit"]["sha"],
                        "kind": "target_pin_roll",
                        "detail": json.dumps(env.get("target_pins", {}), sort_keys=True),
                    }
                )

    all_cpus = [meta["cpu_model"] for meta in commits_meta]
    n_filtered = len(filtered)
    metric_obs: dict[str, list[tuple[int, float | int | str]]] = {}
    for idx, rec in enumerate(filtered):
        for m, raw_v in rec["metrics"].items():
            if raw_v is not None:
                metric_obs.setdefault(m, []).append((idx, raw_v))
    all_metric_ids = sorted(metric_obs)
    descriptors = {
        m: describe_metric(m, suites_cfg=cfg, record_descriptors=merged_rec_descs)
        for m in all_metric_ids
    }
    anomalies: list[dict[str, Any]] = []

    for idx, meta in enumerate(commits_meta):
        if meta["hw_changed"]:
            prev_cpu = commits_meta[idx - 1]["cpu_model"]
            anomalies.append(
                {
                    "commit_index": idx,
                    "sha": meta["sha"],
                    "short_sha": meta["short"],
                    "metric": "environment.cpu_model",
                    "kind": "hardware_shift",
                    "severity": "info",
                    "detail": f"{prev_cpu} -> {meta['cpu_model']}",
                }
            )

    # 1. Build per-(metric, cpu_model) series and run bounded E-Divisive first.
    ediv_series: dict[tuple[str, str], list[tuple[int, float]]] = {}
    min_rel_by_metric: dict[str, float] = {}
    full_sku_positions: dict[tuple[str, str], dict[int, int]] = {}
    for metric_id in all_metric_ids:
        desc = descriptors[metric_id]
        if desc.get("unit") == "enum":
            continue
        sig_class = str(desc.get("signal_class", "noisy_wall_clock"))
        if sig_class in (
            "deterministic_exact",
            "low_variance_artifact_bytes",
            "deterministic_counter",
        ):
            continue
        if desc.get("workload_normalized_by"):
            continue
        is_budgeted = _has_budget_or_ratchet(budgets_cfg, metric_id, exact_only=True)
        is_primary = desc.get("display_tier") == "primary" or is_budgeted
        if not include_secondary_changepoints and not is_primary:
            continue
        min_rel_by_metric[metric_id] = perf_changepoints.SIGNAL_MIN_REL_DELTA.get(
            sig_class, 0.08
        )
        by_cpu: dict[str, list[tuple[int, float]]] = {}
        for idx, raw_v in metric_obs[metric_id]:
            if isinstance(raw_v, str):
                continue
            cpu_key = all_cpus[idx]
            pos_map = full_sku_positions.setdefault((metric_id, cpu_key), {})
            pts = by_cpu.setdefault(cpu_key, [])
            pos_map[idx] = len(pts)
            pts.append((idx, float(raw_v)))
        for cpu_key, pts in by_cpu.items():
            if len(pts) >= 2 * perf_changepoints.MIN_SEG_DEFAULT:
                ediv_series[(metric_id, cpu_key)] = pts

    per_sku_cps, next_cp_state = perf_changepoints.detect_per_sku_changepoints(
        ediv_series,
        min_rel_by_metric,
        prior_state=prior_cp_state,
        global_shas=[m["sha"] for m in commits_meta],
        w_ediv=w_ediv,
    )
    finalized_cp_globals: dict[tuple[str, str], list[int]] = {}
    finalized_cp_sku_pos: dict[tuple[str, str], list[int]] = {}
    for key, cps in per_sku_cps.items():
        pos_map = full_sku_positions.get(key, {})
        fins = sorted(
            int(c["global_index"]) for c in cps if c.get("status") == "finalized"
        )
        if fins:
            finalized_cp_globals[key] = fins
            finalized_cp_sku_pos[key] = [
                pos_map[g] for g in fins if g in pos_map
            ]

    def _last_cp_global(metric_id: str, cpu_key: str, idx: int) -> int:
        fins = finalized_cp_globals.get((metric_id, cpu_key), ())
        anchor = 0
        for g in fins:
            if g <= idx:
                anchor = g
            else:
                break
        return anchor

    # 2. Evaluate workload scale changes, deterministic steps, low-variance
    #    artifact bytes, and per-SKU re-baselined noisy MAD per metric.
    pending_noisy: dict[int, list[dict[str, Any]]] = {}
    eval_primary_noisy_by_idx: dict[int, int] = {}

    for metric_id in all_metric_ids:
        desc = descriptors[metric_id]
        if desc.get("unit") == "enum" or desc["direction"] != "lower_is_better":
            continue
        is_budgeted = _has_budget_or_ratchet(budgets_cfg, metric_id, exact_only=True)
        is_primary = desc.get("display_tier") == "primary" or is_budgeted
        obs = metric_obs[metric_id]
        norm_by = desc.get("workload_normalized_by")
        if norm_by:
            prev_scale: float | None = None
            for idx, sv in metric_obs.get(norm_by, ()):
                if isinstance(sv, str):
                    continue
                sval = float(sv)
                if prev_scale is not None and sval != prev_scale:
                    annotations.append(
                        {
                            "commit_index": idx,
                            "sha": commits_meta[idx]["sha"],
                            "metric": metric_id,
                            "kind": "workload_scale_change",
                            "detail": f"{norm_by}: {prev_scale:g} -> {sval:g}",
                        }
                    )
                prev_scale = sval

        reg_rules = (
            regression_rules_for_metric(budgets_cfg, metric_id)
            if budgets_cfg is not None
            else []
        )
        sig_class = str(desc.get("signal_class", "noisy_wall_clock"))

        if sig_class == "low_variance_artifact_bytes":
            prior_vals: list[float] = []
            for idx, raw_val in obs:
                if isinstance(raw_val, str):
                    continue
                val = float(raw_val)
                if prior_vals:
                    base = (
                        _fast_median(prior_vals[-window:])
                        if len(prior_vals) >= min_history
                        else prior_vals[-1]
                    )
                    delta = val - base
                    if delta > artifact_bytes_tol:
                        anomalies.append(
                            {
                                "commit_index": idx,
                                "sha": commits_meta[idx]["sha"],
                                "short_sha": commits_meta[idx]["short"],
                                "metric": metric_id,
                                "kind": "confirmed_regression",
                                "status": "artifact_bytes_delta",
                                "severity": "warning",
                                "spotlight_eligible": is_primary,
                                "value": val,
                                "baseline": round(base, 3),
                                "abs_delta": round(delta, 3),
                                "rel_delta": round(delta / max(base, 1.0), 4),
                            }
                        )
                prior_vals.append(val)
            continue

        if desc["deterministic"]:
            prev_val: float | None = None
            b_min, b_max = (
                budget_bounds_for_metric(budgets_cfg, metric_id)
                if budgets_cfg is not None
                else (None, None)
            )
            r_bnd = (
                ratchet_bound_for_metric(budgets_cfg, metric_id)
                if budgets_cfg is not None
                else None
            )
            r_cap = r_bnd["effective_cap"] + 1.0e-12 if r_bnd is not None else None
            for idx, raw_val in obs:
                if isinstance(raw_val, str):
                    continue
                val = float(raw_val)
                if prev_val is not None:
                    abs_delta = val - prev_val
                    rel_delta = abs_delta / max(prev_val, 1.0)
                    if sig_class == "deterministic_counter":
                        min_floor = (
                            1_000_000.0
                            if desc["unit"] == "instructions"
                            else (10_000.0 if desc["unit"] == "heartbeats" else 0.0)
                        )
                        triggered = rel_delta >= 0.02 and abs_delta >= min_floor
                    else:
                        min_abs = det_min_bytes if desc["unit"] == "B" else 0
                        triggered = rel_delta > det_rel_delta and abs_delta >= min_abs

                    if triggered:
                        breaches_cap = False
                        if budgets_cfg is not None and (
                            (b_max is not None and val > b_max)
                            or (b_min is not None and val < b_min)
                            or (r_cap is not None and val > r_cap)
                        ):
                            breaches_cap = True
                        if sig_class == "deterministic_counter":
                            det_status = "immediate_deterministic_step"
                            sev = "warning"
                            spot_ok = is_primary
                        elif budgets_cfg is None:
                            det_status = "deterministic_growth"
                            sev = "warning"
                            spot_ok = is_primary
                        elif breaches_cap:
                            det_status = "deterministic_step_budget_breach"
                            sev = "error"
                            spot_ok = True
                        else:
                            det_status = "deterministic_step_within_budget"
                            sev = "info"
                            spot_ok = False
                        anomalies.append(
                            {
                                "commit_index": idx,
                                "sha": commits_meta[idx]["sha"],
                                "short_sha": commits_meta[idx]["short"],
                                "metric": metric_id,
                                "kind": "deterministic_growth",
                                "status": det_status,
                                "severity": sev,
                                "spotlight_eligible": spot_ok,
                                "value": val,
                                "baseline": prev_val,
                                "rel_delta": round(rel_delta, 4),
                            }
                        )
                prev_val = val
            continue

        # Noisy / low-variance memory metrics: per-SKU re-baselined Median/MAD.
        # Iterate directly over `obs` so intervening commits omitting a sparse
        # cadence metric (e.g. `main` pushes between `nightly` runs) do not
        # reset `prev_z_by_cpu`.
        prev_z_by_cpu: dict[str, float | None] = {}
        sku_vals_by_cpu: dict[str, list[float]] = {}
        sku_idxs_by_cpu: dict[str, list[int]] = {}
        start_pos_by_cpu: dict[str, int] = {}
        for idx, raw_val in obs:
            if raw_val is None or isinstance(raw_val, str):
                continue
            cpu_key = all_cpus[idx]
            val = float(raw_val)
            sku_vals = sku_vals_by_cpu.setdefault(cpu_key, [])
            sku_idxs = sku_idxs_by_cpu.setdefault(cpu_key, [])
            if reg_rules:
                reg_evaluated = False
                same_cpu_prior = [
                    r
                    for r in filtered[:idx]
                    if r["environment"]["cpu_model"] == cpu_key
                    and r["commit"]["sha"] != filtered[idx]["commit"]["sha"]
                ]
                for rule in reg_rules:
                    cnt_metric = rule.get("min_count_metric")
                    min_cnt_val = rule.get("min_count_value")
                    if cnt_metric is not None and min_cnt_val is not None and (
                        cnt_metric not in filtered[idx]["metrics"]
                        or float(filtered[idx]["metrics"][cnt_metric]) < float(min_cnt_val)
                    ):
                        continue
                    rule_window = int(rule.get("window", window))
                    rule_min_history = int(rule.get("min_history", min_history))
                    eligible_prior = same_cpu_prior
                    if cnt_metric is not None and min_cnt_val is not None:
                        eligible_prior = [
                            r
                            for r in eligible_prior
                            if cnt_metric in r["metrics"]
                            and float(r["metrics"][cnt_metric]) >= float(min_cnt_val)
                        ]
                    trailing_vals = [
                        float(r["metrics"][metric_id])
                        for r in eligible_prior
                        if metric_id in r["metrics"]
                    ][-rule_window:]
                    if len(trailing_vals) < rule_min_history:
                        continue
                    reg_evaluated = True
                    if idx < n_filtered - 1:
                        max_rel = float(rule["max_regression_vs_trailing_median"])
                        baseline = _fast_median(trailing_vals)
                        if baseline == 0.0:
                            if val > 0.0:
                                anomalies.append(
                                    {
                                        "commit_index": idx,
                                        "sha": commits_meta[idx]["sha"],
                                        "short_sha": commits_meta[idx]["short"],
                                        "metric": metric_id,
                                        "kind": "budget_breach",
                                        "severity": "error",
                                        "value": val,
                                        "limit": 0.0,
                                        "bound": "max_regression_vs_trailing_median",
                                        "baseline": 0.0,
                                        "max_rel_delta": max_rel,
                                        "rel_delta": None,
                                        "history_count": len(trailing_vals),
                                    }
                                )
                        else:
                            rel_delta = (val - baseline) / baseline
                            if rel_delta > max_rel + 1.0e-12:
                                anomalies.append(
                                    {
                                        "commit_index": idx,
                                        "sha": commits_meta[idx]["sha"],
                                        "short_sha": commits_meta[idx]["short"],
                                        "metric": metric_id,
                                        "kind": "budget_breach",
                                        "severity": "error",
                                        "value": val,
                                        "limit": round(baseline * (1.0 + max_rel), 6),
                                        "bound": "max_regression_vs_trailing_median",
                                        "baseline": round(baseline, 6),
                                        "max_rel_delta": max_rel,
                                        "rel_delta": round(rel_delta, 6),
                                        "history_count": len(trailing_vals),
                                    }
                                )
                if reg_evaluated:
                    prev_z_by_cpu[cpu_key] = None
                    sku_idxs.append(idx)
                    sku_vals.append(val)
                    continue

            anchor_g = _last_cp_global(metric_id, cpu_key, idx)
            p_start = start_pos_by_cpu.get(cpu_key, 0)
            n_sku = len(sku_idxs)
            while p_start < n_sku and sku_idxs[p_start] < anchor_g:
                p_start += 1
            start_pos_by_cpu[cpu_key] = p_start
            post_start = p_start if n_sku - p_start <= window else n_sku - window
            post_cp_vals = sku_vals[post_start:]
            if len(post_cp_vals) < min_history:
                prev_z_by_cpu[cpu_key] = None
                sku_idxs.append(idx)
                sku_vals.append(val)
                continue
            if is_primary:
                eval_primary_noisy_by_idx[idx] = (
                    eval_primary_noisy_by_idx.get(idx, 0) + 1
                )
            med = _fast_median(post_cp_vals)
            mad = _fast_median([abs(y - med) for y in post_cp_vals])
            if med == 0.0:
                if val == 0.0:
                    prev_z_by_cpu[cpu_key] = 0.0
                    sku_idxs.append(idx)
                    sku_vals.append(val)
                    continue
                sigma = max(1.4826 * mad, 1.0)
                z = (val - med) / sigma
                rel_delta = 1.0
            else:
                sigma = max(1.4826 * mad, mad_floor_rel * med, 1.0e-9)
                z = (val - med) / sigma
                rel_delta = (val - med) / med

            sku_pos = full_sku_positions.get((metric_id, cpu_key), {}).get(idx, n_sku)
            cp_sposes = finalized_cp_sku_pos.get((metric_id, cpu_key), ())
            deduped = any(abs(sku_pos - c_pos) <= dedup_obs for c_pos in cp_sposes)

            prev_z = prev_z_by_cpu.get(cpu_key)
            spot_ok = is_primary and norm_by is None
            if (
                prev_z is not None
                and z > confirmed_z
                and prev_z > confirmed_z
                and rel_delta > min_rel_delta
            ) or (z > severe_z and rel_delta > severe_rel_delta):
                cand = {
                    "commit_index": idx,
                    "sha": commits_meta[idx]["sha"],
                    "short_sha": commits_meta[idx]["short"],
                    "metric": metric_id,
                    "kind": "confirmed_regression",
                    "severity": "error",
                    "spotlight_eligible": spot_ok,
                    "deduped_by_cp": deduped,
                    "value": val,
                    "baseline": round(med, 3),
                    "sigma": round(sigma, 3),
                    "z_score": round(z, 3),
                    "rel_delta": round(rel_delta, 4),
                    "_p_val": 0.5 * math.erfc(max(z, 0.0) / math.sqrt(2.0)),
                }
                if is_primary:
                    pending_noisy.setdefault(idx, []).append(cand)
                else:
                    cand.pop("_p_val", None)
                    anomalies.append(cand)
            elif z > spike_z and rel_delta > spike_min_rel_delta:
                spike = {
                    "commit_index": idx,
                    "sha": commits_meta[idx]["sha"],
                    "short_sha": commits_meta[idx]["short"],
                    "metric": metric_id,
                    "kind": "candidate_spike",
                    "severity": "info",
                    "spotlight_eligible": False,
                    "deduped_by_cp": deduped,
                    "value": val,
                    "baseline": round(med, 3),
                    "sigma": round(sigma, 3),
                    "z_score": round(z, 3),
                    "rel_delta": round(rel_delta, 4),
                    "_p_val": 0.5 * math.erfc(max(z, 0.0) / math.sqrt(2.0)),
                }
                if is_primary:
                    pending_noisy.setdefault(idx, []).append(spike)
                else:
                    spike.pop("_p_val", None)
                    anomalies.append(spike)
            prev_z_by_cpu[cpu_key] = z
            sku_idxs.append(idx)
            sku_vals.append(val)

    # Apply per-commit BH-FDR backstop across all evaluated primary noisy tests.
    for idx, cands in sorted(pending_noisy.items()):
        pvals = [float(c.pop("_p_val", 1.0)) for c in cands]
        mask = _bh_fdr_mask(
            pvals, fdr_q, total_tests=eval_primary_noisy_by_idx.get(idx, len(pvals))
        )
        for cand, ok in zip(cands, mask):
            if ok:
                anomalies.append(cand)

    latest_rec = filtered[-1]
    latest_budgets = (
        evaluate_budgets(
            latest_rec, budgets_cfg, history=filtered[:-1], suites_cfg=cfg
        )
        if budgets_cfg is not None
        else []
    )
    for b in latest_budgets:
        anom: dict[str, Any] = {
            "commit_index": len(filtered) - 1,
            "sha": latest_rec["commit"]["sha"],
            "short_sha": latest_rec["commit"]["short_sha"],
            "metric": b["metric"],
            "kind": "budget_breach",
            "severity": "error",
            "spotlight_eligible": True,
            "value": b["value"],
            "limit": b["limit"],
            "bound": b["kind"],
        }
        for extra_k in ("baseline", "rel_delta", "max_rel_delta", "history_count"):
            if extra_k in b:
                anom[extra_k] = b[extra_k]
        anomalies.append(anom)

    latest_idx = len(filtered) - 1
    anomalies.sort(key=lambda a: (int(a["commit_index"]), str(a["metric"]), str(a["kind"])))
    latest_anomalies = [a for a in anomalies if a["commit_index"] == latest_idx]

    # Merge cross-SKU E-Divisive changepoints and coalesce MAD episodes.
    cp_regressions, cp_improvements = _merge_spotlight_changepoints(
        per_sku_cps, descriptors, commits_meta, gap_commits=episode_gap
    )
    mad_episodes = _coalesce_mad_episodes(
        anomalies, commits_meta, descriptors, gap_commits=episode_gap
    )

    spotlight_events: list[dict[str, Any]] = []
    for b in latest_budgets:
        d = descriptors.get(b["metric"], {})
        spotlight_events.append(
            {
                "kind": "budget_breach",
                "metric": b["metric"],
                "suite": d.get("suite"),
                "subsystem": d.get("subsystem"),
                "severity": "error",
                "commit_index": latest_idx,
                "sha": latest_rec["commit"]["sha"],
                "short_sha": latest_rec["commit"]["short_sha"],
                "value": b["value"],
                "limit": b["limit"],
                "bound": b["kind"],
            }
        )
    spotlight_events.extend(sorted(cp_regressions, key=lambda c: -c["commit_index"]))
    for a in sorted(anomalies, key=lambda x: -int(x["commit_index"])):
        if not a.get("spotlight_eligible"):
            continue
        if a.get("kind") == "deterministic_growth" or (
            a.get("status") == "artifact_bytes_delta"
        ):
            d = descriptors.get(a["metric"], {})
            ev: dict[str, Any] = {
                "kind": a.get("status", "immediate_deterministic_step"),
                "metric": a["metric"],
                "suite": d.get("suite"),
                "subsystem": d.get("subsystem"),
                "severity": a["severity"],
                "commit_index": a["commit_index"],
                "sha": a["sha"],
                "short_sha": a["short_sha"],
                "value": a["value"],
                "baseline": a["baseline"],
                "rel_delta": a["rel_delta"],
            }
            if "abs_delta" in a:
                ev["abs_delta"] = a["abs_delta"]
            spotlight_events.append(ev)
    spotlight_events.extend(sorted(mad_episodes, key=lambda e: -e["latest_index"]))

    # Non-contiguous same-SKU rolling baselines anchored to last finalized CP
    # (pre-CP same-SKU fallback strictly for KPI cards while < min_history).
    # Track each metric's most recent non-null observation so sparse-cadence
    # suites (e.g. nightly-only probes) stay visible across intervening pushes.
    prev_metrics = filtered[-2]["metrics"] if len(filtered) >= 2 else {}
    latest_obs_info: dict[str, dict[str, Any]] = {}
    effective_latest_metrics: dict[str, Any] = {}
    rolling_baselines: dict[str, float] = {}
    for metric_id in all_metric_ids:
        obs_list = metric_obs.get(metric_id, ())
        if not obs_list:
            continue
        obs_idx, cur_raw = obs_list[-1]
        latest_obs_info[metric_id] = {
            "commit_index": obs_idx,
            "sha": commits_meta[obs_idx]["sha"],
            "short_sha": commits_meta[obs_idx]["short"],
            "value": cur_raw,
        }
        effective_latest_metrics[metric_id] = cur_raw
        if isinstance(cur_raw, str):
            continue
        obs_cpu = all_cpus[obs_idx]
        same_sku_pairs = [
            (i, float(v))
            for i, v in obs_list
            if i < obs_idx and all_cpus[i] == obs_cpu and not isinstance(v, str)
        ]
        if not same_sku_pairs:
            continue
        anchor_g = _last_cp_global(metric_id, obs_cpu, obs_idx)
        post_vals = [v for g_i, v in same_sku_pairs if g_i >= anchor_g][-window:]
        chosen = (
            post_vals
            if len(post_vals) >= min_history
            else [v for _, v in same_sku_pairs][-window:]
        )
        if chosen:
            rolling_baselines[metric_id] = _fast_median(chosen)

    cat_prev: dict[str, float] = {}
    cat_base: dict[str, float] = {}
    for cat in CATEGORIES:
        cat_ids_head = [
            m
            for m in latest_rec["metrics"]
            if descriptors[m]["category"] == cat
            and descriptors[m]["direction"] == "lower_is_better"
        ]
        cat_ids_eff = [
            m
            for m in effective_latest_metrics
            if descriptors[m]["category"] == cat
            and descriptors[m]["direction"] == "lower_is_better"
        ]
        if prev_metrics:
            r_prev = compute_geomean_ratio(prev_metrics, latest_rec["metrics"], cat_ids_head)
            if r_prev is not None:
                cat_prev[cat] = r_prev
        if rolling_baselines:
            r_base = compute_geomean_ratio(
                rolling_baselines, effective_latest_metrics, cat_ids_eff
            )
            if r_base is not None:
                cat_base[cat] = r_base

    sub_base: dict[str, float] = {}
    if rolling_baselines:
        all_subs = sorted({str(d.get("subsystem", "")) for d in descriptors.values() if d.get("subsystem")})
        for sub_id in all_subs:
            sub_ids = [
                m
                for m in effective_latest_metrics
                if descriptors[m].get("subsystem") == sub_id
                and descriptors[m]["direction"] == "lower_is_better"
            ]
            r_sub = compute_geomean_ratio(
                rolling_baselines, effective_latest_metrics, sub_ids
            )
            if r_sub is not None:
                sub_base[sub_id] = r_sub

    changepoints_by_metric: dict[str, list[dict[str, Any]]] = {}
    for (metric_id, sku), cps in sorted(per_sku_cps.items()):
        if cps:
            lst = changepoints_by_metric.setdefault(metric_id, [])
            for cp in cps:
                lst.append({**cp, "sku": sku})

    return {
        "profile": target_profile,
        "commits": commits_meta,
        "anomalies": anomalies,
        "latest_anomalies": latest_anomalies,
        "category_geomean_vs_prev": cat_prev,
        "category_geomean_vs_baseline": cat_base,
        "subsystem_geomean_vs_baseline": sub_base,
        "latest_budget_violations": latest_budgets,
        "changepoints": changepoints_by_metric,
        "next_cp_state": next_cp_state,
        "spotlight_events": spotlight_events,
        "spotlight_improvements": sorted(cp_improvements, key=lambda c: -c["commit_index"]),
        "mad_episodes": mad_episodes,
        "annotations": annotations,
        "rolling_baselines": rolling_baselines,
        "latest_observations": latest_obs_info,
        "descriptors": descriptors,
    }


def render_summary_markdown(
    records: list[dict[str, Any]],
    budgets_cfg: dict[str, Any] | None = None,
    *,
    profile: str | None = None,
    suites_cfg: dict[str, Any] | None = None,
    analysis: dict[str, Any] | None = None,
    latest_record: dict[str, Any] | None = None,
) -> str:
    """Render concise Markdown summary for `$GITHUB_STEP_SUMMARY`."""
    if not records:
        return "## Anneal Performance Summary\n\nNo telemetry records found.\n"
    if analysis is None:
        analysis = analyze_history(
            records, budgets_cfg, profile=profile, suites_cfg=suites_cfg
        )
    target_profile = analysis["profile"]
    filtered = [r for r in records if r["environment"]["profile"] == target_profile]
    latest = filtered[-1]
    c = latest["commit"]
    lines = [
        "## Anneal Performance Tracking Summary",
        "",
        f"- **Commit:** `{c['short_sha']}` — {c['subject']}",
        f"- **Profile:** `{target_profile}` (`{latest['environment']['cpu_model']}`)",
        f"- **History Depth:** `{len(filtered)}` commit(s)",
        "",
    ]

    geomeans = analysis["category_geomean_vs_baseline"]
    if geomeans:
        lines.extend(
            [
                "### Category Geometric Mean vs. Rolling Baseline",
                "",
                "| Category | Ratio | Delta |",
                "| :--- | ---: | ---: |",
            ]
        )
        for cat in CATEGORIES:
            if cat in geomeans:
                ratio = geomeans[cat]
                pct = (ratio - 1.0) * 100.0
                lines.append(f"| `{cat}` | `{ratio:.4f}x` | `{pct:+.2f}%` |")
        lines.append("")

    key_metrics = [
        "verify.scalar.cold_no_cache_total_ms",
        "verify.scalar.cold_prebuilt_total_ms",
        "verify.scalar.warm_disk_total_ms",
        "verify.scalar.f1_total_ms",
        "verify.scalar.t_incr_ms",
        "theory_elab.summary.critical_path_ms",
        "theory_elab.summary.slowest_module_ms",
        "memory_rss.theory_elab.max_module_maxrss_kib",
        "artifact_size.bundled_olean.total_bytes",
        "artifact_size.bin.cargo_anneal_bytes",
        "zerocopy_proofs.suite.total_ms",
        "zerocopy_proofs.suite.t_batch_ms_per_fn",
        "zerocopy_proofs.suite.t_proof_ms_per_fn",
        "zerocopy_proofs.suite.t_incr_ms",
        "zerocopy_proofs.suite.verified_units_count",
        "zerocopy_proofs.suite.verified_functions_count",
        "zerocopy_proofs.suite.proof_lines_count",
        "zerocopy_proofs.suite.spec_lines_count",
        "zerocopy_proofs.suite.proof_to_rust_ratio",
        "zerocopy_proofs.suite.spec_to_rust_ratio",
    ]
    present_keys = [k for k in key_metrics if k in latest["metrics"]]
    if present_keys:
        lines.extend(
            [
                "### Key Measurements",
                "",
                "| Metric | Value | Unit |",
                "| :--- | ---: | :--- |",
            ]
        )
        for k in present_keys:
            desc = describe_metric(k, suites_cfg=suites_cfg)
            val = latest["metrics"][k]
            fmt_val = f"{val:,.1f}" if isinstance(val, float) else f"{val:,}"
            lines.append(f"| `{k}` | `{fmt_val}` | `{desc['unit']}` |")
        lines.append("")

    raw_latest_refs = latest.get("receipt_refs")
    if (
        not isinstance(raw_latest_refs, dict)
        and isinstance(latest_record, dict)
        and latest_record.get("commit", {}).get("sha") == latest["commit"]["sha"]
        and latest_record.get("environment", {}).get("profile")
        == latest["environment"]["profile"]
    ):
        raw_latest_refs = latest_record.get("receipt_refs")
    latest_adapters = (
        raw_latest_refs.get("adapters")
        if isinstance(raw_latest_refs, dict)
        else None
    )
    failed_adapters = [
        (sid, info)
        for sid, info in sorted(latest_adapters.items())
        if isinstance(info, dict)
        and info.get("status") is not None
        and info.get("status") != "ok"
    ] if isinstance(latest_adapters, dict) else []
    if failed_adapters:
        lines.extend(
            [
                "### Adapter Failures",
                "",
                "| Suite | Status | Return Code | Error |",
                "| :--- | :--- | ---: | :--- |",
            ]
        )
        for sid, info in failed_adapters:
            rc_s = (
                str(info["returncode"])
                if info.get("returncode") is not None
                else "n/a"
            )
            err_s = str(info.get("error") or "-")
            lines.append(
                f"| `{sid}` | `{info.get('status')}` | `{rc_s}` | `{err_s}` |"
            )
        lines.append("")

    latest_anomalies = analysis["latest_anomalies"]
    if latest_anomalies:
        lines.extend(["### Latest Commit Alerts", ""])
        for anom in latest_anomalies:
            lines.append(
                f"- **{anom['kind']}** (`{anom['severity']}`) on `{anom['metric']}`: "
                f"value={anom.get('value', anom.get('detail'))}"
            )
        lines.append("")
    elif not failed_adapters:
        lines.append("No regressions or budget breaches detected on latest commit.\n")

    return "\n".join(lines) + "\n"


def _validate_collect_categories(categories: set[str]) -> None:
    if not categories:
        raise ValidationError("empty category selection")
    unknown = categories - ALLOWED_CATEGORIES
    if unknown:
        raise ValidationError(f"unknown categories: {sorted(unknown)}")
    non_collectable = categories - ALLOWED_COLLECTABLE_CATEGORIES
    if non_collectable:
        raise ValidationError(
            "non-collectable categories for `collect`: "
            f"{sorted(non_collectable)} (`differential_oracle` metrics are "
            "emitted by `ci/check_mir_differential.py`, not "
            "`perf_tracking.py collect`)"
        )


def _parse_categories(raw: str | None) -> set[str]:
    if not raw:
        return set(COLLECTABLE_CATEGORIES)
    chosen = {part.strip() for part in raw.split(",") if part.strip()}
    _validate_collect_categories(chosen)
    return chosen


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    p_collect = sub.add_parser("collect", help="Collect Anneal performance telemetry")
    p_collect.add_argument(
        "--anneal-root",
        type=Path,
        default=anneal_ci_lib.default_anneal_root(__file__),
    )
    p_collect.add_argument(
        "--git-repo",
        type=Path,
        default=None,
        help="Git repository supplying commit metadata (defaults to --anneal-root)",
    )
    p_collect.add_argument(
        "--target-crate",
        action="append",
        default=[],
        help="External target crate in `<name>=<dir>` form (repeatable)",
    )
    p_collect.add_argument("--output", type=Path)
    p_collect.add_argument(
        "--profile",
        default=f"{platform.system().lower()}-{platform.machine().lower()}",
    )
    p_collect.add_argument("--categories", help="Comma-separated category subset")
    p_collect.add_argument(
        "--suite",
        action="append",
        default=[],
        help="Registered suite ID from bench/suites.toml (repeatable)",
    )
    p_collect.add_argument(
        "--cadence",
        help="Collect all suites matching cadence (e.g. pr_fast, main, nightly)",
    )
    p_collect.add_argument(
        "--smoke",
        action="store_true",
        help="Run fast smoke arguments from bench/suites.toml",
    )
    p_collect.add_argument(
        "--render-preview",
        type=Path,
        default=None,
        help="Compile a local dashboard preview into this directory after collect",
    )
    p_collect.add_argument("--modules", help="Comma-separated Lean module subset")
    p_collect.add_argument("--verify-repeats", type=int, default=3)
    p_collect.add_argument("--cold-no-cache-repeats", type=int, default=1)
    p_collect.add_argument("--cli", type=Path)
    p_collect.add_argument("--capture", type=Path)
    p_collect.add_argument("--sysroot", type=Path)
    p_collect.add_argument("--lean", type=Path)
    p_collect.add_argument("--auditor", type=Path)
    p_collect.add_argument("--install-root", type=Path)
    p_collect.add_argument("--target-dir", type=Path)
    p_collect.add_argument("--omnibus-archive", type=Path)
    p_collect.add_argument("--branch")
    p_collect.add_argument("--timeout", type=float, default=600.0)
    p_collect.add_argument("--time-bin", type=Path, default=DEFAULT_TIME_BIN)

    p_val = sub.add_parser("validate", help="Validate record JSON or JSONL")
    p_val.add_argument("input", type=Path)
    p_val.add_argument("--jsonl", action="store_true")

    p_bud = sub.add_parser("check-budgets", help="Evaluate Tier A budget ceilings")
    p_bud.add_argument("record", type=Path)
    p_bud.add_argument(
        "--budgets",
        type=Path,
        default=DEFAULT_BUDGETS_PATH,
    )
    p_bud.add_argument(
        "--history",
        type=Path,
        default=None,
        help="Optional records.jsonl history for trailing-median regression rules",
    )
    p_bud.add_argument("--json-out", type=Path)

    p_app = sub.add_parser("append", help="Idempotently append record to JSONL")
    p_app.add_argument("records_jsonl", type=Path)
    p_app.add_argument("record", type=Path)

    p_ana = sub.add_parser("analyze", help="Run Tier A/B regression analysis")
    p_ana.add_argument("records_jsonl", type=Path)
    p_ana.add_argument("--budgets", type=Path, default=None)
    p_ana.add_argument("--profile")
    p_ana.add_argument("--json-out", type=Path)
    p_ana.add_argument("--fail-on-regression", action="store_true")

    p_sum = sub.add_parser("summary-markdown", help="Emit Markdown summary")
    p_sum.add_argument("records_jsonl", type=Path)
    p_sum.add_argument("--budgets", type=Path, default=None)
    p_sum.add_argument("--latest-record", type=Path, default=None)
    p_sum.add_argument("--profile")
    p_sum.add_argument("--output", type=Path)

    args = parser.parse_args(argv)

    if args.command == "collect":
        suite_list = [s.strip() for raw in args.suite for s in raw.split(",") if s.strip()]
        categories = (
            _parse_categories(args.categories)
            if (args.categories or (not suite_list and not args.cadence))
            else None
        )
        anneal_root = args.anneal_root.resolve(strict=True)
        git_repo = (args.git_repo or anneal_root).resolve(strict=True)
        target_crates = parse_target_crate_specs(args.target_crate)
        modules = (
            [m.strip() for m in args.modules.split(",") if m.strip()]
            if args.modules
            else None
        )
        tools = _discover_tools(
            anneal_root,
            cli=args.cli,
            capture=args.capture,
            sysroot=args.sysroot,
            lean=args.lean,
            auditor=args.auditor,
            install_root=args.install_root,
            target_dir=args.target_dir,
        )
        record = collect_record(
            anneal_root=anneal_root,
            git_repo=git_repo,
            target_crates=target_crates,
            profile=args.profile,
            categories=categories,
            modules=modules,
            suites=suite_list or None,
            cadence=args.cadence,
            smoke=args.smoke,
            verify_repeats=max(1, args.verify_repeats),
            cold_no_cache_repeats=max(0, args.cold_no_cache_repeats),
            tools=tools,
            omnibus_archive=args.omnibus_archive,
            branch_override=args.branch,
            timeout=args.timeout,
            time_bin=args.time_bin,
        )
        payload = json.dumps(record, indent=2, sort_keys=True) + "\n"
        if args.output:
            _atomic_write_text(args.output, payload)
        else:
            sys.stdout.write(payload)
        if args.render_preview is not None:
            import bench_compile  # noqa: E402
            import check_perf_zone2_clean  # noqa: E402

            prev_dir = args.render_preview
            ensure_not_symlink(prev_dir, "render-preview dir")
            dash_dir = prev_dir / "dashboard"
            ensure_not_symlink(dash_dir, "render-preview dashboard dir")

            def _cleanup_preview_dir() -> None:
                if dash_dir.exists() and not dash_dir.is_symlink():
                    shutil.rmtree(dash_dir, ignore_errors=True)

            try:
                policy_p = anneal_root / "ci" / "zone2_denylist.toml"
                if not policy_p.is_file():
                    policy_p = check_perf_zone2_clean.DEFAULT_POLICY_PATH
                env_hashed = os.environ.get("ANNEAL_ZONE2_HASHED_DENYLIST", "").strip()
                if env_hashed:
                    hashed_p = Path(env_hashed)
                else:
                    hashed_p = anneal_root / "ci" / "zone2_hashed_tokens.toml"
                    if not hashed_p.is_file():
                        hashed_p = check_perf_zone2_clean.DEFAULT_HASHED_PATH
                env_extra = os.environ.get("ANNEAL_ZONE2_EXTRA_DENYLIST", "").strip()
                extra_p = Path(env_extra) if env_extra else None
                env_exempt = os.environ.get(
                    "ANNEAL_ZONE2_EXTRA_SUBJECT_EXEMPTIONS", ""
                ).strip()
                exempt_p = Path(env_exempt) if env_exempt else None
                policy = check_perf_zone2_clean.load_policy(
                    policy_p,
                    hashed_p,
                    extra_denylist_path=extra_p,
                    extra_subject_exemptions_path=exempt_p,
                )
                prev_dir.mkdir(parents=True, exist_ok=True)
                bench_compile.compile_dashboard(
                    [record],
                    dash_dir,
                    budgets_cfg=resolve_budgets_cfg(None, anneal_root=anneal_root),
                    suites_cfg=resolve_suites_cfg(anneal_root=anneal_root),
                    profile=args.profile,
                )
                res = check_perf_zone2_clean.sanitize_stage_dir(dash_dir, policy)
            except Exception as exc:
                _cleanup_preview_dir()
                print(
                    f"Zone-2 preview sanitization failed closed: {exc}",
                    file=sys.stderr,
                )
                return 3
            if res["rc"] != 0:
                _cleanup_preview_dir()
                print(
                    f"Zone-2 sanitizer violations in preview: {res['findings']}",
                    file=sys.stderr,
                )
                return 3
            print(f"Compiled validated preview to {dash_dir}", file=sys.stderr)
        return 0

    if args.command == "validate":
        if args.jsonl:
            recs = load_records_jsonl(args.input)
            print(f"Validated {len(recs)} record(s) in {args.input}")
        else:
            load_record(args.input)
            print(f"Validated record {args.input}")
        return 0

    if args.command == "check-budgets":
        rec = load_record(args.record)
        cfg = load_budgets(args.budgets)
        prior_history: list[dict[str, Any]] | None = None
        if args.history is not None:
            ensure_not_symlink(args.history, "records JSONL")
            if not args.history.is_file():
                raise ValidationError(f"missing history file: {args.history}")
            hist_recs = load_records_jsonl(args.history)
            rec_key = (rec["commit"]["unix_ts"], rec["commit"]["sha"])
            prior_history = [
                r
                for r in hist_recs
                if r["environment"]["profile"] == rec["environment"]["profile"]
                and r["commit"]["sha"] != rec["commit"]["sha"]
                and (r["commit"]["unix_ts"], r["commit"]["sha"]) < rec_key
            ]
        violations, skipped = evaluate_budgets_with_diagnostics(
            rec, cfg, history=prior_history
        )
        if args.json_out:
            _atomic_write_text(
                args.json_out,
                json.dumps(
                    {
                        "violations": violations,
                        "skipped_regression_gates": skipped,
                    },
                    indent=2,
                )
                + "\n",
            )
        for skip in skipped:
            if skip["reason"] == "below_min_count":
                print(
                    f"regression gate skipped ({skip['metric']}): "
                    f"{skip['count_metric']}={skip['count_value']} < "
                    f"{skip['min_count_value']}"
                )
            elif skip["reason"] == "missing_min_count_metric":
                print(
                    f"regression gate skipped ({skip['metric']}): "
                    f"missing {skip['count_metric']} "
                    f"(requires >= {skip['min_count_value']})"
                )
            else:
                print(
                    f"regression gate skipped ({skip['metric']}): "
                    f"{skip['history_count']}/{skip['min_history']} baseline "
                    f"records ({skip['reason']})"
                )
        if violations:
            for v in violations:
                print(
                    f"BUDGET VIOLATION {v['metric']}: value={v['value']} "
                    f"({v['kind']}={v['limit']})",
                    file=sys.stderr,
                )
            return 1
        print(f"All {len(rec['metrics'])} metrics within Tier A budgets.")
        return 0

    if args.command == "append":
        rec = load_record(args.record)
        updated = append_record(args.records_jsonl, rec)
        print(f"Stored {len(updated)} total record(s) in {args.records_jsonl}")
        return 0

    if args.command == "analyze":
        recs = load_records_jsonl(args.records_jsonl)
        cfg = resolve_budgets_cfg(args.budgets)
        report = analyze_history(recs, cfg, profile=args.profile)
        payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
        if args.json_out:
            _atomic_write_text(args.json_out, payload)
        else:
            sys.stdout.write(payload)
        if args.fail_on_regression:
            blocking = [
                a
                for a in report["latest_anomalies"]
                if a["kind"] in ("confirmed_regression", "budget_breach")
            ]
            if blocking:
                return 1
        return 0

    if args.command == "summary-markdown":
        recs = load_records_jsonl(args.records_jsonl)
        cfg = resolve_budgets_cfg(args.budgets)
        latest_rec = load_record(args.latest_record) if args.latest_record else None
        md = render_summary_markdown(
            recs, cfg, profile=args.profile, latest_record=latest_rec
        )
        if args.output:
            _atomic_write_text(args.output, md)
        else:
            sys.stdout.write(md)
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
