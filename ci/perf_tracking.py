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
from datetime import datetime, timezone
import fnmatch
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any, Mapping

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import anneal_ci_lib  # noqa: E402
import prebuild_bundled_oleans  # noqa: E402
import verify_zerocopy  # noqa: E402

RECORD_SCHEMA = "anneal-perf-record/v1"
BUDGETS_SCHEMA = "anneal-perf-budgets/v1"
PROOF_UNITS_SCHEMA = "anneal-proof-units/v1"
SEMANTICS_DETAIL_V2_SCHEMA = "anneal-semantic-detail/v2"
DEFAULT_REPO_SLUG = "google/anneal"
ALPHA_NOTICE = (
    "Alpha software — automated CI checks only; not yet audited "
    "(this is alpha software!)."
)

ALLOWED_TOP_LEVEL_KEYS = frozenset(
    {"schema", "commit", "environment", "sampling", "metrics"}
)
ALLOWED_UNIT_ROLES = frozenset({"anneal_builtin", "downstream_canary"})
ALLOWED_STABILITY_CHANNELS = frozenset({"stable", "unstable"})
ALLOWED_OVERALL_STATUSES = frozenset({"PASS", "UNVERIFIED"})
VERIFIED_UNIT_STATUSES = frozenset({"selected_unit_verified", "crate_verified"})
PROOF_UNIT_INT_KEYS = (
    "commit_unix_ts",
    "sorry_count",
    "spec_loc",
    "proof_loc",
    "verified_fn_count",
    "dsimp_count",
    "rfl_count",
    "census_entry_count",
    "peak_rss_kib",
    "verify_wall_ms",
)
REQUIRED_COMMIT_KEYS = frozenset(
    {"sha", "short_sha", "timestamp", "unix_ts", "subject", "branch"}
)
OPTIONAL_COMMIT_KEYS = frozenset({"repo_url"})
ALLOWED_COMMIT_KEYS = REQUIRED_COMMIT_KEYS | OPTIONAL_COMMIT_KEYS
GITHUB_REPO_URL_RE = re.compile(
    r"\Ahttps://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\Z"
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
REQUIRED_SAMPLING_KEYS = frozenset({"verify_repeats", "aggregation"})
ALLOWED_SAMPLING_KEYS = REQUIRED_SAMPLING_KEYS | frozenset({"rss_method"})

SHA40_RE = re.compile(r"\A[0-9a-f]{40}\Z")
SHA256_RE = re.compile(r"\A[0-9a-f]{64}\Z")
SLUG_ID_RE = re.compile(r"\A[A-Za-z0-9][A-Za-z0-9._-]{0,127}\Z")
BRANCH_RE = re.compile(r"\A[A-Za-z0-9][A-Za-z0-9._/-]{0,127}\Z")
ISO_UTC_RE = re.compile(
    r"\A20\d{2}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d{1,6})?Z\Z"
)
REPO_SLUG_RE = re.compile(
    r"\A(?!\.\.?(?:/|\Z))[A-Za-z0-9._-]{1,64}/(?!\.\.?\Z)[A-Za-z0-9._-]{1,128}\Z"
)
METRIC_ID_RE = re.compile(r"\A[a-z0-9_]+(\.[a-z0-9_-]+){2,}\Z")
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
    # nor uploaded from `.git`-less `ci-core` `anneal-ws-test` runs yet.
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
}

DEFAULT_BUDGETS_PATH = _CI_DIR / "perf_budgets.json"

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


class ValidationError(ValueError):
    """Raised when telemetry or budget inputs violate schema invariants."""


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


def validate_github_repo_url(repo_url: Any) -> str:
    """Validate an optional GitHub repository URL (`https://github.com/org/repo`)."""
    if not isinstance(repo_url, str):
        raise ValidationError(f"invalid GitHub repo_url {repo_url!r}; must be string")
    cleaned = repo_url.rstrip("/")
    if not GITHUB_REPO_URL_RE.match(cleaned):
        raise ValidationError(
            f"invalid GitHub repo_url {repo_url!r}; expected {GITHUB_REPO_URL_RE.pattern}"
        )
    owner, repo = cleaned[len("https://github.com/") :].split("/", 1)
    if owner in (".", "..") or repo in (".", ".."):
        raise ValidationError(
            f"invalid GitHub owner/repo path segment in {repo_url!r}"
        )
    return cleaned


def validate_record(record: Any) -> dict[str, Any]:
    """Validate one `anneal-perf-record/v1` object fail-closed."""
    if not isinstance(record, dict):
        raise ValidationError("record must be a JSON object")

    keys = set(record.keys())
    unknown = keys - ALLOWED_TOP_LEVEL_KEYS
    if unknown:
        raise ValidationError(f"unknown top-level keys: {sorted(unknown)}")
    missing = ALLOWED_TOP_LEVEL_KEYS - keys
    if missing:
        raise ValidationError(f"missing top-level keys: {sorted(missing)}")

    if record["schema"] != RECORD_SCHEMA:
        raise ValidationError(
            f"unsupported schema {record['schema']!r} (expected {RECORD_SCHEMA!r})"
        )

    commit = record["commit"]
    if not isinstance(commit, dict):
        raise ValidationError("commit must be an object")
    c_keys = set(commit.keys())
    if not REQUIRED_COMMIT_KEYS.issubset(c_keys) or (c_keys - ALLOWED_COMMIT_KEYS):
        raise ValidationError(
            f"commit keys mismatch: {sorted(c_keys)} vs {sorted(REQUIRED_COMMIT_KEYS)}"
        )
    if "repo_url" in commit:
        validate_github_repo_url(commit["repo_url"])
    if not isinstance(commit["sha"], str) or not SHA40_RE.match(commit["sha"]):
        raise ValidationError(f"invalid 40-hex commit.sha: {commit['sha']!r}")
    for str_k in ("short_sha", "timestamp", "subject", "branch"):
        if not isinstance(commit[str_k], str) or not commit[str_k]:
            if str_k == "subject" and isinstance(commit[str_k], str):
                continue
            raise ValidationError(f"commit.{str_k} must be a non-empty string")
    if not _is_non_bool_int(commit["unix_ts"]) or commit["unix_ts"] < 0:
        raise ValidationError(f"invalid commit.unix_ts: {commit['unix_ts']!r}")

    env = record["environment"]
    if not isinstance(env, dict):
        raise ValidationError("environment must be an object")
    e_keys = set(env.keys())
    if e_keys != REQUIRED_ENV_KEYS:
        raise ValidationError(
            f"environment keys mismatch: {sorted(e_keys)} vs {sorted(REQUIRED_ENV_KEYS)}"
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
    if not _is_non_bool_int(env["vcpu_count"]) or env["vcpu_count"] < 1:
        raise ValidationError(f"invalid environment.vcpu_count: {env['vcpu_count']!r}")
    if not _is_non_bool_int(env["ram_total_kib"]) or env["ram_total_kib"] < 0:
        raise ValidationError(
            f"invalid environment.ram_total_kib: {env['ram_total_kib']!r}"
        )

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

    metrics = record["metrics"]
    if not isinstance(metrics, dict) or not metrics:
        raise ValidationError("metrics must be a non-empty object")
    for metric_id, val in metrics.items():
        if not isinstance(metric_id, str) or not METRIC_ID_RE.match(metric_id):
            raise ValidationError(f"invalid metric ID: {metric_id!r}")
        category = metric_id.split(".", 1)[0]
        if category not in ALLOWED_CATEGORIES:
            raise ValidationError(
                f"unknown metric category {category!r} in {metric_id!r}"
            )
        if not _is_finite_nonneg_number(val):
            raise ValidationError(
                f"metric {metric_id!r} must be finite non-negative number, got {val!r}"
            )
    return record


def load_record(path: Path) -> dict[str, Any]:
    """Read and validate one JSON telemetry record."""
    ensure_not_symlink(path, "record file")
    try:
        raw = path.read_text(encoding="utf-8")
        data = json.loads(raw)
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValidationError(f"cannot parse record {path}: {exc}") from exc
    return validate_record(data)


def load_records_jsonl(path: Path) -> list[dict[str, Any]]:
    """Read and validate all non-empty lines of a JSONL telemetry log."""
    ensure_not_symlink(path, "records JSONL")
    if not path.exists():
        return []
    records: list[dict[str, Any]] = []
    for lineno, line in enumerate(
        path.read_text(encoding="utf-8").splitlines(), start=1
    ):
        stripped = line.strip()
        if not stripped:
            continue
        try:
            obj = json.loads(stripped)
            records.append(validate_record(obj))
        except (json.JSONDecodeError, ValidationError) as exc:
            raise ValidationError(f"{path}:{lineno}: {exc}") from exc
    return records


def _must(cond: bool, msg: str) -> None:
    if not cond:
        raise ValidationError(msg)


_NO_DUP = {"object_pairs_hook": anneal_ci_lib.reject_duplicate_json_keys}


def _check_obj(
    obj: Any,
    label: str,
    *,
    ints: tuple[str, ...] = (),
    bools: tuple[str, ...] = (),
    slugs: tuple[str, ...] = (),
    opt_slugs: tuple[str, ...] = (),
    strs: tuple[str, ...] = (),
    lists: tuple[str, ...] = (),
    extra: tuple[str, ...] = (),
) -> dict[str, Any]:
    _must(isinstance(obj, dict), f"{label} must be a JSON object")
    req = frozenset((*ints, *bools, *slugs, *opt_slugs, *strs, *lists, *extra))
    keys = set(obj.keys())
    _must(not (keys - req), f"{label} unknown keys: {sorted(keys - req)}")
    _must(not (req - keys), f"{label} missing keys: {sorted(req - keys)}")
    for fields, pred, kind in (
        (ints, lambda v: _is_non_bool_int(v) and v >= 0, "non-negative int"),
        (bools, lambda v: isinstance(v, bool), "boolean"),
        (slugs, lambda v: isinstance(v, str) and bool(SLUG_ID_RE.match(v)), "slug"),
        (
            opt_slugs,
            lambda v: isinstance(v, str) and (not v or bool(SLUG_ID_RE.match(v))),
            "slug",
        ),
        (strs, lambda v: isinstance(v, str), "str"),
        (lists, lambda v: isinstance(v, list), "list"),
    ):
        for k in fields:
            _must(pred(obj[k]), f"invalid {label}.{k} ({kind}): {obj[k]!r}")
    return obj


def _require_regex(val: Any, pattern: re.Pattern[str], label: str) -> str:
    _must(
        isinstance(val, str) and bool(pattern.match(val)),
        f"invalid {label}: {val!r}",
    )
    return val


def _require_branch(val: Any, label: str) -> str:
    s = _require_regex(val, BRANCH_RE, label)
    _must(
        ".." not in s and "//" not in s and not s.endswith(("/", ".lock")),
        f"bad {label}: {s!r}",
    )
    return s


def _parse_utc_ts(val: Any, label: str) -> datetime:
    s = _require_regex(val, ISO_UTC_RE, label)
    try:
        return datetime.fromisoformat(s[:-1] + "+00:00")
    except ValueError as exc:
        raise ValidationError(f"invalid {label}: {val!r}") from exc


def _check_repo_sha_ts(obj: dict[str, Any], label: str) -> None:
    _require_regex(obj["repo"], REPO_SLUG_RE, f"{label}.repo")
    _require_regex(obj["commit_sha"], SHA40_RE, f"{label}.commit_sha")
    _parse_utc_ts(obj["evaluated_at_utc"], f"{label}.evaluated_at_utc")


def _write_json(path: Path, obj: dict[str, Any]) -> None:
    ensure_not_symlink(path, "json file")
    _atomic_write_text(path, json.dumps(obj, indent=2, sort_keys=True) + "\n")


def _load_json_validated(path: Path, label: str, validator: Any) -> dict[str, Any]:
    ensure_not_symlink(path, f"{label} file")
    try:
        return validator(json.loads(path.read_text(encoding="utf-8"), **_NO_DUP))
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        raise ValidationError(f"cannot parse {label} {path}: {exc}") from exc


def _require_in(val: Any, allowed: frozenset[str], label: str) -> str:
    _must(isinstance(val, str) and val in allowed, f"invalid {label}: {val!r}")
    return val


def validate_proof_units(payload: Any) -> dict[str, Any]:
    """Validate one `anneal-proof-units/v1` payload fail-closed."""
    obj = _check_obj(
        payload,
        "proof-units",
        ints=("commit_unix_ts",),
        lists=("units",),
        extra=("schema", "repo", "branch", "commit_sha", "evaluated_at_utc"),
    )
    _must(
        obj["schema"] == PROOF_UNITS_SCHEMA,
        f"unsupported proof-units schema {obj['schema']!r}",
    )
    _check_repo_sha_ts(obj, "proof-units")
    _require_branch(obj["branch"], "proof-units.branch")
    seen: set[str] = set()
    for idx, raw in enumerate(obj["units"]):
        lbl = f"proof-units.units[{idx}]"
        u = _check_obj(
            raw,
            lbl,
            ints=PROOF_UNIT_INT_KEYS,
            bools=("verified", "manifest_valid"),
            slugs=("unit_id",),
            strs=("specification", "theorem"),
            lists=("axioms",),
            extra=(
                "repo",
                "branch",
                "commit_sha",
                "evaluated_at_utc",
                "olean_bytes",
                "unit_role",
                "model_manifest_sha256",
            ),
        )
        _must(
            u["unit_id"] not in seen, f"duplicate proof unit_id: {u['unit_id']!r}"
        )
        seen.add(u["unit_id"])
        for k in (
            "repo",
            "branch",
            "commit_sha",
            "commit_unix_ts",
            "evaluated_at_utc",
        ):
            _must(u[k] == obj[k], f"{lbl}.{k} mismatches snapshot envelope")
        _require_in(u["unit_role"], ALLOWED_UNIT_ROLES, f"{lbl}.unit_role")
        mms = u["model_manifest_sha256"]
        _must(
            isinstance(mms, str) and (not mms or bool(SHA256_RE.match(mms))),
            f"{lbl}.model_manifest_sha256 invalid: {mms!r}",
        )
        _must(
            all(isinstance(a, str) and a for a in u["axioms"]),
            f"{lbl}.axioms invalid",
        )
        _must(
            not u["manifest_valid"] or u["sorry_count"] == 0,
            f"{lbl}: manifest_valid w/ sorry",
        )
        if u["verified"]:
            _must(
                u["sorry_count"] == 0
                and u["manifest_valid"]
                and u["specification"]
                and u["theorem"],
                f"{lbl}: missing proof evidence",
            )
            _must(
                set(u["axioms"]).issubset(verify_zerocopy.ALLOWED_AXIOMS),
                f"{lbl}: unapproved axioms {u['axioms']!r}",
            )
        ob = u["olean_bytes"]
        _must(
            ob is None or (_is_non_bool_int(ob) and ob >= 0),
            f"{lbl}.olean_bytes invalid",
        )
    return obj


def load_proof_units(path: Path) -> dict[str, Any]:
    """Read and validate one `proof-units.json` snapshot fail-closed."""
    return _load_json_validated(path, "proof-units", validate_proof_units)


def _pu_rank(p: dict[str, Any]) -> tuple[bool, int, datetime]:
    ev = _parse_utc_ts(p["evaluated_at_utc"], "evaluated_at_utc")
    return (p["branch"] == "main", int(p["commit_unix_ts"]), ev)


def write_proof_units(
    path: Path,
    payload: dict[str, Any],
    *,
    main_only: bool = False,
) -> dict[str, Any]:
    """Validate and update `proof-units.json` without channel or commit regression."""
    val = validate_proof_units(payload)
    ensure_not_symlink(path, "proof-units file")
    cur = load_proof_units(path) if path.exists() else None
    if (main_only and val["branch"] != "main") or (
        cur and _pu_rank(cur) > _pu_rank(val)
    ):
        return cur if cur is not None else val
    _write_json(path, val)
    return val


def _validate_detail_v2(detail: Any) -> dict[str, Any]:
    d = _check_obj(
        detail,
        "detail",
        ints=("upstream_pin_patch_count",),
        extra=(
            "schema",
            "stability_channel",
            "trusted_tree_sha256",
            "prototype_meta",
            "measured_proof_units",
        ),
    )
    _must(
        d["schema"] == SEMANTICS_DETAIL_V2_SCHEMA,
        f"unsupported detail.schema {d['schema']!r}",
    )
    _require_in(
        d["stability_channel"],
        ALLOWED_STABILITY_CHANNELS,
        "detail.stability_channel",
    )
    _require_regex(
        d["trusted_tree_sha256"], SHA256_RE, "detail.trusted_tree_sha256"
    )
    _check_obj(
        d["prototype_meta"],
        "detail.prototype_meta",
        bools=("is_prototype",),
        strs=("stamp", "hash_root"),
    )
    mpu = _check_obj(
        d["measured_proof_units"],
        "detail.measured_proof_units",
        bools=("lean_export_included_in_collect",),
        ints=(
            "builtin_count",
            "downstream_canary_count",
            "verified_count",
            "total_count",
        ),
    )
    _must(
        mpu["builtin_count"] + mpu["downstream_canary_count"]
        == mpu["total_count"],
        "measured_proof_units role counts do not sum to total_count",
    )
    _must(
        mpu["verified_count"] <= mpu["total_count"],
        "verified_count exceeds total_count",
    )
    return d


def validate_semantics_detail(record: Any) -> dict[str, Any]:
    """Validate one `semantics-detail.jsonl` row embedding v2 detail."""
    row = _check_obj(
        record,
        "semantics-detail",
        ints=("commit_unix_ts", "order_key"),
        slugs=("env_profile",),
        strs=("alpha_notice", "source_url"),
        lists=("measured_categories",),
        extra=(
            "repo",
            "branch",
            "commit_sha",
            "evaluated_at_utc",
            "stability_channel",
            "assurance_tier",
            "overall_status",
            "detail",
        ),
    )
    _check_repo_sha_ts(row, "semantics-detail")
    br = _require_branch(row["branch"], "semantics-detail.branch")
    ch = _require_in(
        row["stability_channel"], ALLOWED_STABILITY_CHANNELS, "stability_channel"
    )
    _must(row["assurance_tier"] == "alpha_unaudited", "invalid assurance_tier")
    st = _require_in(
        row["overall_status"], ALLOWED_OVERALL_STATUSES, "overall_status"
    )
    _must(bool(row["alpha_notice"]), "semantics-detail.alpha_notice must be non-empty")
    _must(
        row["order_key"] == row["commit_unix_ts"],
        "order_key mismatches commit_unix_ts",
    )
    _must(
        row["source_url"]
        == f"https://github.com/{row['repo']}/commit/{row['commit_sha']}",
        "semantics-detail.source_url mismatch",
    )
    cats = row["measured_categories"]
    _must(
        bool(cats)
        and all(isinstance(c, str) and c in ALLOWED_CATEGORIES for c in cats)
        and len(set(cats)) == len(cats),
        "invalid semantics-detail.measured_categories",
    )
    detail = _validate_detail_v2(row["detail"])
    exp_ch = "stable" if br == "main" else "unstable"
    pm = detail["prototype_meta"]
    p_iso = br != "main"
    mpu = detail["measured_proof_units"]
    _must(
        ch == exp_ch
        and detail["stability_channel"] == exp_ch
        and bool(pm["stamp"]) == p_iso
        and pm["is_prototype"] == p_iso
        and pm["hash_root"] == "trusted/**",
        "branch/stability_channel/prototype_meta mismatch",
    )
    ok = mpu["total_count"] > 0 and mpu["verified_count"] == mpu["total_count"]
    _must(
        st == ("PASS" if ok else "UNVERIFIED"),
        f"overall_status {st!r} mismatch",
    )
    return row


def load_semantics_detail(path: Path) -> dict[str, Any]:
    """Read and validate one semantics-detail JSON record."""
    return _load_json_validated(path, "semantics-detail", validate_semantics_detail)


def load_semantics_detail_jsonl(path: Path) -> list[dict[str, Any]]:
    """Read and validate all lines of `semantics-detail.jsonl`."""
    ensure_not_symlink(path, "semantics-detail JSONL")
    if not path.exists():
        return []
    rows: list[dict[str, Any]] = []
    for lineno, line in enumerate(
        path.read_text(encoding="utf-8").splitlines(), start=1
    ):
        if s := line.strip():
            try:
                rows.append(validate_semantics_detail(json.loads(s, **_NO_DUP)))
            except ValueError as exc:
                raise ValidationError(f"{path}:{lineno}: {exc}") from exc
    return rows


def append_semantics_detail(
    jsonl_path: Path, record: dict[str, Any]
) -> list[dict[str, Any]]:
    """Idempotently upsert `(commit_sha, env_profile, stability_channel)`."""
    validate_semantics_detail(record)
    key = (
        record["commit_sha"],
        record["env_profile"],
        record["stability_channel"],
    )
    updated = sorted(
        [
            i
            for i in load_semantics_detail_jsonl(jsonl_path)
            if (i["commit_sha"], i["env_profile"], i["stability_channel"]) != key
        ]
        + [record],
        key=lambda r: (
            r["order_key"],
            r["commit_sha"],
            r["env_profile"],
            r["stability_channel"],
        ),
    )
    _atomic_write_text(
        jsonl_path,
        "".join(
            json.dumps(r, sort_keys=True, separators=(",", ":")) + "\n"
            for r in updated
        ),
    )
    return updated


def _walk_no_symlinks(
    root_dir: Path, label: str, *, skip_dirs: tuple[str, ...] = ()
) -> list[Path]:
    ensure_not_symlink(root_dir, label)
    if not root_dir.is_dir():
        return []
    files: list[Path] = []
    for r_s, dirs, fns in os.walk(root_dir, followlinks=False):
        rp = Path(r_s)
        dirs[:] = [
            d
            for d in sorted(dirs)
            if ensure_not_symlink(rp / d, f"{label} subdir") is None
            and d not in skip_dirs
        ]
        for name in sorted(fns):
            ensure_not_symlink(fp := rp / name, f"{label} file")
            files.append(fp)
    return files


def compute_trusted_tree_sha256(anneal_root: Path) -> str:
    """Hash tracked `trusted/**` files deterministically while rejecting symlinks."""
    ensure_not_symlink(trusted_dir := anneal_root / "trusted", "trusted")
    _must(trusted_dir.is_dir(), f"missing trusted directory: {trusted_dir}")
    if (anneal_root / ".git").exists():
        raw = subprocess.check_output(
            [
                "git",
                *anneal_ci_lib.SAFE_GIT_FLAGS,
                "-C",
                str(anneal_root),
                "ls-files",
                "-z",
                "--",
                "trusted",
            ],
            env=dict(os.environ, GIT_OPTIONAL_LOCKS="0"),
        )
        paths = [
            _check_contained_no_symlinks(anneal_root, b.decode(), "trusted")
            for b in raw.split(b"\0")
            if b
        ]
        _must(
            all(p.is_file() for p in paths),
            "missing tracked file under trusted/",
        )
    else:
        skip = ("target", "__pycache__", ".lake")
        paths = _walk_no_symlinks(trusted_dir, "trusted", skip_dirs=skip)
    _must(bool(paths), f"no files found under {trusted_dir}")
    h = hashlib.sha256()
    for fp in sorted(paths, key=lambda p: p.relative_to(anneal_root).as_posix()):
        rel = fp.relative_to(anneal_root).as_posix()
        data = fp.read_bytes()
        h.update(f"{rel}\0{len(data)}\0".encode("utf-8") + data)
    return h.hexdigest()


def read_vendor_patch_count(anneal_root: Path) -> int:
    """Return `len(patched_files)` from `vendor/lean-miri/UPSTREAM_PIN.json`."""
    pin = _check_contained_no_symlinks(
        anneal_root, "vendor/lean-miri/UPSTREAM_PIN.json", "pin"
    )
    data = _load_json_validated(pin, "UPSTREAM_PIN.json", lambda d: d)
    patched = data.get("patched_files") if isinstance(data, dict) else None
    _must(
        isinstance(patched, list)
        and all(
            (isinstance(p, dict) and isinstance(p.get("path"), str) and p["path"])
            or (isinstance(p, str) and p)
            for p in patched
        ),
        f"invalid patched_files in {pin}",
    )
    return len(patched)


def _sum_exported_olean_bytes(artifacts_dir: Path | None) -> int | None:
    if artifacts_dir is None:
        return None
    oleans = [
        f
        for f in _walk_no_symlinks(artifacts_dir / "lean-lib", "lean-lib")
        if ".olean" in f.name
    ]
    proofs = [f for f in oleans if f.name.startswith("Proof.olean")]
    return sum(f.stat().st_size for f in (proofs or oleans)) if oleans else None


def _check_contained_no_symlinks(
    root_dir: Path, raw_rel: str, label: str
) -> Path:
    rel_p = Path(raw_rel)
    _must(
        not rel_p.is_absolute() and ".." not in rel_p.parts,
        f"{label} escapes: {raw_rel!r}",
    )
    cur = root_dir
    for part in rel_p.parts:
        ensure_not_symlink(cur := cur / part, label)
    return cur


def _unit_source_stats(
    unit_dir: Path, req: dict[str, Any] | None = None
) -> tuple[int, ...]:
    """Return `(spec_loc, proof_loc, dsimp_count, rfl_count)` for one unit."""
    ensure_not_symlink(unit_dir, "proof unit dir")
    ensure_not_symlink(rp := unit_dir / "request.json", "request.json")
    if req is None and rp.is_file():
        req = json.loads(rp.read_text(encoding="utf-8"), **_NO_DUP)
    cfg = req.get("proof", {}) if isinstance(req, dict) else {}
    chk = _check_contained_no_symlinks
    src_root = chk(unit_dir, str(cfg.get("source_root", ".")), "source_root")
    by_role: dict[str, list[Path]] = {"specification": [], "proof": []}
    for src in cfg.get("sources", []) or []:
        if isinstance(src, dict) and src.get("path") and src.get("role") in by_role:
            by_role[src["role"]].append(
                chk(src_root, str(src["path"]), src["role"])
            )
    spec_loc = proof_loc = dsimp_count = rfl_count = 0
    for role, fallback in (("specification", "Spec.lean"), ("proof", "Proof.lean")):
        for p in by_role[role] or [src_root / fallback]:
            ensure_not_symlink(p, f"{role} source")
            if p.is_file():
                txt = p.read_text(encoding="utf-8")
                if role == "specification":
                    spec_loc += len(txt.splitlines())
                    continue
                proof_loc += len(txt.splitlines())
                s = verify_zerocopy._strip_lean_comments_and_strings(txt)
                dsimp_count += len(re.findall(r"\bdsimp\b", s))
                rfl_count += len(re.findall(r"\brfl\b", s))
    return spec_loc, proof_loc, dsimp_count, rfl_count


def _extract_proof_unit_entry(
    *,
    unit_id: str,
    unit_role: str,
    unit_dir: Path,
    receipt: dict[str, Any],
    meas: SubprocessMeasurement,
    artifacts_dir: Path | None = None,
    request: dict[str, Any] | None = None,
) -> dict[str, Any]:
    audit = receipt.get("audit") or {}
    raw_sorry = audit.get("sorryDeclarations")
    alt = audit.get("checkedAlternateProofs")
    sorry_count = len(raw_sorry) if isinstance(raw_sorry, list) else 0
    manifest_valid = (
        isinstance(raw_sorry, list)
        and audit.get("replay") is True
        and audit.get("exactType") is True
        and alt == 0
        and _is_non_bool_int(alt)
        and sorry_count == 0
    )
    spec_loc, proof_loc, dsimp_count, rfl_count = _unit_source_stats(
        unit_dir, request
    )
    sel = receipt.get("selected") or []
    raw_c = receipt.get("census")
    c = sel if raw_c is None else raw_c
    timing = receipt.get("timing_ms") or {}
    return {
        "unit_id": unit_id,
        "unit_role": unit_role,
        "sorry_count": int(sorry_count),
        "verified": bool(
            receipt.get("status") in VERIFIED_UNIT_STATUSES and manifest_valid
        ),
        "manifest_valid": bool(manifest_valid),
        "theorem": str(audit.get("theorem") or ""),
        "specification": str(audit.get("specification") or ""),
        "spec_loc": spec_loc,
        "proof_loc": proof_loc,
        "dsimp_count": dsimp_count,
        "rfl_count": rfl_count,
        "axioms": [str(a) for a in (audit.get("axioms") or []) if a],
        "verified_fn_count": len(sel) if isinstance(sel, list) else 0,
        "census_entry_count": len(c) if isinstance(c, list) else 0,
        "olean_bytes": _sum_exported_olean_bytes(artifacts_dir),
        "peak_rss_kib": int(meas.maxrss_kib),
        "verify_wall_ms": int(round(float(timing.get("total", meas.elapsed_ms)))),
        "model_manifest_sha256": str(receipt.get("model_manifest_sha256") or ""),
    }


def build_proof_units_payload(
    *,
    unit_entries: list[dict[str, Any]],
    commit_meta: dict[str, Any],
    repo: str,
    evaluated_at_utc: str,
) -> dict[str, Any]:
    """Assemble and validate an `anneal-proof-units/v1` snapshot."""
    shared = {
        "repo": repo,
        "branch": commit_meta["branch"],
        "commit_sha": commit_meta["sha"],
        "commit_unix_ts": commit_meta["unix_ts"],
        "evaluated_at_utc": evaluated_at_utc,
    }
    units = sorted(
        (dict(e, **shared) for e in unit_entries),
        key=lambda u: (u["unit_role"], u["unit_id"]),
    )
    return validate_proof_units(
        {"schema": PROOF_UNITS_SCHEMA, **shared, "units": units}
    )


def build_semantics_detail_row(
    *,
    anneal_root: Path,
    commit_meta: dict[str, Any],
    repo: str,
    profile: str,
    evaluated_at_utc: str,
    unit_entries: list[dict[str, Any]],
    measured_categories: list[str],
    lean_export_included_in_collect: bool = False,
) -> dict[str, Any]:
    """Assemble one strictly factual `semantics-detail.jsonl` v2 row."""
    br, sha, ts = (
        commit_meta["branch"],
        commit_meta["sha"],
        commit_meta["unix_ts"],
    )
    ch = "stable" if br == "main" else "unstable"
    ver_cnt = sum(1 for u in unit_entries if u["verified"])
    bi = sum(1 for u in unit_entries if u["unit_role"] == "anneal_builtin")
    detail = {
        "schema": SEMANTICS_DETAIL_V2_SCHEMA,
        "stability_channel": ch,
        "trusted_tree_sha256": compute_trusted_tree_sha256(anneal_root),
        "upstream_pin_patch_count": read_vendor_patch_count(anneal_root),
        "prototype_meta": {
            "is_prototype": br != "main",
            "hash_root": "trusted/**",
            "stamp": "" if br == "main" else f"PROTOTYPE@{commit_meta['short_sha']}",
        },
        "measured_proof_units": {
            "builtin_count": bi,
            "downstream_canary_count": len(unit_entries) - bi,
            "verified_count": ver_cnt,
            "total_count": len(unit_entries),
            "lean_export_included_in_collect": lean_export_included_in_collect,
        },
    }
    return validate_semantics_detail(
        {
            "repo": repo,
            "branch": br,
            "commit_sha": sha,
            "order_key": ts,
            "commit_unix_ts": ts,
            "evaluated_at_utc": evaluated_at_utc,
            "env_profile": profile,
            "stability_channel": ch,
            "alpha_notice": ALPHA_NOTICE,
            "assurance_tier": "alpha_unaudited",
            "measured_categories": sorted(measured_categories),
            "overall_status": (
                "PASS"
                if unit_entries and ver_cnt == len(unit_entries)
                else "UNVERIFIED"
            ),
            "source_url": f"https://github.com/{repo}/commit/{sha}",
            "detail": detail,
        }
    )


def load_budgets(path: Path) -> dict[str, Any]:
    """Read and validate `anneal-perf-budgets/v1` JSON."""
    ensure_not_symlink(path, "budgets file")
    if not path.is_file():
        raise ValidationError(f"missing budgets file: {path}")
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.get("schema") != BUDGETS_SCHEMA:
        raise ValidationError(f"unsupported budgets schema in {path}")
    rolling = dict(DEFAULT_ROLLING_POLICY)
    raw_rolling = data.get("rolling", {})
    if not isinstance(raw_rolling, dict):
        raise ValidationError("budgets.rolling must be an object")
    rolling.update(raw_rolling)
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
                not isinstance(cnt_m, str)
                or not METRIC_ID_RE.match(cnt_m)
                or cnt_m.split(".", 1)[0] not in ALLOWED_CATEGORIES
            ):
                raise ValidationError(
                    f"budgets[{idx}].min_count_metric invalid: {cnt_m!r}"
                )
            if not _is_finite_nonneg_number(rule["min_count_value"]):
                raise ValidationError(
                    f"budgets[{idx}].min_count_value invalid: {rule['min_count_value']!r}"
                )
    return {"schema": BUDGETS_SCHEMA, "rolling": rolling, "budgets": budgets}


def resolve_budgets_cfg(explicit_path: Path | None) -> dict[str, Any] | None:
    """Load explicit `--budgets` fail-closed, or default budgets if present."""
    if explicit_path is not None:
        return load_budgets(explicit_path)
    if DEFAULT_BUDGETS_PATH.exists() or DEFAULT_BUDGETS_PATH.is_symlink():
        return load_budgets(DEFAULT_BUDGETS_PATH)
    return None


def describe_metric(metric_id: str) -> dict[str, Any]:
    """Infer canonical `MetricDescriptor` metadata from a metric ID."""
    if not METRIC_ID_RE.match(metric_id):
        raise ValidationError(f"invalid metric ID: {metric_id!r}")
    parts = metric_id.split(".")
    category = parts[0]
    if category not in ALLOWED_CATEGORIES:
        raise ValidationError(f"unknown category in metric ID: {metric_id!r}")

    if category == "verify":
        subject = parts[1]
        measure = parts[2]
        if measure == "f1_total_ms":
            return {
                "id": metric_id,
                "label": f"{subject} verify (F1 total, capture included)",
                "category": "verify",
                "group": f"verify.{subject}.f1",
                "unit": "ms",
                "direction": "lower_is_better",
                "deterministic": False,
            }
        if measure == "t_incr_ms":
            return {
                "id": metric_id,
                "label": f"{subject} verify (T_incr warm incremental)",
                "category": "verify",
                "group": f"verify.{subject}.t_incr",
                "unit": "ms",
                "direction": "lower_is_better",
                "deterministic": False,
            }
        if measure in ("proof_lines_count", "spec_lines_count", "rust_lines_count"):
            kind = measure.removesuffix("_lines_count")
            return {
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
        if measure in ("proof_to_rust_ratio", "spec_to_rust_ratio"):
            is_proof = measure == "proof_to_rust_ratio"
            return {
                "id": metric_id,
                "label": (
                    f"{subject} proof-to-Rust ratio (R)"
                    if is_proof
                    else f"{subject} spec-to-Rust ratio"
                ),
                "category": "verify",
                "group": f"verify.{subject}.ratio",
                "unit": "x",
                "direction": "lower_is_better" if is_proof else "informational",
                "deterministic": True,
            }
        if measure.endswith("_ms"):
            mode_raw, sep, sub_raw = measure.removesuffix("_ms").partition("_audit_")
            if sep and sub_raw in _AUDIT_TIMING_SLUGS:
                return {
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
        if measure.endswith("_total_ms"):
            phase = "total"
        elif measure.endswith("_capture_ms"):
            phase = "capture"
        elif measure.endswith("_proof_audit_ms"):
            phase = "proof_audit"
        else:
            phase = measure
        mode = measure.removesuffix(f"_{phase}_ms").replace("_", " ")
        return {
            "id": metric_id,
            "label": f"{subject} verify ({mode}, {phase.replace('_', ' ')})",
            "category": "verify",
            "group": f"verify.{subject}.{phase}",
            "unit": "ms",
            "direction": "lower_is_better",
            "deterministic": False,
        }

    if category == "theory_elab":
        if parts[1] == "summary":
            return {
                "id": metric_id,
                "label": f"theory summary ({parts[2].replace('_', ' ')})",
                "category": "theory_elab",
                "group": "theory_elab.summary",
                "unit": "ms",
                "direction": "lower_is_better",
                "deterministic": False,
            }
        mod_name = parts[1].replace("_", ".")
        return {
            "id": metric_id,
            "label": f"{mod_name} (cold lean -j1)",
            "category": "theory_elab",
            "group": "theory_elab.module.cold_j1",
            "unit": "ms",
            "direction": "lower_is_better",
            "deterministic": False,
        }

    if category == "memory_rss":
        target = parts[1]
        if target.startswith("theory_"):
            mod_name = target[len("theory_") :].replace("_", ".")
            label = f"{mod_name} peak RSS"
            group = "memory_rss.theory_elab"
        elif target == "theory_elab":
            label = "theory_elab max module RSS"
            group = "memory_rss.theory_elab"
        elif target.startswith("zerocopy_"):
            unit_name = target[len("zerocopy_") :]
            label = f"zerocopy {unit_name} peak RSS"
            group = "memory_rss.zerocopy_proofs"
        else:
            label = f"{target.replace('_', ' ')} ({parts[2].replace('_', ' ')})"
            group = f"memory_rss.{target}"
        return {
            "id": metric_id,
            "label": label,
            "category": "memory_rss",
            "group": group,
            "unit": "KiB",
            "direction": "lower_is_better",
            "deterministic": False,
        }

    if category == "artifact_size":
        scope = parts[1]
        if scope == "module" and len(parts) >= 4:
            mod_name = parts[2].replace("_", ".")
            part_name = parts[3].removesuffix("_bytes").replace("_", ".")
            return {
                "id": metric_id,
                "label": f"{mod_name} .{part_name} size",
                "category": "artifact_size",
                "group": f"artifact_size.module.{parts[2]}",
                "unit": "B",
                "direction": "lower_is_better",
                "deterministic": True,
            }
        if scope == "bundled_olean":
            part_name = parts[2].removesuffix("_bytes")
            return {
                "id": metric_id,
                "label": f"bundled .olean* ({part_name})",
                "category": "artifact_size",
                "group": "artifact_size.bundled_olean",
                "unit": "B",
                "direction": "lower_is_better",
                "deterministic": True,
            }
        return {
            "id": metric_id,
            "label": f"{scope} {parts[2].removesuffix('_bytes')}",
            "category": "artifact_size",
            "group": f"artifact_size.{scope}",
            "unit": "B",
            "direction": "lower_is_better",
            "deterministic": True,
        }

    if category == "differential_oracle":
        section = parts[1]
        measure = parts[2]
        if section == "mutants":
            return {
                "id": metric_id,
                "label": f"differential oracle ({section} {measure.removesuffix('_pct').replace('_', ' ')})",
                "category": "differential_oracle",
                "group": "differential_oracle.mutants",
                "unit": "%",
                "direction": "higher_is_better",
                "deterministic": True,
            }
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
            "lower_is_better" if measure in lower_measures else "higher_is_better"
        )
        return {
            "id": metric_id,
            "label": f"differential oracle ({section} {measure.replace('_', ' ')})",
            "category": "differential_oracle",
            "group": f"differential_oracle.{section}",
            "unit": "count",
            "direction": direction,
            "deterministic": True,
        }

    # `zerocopy_proofs`
    unit_name = parts[1]
    measure = parts[2]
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
    if unit_name == "suite" and measure in ("proof_lines_count", "spec_lines_count"):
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
    if unit_name == "suite" and measure in ("proof_to_rust_ratio", "spec_to_rust_ratio"):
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
    if unit_name == "suite" and measure.startswith("audit_") and measure.endswith("_ms"):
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
                f"zerocopy {unit_name} proof-to-Rust ratio (R)"
                if is_proof
                else f"zerocopy {unit_name} spec-to-Rust ratio"
            ),
            "category": "zerocopy_proofs",
            "group": f"zerocopy_proofs.{measure}",
            "unit": "x",
            "direction": "lower_is_better" if is_proof else "informational",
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
    return anneal_ci_lib.discover_tools(
        anneal_root,
        cli=cli,
        capture=capture,
        sysroot=sysroot,
        lean=lean,
        auditor=auditor,
        install_root=install_root,
        target_dir=target_dir,
    )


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
    unit_records_out: list[dict[str, Any]] | None = None,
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

        if unit_records_out is not None:
            # Export scalar Proof.olean* in a separate post-timing run so
            # timed scalar benchmarks stay unmodified.
            ed = tmp / "scalar-export-unit"
            ad = tmp / "scalar-artifacts"
            _stage_scalar_fixture(fixture_dir, ed)
            rec_e, m_e = _run_cargo_anneal_verify(
                cli=cli,
                request_path=ed / "request.json",
                cwd=ed,
                capture=tools["capture"],
                sysroot=tools["sysroot"],
                lean=lean_bin,
                xdg_cache_home=warm_xdg,
                extra_flags=["--no-rebuild-bundled", "--export-lean-lib"],
                artifacts_dir=ad,
                timeout=timeout,
                time_bin=time_bin,
            )
            unit_records_out.append(
                _extract_proof_unit_entry(
                    unit_id="scalar",
                    unit_role="anneal_builtin",
                    unit_dir=ed,
                    receipt=rec_e,
                    meas=m_e,
                    artifacts_dir=ad,
                )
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
    tb_submodules = prebuild_bundled_oleans.load_trusted_boundary_submodule_sources(
        anneal_root
    )
    tb_submodule_names = {m for m, _ in tb_submodules}

    if selected_modules:
        unknown = [
            m
            for m in selected_modules
            if m != "TrustedBoundary"
            and m not in tb_submodule_names
            and m not in bundled_sources
        ]
        if unknown:
            raise RuntimeError(f"unknown --modules selection: {unknown}")
        record_set = set(selected_modules)
    else:
        record_set = set(bundled_sources.keys()) | {"TrustedBoundary"} | tb_submodule_names

    metrics: dict[str, float | int] = {}
    rss_methods: set[str] = set()
    mod_durations: dict[str, float] = {}
    mod_deps: dict[str, list[str]] = {}
    mod_rss: dict[str, int] = {}
    sum_public = 0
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

        entry_file = control_dir / "TrustedBoundaryEntry.lean"
        entry_file.write_text("import TrustedBoundary\n", encoding="utf-8")

        tb_chain = [*tb_submodules, ("TrustedBoundary", inspector_src)]
        inspector_out = out_dir / "TrustedBoundary.olean"
        for tb_mod, tb_src in tb_chain:
            rel_mod = tb_mod.replace(".", "/")
            tb_bytes = tb_src.read_bytes()
            staged_tb = control_dir / f"{rel_mod}.lean"
            staged_tb.parent.mkdir(parents=True, exist_ok=True)
            staged_tb.write_bytes(tb_bytes)
            tb_out = out_dir / f"{rel_mod}.olean"
            tb_out.parent.mkdir(parents=True, exist_ok=True)
            tb_deps = prebuild_bundled_oleans.parse_trusted_boundary_imports(tb_bytes)
            tb_lean_path = (
                os.pathsep.join([str(control_dir), str(lean_prefix / "lib/lean")])
                if tb_deps
                else str(lean_prefix / "lib/lean")
            )
            ins_meas = run_measured_subprocess(
                [
                    str(lean_exec),
                    *LEAN_BASE_COMPILE_FLAGS,
                    "-R",
                    str(control_dir),
                    "-o",
                    str(tb_out),
                    str(staged_tb),
                ],
                cwd=tmp,
                env=_lean_subprocess_env(tb_lean_path),
                timeout=timeout,
                time_bin=time_bin,
            )
            if ins_meas.returncode != 0:
                raise RuntimeError(
                    f"failed compiling {tb_mod} (rc={ins_meas.returncode}):\n"
                    f"stdout:\n{ins_meas.stdout}\nstderr:\n{ins_meas.stderr}"
                )
            rss_methods.add(ins_meas.rss_method)
            ctrl_olean = control_dir / f"{rel_mod}.olean"
            ctrl_olean.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(tb_out, ctrl_olean)

            if tb_mod in record_set:
                slug = tb_mod.lower().replace(".", "_")
                mod_durations[tb_mod] = round(ins_meas.elapsed_ms, 3)
                mod_deps[tb_mod] = [d for d in tb_deps if d in record_set]
                mod_rss[tb_mod] = ins_meas.maxrss_kib
                metrics[f"theory_elab.{slug}.cold_j1_ms"] = round(
                    ins_meas.elapsed_ms, 3
                )
                metrics[f"memory_rss.theory_{slug}.cold_j1_maxrss_kib"] = (
                    ins_meas.maxrss_kib
                )
                for ext, suffix_key in (
                    ("olean", "olean_bytes"),
                    ("olean.server", "olean_server_bytes"),
                    ("olean.private", "olean_private_bytes"),
                ):
                    p = out_dir / f"{rel_mod}.{ext}"
                    if p.is_file():
                        sz = p.stat().st_size
                        metrics[f"artifact_size.module.{slug}.{suffix_key}"] = sz
                        if ext == "olean":
                            sum_public += sz
                        elif ext == "olean.server":
                            sum_server += sz
                        else:
                            sum_private += sz

        # Discover exact module DAG if any bundled Trusted.*/Anneal.* modules
        # are selected.
        needed_bundled = {
            m for m in record_set if m != "TrustedBoundary" and m not in tb_submodule_names
        }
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
        metrics["artifact_size.bundled_olean.public_bytes"] = sum_public
        metrics["artifact_size.bundled_olean.server_bytes"] = sum_server
        metrics["artifact_size.bundled_olean.private_bytes"] = sum_private
        metrics["artifact_size.bundled_olean.total_bytes"] = (
            sum_public + sum_server + sum_private
        )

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
    unit_records_out: list[dict[str, Any]] | None = None,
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
            if unit_records_out is not None:
                # Omit --export-lean-lib during zerocopy_proofs so timed runs
                # and skipKernelTC elaboration optimization stay unmodified.
                unit_records_out.append(
                    _extract_proof_unit_entry(
                        unit_id=unit_dir.name,
                        unit_role="downstream_canary",
                        unit_dir=unit_dir,
                        receipt=receipt,
                        meas=meas,
                        artifacts_dir=None,
                        request=request,
                    )
                )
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


def collect_record(
    *,
    anneal_root: Path,
    git_repo: Path | None = None,
    target_crates: Mapping[str, str | Path] | None = None,
    profile: str,
    categories: set[str],
    modules: list[str] | None,
    verify_repeats: int,
    cold_no_cache_repeats: int,
    tools: dict[str, Path | None],
    omnibus_archive: Path | None,
    branch_override: str | None,
    timeout: float,
    time_bin: Path | None,
    repo_slug: str = DEFAULT_REPO_SLUG,
    evaluated_at_utc: str | None = None,
    extras_out: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Collect one complete validated `anneal-perf-record/v1` object."""
    _validate_collect_categories(categories)
    zerocopy_root: Path | None = None
    if "zerocopy_proofs" in categories:
        zerocopy_root = resolve_target_crate("zerocopy", target_crates)
    resolved_git_repo = anneal_root if git_repo is None else git_repo
    metrics: dict[str, float | int] = {}
    rss_methods: set[str] = set()
    unit_records: list[dict[str, Any]] | None = (
        [] if extras_out is not None else None
    )

    if "verify" in categories:
        v_metrics, v_rss = collect_verify_scalar(
            anneal_root=anneal_root,
            tools=tools,
            verify_repeats=verify_repeats,
            cold_no_cache_repeats=cold_no_cache_repeats,
            timeout=timeout,
            time_bin=time_bin,
            unit_records_out=unit_records,
        )
        metrics.update(v_metrics)
        rss_methods.update(v_rss)

    if "theory_elab" in categories or (
        "artifact_size" in categories and tools.get("lean") is not None
    ):
        if tools.get("lean") is None:
            raise RuntimeError("missing `--lean` executable for theory_elab")
        t_metrics, t_rss = collect_theory_and_oleans(
            anneal_root=anneal_root,
            lean_bin=tools["lean"],
            selected_modules=modules,
            timeout=timeout,
            time_bin=time_bin,
        )
        for k, v in t_metrics.items():
            cat = k.split(".", 1)[0]
            if cat in categories:
                metrics[k] = v
        if "theory_elab" in categories or "memory_rss" in categories:
            rss_methods.update(t_rss)

    if "artifact_size" in categories:
        metrics.update(
            collect_binary_and_archive_sizes(
                tools=tools, omnibus_archive=omnibus_archive
            )
        )

    if "zerocopy_proofs" in categories:
        z_metrics, z_rss = collect_zerocopy_proofs(
            target_crate_root=zerocopy_root,
            target_crates=target_crates,
            tools=tools,
            timeout=timeout,
            time_bin=time_bin,
            unit_records_out=unit_records,
        )
        for k, v in z_metrics.items():
            cat = k.split(".", 1)[0]
            if cat in categories:
                metrics[k] = v
        rss_methods.update(z_rss)

    if not metrics:
        raise RuntimeError("collected zero metrics")

    lean_ver = "unknown"
    if tools.get("lean") is not None:
        raw_lean = _read_tool_version([str(tools["lean"]), "--version"], "unknown")
        m = re.search(r"version\s+([0-9]+\.[0-9]+\.[0-9]+[^\s,]*)", raw_lean)
        lean_ver = m.group(1) if m else raw_lean

    rustc_ver = "unknown"
    if tools.get("sysroot") is not None:
        rustc_bin = tools["sysroot"] / "bin/rustc"
        if rustc_bin.is_file():
            rustc_ver = _read_tool_version([str(rustc_bin), "--version"], "unknown")
    if rustc_ver == "unknown":
        rustc_ver = _read_tool_version(
            ["rustup", "run", "nightly-2026-05-31", "rustc", "--version"], "unknown"
        )

    commit_meta = _read_git_commit_metadata(resolved_git_repo, branch_override)
    rss_method = "fallback_wait4" if "fallback_wait4" in rss_methods else "usr_bin_time"
    record = {
        "schema": RECORD_SCHEMA,
        "commit": commit_meta,
        "environment": {
            "profile": profile,
            "os": platform.system() or "Linux",
            "arch": platform.machine() or "x86_64",
            "cpu_model": _read_linux_cpu_model(),
            "vcpu_count": max(1, os.cpu_count() or 1),
            "ram_total_kib": _read_linux_ram_kib(),
            "lean_version": lean_ver,
            "rustc_version": rustc_ver,
        },
        "sampling": {
            "verify_repeats": verify_repeats,
            "aggregation": "median",
            "rss_method": rss_method,
        },
        "metrics": dict(sorted(metrics.items())),
    }
    validated = validate_record(record)
    if extras_out is not None:
        ts = evaluated_at_utc or datetime.now(timezone.utc).strftime(
            "%Y-%m-%dT%H:%M:%SZ"
        )
        kw = {
            "commit_meta": commit_meta,
            "repo": repo_slug,
            "evaluated_at_utc": ts,
            "unit_entries": unit_records or [],
        }
        extras_out["proof_units"] = build_proof_units_payload(**kw)
        extras_out["semantics_detail"] = build_semantics_detail_row(
            anneal_root=anneal_root,
            profile=profile,
            measured_categories=sorted(categories),
            lean_export_included_in_collect=False,
            **kw,
        )
    return validated


def _rule_matches_metric(rule: dict[str, Any], metric_id: str) -> bool:
    if "metric" in rule:
        return metric_id == rule["metric"]
    return fnmatch.fnmatchcase(metric_id, rule["pattern"])


def budget_bounds_for_metric(
    budgets_cfg: dict[str, Any], metric_id: str
) -> tuple[float | None, float | None]:
    """Return tightest `(budget_min, budget_max)` matching `metric_id`."""
    min_val: float | None = None
    max_val: float | None = None
    for rule in budgets_cfg.get("budgets", ()):
        if not _rule_matches_metric(rule, metric_id):
            continue
        if "max_value" in rule:
            v = float(rule["max_value"])
            max_val = v if max_val is None else min(max_val, v)
        if "min_value" in rule:
            v = float(rule["min_value"])
            min_val = v if min_val is None else max(min_val, v)
    return min_val, max_val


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


def evaluate_budgets_with_diagnostics(
    record: dict[str, Any],
    budgets_cfg: dict[str, Any],
    *,
    history: list[dict[str, Any]] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Evaluate Tier A ceilings/floors and trailing-median regression rules.

    Returns `(violations, skipped_regression_gates)` so callers can surface
    explicit diagnostics whenever a `max_regression_vs_trailing_median` gate
    cannot be evaluated (for example due to insufficient same-SKU history,
    missing `--history`, or a batch below `min_count_value`).
    """
    validate_record(record)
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
    return violations, skipped_regression_gates


def evaluate_budgets(
    record: dict[str, Any],
    budgets_cfg: dict[str, Any],
    *,
    history: list[dict[str, Any]] | None = None,
) -> list[dict[str, Any]]:
    """Evaluate Tier A `max_value`, `min_value`, and trailing-median regression rules."""
    violations, _ = evaluate_budgets_with_diagnostics(
        record, budgets_cfg, history=history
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
    baseline: dict[str, float | int],
    current: dict[str, float | int],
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
        a = float(baseline[k])
        b = float(current[k])
        if a > 0.0 and b > 0.0 and math.isfinite(a) and math.isfinite(b):
            log_ratios.append(math.log(b / a))
    if not log_ratios:
        return None
    return round(math.exp(sum(log_ratios) / len(log_ratios)), 6)


def analyze_history(
    records: list[dict[str, Any]],
    budgets_cfg: dict[str, Any] | None = None,
    *,
    profile: str | None = None,
) -> dict[str, Any]:
    """Run Tier A + Tier B rolling `Median/MAD` analysis on `records`."""
    if not records:
        return {
            "profile": profile or "",
            "commits": [],
            "anomalies": [],
            "latest_anomalies": [],
            "category_geomean_vs_prev": {},
            "category_geomean_vs_baseline": {},
            "latest_budget_violations": [],
        }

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
            "latest_budget_violations": [],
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

    commits_meta: list[dict[str, Any]] = []
    for idx, rec in enumerate(filtered):
        cpu_model = rec["environment"]["cpu_model"]
        prev_cpu = filtered[idx - 1]["environment"]["cpu_model"] if idx > 0 else cpu_model
        entry: dict[str, Any] = {
            "sha": rec["commit"]["sha"],
            "short": rec["commit"]["short_sha"],
            "ts": rec["commit"]["unix_ts"],
            "timestamp": rec["commit"]["timestamp"],
            "subject": rec["commit"]["subject"],
            "cpu_model": cpu_model,
            "hw_changed": idx > 0 and cpu_model != prev_cpu,
        }
        if "repo_url" in rec["commit"]:
            entry["repo_url"] = validate_github_repo_url(rec["commit"]["repo_url"])
        commits_meta.append(entry)

    all_metric_ids = sorted(
        {m for rec in filtered for m in rec["metrics"].keys()}
    )
    descriptors = {m: describe_metric(m) for m in all_metric_ids}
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

    for metric_id in all_metric_ids:
        desc = descriptors[metric_id]
        if desc["direction"] != "lower_is_better":
            continue
        reg_rules = (
            regression_rules_for_metric(budgets_cfg, metric_id)
            if budgets_cfg is not None
            else []
        )
        series = [rec["metrics"].get(metric_id) for rec in filtered]

        if desc["deterministic"]:
            prev_val: float | None = None
            for idx, raw_val in enumerate(series):
                if raw_val is None:
                    continue
                val = float(raw_val)
                if prev_val is not None:
                    abs_delta = val - prev_val
                    rel_delta = abs_delta / max(prev_val, 1.0)
                    min_abs = det_min_bytes if desc["unit"] == "B" else 0
                    if rel_delta > det_rel_delta and abs_delta >= min_abs:
                        anomalies.append(
                            {
                                "commit_index": idx,
                                "sha": commits_meta[idx]["sha"],
                                "short_sha": commits_meta[idx]["short"],
                                "metric": metric_id,
                                "kind": "deterministic_growth",
                                "severity": "warning",
                                "value": val,
                                "baseline": prev_val,
                                "rel_delta": round(rel_delta, 4),
                            }
                        )
                prev_val = val
            continue

        # Non-contiguous same-CPU SKU lookback prevents hosted runner CPU
        # alternation from resetting baselines and blinding KPIs or MAD.
        prev_z_by_cpu: dict[str, float | None] = {}
        same_sku_history_by_cpu: dict[str, list[float]] = {}
        for idx, raw_val in enumerate(series):
            cpu_key = commits_meta[idx]["cpu_model"]
            if raw_val is None:
                prev_z_by_cpu[cpu_key] = None
                continue
            val = float(raw_val)
            if reg_rules:
                # Evaluate explicit trailing-median budget rules per commit.
                # Suppress generic Tier B MAD only on commits where at least
                # one regression rule actually evaluated; if all rules skipped
                # (e.g. small batch or insufficient same-SKU history), fall
                # through to Tier B MAD so regressions remain visible.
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
                        or float(filtered[idx]["metrics"][cnt_metric])
                        < float(min_cnt_val)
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
                    # Historical breaches (idx < latest) are recorded here so
                    # dashboard history preserves past regressions; the latest
                    # commit's breaches are emitted via `evaluate_budgets`
                    # below to avoid duplication.
                    if idx < len(filtered) - 1:
                        max_rel = float(rule["max_regression_vs_trailing_median"])
                        baseline = float(statistics.median(trailing_vals))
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
                    same_sku_history_by_cpu.setdefault(cpu_key, []).append(val)
                    continue

            sku_vals = same_sku_history_by_cpu.setdefault(cpu_key, [])
            history = sku_vals[-window:]
            if len(history) < min_history:
                prev_z_by_cpu[cpu_key] = None
                sku_vals.append(val)
                continue
            med = float(statistics.median(history))
            mad = float(statistics.median(abs(y - med) for y in history))
            if med == 0.0:
                if val == 0.0:
                    prev_z_by_cpu[cpu_key] = 0.0
                    sku_vals.append(val)
                    continue
                sigma = max(1.4826 * mad, 1.0)
                z = (val - med) / sigma
                rel_delta = 1.0
            else:
                sigma = max(1.4826 * mad, mad_floor_rel * med, 1.0e-9)
                z = (val - med) / sigma
                rel_delta = (val - med) / med

            prev_z = prev_z_by_cpu.get(cpu_key)
            if (
                prev_z is not None
                and z > confirmed_z
                and prev_z > confirmed_z
                and rel_delta > min_rel_delta
            ) or (z > severe_z and rel_delta > severe_rel_delta):
                anomalies.append(
                    {
                        "commit_index": idx,
                        "sha": commits_meta[idx]["sha"],
                        "short_sha": commits_meta[idx]["short"],
                        "metric": metric_id,
                        "kind": "confirmed_regression",
                        "severity": "error",
                        "value": val,
                        "baseline": round(med, 3),
                        "sigma": round(sigma, 3),
                        "z_score": round(z, 3),
                        "rel_delta": round(rel_delta, 4),
                    }
                )
            elif z > spike_z and rel_delta > spike_min_rel_delta:
                anomalies.append(
                    {
                        "commit_index": idx,
                        "sha": commits_meta[idx]["sha"],
                        "short_sha": commits_meta[idx]["short"],
                        "metric": metric_id,
                        "kind": "candidate_spike",
                        "severity": "info",
                        "value": val,
                        "baseline": round(med, 3),
                        "sigma": round(sigma, 3),
                        "z_score": round(z, 3),
                        "rel_delta": round(rel_delta, 4),
                    }
                )
            prev_z_by_cpu[cpu_key] = z
            sku_vals.append(val)

    latest_rec = filtered[-1]
    latest_budgets = (
        evaluate_budgets(latest_rec, budgets_cfg, history=filtered[:-1])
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
            "value": b["value"],
            "limit": b["limit"],
            "bound": b["kind"],
        }
        for extra_k in ("baseline", "rel_delta", "max_rel_delta", "history_count"):
            if extra_k in b:
                anom[extra_k] = b[extra_k]
        anomalies.append(anom)

    latest_idx = len(filtered) - 1
    latest_anomalies = [a for a in anomalies if a["commit_index"] == latest_idx]

    # Category GeoMean summaries against previous commit and non-contiguous
    # same-SKU rolling baseline.
    prev_metrics = filtered[-2]["metrics"] if len(filtered) >= 2 else {}
    latest_cpu = latest_rec["environment"]["cpu_model"]
    rolling_baselines: dict[str, float] = {}
    for metric_id in latest_rec["metrics"]:
        hist = [
            float(r["metrics"][metric_id])
            for r in filtered[:latest_idx]
            if r["environment"]["cpu_model"] == latest_cpu
            and metric_id in r["metrics"]
        ][-window:]
        if hist:
            rolling_baselines[metric_id] = float(statistics.median(hist))

    cat_prev: dict[str, float] = {}
    cat_base: dict[str, float] = {}
    for cat in CATEGORIES:
        cat_ids = [
            m
            for m in latest_rec["metrics"]
            if descriptors[m]["category"] == cat
            and descriptors[m]["direction"] == "lower_is_better"
        ]
        if prev_metrics:
            r_prev = compute_geomean_ratio(prev_metrics, latest_rec["metrics"], cat_ids)
            if r_prev is not None:
                cat_prev[cat] = r_prev
        if rolling_baselines:
            r_base = compute_geomean_ratio(
                rolling_baselines, latest_rec["metrics"], cat_ids
            )
            if r_base is not None:
                cat_base[cat] = r_base

    return {
        "profile": target_profile,
        "commits": commits_meta,
        "anomalies": anomalies,
        "latest_anomalies": latest_anomalies,
        "category_geomean_vs_prev": cat_prev,
        "category_geomean_vs_baseline": cat_base,
        "latest_budget_violations": latest_budgets,
    }


def render_summary_markdown(
    records: list[dict[str, Any]],
    budgets_cfg: dict[str, Any] | None = None,
    *,
    profile: str | None = None,
) -> str:
    """Render concise Markdown summary for `$GITHUB_STEP_SUMMARY`."""
    if not records:
        return "## Anneal Performance Summary\n\nNo telemetry records found.\n"
    analysis = analyze_history(records, budgets_cfg, profile=profile)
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
            desc = describe_metric(k)
            val = latest["metrics"][k]
            fmt_val = f"{val:,.1f}" if isinstance(val, float) else f"{val:,}"
            lines.append(f"| `{k}` | `{fmt_val}` | `{desc['unit']}` |")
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
    else:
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
    for opt in (
        "--proof-units-out",
        "--semantics-detail-out",
    ):
        p_collect.add_argument(opt, type=Path)
    p_collect.add_argument("--repo", default=DEFAULT_REPO_SLUG)
    p_collect.add_argument("--evaluated-at-utc")
    p_collect.add_argument("--branch")
    p_collect.add_argument("--timeout", type=float, default=600.0)
    p_collect.add_argument("--time-bin", type=Path, default=DEFAULT_TIME_BIN)

    p_val = sub.add_parser("validate", help="Validate record JSON or JSONL")
    p_val.add_argument("input", type=Path)
    p_val.add_argument("--jsonl", action="store_true")

    for cmd, args_spec, hlp in (
        ("validate-proof-units", ("input",), "Validate proof-units JSON"),
        (
            "validate-semantics-detail",
            ("input", "--jsonl"),
            "Validate semantics-detail JSON/JSONL",
        ),
        (
            "write-proof-units",
            ("dest", "input", "--main-only"),
            "Update proof-units JSON",
        ),
        (
            "append-semantics-detail",
            ("jsonl", "input"),
            "Upsert semantics-detail JSONL",
        ),
    ):
        p = sub.add_parser(cmd, help=hlp)
        for a in args_spec:
            p.add_argument(
                a, **({"action": "store_true"} if "--" in a else {"type": Path})
            )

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
    p_sum.add_argument("--profile")
    p_sum.add_argument("--output", type=Path)

    args = parser.parse_args(argv)

    if args.command == "collect":
        categories = _parse_categories(args.categories)
        _require_regex(args.repo, REPO_SLUG_RE, "--repo")
        if args.branch is not None:
            _require_branch(args.branch, "--branch")
        if args.evaluated_at_utc is not None:
            _parse_utc_ts(args.evaluated_at_utc, "--evaluated-at-utc")
        for p in (args.output, args.proof_units_out, args.semantics_detail_out):
            if p is not None:
                ensure_not_symlink(p, "collect output")
        anneal_root = args.anneal_root.resolve(strict=True)
        git_repo = (args.git_repo or anneal_root).resolve(strict=True)
        target_crates = parse_target_crate_specs(args.target_crate)
        extras = (
            {}
            if args.proof_units_out or args.semantics_detail_out
            else None
        )
        if extras is not None:
            _require_branch(
                _read_git_commit_metadata(git_repo, args.branch)["branch"],
                "branch",
            )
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
            verify_repeats=max(1, args.verify_repeats),
            cold_no_cache_repeats=max(1, args.cold_no_cache_repeats),
            tools=tools,
            omnibus_archive=args.omnibus_archive,
            branch_override=args.branch,
            timeout=args.timeout,
            time_bin=args.time_bin,
            repo_slug=args.repo,
            evaluated_at_utc=args.evaluated_at_utc,
            extras_out=extras,
        )
        payload = json.dumps(record, indent=2, sort_keys=True) + "\n"
        if args.output:
            _atomic_write_text(args.output, payload)
        else:
            sys.stdout.write(payload)
        if args.proof_units_out and extras is not None:
            _write_json(args.proof_units_out, extras["proof_units"])
        if args.semantics_detail_out and extras is not None:
            _write_json(args.semantics_detail_out, extras["semantics_detail"])
        return 0

    if args.command == "validate":
        if args.jsonl:
            recs = load_records_jsonl(args.input)
            print(f"Validated {len(recs)} record(s) in {args.input}")
        else:
            load_record(args.input)
            print(f"Validated record {args.input}")
        return 0

    if args.command == "validate-proof-units":
        pu = load_proof_units(args.input)
        print(f"Validated {len(pu['units'])} unit(s) in {args.input}")
        return 0

    if args.command == "validate-semantics-detail":
        n = (
            len(load_semantics_detail_jsonl(args.input))
            if args.jsonl
            else (load_semantics_detail(args.input), 1)[1]
        )
        print(f"Validated {n} semantics row(s) in {args.input}")
        return 0

    if args.command == "write-proof-units":
        pu = write_proof_units(
            args.dest, load_proof_units(args.input), main_only=args.main_only
        )
        print(
            f"Proof-units {pu['commit_sha'][:12]} ({pu['branch']}, "
            f"{len(pu['units'])} unit(s))"
        )
        return 0

    if args.command == "append-semantics-detail":
        rows = append_semantics_detail(
            args.jsonl, load_semantics_detail(args.input)
        )
        print(f"Stored {len(rows)} row(s) in {args.jsonl}")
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
        md = render_summary_markdown(recs, cfg, profile=args.profile)
        if args.output:
            _atomic_write_text(args.output, md)
        else:
            sys.stdout.write(md)
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
