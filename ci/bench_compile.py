#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Compile weekly telemetry archives and sharded static dashboard assets."""

from __future__ import annotations

import argparse
from collections.abc import Mapping
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import perf_tracking  # noqa: E402
import render_perf_dashboard  # noqa: E402

ARCHIVE_INDEX_SCHEMA = "anneal-perf-archive-index/v1"
MANIFEST_SCHEMA = "anneal-perf-manifest/v2"
COMMITS_SCHEMA = "anneal-perf-commits/v1"
SUMMARY_SCHEMA = "anneal-perf-summary/v2"
SUITE_SHARD_SCHEMA = "anneal-perf-suite/v2"
GROUP_SHARD_SCHEMA = "anneal-perf-group-shard/v1"
LATEST_SCHEMA = "anneal-perf-latest/v1"

RECENT_WINDOW = 200
FULL_WINDOW = 1000
PRIMARY_INLINE_CAP = 80
GROUP_BUCKET_SIZE = 96
SMALL_SUITE_INLINE_CAP = 64
SPOTLIGHT_FEED_CAP = 100
_BUCKET_NAME_RE = re.compile(r"^[0-9]{4}-(?:W[0-9]{2}|[0-9]{2})$")
_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")


def _contained_path(root: Path, *parts: str, label: str) -> Path:
    """Join `parts` under `root`, rejecting symlinks and path escapes."""
    root_abs = root.resolve()
    cur = root_abs
    for part in parts:
        cur = cur / part
        perf_tracking.ensure_not_symlink(cur, f"{label} ({part})")
    resolved = cur.resolve()
    if not resolved.is_relative_to(root_abs):
        raise perf_tracking.ValidationError(
            f"{label} escapes root directory: {cur}"
        )
    return resolved


def _compact_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True
    ).encode("utf-8")


def _atomic_write_bytes(path: Path, data: bytes) -> None:
    perf_tracking.ensure_not_symlink(path, f"output path {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    # `mkstemp` creates the temp file with O_EXCL and an unpredictable name.
    fd, tmp_name = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.tmp.")
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
            fh.flush()
            os.fchmod(fh.fileno(), 0o644)
            os.fsync(fh.fileno())
        os.replace(tmp_name, path)
    except BaseException:
        try:
            os.unlink(tmp_name)
        except FileNotFoundError:
            pass
        raise


def _zstd_compress(raw: bytes, level: int = 9) -> bytes:
    proc = subprocess.run(
        ["zstd", "-q", "-c", f"-{level}", "-"],
        input=raw,
        capture_output=True,
        check=True,
    )
    return proc.stdout


def _zstd_decompress(compressed: bytes) -> bytes:
    proc = subprocess.run(
        ["zstd", "-q", "-d", "-c", "-"],
        input=compressed,
        capture_output=True,
        check=True,
    )
    return proc.stdout


def iso_week_key(unix_ts: int) -> str:
    """Format UTC Unix timestamp as `YYYY-Www`."""
    dt = datetime.datetime.fromtimestamp(unix_ts, tz=datetime.timezone.utc)
    iso_year, iso_week, _ = dt.isocalendar()
    return f"{iso_year:04d}-W{iso_week:02d}"


def month_key(unix_ts: int) -> str:
    """Format UTC Unix timestamp as `YYYY-MM`."""
    dt = datetime.datetime.fromtimestamp(unix_ts, tz=datetime.timezone.utc)
    return f"{dt.year:04d}-{dt.month:02d}"


def load_archive_records(
    records_dir: Path,
    *,
    fallback_jsonl: Path | None = None,
    suites_cfg: dict[str, Any] | None = None,
) -> list[dict[str, Any]]:
    """Load and upcast records from weekly/monthly archives and optional JSONL."""
    perf_tracking.ensure_not_symlink(records_dir, "records archive directory")
    by_key: dict[tuple[str, str], dict[str, Any]] = {}
    validated_ids: set[str] = set()
    v1_suite_cache: dict[str, str] = {}

    if fallback_jsonl is not None and fallback_jsonl.exists():
        for rec in perf_tracking.load_records_jsonl(
            fallback_jsonl, suites_cfg=suites_cfg
        ):
            up = perf_tracking.upcast_v1_record(
                rec,
                suites_cfg=suites_cfg,
                _validated_ids=validated_ids,
                _v1_suite_cache=v1_suite_cache,
                _copy_v2=False,
            )
            by_key[(up["commit"]["sha"], up["environment"]["profile"])] = up

    index_path = records_dir / "index.json"
    if index_path.exists():
        perf_tracking.ensure_not_symlink(index_path, "archive index")
        index = json.loads(index_path.read_text(encoding="utf-8"))
        if not isinstance(index, dict):
            raise perf_tracking.ValidationError("archive index must be a JSON object")
        if index.get("schema") != ARCHIVE_INDEX_SCHEMA:
            raise perf_tracking.ValidationError(
                f"unsupported archive index schema: {index.get('schema')!r}"
            )
        bucket_entries: list[tuple[str, Any]] = []
        for group_key in ("months", "weeks"):
            raw_group = index.get(group_key)
            if raw_group is None:
                continue
            if not isinstance(raw_group, dict):
                raise perf_tracking.ValidationError(
                    f"archive index `{group_key}` must be a JSON object"
                )
            for b_name, b_meta in sorted(raw_group.items()):
                bucket_entries.append((b_name, b_meta))
        for bucket_name, meta in bucket_entries:
            if not isinstance(bucket_name, str) or not _BUCKET_NAME_RE.fullmatch(
                bucket_name
            ):
                raise perf_tracking.ValidationError(
                    f"invalid archive bucket name: {bucket_name!r}"
                )
            if not isinstance(meta, dict):
                raise perf_tracking.ValidationError(
                    f"archive bucket metadata for {bucket_name!r} must be an object"
                )
            expected_sha = meta.get("sha256")
            if not isinstance(expected_sha, str) or not _SHA256_HEX_RE.fullmatch(
                expected_sha
            ):
                raise perf_tracking.ValidationError(
                    f"missing or invalid sha256 for archive bucket {bucket_name!r}"
                )
            arc_path = _contained_path(
                records_dir, f"{bucket_name}.jsonl.zst", label="archive bucket"
            )
            if not arc_path.is_file():
                raise perf_tracking.ValidationError(f"missing archive {arc_path}")
            body = _zstd_decompress(arc_path.read_bytes())
            if hashlib.sha256(body).hexdigest() != expected_sha:
                raise perf_tracking.ValidationError(
                    f"sha256 mismatch on archive {arc_path.name}"
                )
            for lineno, line in enumerate(body.decode("utf-8").splitlines(), start=1):
                if not line.strip():
                    continue
                try:
                    raw_rec = json.loads(line)
                    up = perf_tracking.upcast_v1_record(
                        raw_rec,
                        suites_cfg=suites_cfg,
                        _validated_ids=validated_ids,
                        _v1_suite_cache=v1_suite_cache,
                        _copy_v2=False,
                    )
                except (json.JSONDecodeError, perf_tracking.ValidationError) as exc:
                    raise perf_tracking.ValidationError(
                        f"{arc_path.name}:{lineno}: {exc}"
                    ) from exc
                by_key[(up["commit"]["sha"], up["environment"]["profile"])] = up

    records = list(by_key.values())
    records.sort(key=lambda r: (r["commit"]["unix_ts"], r["commit"]["sha"]))
    return records


def _record_metric_suite(
    metric_id: str,
    rec_descs: Mapping[str, Any] | None,
    suites_cfg: dict[str, Any] | None,
) -> str | None:
    if isinstance(rec_descs, Mapping):
        d = rec_descs.get(metric_id)
        if isinstance(d, Mapping) and isinstance(d.get("suite"), str):
            return str(d["suite"])
    try:
        desc = perf_tracking.describe_metric(
            metric_id, suites_cfg=suites_cfg, record_descriptors=rec_descs
        )
        suite = desc.get("suite")
        return str(suite) if isinstance(suite, str) else None
    except perf_tracking.ValidationError:
        return None


def _is_metric_deterministic(
    metric_id: str,
    rec_descs: Mapping[str, Any] | None,
    suites_cfg: dict[str, Any] | None,
) -> bool:
    try:
        desc = perf_tracking.describe_metric(
            metric_id, suites_cfg=suites_cfg, record_descriptors=rec_descs
        )
        return bool(desc.get("deterministic"))
    except perf_tracking.ValidationError:
        return False


def _merge_same_sha_record(
    existing: dict[str, Any],
    incoming: dict[str, Any],
    suites_cfg: dict[str, Any] | None,
) -> dict[str, Any]:
    """Merge same-(sha, profile) records while preserving disjoint suites."""
    ex_descs = existing.get("metric_descriptors") or {}
    in_descs = incoming.get("metric_descriptors") or {}
    in_suites = set(incoming.get("suites_run") or ())
    if not in_suites:
        for mid in incoming.get("metrics") or {}:
            sid = _record_metric_suite(mid, in_descs, suites_cfg)
            if sid:
                in_suites.add(sid)

    ex_cpu = existing.get("environment", {}).get("cpu_model")
    in_cpu = incoming.get("environment", {}).get("cpu_model")
    same_sku = ex_cpu == in_cpu
    in_metrics = incoming.get("metrics") or {}
    in_all_det = bool(in_metrics) and all(
        _is_metric_deterministic(mid, in_descs, suites_cfg)
        for mid in in_metrics
    )

    merged = dict(incoming)
    if not same_sku and in_all_det:
        # Preserve existing's CPU SKU so carried-over wall-clock/RSS metrics
        # are not misattributed when incoming only contributes deterministic
        # metrics (e.g. artifact_footprints or Callgrind Ir).
        merged["environment"] = dict(existing["environment"])
        if "sampling" in existing:
            merged["sampling"] = dict(existing["sampling"])

    carry_noisy = same_sku or in_all_det
    merged_metrics: dict[str, Any] = {}
    merged_descs: dict[str, Any] = {}
    carried_suites: set[str] = set()
    for mid, val in (existing.get("metrics") or {}).items():
        owner = _record_metric_suite(mid, ex_descs, suites_cfg)
        if owner is not None and owner in in_suites:
            continue
        if not carry_noisy and not _is_metric_deterministic(
            mid, ex_descs, suites_cfg
        ):
            continue
        merged_metrics[mid] = val
        if owner is not None:
            carried_suites.add(owner)
        if isinstance(ex_descs, Mapping) and mid in ex_descs:
            merged_descs[mid] = dict(ex_descs[mid])

    for mid, val in in_metrics.items():
        merged_metrics[mid] = val
    if isinstance(in_descs, Mapping):
        for mid, desc in in_descs.items():
            merged_descs[mid] = dict(desc)

    merged["metrics"] = merged_metrics
    if merged_descs:
        merged["metric_descriptors"] = merged_descs
    else:
        merged.pop("metric_descriptors", None)

    ex_suites = (
        set(existing.get("suites_run") or ()) if carry_noisy else carried_suites
    )
    merged_suites = sorted(ex_suites | set(incoming.get("suites_run") or ()))
    if merged_suites:
        merged["suites_run"] = merged_suites

    ex_refs = (
        dict(existing["receipt_refs"])
        if isinstance(existing.get("receipt_refs"), Mapping)
        else {}
    )
    in_refs = (
        dict(incoming["receipt_refs"])
        if isinstance(incoming.get("receipt_refs"), Mapping)
        else {}
    )
    ex_adapters = (
        dict(ex_refs["adapters"])
        if isinstance(ex_refs.get("adapters"), Mapping)
        else {}
    )
    in_adapters = (
        dict(in_refs["adapters"])
        if isinstance(in_refs.get("adapters"), Mapping)
        else {}
    )
    merged_adapters = {
        sid: val
        for sid, val in ex_adapters.items()
        if sid not in in_suites and (carry_noisy or sid in carried_suites)
    }
    merged_adapters.update(in_adapters)
    merged_refs = dict(ex_refs)
    merged_refs.update(in_refs)
    if merged_adapters:
        merged_refs["adapters"] = merged_adapters
    else:
        merged_refs.pop("adapters", None)
    if merged_refs:
        merged["receipt_refs"] = merged_refs
    else:
        merged.pop("receipt_refs", None)
    return merged


def upsert_weekly_archive(
    records_dir: Path,
    new_record: dict[str, Any] | None = None,
    *,
    seed_jsonl: Path | None = None,
    dual_write_jsonl: Path | None = None,
    suites_cfg: dict[str, Any] | None = None,
) -> tuple[list[dict[str, Any]], list[str]]:
    """Upsert `new_record` into ISO-weekly `YYYY-Www.jsonl.zst` archives."""
    records = load_archive_records(
        records_dir, fallback_jsonl=seed_jsonl, suites_cfg=suites_cfg
    )
    by_key = {(r["commit"]["sha"], r["environment"]["profile"]): r for r in records}
    if new_record is not None:
        up_new = perf_tracking.upcast_v1_record(new_record, suites_cfg=suites_cfg)
        key = (up_new["commit"]["sha"], up_new["environment"]["profile"])
        if key in by_key:
            by_key[key] = _merge_same_sha_record(by_key[key], up_new, suites_cfg)
        else:
            by_key[key] = up_new

    all_records = sorted(
        by_key.values(), key=lambda r: (r["commit"]["unix_ts"], r["commit"]["sha"])
    )
    checked_no_override: set[str] = set()
    for rec in all_records:
        rec_descs = rec.get("metric_descriptors")
        for metric_id in rec["metrics"]:
            if not rec_descs and metric_id in checked_no_override:
                continue
            perf_tracking.describe_metric(
                metric_id,
                suites_cfg=suites_cfg,
                record_descriptors=rec_descs,
            )
            if not rec_descs:
                checked_no_override.add(metric_id)

    records_dir.mkdir(parents=True, exist_ok=True)
    prev_index_path = records_dir / "index.json"
    prev_months: dict[str, Any] = {}
    prev_weeks: dict[str, Any] = {}
    if prev_index_path.is_file():
        prev_index = json.loads(prev_index_path.read_text(encoding="utf-8"))
        prev_months = prev_index.get("months") or {}
        prev_weeks = prev_index.get("weeks") or {}

    by_month: dict[str, list[dict[str, Any]]] = {}
    by_week: dict[str, list[dict[str, Any]]] = {}
    for rec in all_records:
        mk = month_key(rec["commit"]["unix_ts"])
        if mk in prev_months:
            by_month.setdefault(mk, []).append(rec)
        else:
            by_week.setdefault(iso_week_key(rec["commit"]["unix_ts"]), []).append(
                rec
            )

    changed_files: list[str] = []

    def _write_buckets(
        grouped: dict[str, list[dict[str, Any]]],
        prev_group: Mapping[str, Any],
    ) -> dict[str, dict[str, Any]]:
        meta_out: dict[str, dict[str, Any]] = {}
        for bucket, b_recs in sorted(grouped.items()):
            body = b"".join(_compact_json_bytes(r) + b"\n" for r in b_recs)
            body_sha = hashlib.sha256(body).hexdigest()
            arc_path = _contained_path(
                records_dir, f"{bucket}.jsonl.zst", label="archive bucket"
            )
            prev_meta = prev_group.get(bucket, {})
            if (
                isinstance(prev_meta, Mapping)
                and prev_meta.get("sha256") == body_sha
                and arc_path.is_file()
                and not arc_path.is_symlink()
            ):
                zst_bytes = arc_path.stat().st_size
            else:
                compressed = _zstd_compress(body, level=9)
                _atomic_write_bytes(arc_path, compressed)
                zst_bytes = len(compressed)
                changed_files.append(f"{bucket}.jsonl.zst")
            meta_out[bucket] = {
                "rows": len(b_recs),
                "zst_bytes": zst_bytes,
                "sha256": body_sha,
            }
        return meta_out

    months_meta = _write_buckets(by_month, prev_months)
    weeks_meta = _write_buckets(by_week, prev_weeks)

    index_obj: dict[str, Any] = {
        "schema": ARCHIVE_INDEX_SCHEMA,
        "granularity": "iso_week",
        "weeks": weeks_meta,
    }
    if months_meta:
        index_obj["months"] = months_meta
    _atomic_write_bytes(prev_index_path, _compact_json_bytes(index_obj))
    changed_files.append("index.json")

    stale_buckets = (set(prev_months) - set(months_meta)) | (
        set(prev_weeks) - set(weeks_meta)
    )
    for stale in sorted(stale_buckets):
        if not isinstance(stale, str) or not _BUCKET_NAME_RE.fullmatch(stale):
            continue
        stale_path = _contained_path(
            records_dir, f"{stale}.jsonl.zst", label="stale archive bucket"
        )
        if stale_path.is_file() and not stale_path.is_symlink():
            stale_path.unlink()

    if dual_write_jsonl is not None:
        # Transitional v1-compatible mirror for legacy JSONL consumers and
        # safe rollback until summary-markdown and check-budgets cut over to
        # weekly `.jsonl.zst` archives directly.
        v1_rows = [
            downcast_v2_to_v1_record(r)
            for r in all_records
        ]
        lines = b"".join(
            _compact_json_bytes(row) + b"\n"
            for row in v1_rows
            if row is not None
        )
        _atomic_write_bytes(dual_write_jsonl, lines)

    return all_records, changed_files


_V1_METRIC_ID_RE = re.compile(r"^[a-z0-9_]+(\.[a-z0-9_-]+){2,}$")


def downcast_v2_to_v1_record(record: Mapping[str, Any]) -> dict[str, Any] | None:
    """Project a v2 record down to strict `anneal-perf-record/v1` for rollback safety.

    Drops v2-only top-level keys (`zone`, `suites_run`, `receipt_refs`,
    `metric_descriptors`), v2-only environment keys (`runner_class`,
    `target_pins`, etc.), non-numeric enum metrics, two-part metric IDs
    rejected by the base v1 three-part regex, and v2-only metric categories.
    Returns `None` if no v1-representable numeric metrics remain.
    """
    raw_metrics = record.get("metrics")
    if not isinstance(raw_metrics, Mapping):
        return None
    v1_metrics = {
        k: v
        for k, v in raw_metrics.items()
        if (
            isinstance(k, str)
            and _V1_METRIC_ID_RE.match(k) is not None
            and k.split(".", 1)[0] in perf_tracking.ALLOWED_CATEGORIES
            and not isinstance(v, (bool, str))
            and perf_tracking._is_finite_nonneg_number(v)
        )
    }
    if not v1_metrics:
        return None
    raw_env = record.get("environment")
    if not isinstance(raw_env, Mapping):
        return None
    v1_env = {
        k: raw_env[k]
        for k in perf_tracking.REQUIRED_ENV_KEYS
        if k in raw_env
    }
    if len(v1_env) != len(perf_tracking.REQUIRED_ENV_KEYS):
        return None
    return {
        "schema": perf_tracking.RECORD_SCHEMA,
        "commit": dict(record["commit"]),
        "environment": v1_env,
        "sampling": dict(record["sampling"]),
        "metrics": v1_metrics,
    }


def _apply_aliases(
    records: list[dict[str, Any]],
    suites_cfg: dict[str, Any],
) -> list[dict[str, Any]]:
    """Stitch declared `[[suites.<id>.aliases]]` history in memory."""
    alias_pairs: list[tuple[str, str]] = []
    for sdef in suites_cfg.get("suites", {}).values():
        for alias in sdef.get("aliases", ()):
            old_id = alias.get("old_id")
            new_id = alias.get("new_id")
            if isinstance(old_id, str) and isinstance(new_id, str):
                alias_pairs.append((old_id, new_id))
    if not alias_pairs:
        return records
    out: list[dict[str, Any]] = []
    for rec in records:
        metrics = rec["metrics"]
        rec_descs = rec.get("metric_descriptors")
        copied: dict[str, Any] | None = None
        copied_descs: dict[str, Any] | None = None
        for old_id, new_id in alias_pairs:
            cur_m = copied if copied is not None else metrics
            if old_id in cur_m:
                if copied is None:
                    copied = dict(metrics)
                old_val = copied.pop(old_id)
                if new_id not in copied:
                    copied[new_id] = old_val
            cur_d = copied_descs if copied_descs is not None else rec_descs
            if isinstance(cur_d, Mapping) and old_id in cur_d:
                if copied_descs is None:
                    copied_descs = dict(rec_descs or {})
                old_desc = copied_descs.pop(old_id)
                if new_id not in copied_descs:
                    copied_descs[new_id] = dict(old_desc)
        if copied is not None or copied_descs is not None:
            new_rec = dict(rec)
            if copied is not None:
                new_rec["metrics"] = copied
            if copied_descs is not None:
                if copied_descs:
                    new_rec["metric_descriptors"] = copied_descs
                else:
                    new_rec.pop("metric_descriptors", None)
            out.append(new_rec)
        else:
            out.append(rec)
    return out


def _intern_column(values: list[str]) -> dict[str, Any]:
    vocab = sorted(set(values))
    idx_map = {v: i for i, v in enumerate(vocab)}
    return {"vocab": vocab, "codes": [idx_map[v] for v in values]}


def _build_compare_row_stats(
    metric_id: str,
    desc: dict[str, Any],
    base_val: float | None,
    head_val: float | str | None,
    budgets_cfg: dict[str, Any] | None,
) -> dict[str, Any] | None:
    if head_val is None or isinstance(head_val, str):
        return None
    val = float(head_val)
    # Emit rows even without a rolling baseline (new metric, first record on a
    # SKU, or single-record preview) so Band-1/ratchet breaches stay visible.
    delta_pct = (
        round((val - base_val) / base_val * 100.0, 2)
        if base_val is not None and base_val > 0.0
        else None
    )
    row: dict[str, Any] = {
        "base": round(base_val, 4) if base_val is not None else None,
        "head": round(val, 4),
        "delta_pct": delta_pct,
        "signal_class": desc.get("signal_class"),
        "deterministic": bool(desc.get("deterministic", False)),
        "direction": str(desc.get("direction", "lower_is_better")),
        "retired": bool(desc.get("retired", False)),
    }
    if budgets_cfg is not None:
        b_min, b_max = perf_tracking.budget_bounds_for_metric(budgets_cfg, metric_id)
        if b_max is not None:
            row["budget_max"] = b_max
        if b_min is not None:
            row["budget_min"] = b_min
        ratchet = perf_tracking.ratchet_bound_for_metric(budgets_cfg, metric_id)
        if ratchet is not None:
            row["ratchet_cap"] = ratchet["effective_cap"]
    return row


def _compile_profile_shards(
    records: list[dict[str, Any]],
    *,
    profile: str,
    output_dir: Path,
    suites_cfg: dict[str, Any],
    budgets_cfg: dict[str, Any] | None,
    prior_cp_state: dict[str, Any] | None,
) -> dict[str, Any]:
    prof_records = [
        r for r in records if r["environment"]["profile"] == profile
    ][-FULL_WINDOW:]
    analysis = perf_tracking.analyze_history(
        prof_records,
        budgets_cfg,
        profile=profile,
        prior_cp_state=prior_cp_state,
        suites_cfg=suites_cfg,
    )
    perf_tracking.validate_profile_name(profile)
    prof_dir = _contained_path(
        output_dir, "profiles", profile, label="profile output dir"
    )
    prof_dir.mkdir(parents=True, exist_ok=True)
    _atomic_write_bytes(
        _contained_path(prof_dir, "cp_state.json", label="cp_state"),
        _compact_json_bytes(analysis["next_cp_state"]),
    )

    descriptors = analysis["descriptors"]
    # Build columnar commit index with interned environment vocabs.
    ann_by_commit: dict[int, list[dict[str, Any]]] = {}
    for ann in analysis["annotations"]:
        ann_by_commit.setdefault(int(ann["commit_index"]), []).append(ann)

    commits_col = {
        "schema": COMMITS_SCHEMA,
        "zone": "z2-public",
        "sha": [r["commit"]["sha"] for r in prof_records],
        "short_sha": [r["commit"]["short_sha"] for r in prof_records],
        "ts": [r["commit"]["unix_ts"] for r in prof_records],
        "subject": [r["commit"]["subject"] for r in prof_records],
        "cpu_model": _intern_column(
            [r["environment"]["cpu_model"] for r in prof_records]
        ),
        "lean_version": _intern_column(
            [r["environment"]["lean_version"] for r in prof_records]
        ),
        "rustc_version": _intern_column(
            [r["environment"]["rustc_version"] for r in prof_records]
        ),
        "target_pins": _intern_column(
            [
                json.dumps(r["environment"].get("target_pins", {}), sort_keys=True)
                for r in prof_records
            ]
        ),
        "annotations": analysis["annotations"],
    }
    _atomic_write_bytes(prof_dir / "commits.json", _compact_json_bytes(commits_col))

    # Build summary with hard-capped Spotlight feed + lazy overflow pages.
    feed = list(analysis["spotlight_events"])
    n_feed_pages = max(
        0,
        math.ceil(max(0, len(feed) - SPOTLIGHT_FEED_CAP) / SPOTLIGHT_FEED_CAP),
    )
    latest_rec = prof_records[-1]
    sub_geomeans = analysis["subsystem_geomean_vs_baseline"]
    sub_breach_counts: dict[str, int] = {}
    for item in analysis["latest_budget_violations"]:
        sub = descriptors.get(item["metric"], {}).get("subsystem")
        if sub:
            sub_breach_counts[sub] = sub_breach_counts.get(sub, 0) + 1

    subsystem_kpis: dict[str, Any] = {}
    for sub_id, s_meta in sorted(
        suites_cfg["subsystems"].items(), key=lambda kv: int(kv[1].get("order", 999))
    ):
        subsystem_kpis[sub_id] = {
            "title": s_meta.get("title", sub_id),
            "order": int(s_meta.get("order", 999)),
            "geomean_vs_baseline": sub_geomeans.get(sub_id),
            "open_breaches": sub_breach_counts.get(sub_id, 0),
        }

    summary_obj = {
        "schema": SUMMARY_SCHEMA,
        "zone": "z2-public",
        "profile": profile,
        "history_depth": len(prof_records),
        "latest_commit": latest_rec["commit"],
        "subsystem_kpis": subsystem_kpis,
        "category_geomean_vs_baseline": analysis["category_geomean_vs_baseline"],
        "subsystem_geomean_vs_baseline": sub_geomeans,
        "spotlight_feed": feed[:SPOTLIGHT_FEED_CAP],
        "feed_total": len(feed),
        "feed_pages": n_feed_pages,
        "improvements": analysis["spotlight_improvements"][:SPOTLIGHT_FEED_CAP],
        "improvements_total": len(analysis["spotlight_improvements"]),
        "latest_budget_violations": analysis["latest_budget_violations"],
    }
    _atomic_write_bytes(prof_dir / "summary.json", _compact_json_bytes(summary_obj))

    feed_dir = _contained_path(prof_dir, "feed", label="feed dir")
    if feed_dir.exists():
        shutil.rmtree(feed_dir)
    for page_idx in range(n_feed_pages):
        start = SPOTLIGHT_FEED_CAP + page_idx * SPOTLIGHT_FEED_CAP
        page_obj = {
            "page": page_idx + 1,
            "items": feed[start : start + SPOTLIGHT_FEED_CAP],
        }
        _atomic_write_bytes(
            _contained_path(
                feed_dir, f"page-{page_idx + 1:04d}.json", label="feed page"
            ),
            _compact_json_bytes(page_obj),
        )

    # Group metrics by owning suite and partition large secondary sets.
    by_suite: dict[str, list[str]] = {}
    for metric_id, desc in sorted(descriptors.items()):
        suite_id = perf_tracking.validate_suite_id(
            str(desc.get("suite") or desc["category"])
        )
        by_suite.setdefault(suite_id, []).append(metric_id)

    rolling_baselines = analysis["rolling_baselines"]
    head_metrics = latest_rec["metrics"]
    suites_manifest: dict[str, Any] = {}
    suites_dir = _contained_path(prof_dir, "suites", label="suites dir")
    if suites_dir.exists():
        shutil.rmtree(suites_dir)
    suites_dir.mkdir(parents=True, exist_ok=True)

    recent_recs = prof_records[-RECENT_WINDOW:]
    all_primary_ids: list[str] = []
    all_compare_inline_ids: list[str] = []

    for suite_id, metric_ids in sorted(by_suite.items()):
        metric_ids.sort(key=lambda m: (str(descriptors[m]["group"]), m))
        prim = [
            m
            for m in metric_ids
            if descriptors[m].get("display_tier") == "primary"
            or perf_tracking._has_budget_or_ratchet(budgets_cfg, m, exact_only=True)
        ]
        prim_set = set(prim)
        if len(prim) > PRIMARY_INLINE_CAP:
            extra_prim = prim[PRIMARY_INLINE_CAP:]
            prim = prim[:PRIMARY_INLINE_CAP]
            sec = extra_prim + [m for m in metric_ids if m not in prim_set]
        else:
            sec = [m for m in metric_ids if m not in prim_set]
        all_primary_ids.extend(prim)

        sdef = suites_cfg["suites"].get(suite_id, {})
        phase_stacks = [
            ps
            for ps in sdef.get("phase_stacks", ())
            if any(seg["metric"] in descriptors for seg in ps.get("segments", ()))
        ]
        stack_metrics = {
            seg["metric"]
            for ps in phase_stacks
            for seg in ps.get("segments", ())
            if seg.get("metric") in descriptors
        }
        inline_set = set(prim)
        groups: list[list[str]] = []
        inline_sec: list[str] = []
        if len(metric_ids) <= SMALL_SUITE_INLINE_CAP:
            inline_sec = sec
            inline_set.update(inline_sec)
        else:
            inline_sec = [m for m in sec if m in stack_metrics]
            inline_set.update(inline_sec)
            rem_sec = [m for m in sec if m not in inline_set]
            if rem_sec:
                groups = [
                    rem_sec[i : i + GROUP_BUCKET_SIZE]
                    for i in range(0, len(rem_sec), GROUP_BUCKET_SIZE)
                ]
        all_compare_inline_ids.extend(prim)
        all_compare_inline_ids.extend(inline_sec)

        budget_meta: dict[str, Any] = {}
        if budgets_cfg is not None:
            for m in metric_ids:
                b_min, b_max = perf_tracking.budget_bounds_for_metric(budgets_cfg, m)
                rat = perf_tracking.ratchet_bound_for_metric(budgets_cfg, m)
                if b_min is not None or b_max is not None or rat is not None:
                    entry: dict[str, Any] = {}
                    if b_min is not None:
                        entry["min"] = b_min
                    if b_max is not None:
                        entry["max"] = b_max
                    if rat is not None:
                        entry["ratchet"] = rat["effective_cap"]
                    budget_meta[m] = entry

        suite_cps = {
            m: analysis["changepoints"][m]
            for m in metric_ids
            if m in analysis["changepoints"]
        }

        group_meta = [
            {
                "id": f"g{i:03d}",
                "n": len(g),
                "first": g[0],
                "last": g[-1],
                "groups": sorted({str(descriptors[m]["group"]) for m in g}),
            }
            for i, g in enumerate(groups)
        ]
        metric_groups = {
            m: f"g{i:03d}" for i, g in enumerate(groups) for m in g
        }
        suite_idx_obj: dict[str, Any] = {
            "schema": SUITE_SHARD_SCHEMA,
            "zone": "z2-public",
            "suite": suite_id,
            "subsystem": sdef.get("subsystem") or descriptors[metric_ids[0]].get("subsystem"),
            "recent_offset": max(0, len(prof_records) - len(recent_recs)),
            "groups": group_meta,
            "metric_groups": metric_groups,
            "phase_stacks": phase_stacks,
            "budgets": {m: budget_meta[m] for m in inline_set if m in budget_meta},
            "changepoints": {m: suite_cps[m] for m in inline_set if m in suite_cps},
            "primary_descriptors": {m: descriptors[m] for m in prim},
            "primary_recent200": {
                m: [r["metrics"].get(m) for r in recent_recs] for m in prim
            },
        }
        if inline_sec:
            suite_idx_obj["inline_descriptors"] = {m: descriptors[m] for m in inline_sec}
            suite_idx_obj["inline_recent200"] = {
                m: [r["metrics"].get(m) for r in recent_recs] for m in inline_sec
            }
        _atomic_write_bytes(
            _contained_path(suites_dir, f"{suite_id}.json", label="suite shard"),
            _compact_json_bytes(suite_idx_obj),
        )

        suite_grp_dir = _contained_path(
            suites_dir, suite_id, "groups", label="suite groups dir"
        )
        # Write full primary shard lazily for Window=All on primary metrics too.
        _atomic_write_bytes(
            _contained_path(
                suite_grp_dir, "primary-full.json", label="primary-full shard"
            ),
            _compact_json_bytes(
                {
                    "schema": GROUP_SHARD_SCHEMA,
                    "suite": suite_id,
                    "group_id": "primary",
                    "window": "full",
                    "offset": 0,
                    "descriptors": {m: descriptors[m] for m in prim + inline_sec},
                    "series": {
                        m: [r["metrics"].get(m) for r in prof_records]
                        for m in prim + inline_sec
                    },
                    "budgets": {
                        m: budget_meta[m] for m in prim + inline_sec if m in budget_meta
                    },
                    "changepoints": {
                        m: suite_cps[m] for m in prim + inline_sec if m in suite_cps
                    },
                }
            ),
        )

        for i, grp in enumerate(groups):
            gid = f"g{i:03d}"
            grp_descs = {m: descriptors[m] for m in grp}
            grp_cps = {m: suite_cps[m] for m in grp if m in suite_cps}
            grp_budgets = {m: budget_meta[m] for m in grp if m in budget_meta}
            for kind, win_recs in (
                ("recent200", recent_recs),
                ("full", prof_records),
            ):
                shard_obj = {
                    "schema": GROUP_SHARD_SCHEMA,
                    "suite": suite_id,
                    "group_id": gid,
                    "window": kind,
                    "offset": max(0, len(prof_records) - len(win_recs)),
                    "descriptors": grp_descs,
                    "series": {
                        m: [r["metrics"].get(m) for r in win_recs] for m in grp
                    },
                    "budgets": grp_budgets,
                    "changepoints": grp_cps,
                }
                _atomic_write_bytes(
                    _contained_path(
                        suite_grp_dir, f"{gid}-{kind}.json", label="group shard"
                    ),
                    _compact_json_bytes(shard_obj),
                )

        suites_manifest[suite_id] = {
            "title": sdef.get("title", suite_id),
            "subsystem": sdef.get("subsystem") or descriptors[metric_ids[0]].get("subsystem"),
            "cadence": list(sdef.get("cadence", ())),
            "zone": sdef.get("zone", "z2-public"),
            "n_metrics": len(metric_ids),
            "n_primary": len(prim),
            "n_groups": len(groups),
        }

    # Build compact /compare shards (`head-vs-baseline.json` and
    # `primary-recent200.json`).
    compare_dir = _contained_path(prof_dir, "compare", label="compare dir")
    compare_dir.mkdir(parents=True, exist_ok=True)
    latest_obs = analysis.get("latest_observations") or {}
    latest_sha = latest_rec["commit"]["sha"]
    hvb_rows: dict[str, Any] = {}
    for metric_id, desc in sorted(descriptors.items()):
        head_val = head_metrics.get(metric_id)
        obs_info = latest_obs.get(metric_id)
        observed_sha: str | None = None
        observed_short: str | None = None
        if head_val is None and obs_info is not None:
            head_val = obs_info.get("value")
            if obs_info.get("sha") != latest_sha:
                observed_sha = str(obs_info["sha"])
                observed_short = str(obs_info.get("short_sha", observed_sha[:12]))
        row = _build_compare_row_stats(
            metric_id,
            desc,
            rolling_baselines.get(metric_id),
            head_val,
            budgets_cfg,
        )
        if row is not None:
            if observed_sha is not None:
                row["observed_sha"] = observed_sha
                row["observed_short"] = observed_short
            hvb_rows[metric_id] = row
    _atomic_write_bytes(
        _contained_path(
            compare_dir, "head-vs-baseline.json", label="head-vs-baseline shard"
        ),
        _compact_json_bytes(
            {
                "head_sha": latest_rec["commit"]["sha"],
                "head_short": latest_rec["commit"]["short_sha"],
                "rows": hvb_rows,
            }
        ),
    )

    all_primary_sorted = sorted(set(all_primary_ids))
    all_compare_sorted = sorted(set(all_compare_inline_ids))
    _atomic_write_bytes(
        _contained_path(
            compare_dir, "primary-recent200.json", label="primary-recent200 shard"
        ),
        _compact_json_bytes(
            {
                "offset": max(0, len(prof_records) - len(recent_recs)),
                "descriptors": {m: descriptors[m] for m in all_compare_sorted},
                "series": {
                    m: [r["metrics"].get(m) for r in recent_recs]
                    for m in all_compare_sorted
                },
            }
        ),
    )

    return {
        "analysis": analysis,
        "latest_rec": latest_rec,
        "suites_manifest": suites_manifest,
        "descriptors": descriptors,
        "primary_ids": all_primary_sorted,
    }


def _build_metric_index_rows(descriptors: Mapping[str, Mapping[str, Any]]) -> list[list[Any]]:
    return [
        [
            m,
            str(d.get("suite") or d["category"]),
            str(d.get("label") or m),
            str(d.get("unit") or ""),
            str(d.get("group") or ""),
            str(d.get("display_tier") or "secondary"),
            bool(d.get("retired", False)),
        ]
        for m, d in sorted(descriptors.items())
    ]


def compile_dashboard(
    records: list[dict[str, Any]],
    output_dir: Path,
    *,
    budgets_cfg: dict[str, Any] | None = None,
    suites_cfg: dict[str, Any] | None = None,
    profile: str | None = None,
    repo_url: str = render_perf_dashboard.DEFAULT_REPO_URL,
    prior_cp_dir: Path | None = None,
    write_legacy_bundle: bool = True,
    summary_markdown_out: Path | None = None,
) -> dict[str, Any]:
    """Compile sharded dashboard files under `output_dir`."""
    safe_repo_url = render_perf_dashboard.validate_repo_url(repo_url)
    perf_tracking.ensure_not_symlink(output_dir, f"dashboard output {output_dir}")
    cfg = perf_tracking.load_suites_manifest() if suites_cfg is None else suites_cfg
    if not records:
        raise perf_tracking.ValidationError("cannot compile dashboard from zero records")

    seen_vids: set[str] = set()
    v1_suite_cache: dict[str, str] = {}
    upcasted = [
        perf_tracking.upcast_v1_record(
            r,
            suites_cfg=cfg,
            _validated_ids=seen_vids,
            _v1_suite_cache=v1_suite_cache,
            _copy_v2=False,
        )
        for r in records
    ]
    normalized = _apply_aliases(upcasted, cfg)
    normalized.sort(key=lambda r: (r["commit"]["unix_ts"], r["commit"]["sha"]))

    profiles = sorted({r["environment"]["profile"] for r in normalized})
    default_profile = (
        profile if profile and profile in profiles else normalized[-1]["environment"]["profile"]
    )
    output_dir.mkdir(parents=True, exist_ok=True)

    prof_results: dict[str, dict[str, Any]] = {}
    prior_cp_states: dict[str, dict[str, Any] | None] = {}
    for prof in profiles:
        perf_tracking.validate_profile_name(prof)
        prior_cp_state: dict[str, Any] | None = None
        if prior_cp_dir is not None:
            perf_tracking.ensure_not_symlink(prior_cp_dir, "prior cp_state dir")
            cand = _contained_path(
                prior_cp_dir, "profiles", prof, "cp_state.json", label="prior cp_state"
            )
            if cand.is_file() and not cand.is_symlink():
                prior_cp_state = json.loads(cand.read_text(encoding="utf-8"))
        prior_cp_states[prof] = prior_cp_state
        prof_results[prof] = _compile_profile_shards(
            normalized,
            profile=prof,
            output_dir=output_dir,
            suites_cfg=cfg,
            budgets_cfg=budgets_cfg,
            prior_cp_state=prior_cp_state,
        )

    default_res = prof_results[default_profile]
    default_descs = default_res["descriptors"]
    default_analysis = default_res["analysis"]
    latest_rec = default_res["latest_rec"]

    ordered_subs = [
        {
            "id": sid,
            "title": sdef.get("title", sid),
            "order": int(sdef.get("order", 999)),
            "description": sdef.get("description", ""),
        }
        for sid, sdef in sorted(
            cfg["subsystems"].items(), key=lambda kv: int(kv[1].get("order", 999))
        )
    ]

    manifest_obj = {
        "schema": MANIFEST_SCHEMA,
        "zone": "z2-public",
        "repo_url": safe_repo_url.rstrip("/"),
        "default_profile": default_profile,
        "profiles": profiles,
        "latest_commit": latest_rec["commit"],
        "subsystems": ordered_subs,
        "suites": default_res["suites_manifest"],
        "profile_suites": {p: prof_results[p]["suites_manifest"] for p in profiles},
    }
    _atomic_write_bytes(output_dir / "manifest.json", _compact_json_bytes(manifest_obj))

    for prof, prof_res in prof_results.items():
        prof_index = _build_metric_index_rows(prof_res["descriptors"])
        _atomic_write_bytes(
            _contained_path(
                output_dir,
                "profiles",
                prof,
                "metric-index.json",
                label="profile metric-index",
            ),
            _compact_json_bytes(prof_index),
        )

    metric_index = _build_metric_index_rows(default_descs)
    _atomic_write_bytes(output_dir / "metric-index.json", _compact_json_bytes(metric_index))

    default_latest_obs = default_analysis.get("latest_observations") or {}
    headline: dict[str, Any] = {}
    observed_shas: dict[str, str] = {}
    latest_sha_top = latest_rec["commit"]["sha"]
    for m in default_res["primary_ids"]:
        if m in latest_rec["metrics"]:
            headline[m] = latest_rec["metrics"][m]
        elif m in default_latest_obs:
            headline[m] = default_latest_obs[m]["value"]
            if default_latest_obs[m].get("sha") != latest_sha_top:
                observed_shas[m] = str(default_latest_obs[m]["sha"])
    latest_obj = {
        "schema": LATEST_SCHEMA,
        "zone": "z2-public",
        "latest_commit": latest_rec["commit"],
        "environment": latest_rec["environment"],
        "receipt_refs": latest_rec.get("receipt_refs", {}),
        "subsystem_summaries": default_analysis["subsystem_geomean_vs_baseline"],
        "headline_metrics": headline,
        "observed_shas": observed_shas,
    }
    _atomic_write_bytes(output_dir / "latest.json", _compact_json_bytes(latest_obj))

    if write_legacy_bundle:
        bundle = render_perf_dashboard.build_dashboard_bundle(
            normalized,
            budgets_cfg=budgets_cfg,
            profile=default_profile,
            repo_url=safe_repo_url,
            suites_cfg=cfg,
            analysis=default_analysis,
            prior_cp_state=prior_cp_states.get(default_profile),
            precomputed_descriptors=default_descs,
        )
        _atomic_write_bytes(
            output_dir / "data.json",
            (json.dumps(bundle, sort_keys=True, indent=2) + "\n").encode("utf-8"),
        )
        _atomic_write_bytes(
            output_dir / "index.html",
            render_perf_dashboard.render_html(bundle).encode("utf-8"),
        )

    if summary_markdown_out is not None:
        md = perf_tracking.render_summary_markdown(
            normalized,
            budgets_cfg,
            profile=default_profile,
            suites_cfg=cfg,
            analysis=default_analysis,
        )
        perf_tracking._atomic_write_text(summary_markdown_out, md)

    return manifest_obj


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    p_comp = sub.add_parser(
        "compile",
        help="Upsert weekly archive and compile sharded dashboard output",
    )
    p_comp.add_argument("--records-dir", type=Path, required=True)
    p_comp.add_argument("--output-dir", type=Path, required=True)
    p_comp.add_argument("--append-record", type=Path, default=None)
    p_comp.add_argument("--seed-jsonl", type=Path, default=None)
    p_comp.add_argument("--dual-write-jsonl", type=Path, default=None)
    p_comp.add_argument("--budgets", type=Path, default=perf_tracking.DEFAULT_BUDGETS_PATH)
    p_comp.add_argument("--suites", type=Path, default=perf_tracking.DEFAULT_SUITES_PATH)
    p_comp.add_argument("--profile", default=None)
    p_comp.add_argument("--repo-url", default=render_perf_dashboard.DEFAULT_REPO_URL)
    p_comp.add_argument("--prior-dashboard", type=Path, default=None)
    p_comp.add_argument("--summary-markdown-out", type=Path, default=None)
    p_comp.add_argument("--no-legacy-bundle", action="store_true")

    args = parser.parse_args(argv)
    try:
        suites_cfg = perf_tracking.load_suites_manifest(args.suites)
        budgets_cfg = perf_tracking.resolve_budgets_cfg(
            args.budgets, suites_cfg=suites_cfg
        )
        new_rec = (
            perf_tracking.load_record(args.append_record, suites_cfg=suites_cfg)
            if args.append_record is not None
            else None
        )
        all_recs, _ = upsert_weekly_archive(
            args.records_dir,
            new_rec,
            seed_jsonl=args.seed_jsonl,
            dual_write_jsonl=args.dual_write_jsonl,
            suites_cfg=suites_cfg,
        )
        compile_dashboard(
            all_recs,
            args.output_dir,
            budgets_cfg=budgets_cfg,
            suites_cfg=suites_cfg,
            profile=args.profile,
            repo_url=args.repo_url,
            prior_cp_dir=args.prior_dashboard,
            write_legacy_bundle=not args.no_legacy_bundle,
            summary_markdown_out=args.summary_markdown_out,
        )
        return 0
    except perf_tracking.DuplicateMetricOwnershipError as exc:
        print(f"ERROR: duplicate active metric ownership: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
