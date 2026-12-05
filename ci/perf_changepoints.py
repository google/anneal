#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stdlib Fenwick E-Divisive changepoint detection and tail finalization."""

from __future__ import annotations

import bisect
from concurrent.futures import ProcessPoolExecutor
import os
import random
import statistics
from typing import Any

EDIVISIVE_SEED = 0x414E4E45414C
MIN_SEG_DEFAULT = 5
PERMS_DEFAULT = 200
ALPHA_P_DEFAULT = 0.01
W_EDIV_DEFAULT = 250

SIGNAL_MIN_REL_DELTA: dict[str, float] = {
    "deterministic_counter": 0.02,
    "deterministic_exact": 0.02,
    "low_variance_memory": 0.05,
    "low_variance_artifact_bytes": 0.05,
    "noisy_wall_clock": 0.08,
}


class _Fenwick:
    """Rank-indexed prefix count and sum Fenwick tree."""

    __slots__ = ("n", "cnt", "sm")

    def __init__(self, n: int) -> None:
        self.n = n
        self.cnt = [0] * (n + 1)
        self.sm = [0.0] * (n + 1)

    def add(self, idx: int, val: float) -> None:
        idx += 1
        while idx <= self.n:
            self.cnt[idx] += 1
            self.sm[idx] += val
            idx += idx & -idx

    def query(self, idx: int) -> tuple[int, float]:
        cnt = 0
        sm = 0.0
        while idx > 0:
            cnt += self.cnt[idx]
            sm += self.sm[idx]
            idx -= idx & -idx
        return cnt, sm


def _row_sums(vals: list[float]) -> dict[float, float]:
    ordered = sorted(vals)
    n = len(ordered)
    pref = [0.0]
    for v in ordered:
        pref.append(pref[-1] + v)
    out: dict[float, float] = {}
    for v in set(ordered):
        lo = bisect.bisect_left(ordered, v)
        hi = bisect.bisect_right(ordered, v)
        out[v] = (
            v * lo - pref[lo] + (pref[n] - pref[hi]) - v * (n - hi)
        )
    return out


def _sorted_median(arr: list[float]) -> float:
    n = len(arr)
    mid = n // 2
    if n % 2 == 1:
        return arr[mid]
    return 0.5 * (arr[mid - 1] + arr[mid])


def passes_median_prefilter(
    x: list[float], min_seg: int, min_rel_delta: float
) -> bool:
    """O(n log n) exact split-median delta prefilter before permutations."""
    n = len(x)
    if n < 2 * min_seg:
        return False
    if min_rel_delta <= 0.0:
        return True
    left = sorted(x[:min_seg])
    right = sorted(x[min_seg:])
    for tau in range(min_seg, n - min_seg + 1):
        med_l = _sorted_median(left)
        med_r = _sorted_median(right)
        if med_l == 0.0:
            if med_r != 0.0:
                return True
        elif abs(med_r - med_l) / abs(med_l) >= min_rel_delta:
            return True
        if tau < n - min_seg:
            nxt = x[tau]
            pos = bisect.bisect_left(right, nxt)
            right.pop(pos)
            bisect.insort(left, nxt)
    return False


def best_split(
    x: list[float],
    min_seg: int,
    rows: dict[float, float],
    ranks: dict[float, int],
    total: float,
) -> tuple[int, float]:
    """Find split index `tau` maximizing E-Divisive `Q_hat` in O(n log n)."""
    n = len(x)
    m_ranks = len(ranks)
    fw_cnt = [0] * (m_ranks + 1)
    fw_sm = [0.0] * (m_ranks + 1)
    w_l = 0.0
    l_rows = 0.0
    tot_c = 0
    tot_s = 0.0
    best_tau = -1
    best_q = float("-inf")
    for tau in range(1, n):
        v = x[tau - 1]
        r = ranks[v]
        idx_q = r
        c_lo = 0
        s_lo = 0.0
        while idx_q > 0:
            c_lo += fw_cnt[idx_q]
            s_lo += fw_sm[idx_q]
            idx_q -= idx_q & -idx_q
        c_hi = tot_c - c_lo
        s_hi = tot_s - s_lo
        w_l += v * c_lo - s_lo + s_hi - v * c_hi
        idx_u = r + 1
        while idx_u <= m_ranks:
            fw_cnt[idx_u] += 1
            fw_sm[idx_u] += v
            idx_u += idx_u & -idx_u
        tot_c += 1
        tot_s += v
        l_rows += rows[v]
        if tau < min_seg or n - tau < min_seg:
            continue
        b = l_rows - 2.0 * w_l
        w_r = total - w_l - b
        m = n - tau
        q = (tau * m / n) * (
            2.0 * b / (tau * m)
            - w_l / (tau * (tau - 1) / 2.0)
            - w_r / (m * (m - 1) / 2.0)
        )
        if q > best_q:
            best_q = q
            best_tau = tau
    return best_tau, best_q


def _best_split_packed(
    packed: list[tuple[int, float, float]],
    n: int,
    m_ranks: int,
    min_seg: int,
    total: float,
) -> tuple[int, float]:
    """Find split index `tau` maximizing E-Divisive `Q_hat` on packed tuples."""
    fw_cnt = [0] * (m_ranks + 1)
    fw_sm = [0.0] * (m_ranks + 1)
    w_l = 0.0
    l_rows = 0.0
    tot_c = 0
    tot_s = 0.0
    best_tau = -1
    best_q = float("-inf")
    limit = n - min_seg
    for tau, (r1, row_v, v) in enumerate(packed, start=1):
        if tau >= n:
            break
        idx_q = r1 - 1
        c_lo = 0
        s_lo = 0.0
        while idx_q > 0:
            c_lo += fw_cnt[idx_q]
            s_lo += fw_sm[idx_q]
            idx_q -= idx_q & -idx_q
        w_l += v * (2 * c_lo - tot_c) + (tot_s - 2.0 * s_lo)
        idx_u = r1
        while idx_u <= m_ranks:
            fw_cnt[idx_u] += 1
            fw_sm[idx_u] += v
            idx_u += idx_u & -idx_u
        tot_c += 1
        tot_s += v
        l_rows += row_v
        if tau < min_seg or tau > limit:
            continue
        b = l_rows - 2.0 * w_l
        w_r = total - w_l - b
        m = n - tau
        q = (tau * m / n) * (
            2.0 * b / (tau * m)
            - w_l / (tau * (tau - 1) / 2.0)
            - w_r / (m * (m - 1) / 2.0)
        )
        if q > best_q:
            best_q = q
            best_tau = tau
    return best_tau, best_q


def _test_segment(
    x: list[float],
    min_seg: int,
    perms: int,
    rng: random.Random,
) -> tuple[int, float, float] | None:
    rows = _row_sums(x)
    uniq = sorted(rows)
    if len(uniq) <= 1:
        return None
    ranks = {v: i + 1 for i, v in enumerate(uniq)}
    total = sum(rows[v] for v in x) / 2.0
    packed = [(ranks[v], rows[v], v) for v in x]
    n = len(packed)
    m_ranks = len(uniq)
    tau, q = _best_split_packed(packed, n, m_ranks, min_seg, total)
    if tau < 0:
        return None
    ge = 0
    perm = list(packed)
    for _ in range(perms):
        rng.shuffle(perm)
        _, q_perm = _best_split_packed(perm, n, m_ranks, min_seg, total)
        if q_perm >= q:
            ge += 1
    p_val = (ge + 1) / (perms + 1)
    return tau, q, p_val


def e_divisive(
    x: list[float],
    *,
    min_seg: int = MIN_SEG_DEFAULT,
    perms: int = PERMS_DEFAULT,
    alpha_p: float = ALPHA_P_DEFAULT,
    min_rel_delta: float = 0.0,
    seed: int = EDIVISIVE_SEED,
    max_cps: int = 8,
    use_prefilter: bool = True,
) -> list[dict[str, Any]]:
    """Run hierarchical bisection E-Divisive changepoint detection."""
    if len(x) < 2 * min_seg:
        return []
    if use_prefilter and not passes_median_prefilter(x, min_seg, min_rel_delta):
        return []
    rng = random.Random(seed)
    cps: list[dict[str, Any]] = []
    stack: list[tuple[int, int]] = [(0, len(x))]
    while stack and len(cps) < max_cps:
        lo, hi = stack.pop()
        seg = x[lo:hi]
        if len(seg) < 2 * min_seg:
            continue
        res = _test_segment(seg, min_seg, perms, rng)
        if res is None:
            continue
        tau, _, p_val = res
        if p_val >= alpha_p:
            continue
        before = float(statistics.median(seg[:tau]))
        after = float(statistics.median(seg[tau:]))
        rel = (
            (after - before) / abs(before)
            if before != 0.0
            else (1.0 if after > 0.0 else 0.0)
        )
        if abs(rel) < min_rel_delta:
            continue
        cps.append({
            "index": lo + tau,
            "p_value": round(p_val, 5),
            "before_median": round(before, 6),
            "after_median": round(after, 6),
            "rel_delta": round(rel, 6),
        })
        stack.append((lo, lo + tau))
        stack.append((lo + tau, hi))
    cps.sort(key=lambda item: item["index"])
    return cps


def is_cp_finalized(
    tau_local: int,
    seq_len: int,
    *,
    min_seg: int = MIN_SEG_DEFAULT,
    consecutive_appended_runs: int = 0,
) -> bool:
    """Enforce non-vacuous tail-margin or per-series 2-run stabilization.

    A candidate changepoint at local index `tau_local` inside a subsequence
    of length `seq_len` is finalized only once `tau_local <= seq_len -
    min_seg - 2` (at least `min_seg + 2 = 7` post-change observations) OR
    the exact same global commit remained unchanged across `2` consecutive runs
    that each appended at least `1` observation to this `(metric, SKU)` series.
    """
    if tau_local <= seq_len - min_seg - 2:
        return True
    return consecutive_appended_runs >= 2


def _eval_series_task(
    task: tuple[
        tuple[str, str],
        list[tuple[int, float]],
        float,
        int,
        int,
        float,
        int,
        int,
    ],
) -> tuple[tuple[str, str], list[dict[str, Any]]]:
    key, pairs, min_rel, min_seg, perms, alpha_p, w_ediv, start_pos = task
    tail = pairs[start_pos:][-w_ediv:]
    offset_in_pairs = len(pairs) - len(tail)
    vals = [v for _, v in tail]
    cps = e_divisive(
        vals,
        min_seg=min_seg,
        perms=perms,
        alpha_p=alpha_p,
        min_rel_delta=min_rel,
    )
    out: list[dict[str, Any]] = []
    n_seq = len(tail)
    n_full = len(pairs)
    for cp in cps:
        local_idx = int(cp["index"])
        full_pos = offset_in_pairs + local_idx
        lo_full = max(0, full_pos - 2)
        hi_full = min(n_full - 1, full_pos + 1)
        out.append({
            **cp,
            "local_index": local_idx,
            "seq_len": n_seq,
            "global_index": pairs[full_pos][0],
            "suspect_lo_global": pairs[lo_full][0],
            "suspect_hi_global": pairs[hi_full][0],
            "tail_margin_finalized": is_cp_finalized(
                local_idx, n_seq, min_seg=min_seg
            ),
        })
    return key, out


def detect_per_sku_changepoints(
    series_by_key: dict[tuple[str, str], list[tuple[int, float]]],
    min_rel_by_metric: dict[str, float],
    *,
    prior_state: dict[str, Any] | None = None,
    global_shas: list[str] | None = None,
    min_seg: int = MIN_SEG_DEFAULT,
    perms: int = PERMS_DEFAULT,
    alpha_p: float = ALPHA_P_DEFAULT,
    w_ediv: int = W_EDIV_DEFAULT,
    max_workers: int | None = None,
) -> tuple[dict[tuple[str, str], list[dict[str, Any]]], dict[str, Any]]:
    """Run bounded E-Divisive + tail-margin persistence across `(metric, sku)`."""
    prev_series = (prior_state or {}).get("series", {})
    preloaded: dict[tuple[str, str], tuple[bool, int, dict[str, int], dict[int, dict[str, Any]], int]] = {}
    tasks = []
    for key, pairs in sorted(series_by_key.items()):
        metric_id, sku = key
        state_key = f"{metric_id}|{sku}"
        prev_entry = prev_series.get(state_key, {})
        prev_len = int(prev_entry.get("obs_count", 0))
        prev_last_sha = prev_entry.get("last_sha")
        prev_tent_counts = dict(prev_entry.get("tentative_runs", {}))
        persisted_fin = list(prev_entry.get("finalized", []))
        global_to_sha = {
            idx: global_shas[idx]
            for idx, _ in pairs
            if global_shas and 0 <= idx < len(global_shas)
        }
        cur_last_sha = (
            global_to_sha.get(pairs[-1][0], str(pairs[-1][0])) if pairs else ""
        )
        appended = len(pairs) > prev_len or (
            bool(cur_last_sha)
            and prev_last_sha is not None
            and cur_last_sha != prev_last_sha
        )
        sha_to_pair_pos = {
            global_to_sha[g_idx]: pos
            for pos, (g_idx, _) in enumerate(pairs)
            if g_idx in global_to_sha
        }
        sha_to_global_idx = (
            {s: i for i, s in enumerate(global_shas)} if global_shas else {}
        )
        fin_by_global: dict[int, dict[str, Any]] = {}
        last_fin_pos = 0
        for item in persisted_fin:
            g_sha = item.get("sha")
            if g_sha and g_sha in sha_to_pair_pos:
                pos = sha_to_pair_pos[g_sha]
                g_idx = pairs[pos][0]
                last_fin_pos = max(last_fin_pos, pos)
                lo_sha = item.get("suspect_lo_sha")
                hi_sha = item.get("suspect_hi_sha")
                lo_g = (
                    sha_to_global_idx[lo_sha]
                    if isinstance(lo_sha, str) and lo_sha in sha_to_global_idx
                    else None
                )
                hi_g = (
                    sha_to_global_idx[hi_sha]
                    if isinstance(hi_sha, str) and hi_sha in sha_to_global_idx
                    else None
                )
                fallback_lo = pairs[max(0, pos - 2)][0]
                if lo_g is None:
                    lo_g = min(fallback_lo, g_idx)
                if hi_g is None:
                    hi_g = g_idx
                lo_g = max(0, min(lo_g, g_idx))
                hi_g = max(g_idx, hi_g)
                if global_shas:
                    hi_g = min(len(global_shas) - 1, hi_g)
                item_copy = dict(
                    item,
                    global_index=g_idx,
                    suspect_lo_global=lo_g,
                    suspect_hi_global=hi_g,
                    status="finalized",
                )
                fin_by_global[g_idx] = item_copy
        preloaded[key] = (
            appended,
            prev_len,
            prev_tent_counts,
            fin_by_global,
            last_fin_pos,
        )
        if len(pairs) - last_fin_pos >= 2 * min_seg:
            tasks.append(
                (
                    key,
                    pairs,
                    float(min_rel_by_metric.get(metric_id, 0.08)),
                    min_seg,
                    perms,
                    alpha_p,
                    w_ediv,
                    last_fin_pos,
                )
            )
    results: dict[tuple[str, str], list[dict[str, Any]]] = {}
    workers = max_workers or min(4, max(1, os.cpu_count() or 1))
    if len(tasks) >= 16 and workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for key, cps in pool.map(_eval_series_task, tasks, chunksize=4):
                results[key] = cps
    else:
        for task in tasks:
            key, cps = _eval_series_task(task)
            results[key] = cps

    next_series: dict[str, Any] = {}
    final_by_key: dict[tuple[str, str], list[dict[str, Any]]] = {}

    for key, pairs in sorted(series_by_key.items()):
        metric_id, sku = key
        state_key = f"{metric_id}|{sku}"
        appended, _, prev_tent_counts, fin_by_global, _ = preloaded[key]
        global_to_sha = {
            idx: global_shas[idx]
            for idx, _ in pairs
            if global_shas and 0 <= idx < len(global_shas)
        }

        cur_tent_counts: dict[str, int] = {}
        merged: list[dict[str, Any]] = list(fin_by_global.values())
        for cp in results.get(key, []):
            g_idx = int(cp["global_index"])
            sha = global_to_sha.get(g_idx, str(g_idx))
            if g_idx in fin_by_global:
                continue
            runs = (
                int(prev_tent_counts.get(sha, 0)) + 1
                if appended
                else int(prev_tent_counts.get(sha, 1))
            )
            finalized = is_cp_finalized(
                int(cp["local_index"]),
                int(cp["seq_len"]),
                min_seg=min_seg,
                consecutive_appended_runs=runs,
            )
            lo_idx = int(cp["suspect_lo_global"])
            hi_idx = int(cp["suspect_hi_global"])
            entry = {
                **cp,
                "sha": sha,
                "suspect_lo_sha": (
                    global_shas[lo_idx]
                    if global_shas and 0 <= lo_idx < len(global_shas)
                    else str(lo_idx)
                ),
                "suspect_hi_sha": (
                    global_shas[hi_idx]
                    if global_shas and 0 <= hi_idx < len(global_shas)
                    else str(hi_idx)
                ),
                "status": "finalized" if finalized else "tentative_tail_cp",
            }
            merged.append(entry)
            if finalized:
                fin_by_global[g_idx] = entry
            else:
                cur_tent_counts[sha] = runs

        merged.sort(key=lambda item: int(item["global_index"]))
        final_by_key[key] = merged
        next_series[state_key] = {
            "obs_count": len(pairs),
            "last_sha": (
                global_to_sha.get(pairs[-1][0], str(pairs[-1][0]))
                if pairs
                else ""
            ),
            "finalized": [
                item for item in merged if item.get("status") == "finalized"
            ],
            "tentative_runs": cur_tent_counts,
        }

    return final_by_key, {
        "schema": "anneal-perf-cp-state/v1",
        "series": next_series,
    }
