#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Emit zero-CDN sharded SPA (`index.html`, `app.js`, `style.css`) for `/bench`."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
from typing import Any

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import anneal_ci_lib
import perf_tracking

DASHBOARD_SCHEMA = "anneal-perf-dashboard/v2"
DEFAULT_REPO_URL = "https://github.com/google/anneal"
REPO_URL_RE = re.compile(
    r"^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$"
)


def validate_repo_url(repo_url: str) -> str:
    """Strictly validate GitHub repository URL before embedding in JSON."""
    cleaned = repo_url.rstrip("/")
    if not REPO_URL_RE.match(cleaned):
        raise perf_tracking.ValidationError(
            f"invalid GitHub repo_url {repo_url!r}; expected {REPO_URL_RE.pattern}"
        )
    owner, repo = cleaned[len("https://github.com/") :].split("/", 1)
    if owner in (".", "..") or repo in (".", ".."):
        raise perf_tracking.ValidationError(
            f"invalid GitHub owner/repo path segment in {repo_url!r}"
        )
    return cleaned


def serialize_inline_json(data: Any) -> str:
    """Serialize JSON safely with HTML5 script-breakout escaping."""
    raw = json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return (
        raw.replace("&", "\\u0026")
        .replace("<", "\\u003c")
        .replace(">", "\\u003e")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )


def build_dashboard_bundle(
    records: list[dict[str, Any]],
    budgets_cfg: dict[str, Any] | None = None,
    *,
    profile: str | None = None,
    repo_url: str = DEFAULT_REPO_URL,
    max_commits: int = 1000,
    generated_at: str | None = None,
    suites_cfg: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Compile history into an in-memory summary dictionary helper."""
    safe_repo_url = validate_repo_url(repo_url)
    if max_commits < 1:
        raise perf_tracking.ValidationError("max_commits must be >= 1")
    if not records:
        target_profile = profile or "github-ubuntu-24.04-x86_64"
        return {
            "schema": DASHBOARD_SCHEMA,
            "repo_url": safe_repo_url,
            "generated_at": generated_at or "1970-01-01T00:00:00Z",
            "profile": target_profile,
            "rolling_policy": dict(perf_tracking.DEFAULT_ROLLING_POLICY),
            "commits": [],
            "metrics": {},
            "series": {},
            "summaries": {
                "category_geomean_vs_prev": {},
                "category_geomean_vs_baseline": {},
            },
            "anomalies": [],
        }

    target_profile = profile or records[-1]["environment"]["profile"]
    filtered = [r for r in records if r["environment"]["profile"] == target_profile]
    if len(filtered) > max_commits:
        filtered = filtered[-max_commits:]
    analysis = perf_tracking.analyze_history(
        filtered, budgets_cfg, profile=target_profile, suites_cfg=suites_cfg
    )
    all_metric_ids = sorted(
        {m for rec in filtered for m in rec["metrics"].keys()}
    )
    metrics_meta = {}
    series = {}
    for metric_id in all_metric_ids:
        desc = dict(analysis["descriptors"][metric_id])
        if budgets_cfg is not None:
            b_min, b_max = perf_tracking.budget_bounds_for_metric(budgets_cfg, metric_id)
            if b_max is not None:
                desc["budget_max"] = b_max
            if b_min is not None:
                desc["budget_min"] = b_min
            reg_rules = perf_tracking.regression_rules_for_metric(
                budgets_cfg, metric_id
            )
            if reg_rules:
                desc["budget_max_regression_vs_trailing_median"] = min(
                    float(r["max_regression_vs_trailing_median"]) for r in reg_rules
                )
        metrics_meta[metric_id] = desc
        series[metric_id] = [rec["metrics"].get(metric_id) for rec in filtered]

    rolling = (
        dict(budgets_cfg["rolling"])
        if budgets_cfg is not None
        else dict(perf_tracking.DEFAULT_ROLLING_POLICY)
    )
    ts_default = (
        filtered[-1]["commit"]["timestamp"] if filtered else "1970-01-01T00:00:00Z"
    )
    return {
        "schema": DASHBOARD_SCHEMA,
        "repo_url": safe_repo_url,
        "generated_at": generated_at or ts_default,
        "profile": target_profile,
        "rolling_policy": rolling,
        "commits": analysis["commits"],
        "metrics": metrics_meta,
        "series": series,
        "summaries": {
            "category_geomean_vs_prev": analysis["category_geomean_vs_prev"],
            "category_geomean_vs_baseline": analysis["category_geomean_vs_baseline"],
        },
        "anomalies": analysis["anomalies"],
    }


_SPA_HTML = r"""<!DOCTYPE html>
<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->
<html lang="en" data-theme="light">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Anneal Performance Dashboard</title>
<link rel="icon" href="data:,">
<link rel="stylesheet" href="./style.css">
</head>
<body>
<div class="wrap">
  <header class="topbar">
    <div class="brand-col">
      <div class="title-line">
        <h1>Anneal Performance</h1>
        <span id="hdr-anomalies" class="pill ok">0 open</span>
      </div>
      <div class="meta-row">
        <span>Latest: <a id="hdr-commit" rel="noopener noreferrer">-</a></span>
        <span id="hdr-ts">-</span>
        <span id="hdr-depth">0 commits</span>
      </div>
    </div>
    <nav class="nav-row" aria-label="Dashboard views and settings">
      <div class="seg" role="tablist">
        <button id="nav-overview" type="button" class="active">Overview</button>
        <button id="nav-compare" type="button">/compare</button>
      </div>
      <label class="ctrl-lbl">Profile
        <select id="profile-select"></select>
      </label>
      <button id="theme-toggle" type="button">Dark theme</button>
    </nav>
  </header>

  <section class="toolbar" aria-label="Global controls">
    <div class="seg" id="window-bar" aria-label="Commit window">
      <button type="button" data-win="50">Last 50</button>
      <button type="button" data-win="200" class="active">Last 200</button>
      <button type="button" data-win="500">Last 500</button>
      <button type="button" data-win="all">All</button>
    </div>
    <label class="ctrl-lbl">Signal
      <select id="det-select">
        <option value="all">All signals</option>
        <option value="det">Deterministic only</option>
        <option value="primary">Primary only</option>
      </select>
    </label>
    <label class="chk-lbl">
      <input type="checkbox" id="retired-chk"> Show retired
    </label>
    <div class="search-wrap">
      <input id="global-search" type="search" autocomplete="off"
             placeholder="Jump to metric across suites (/)">
      <div id="search-results" class="search-pop hidden" role="listbox"></div>
    </div>
    <button id="download-json-btn" type="button">Export JSON</button>
  </section>

  <div id="error-banner" class="error-banner hidden" role="alert">
    <span id="error-msg"></span>
    <button id="error-retry-btn" type="button">Retry</button>
  </div>

  <main id="view-overview">
    <section aria-label="Subsystem health KPIs">
      <div id="kpi-grid" class="kpi-grid"></div>
    </section>

    <section class="card spotlight-card" aria-label="Regressions spotlight">
      <div class="sec-hdr">
        <div class="seg">
          <button id="spot-tab-reg" type="button" class="active">Active Regressions (0)</button>
          <button id="spot-tab-imp" type="button">Improvements (0)</button>
        </div>
        <span class="muted small">Capped at 100 entries/page; changepoints show point estimate + approximate suspect range</span>
      </div>
      <div id="spotlight-list" class="spot-list"></div>
      <div class="spot-footer">
        <button id="spot-load-more" type="button" class="hidden">Load more</button>
      </div>
    </section>

    <section class="card explorer-card" aria-label="Suite explorer">
      <div class="sec-hdr">
        <div id="sub-tabs" class="pill-tabs"></div>
      </div>
      <div id="suite-tabs" class="pill-tabs sub-row"></div>
      <div id="group-pills" class="pill-tabs sub-row"></div>

      <div id="detail-panel" class="detail-panel">
        <div class="detail-hdr">
          <div>
            <h2 id="detail-title">Select a metric</h2>
            <div id="detail-id" class="mono muted small"></div>
          </div>
          <div class="detail-actions">
            <button id="overlay-btn" type="button">Overlay Siblings: Off</button>
            <button id="stack-btn" type="button" class="hidden">Stacked Breakdown: Off</button>
            <select id="stack-select" class="hidden"></select>
          </div>
        </div>
        <div id="detail-stats" class="stat-strip"></div>
        <div id="ann-bar" class="ann-bar"></div>
        <div class="canvas-wrap">
          <canvas id="detail-canvas"></canvas>
          <div id="chart-tooltip" class="tooltip hidden"></div>
        </div>
        <div id="detail-legend" class="legend"></div>
      </div>

      <div class="table-hdr">
        <strong id="suite-table-title">Suite metrics</strong>
        <span id="suite-table-count" class="muted small"></span>
      </div>
      <div id="suite-scroll" class="vscroll">
        <table class="data-table">
          <thead>
            <tr>
              <th>Metric</th>
              <th>Group</th>
              <th>Signal</th>
              <th class="num">Current</th>
              <th class="num">Baseline</th>
              <th class="num">Delta %</th>
              <th class="num">Budget / Ratchet</th>
              <th>Status</th>
            </tr>
          </thead>
          <tbody id="suite-tbody"></tbody>
        </table>
      </div>
    </section>
  </main>

  <main id="view-compare" class="hidden">
    <section class="card">
      <div class="compare-hdr">
        <label class="ctrl-lbl">Base
          <select id="cmp-base-select"></select>
        </label>
        <label class="ctrl-lbl">Head
          <select id="cmp-head-select"></select>
        </label>
        <div class="seg" id="cmp-chips">
          <button type="button" data-chip="all" class="active">All</button>
          <button type="button" data-chip="reg">Regressions Only</button>
          <button type="button" data-chip="imp">Improvements Only</button>
          <button type="button" data-chip="gt2">Changed &gt; 2%</button>
        </div>
        <label class="ctrl-lbl">Sort
          <select id="cmp-sort-select">
            <option value="delta">|Delta %| desc</option>
            <option value="sig">Significance</option>
            <option value="id">Metric ID asc</option>
          </select>
        </label>
        <input id="cmp-filter-input" type="search" placeholder="Filter metrics in /compare">
      </div>
      <div id="cmp-groups-bar" class="cmp-groups-bar">
        <label class="ctrl-lbl">Expand secondary group shard:
          <select id="cmp-group-select"></select>
        </label>
        <button id="cmp-load-group-btn" type="button">Load Group</button>
        <span id="cmp-loaded-groups" class="muted small"></span>
      </div>
      <div id="cmp-count" class="muted small"></div>
      <div id="cmp-scroll" class="vscroll">
        <table class="data-table">
          <thead>
            <tr>
              <th>Metric</th>
              <th>Suite</th>
              <th>Signal</th>
              <th class="num">Base</th>
              <th class="num">Head</th>
              <th class="num">Delta %</th>
              <th>Significance</th>
            </tr>
          </thead>
          <tbody id="cmp-tbody"></tbody>
        </table>
      </div>
    </section>
  </main>
</div>
<script src="./app.js" defer></script>
</body>
</html>
"""


_SPA_CSS = r"""/* Copyright 2026 The Fuchsia Authors
 * Licensed under BSD-2-Clause, Apache-2.0, or MIT. */
:root {
  --bg: #f6f7f9;
  --surface: #ffffff;
  --surface-alt: #f0f2f6;
  --border: #d8dee6;
  --text: #151922;
  --muted: #596373;
  --accent: #0b57d0;
  --ok: #137333;
  --ok-bg: #e6f4ea;
  --warn: #b06000;
  --warn-bg: #fef7e0;
  --err: #c5221f;
  --err-bg: #fce8e6;
  --band: rgba(11, 87, 208, 0.12);
  --suspect: rgba(197, 34, 31, 0.08);
  --mono: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
  --sans: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
}
[data-theme="dark"] {
  --bg: #0f131a;
  --surface: #171d26;
  --surface-alt: #1f2733;
  --border: #2c3748;
  --text: #e6edf3;
  --muted: #93a1b5;
  --accent: #6ea8fe;
  --ok: #5bb974;
  --ok-bg: rgba(91, 185, 116, 0.14);
  --warn: #f6ad55;
  --warn-bg: rgba(246, 173, 85, 0.14);
  --err: #f28b82;
  --err-bg: rgba(242, 139, 130, 0.15);
  --band: rgba(110, 168, 254, 0.16);
  --suspect: rgba(242, 139, 130, 0.13);
}
* { box-sizing: border-box; }
body {
  margin: 0;
  font-family: var(--sans);
  background: var(--bg);
  color: var(--text);
  line-height: 1.45;
}
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
.hidden { display: none !important; }
.mono { font-family: var(--mono); }
.muted { color: var(--muted); }
.small { font-size: 0.8rem; }
.wrap { max-width: 1400px; margin: 0 auto; padding: 16px 20px 40px; }
.topbar {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 12px;
  padding-bottom: 12px;
  border-bottom: 1px solid var(--border);
}
.title-line { display: flex; align-items: center; gap: 10px; }
.title-line h1 { margin: 0; font-size: 1.35rem; letter-spacing: -0.01em; }
.meta-row {
  display: flex;
  flex-wrap: wrap;
  gap: 12px;
  margin-top: 4px;
  font-size: 0.84rem;
  color: var(--muted);
}
.nav-row, .toolbar, .compare-hdr, .cmp-groups-bar, .detail-actions {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 8px;
}
.toolbar {
  margin: 12px 0;
  padding: 10px 12px;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 8px;
}
.ctrl-lbl, .chk-lbl {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  font-size: 0.83rem;
  color: var(--muted);
}
button, select, input[type="search"] {
  font-family: inherit;
  font-size: 0.83rem;
  color: var(--text);
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 6px;
  padding: 5px 10px;
}
button { cursor: pointer; }
button:hover { border-color: var(--accent); }
button.active {
  background: var(--accent);
  color: #ffffff;
  border-color: var(--accent);
}
.seg { display: inline-flex; gap: 4px; }
.search-wrap { position: relative; flex: 1 1 240px; max-width: 380px; }
.search-wrap input { width: 100%; }
.search-pop {
  position: absolute;
  top: 100%;
  left: 0;
  right: 0;
  z-index: 40;
  max-height: 320px;
  overflow-y: auto;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 6px;
  box-shadow: 0 8px 20px rgba(0, 0, 0, 0.14);
}
.search-item {
  display: flex;
  justify-content: space-between;
  gap: 8px;
  width: 100%;
  border: 0;
  border-bottom: 1px solid var(--border);
  border-radius: 0;
  text-align: left;
  padding: 6px 10px;
  background: var(--surface);
}
.search-item:hover { background: var(--surface-alt); }
.error-banner {
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 12px;
  background: var(--err-bg);
  color: var(--err);
  border: 1px solid var(--err);
  border-radius: 8px;
  padding: 10px 14px;
  margin-bottom: 12px;
}
.pill {
  display: inline-flex;
  align-items: center;
  padding: 2px 8px;
  border-radius: 999px;
  border: 1px solid var(--border);
  font-size: 0.76rem;
  font-weight: 600;
}
.pill.ok { color: var(--ok); background: var(--ok-bg); border-color: transparent; }
.pill.warn { color: var(--warn); background: var(--warn-bg); border-color: transparent; }
.pill.err { color: var(--err); background: var(--err-bg); border-color: transparent; }
.kpi-grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(260px, 1fr));
  gap: 10px;
  margin-bottom: 14px;
}
.kpi-card {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 10px 12px;
  cursor: pointer;
  text-align: left;
}
.kpi-card.active { border-color: var(--accent); box-shadow: 0 0 0 1px var(--accent); }
.kpi-title { font-size: 0.8rem; font-weight: 600; color: var(--muted); }
.kpi-val { font-size: 1.25rem; font-weight: 700; margin: 3px 0; }
.kpi-meta { display: flex; flex-wrap: wrap; gap: 6px; font-size: 0.76rem; }
.card {
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 14px;
  margin-bottom: 14px;
}
.sec-hdr {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 10px;
  margin-bottom: 10px;
}
.spot-list { display: grid; gap: 8px; max-height: 360px; overflow-y: auto; }
.spot-row {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 8px;
  padding: 8px 10px;
  background: var(--surface-alt);
  border-radius: 6px;
  font-size: 0.83rem;
}
.spot-main { display: flex; flex-direction: column; gap: 3px; }
.spot-note { font-size: 0.76rem; color: var(--muted); }
.spot-footer { margin-top: 8px; text-align: center; }
.pill-tabs { display: flex; flex-wrap: wrap; gap: 6px; }
.sub-row { margin-top: 8px; }
.detail-panel {
  margin-top: 12px;
  padding: 12px;
  border: 1px solid var(--border);
  border-radius: 8px;
  background: var(--surface-alt);
}
.detail-hdr {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: flex-start;
  gap: 10px;
}
.detail-hdr h2 { margin: 0 0 2px; font-size: 1.05rem; }
.stat-strip {
  display: flex;
  flex-wrap: wrap;
  gap: 16px;
  margin: 8px 0;
  font-size: 0.82rem;
}
.ann-bar { display: flex; flex-wrap: wrap; gap: 10px; margin-bottom: 8px; font-size: 0.78rem; }
.canvas-wrap {
  position: relative;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 6px;
  height: 310px;
}
#detail-canvas { width: 100%; height: 100%; display: block; cursor: crosshair; }
.tooltip {
  position: absolute;
  pointer-events: none;
  background: var(--surface);
  border: 1px solid var(--border);
  border-radius: 6px;
  padding: 7px 10px;
  font-size: 0.77rem;
  box-shadow: 0 6px 16px rgba(0, 0, 0, 0.16);
  max-width: 340px;
  z-index: 20;
}
.legend { display: flex; flex-wrap: wrap; gap: 12px; margin-top: 8px; font-size: 0.78rem; }
.legend-item { display: inline-flex; align-items: center; gap: 5px; }
.swatch { width: 11px; height: 11px; border-radius: 2px; display: inline-block; }
.table-hdr {
  display: flex;
  justify-content: space-between;
  align-items: center;
  margin: 14px 0 6px;
}
.vscroll {
  max-height: 520px;
  overflow-y: auto;
  border: 1px solid var(--border);
  border-radius: 6px;
  background: var(--surface);
}
.data-table { width: 100%; border-collapse: collapse; font-size: 0.82rem; }
.data-table th, .data-table td {
  padding: 6px 8px;
  border-bottom: 1px solid var(--border);
  text-align: left;
  white-space: nowrap;
}
.data-table thead th {
  position: sticky;
  top: 0;
  background: var(--surface-alt);
  z-index: 5;
}
.data-table th.num, .data-table td.num { text-align: right; font-family: var(--mono); }
.grp-row td { background: var(--surface-alt); font-weight: 600; cursor: pointer; }
.link-btn {
  border: 0;
  background: transparent;
  padding: 0;
  color: var(--accent);
  font-family: var(--mono);
  font-size: 0.8rem;
  text-align: left;
}
.link-btn:hover { text-decoration: underline; }
.cmp-groups-bar { margin: 8px 0; }
"""


_SPA_JS = r"""// Copyright 2026 The Fuchsia Authors
// Licensed under BSD-2-Clause, Apache-2.0, or MIT.
(function () {
  "use strict";

  var SHA40_RE = /^[0-9a-f]{40}$/;
  var PALETTE = [
    "#0b57d0", "#c5221f", "#137333", "#b06000",
    "#7b1fa2", "#00838f", "#5d4037", "#3949ab", "#ad1457", "#2e7d32"
  ];
  var ANN_LABELS = {
    cpu_model_switch: "CPU SKU",
    lean_version_roll: "Lean",
    rustc_version_roll: "rustc",
    target_pin_roll: "Pins",
    meter_digest_roll: "Meter",
    workload_scale_change: "Scale"
  };
  var SIG_RANK = {
    budget_breach: 5,
    deterministic_step_budget_breach: 5,
    immediate_deterministic_step: 4,
    deterministic_exact: 3,
    deterministic_counter: 3,
    changepoint: 4,
    mad_episode: 3
  };
  var VISIBLE_ROWS = 60;
  var ROW_HEIGHT = 31;

  function assetBase() {
    var p = window.location.pathname || "/";
    if (p.slice(-11) === "/index.html") {
      return p.slice(0, -10);
    }
    return p.slice(-1) === "/" ? p : p + "/";
  }
  var BASE = assetBase();

  var state = {
    view: "overview",
    profile: "",
    subsystem: "",
    suite: "",
    group: "primary",
    metric: "",
    window: "200",
    base: "rolling",
    head: "head",
    stack: "",
    det: "all",
    retired: false,
    q: "",
    spotTab: "reg",
    cmpChip: "all",
    cmpSort: "delta",
    cmpQuery: "",
    overlaySiblings: false,
    ann: {
      cpu_model_switch: false,
      lean_version_roll: true,
      rustc_version_roll: true,
      target_pin_roll: true,
      meter_digest_roll: true,
      workload_scale_change: true
    },
    collapsedGroups: {},
    loadedFeedItems: null,
    loadedFeedNextPage: 1,
    manifest: null,
    cache: {},
    lastRetry: null
  };

  function profCache(prof) {
    if (!state.cache[prof]) {
      state.cache[prof] = {
        commits: null,
        summary: null,
        suites: {},
        shards: {},
        cmpBase: null,
        cmpRecent: null,
        metricIndex: null,
        metricIndexPromise: null
      };
    }
    return state.cache[prof];
  }

  function mk(tag, cls, text) {
    var el = document.createElement(tag);
    if (cls) el.className = cls;
    if (text !== undefined && text !== null) el.textContent = String(text);
    return el;
  }

  function clearEl(el) {
    while (el.firstChild) el.removeChild(el.firstChild);
  }

  function safeRepoBase() {
    var raw = state.manifest && state.manifest.repo_url;
    if (typeof raw !== "string") return "";
    try {
      var u = new URL(raw);
      if (u.protocol !== "https:" || u.hostname !== "github.com") return "";
      var segs = u.pathname.split("/").filter(Boolean);
      if (segs.length !== 2 || segs[0] === "." || segs[0] === ".." ||
          segs[1] === "." || segs[1] === "..") {
        return "";
      }
      return u.origin + "/" + segs[0] + "/" + segs[1];
    } catch (e) {
      return "";
    }
  }

  function safeCommitHref(sha) {
    if (!sha || !SHA40_RE.test(sha)) return "";
    var base = safeRepoBase();
    return base ? base + "/commit/" + sha : "";
  }

  function formatValue(val, unit) {
    if (val === null || val === undefined) return "-";
    if (typeof val === "string") return val;
    if (unit === "ms") {
      if (val >= 1000) return (val / 1000).toFixed(2) + " s";
      return val.toFixed(1) + " ms";
    }
    if (unit === "ms/fn") return val.toFixed(1) + " ms/fn";
    if (unit === "KiB") {
      if (val >= 1048576) return (val / 1048576).toFixed(2) + " GiB";
      if (val >= 1024) return (val / 1024).toFixed(1) + " MiB";
      return Math.round(val) + " KiB";
    }
    if (unit === "B") {
      if (val >= 1048576) return (val / 1048576).toFixed(2) + " MiB";
      if (val >= 1024) return (val / 1024).toFixed(1) + " KiB";
      return Math.round(val) + " B";
    }
    if (unit === "%") return val.toFixed(2) + "%";
    if (unit === "x" || unit === "ratio") return val.toFixed(2) + "x";
    if (unit === "instructions") {
      if (val >= 1e6) return (val / 1e6).toFixed(2) + "M Ir";
      if (val >= 1e3) return (val / 1e3).toFixed(1) + "K Ir";
      return Math.round(val) + " Ir";
    }
    if (unit === "heartbeats") {
      if (val >= 1e6) return (val / 1e6).toFixed(2) + "M hb";
      if (val >= 1e3) return (val / 1e3).toFixed(1) + "K hb";
      return Math.round(val) + " hb";
    }
    return Number.isInteger(val) ? String(val) : val.toFixed(2);
  }

  function fastMedian(arr) {
    if (!arr.length) return null;
    var s = arr.slice().sort(function (a, b) { return a - b; });
    var mid = Math.floor(s.length / 2);
    return (s.length % 2 === 1) ? s[mid] : 0.5 * (s[mid - 1] + s[mid]);
  }

  function showError(msg, retryFn) {
    var b = document.getElementById("error-banner");
    document.getElementById("error-msg").textContent = msg;
    state.lastRetry = retryFn || null;
    b.classList.remove("hidden");
  }

  function hideError() {
    document.getElementById("error-banner").classList.add("hidden");
  }

  function fetchJson(relPath) {
    return fetch(BASE + relPath, { credentials: "same-origin" }).then(function (r) {
      if (!r.ok) {
        throw new Error("HTTP " + r.status + " fetching " + relPath);
      }
      return r.json();
    });
  }

  function safeDecode(str) {
    try { return decodeURIComponent(str); } catch (e) { return str; }
  }

  function parseHash() {
    state.view = "overview";
    state.profile = "";
    state.subsystem = "";
    state.suite = "";
    state.group = "primary";
    state.metric = "";
    state.window = "200";
    state.base = "rolling";
    state.head = "head";
    state.stack = "";
    state.det = "all";
    state.retired = false;
    state.q = "";
    var h = (window.location.hash || "").replace(/^#/, "");
    if (!h) return;
    h.split("&").forEach(function (kv) {
      var idx = kv.indexOf("=");
      if (idx < 0) return;
      var k = safeDecode(kv.slice(0, idx));
      var v = safeDecode(kv.slice(idx + 1));
      if (k === "view" && (v === "overview" || v === "compare")) state.view = v;
      else if (k === "profile") state.profile = v;
      else if (k === "subsystem") state.subsystem = v;
      else if (k === "suite") state.suite = v;
      else if (k === "group") state.group = v;
      else if (k === "metric") state.metric = v;
      else if (k === "window" && (v === "50" || v === "200" || v === "500" || v === "all")) {
        state.window = v;
      } else if (k === "base") state.base = v;
      else if (k === "head") state.head = v;
      else if (k === "stack") state.stack = v;
      else if (k === "det" && (v === "all" || v === "det" || v === "primary")) state.det = v;
      else if (k === "retired") state.retired = (v === "1");
      else if (k === "q") state.q = v;
    });
  }

  function writeHash() {
    var pairs = [
      ["view", state.view],
      ["profile", state.profile],
      ["subsystem", state.subsystem],
      ["suite", state.suite],
      ["group", state.group],
      ["metric", state.metric],
      ["window", state.window],
      ["base", state.base],
      ["head", state.head],
      ["stack", state.stack],
      ["det", state.det],
      ["retired", state.retired ? "1" : "0"],
      ["q", state.q]
    ].filter(function (p) { return p[1] !== "" && p[1] !== "0"; });
    var next = "#" + pairs.map(function (p) {
      return encodeURIComponent(p[0]) + "=" + encodeURIComponent(p[1]);
    }).join("&");
    if (window.location.hash !== next) {
      try { window.history.replaceState(null, "", next); } catch (e) {}
    }
  }

  function applyTheme(theme) {
    var t = theme === "dark" ? "dark" : "light";
    document.documentElement.setAttribute("data-theme", t);
    document.getElementById("theme-toggle").textContent =
      t === "dark" ? "Light theme" : "Dark theme";
    try { localStorage.setItem("anneal-perf-theme", t); } catch (e) {}
  }

  function initTheme() {
    var saved = "light";
    try { saved = localStorage.getItem("anneal-perf-theme") || "light"; } catch (e) {}
    applyTheme(saved);
  }

  function activeSuitesMap() {
    var m = state.manifest;
    if (!m) return {};
    if (m.profile_suites && m.profile_suites[state.profile]) {
      return m.profile_suites[state.profile];
    }
    return m.suites || {};
  }

  function suiteListForSubsystem(subId) {
    var suites = activeSuitesMap();
    return Object.keys(suites).filter(function (sid) {
      return suites[sid].subsystem === subId && suites[sid].n_metrics > 0;
    });
  }

  function ensureSelectionDefaults() {
    var m = state.manifest;
    if (m && (!state.profile || (m.profiles && m.profiles.indexOf(state.profile) === -1))) {
      state.profile = m.default_profile || (m.profiles && m.profiles[0]) || "";
    }
    var subs = (m && m.subsystems) || [];
    var suites = activeSuitesMap();
    if (state.suite && suites[state.suite]) {
      state.subsystem = suites[state.suite].subsystem;
      return;
    }
    var validSub = subs.some(function (s) { return s.id === state.subsystem; }) &&
      suiteListForSubsystem(state.subsystem).length > 0;
    if (!validSub && subs.length) {
      var nonEmpty = subs.filter(function (s) {
        return suiteListForSubsystem(s.id).length > 0;
      });
      state.subsystem = (nonEmpty[0] || subs[0]).id;
    }
    var sl = suiteListForSubsystem(state.subsystem);
    if (sl.length && sl.indexOf(state.suite) === -1) {
      state.suite = sl[0];
      state.group = "primary";
      state.metric = "";
      state.stack = "";
    }
  }

  function loadProfileBase(prof) {
    var pc = profCache(prof);
    var pCommits = pc.commits
      ? Promise.resolve(pc.commits)
      : fetchJson("profiles/" + encodeURIComponent(prof) + "/commits.json").then(function (d) {
        pc.commits = d;
        return d;
      });
    var pSum = pc.summary
      ? Promise.resolve(pc.summary).then(function (d) {
        if (!pc.loadedFeedItems) {
          pc.loadedFeedItems = (d.spotlight_feed || []).slice();
          pc.loadedFeedNextPage = 1;
        }
        state.loadedFeedItems = pc.loadedFeedItems.slice();
        state.loadedFeedNextPage = pc.loadedFeedNextPage || 1;
        return d;
      })
      : fetchJson("profiles/" + encodeURIComponent(prof) + "/summary.json").then(function (d) {
        pc.summary = d;
        pc.loadedFeedItems = (d.spotlight_feed || []).slice();
        pc.loadedFeedNextPage = 1;
        state.loadedFeedItems = pc.loadedFeedItems.slice();
        state.loadedFeedNextPage = 1;
        return d;
      });
    return Promise.all([pCommits, pSum]);
  }

  function loadSuiteIndex(prof, suiteId) {
    var pc = profCache(prof);
    if (pc.suites[suiteId]) return Promise.resolve(pc.suites[suiteId]);
    return fetchJson(
      "profiles/" + encodeURIComponent(prof) + "/suites/" + encodeURIComponent(suiteId) + ".json"
    ).then(function (d) {
      pc.suites[suiteId] = d;
      return d;
    });
  }

  function loadGroupShard(prof, suiteId, groupId, winKind) {
    var pc = profCache(prof);
    var key = suiteId + "|" + groupId + "|" + winKind;
    if (pc.shards[key]) return Promise.resolve(pc.shards[key]);
    var path = "profiles/" + encodeURIComponent(prof) + "/suites/" +
      encodeURIComponent(suiteId) + "/groups/" +
      encodeURIComponent(groupId) + "-" + winKind + ".json";
    return fetchJson(path).then(function (d) {
      pc.shards[key] = d;
      return d;
    });
  }

  function loadHeadVsBaseline(prof) {
    var pc = profCache(prof);
    if (pc.cmpBase) return Promise.resolve(pc.cmpBase);
    return fetchJson("profiles/" + encodeURIComponent(prof) + "/compare/head-vs-baseline.json").then(function (d) {
      pc.cmpBase = d;
      return d;
    });
  }

  // `/compare` only: lazily fetches `primary-recent200.json` on first use.
  function loadCompareData(prof) {
    var pc = profCache(prof);
    var p1 = loadHeadVsBaseline(prof);
    var p2 = pc.cmpRecent
      ? Promise.resolve(pc.cmpRecent)
      : fetchJson("profiles/" + encodeURIComponent(prof) + "/compare/primary-recent200.json").then(function (d) {
        pc.cmpRecent = d;
        return d;
      });
    return Promise.all([p1, p2]);
  }

  function loadMetricIndex(prof) {
    var p = prof || state.profile;
    var pc = profCache(p);
    if (pc.metricIndex) return Promise.resolve(pc.metricIndex);
    if (pc.metricIndexPromise) return pc.metricIndexPromise;
    var path = p ? "profiles/" + encodeURIComponent(p) + "/metric-index.json" : "metric-index.json";
    pc.metricIndexPromise = fetchJson(path).then(function (d) {
      pc.metricIndex = d;
      pc.metricIndexPromise = null;
      return d;
    }).catch(function (err) {
      pc.metricIndexPromise = null;
      throw err;
    });
    return pc.metricIndexPromise;
  }

  function needFullWindow() {
    return state.window === "500" || state.window === "all";
  }

  function ensureActiveSeriesLoaded() {
    var prof = state.profile;
    var suiteId = state.suite;
    if (!prof || !suiteId) return Promise.resolve();
    return loadSuiteIndex(prof, suiteId).then(function (sIdx) {
      if (state.group && state.group !== "primary") {
        var hasGrp = (sIdx.groups || []).some(function (g) {
          return g.id === state.group;
        });
        if (!hasGrp) {
          state.group = "primary";
          writeHash();
        }
      }
      var tasks = [];
      if (needFullWindow()) {
        tasks.push(loadGroupShard(prof, suiteId, "primary", "full"));
      }
      if (state.group && state.group !== "primary") {
        var wk = needFullWindow() ? "full" : "recent200";
        tasks.push(loadGroupShard(prof, suiteId, state.group, wk));
      }
      return Promise.all(tasks);
    });
  }

  function commitCpu(commitsCol, idx) {
    var col = commitsCol && commitsCol.cpu_model;
    if (!col || !col.codes || idx < 0 || idx >= col.codes.length) return "";
    return col.vocab[col.codes[idx]] || "";
  }

  function commitVocabVal(col, idx) {
    if (!col || !col.codes || idx < 0 || idx >= col.codes.length) return "";
    return col.vocab[col.codes[idx]] || "";
  }

  function activeSuiteBundle() {
    var pc = profCache(state.profile);
    var sIdx = pc.suites[state.suite];
    if (!sIdx) return null;
    var totalN = pc.commits ? pc.commits.sha.length : 0;
    var descs = Object.assign({}, sIdx.primary_descriptors || {}, sIdx.inline_descriptors || {});
    var cps = Object.assign({}, sIdx.changepoints || {});
    var budgets = Object.assign({}, sIdx.budgets || {});
    var rawSeries = Object.assign({}, sIdx.primary_recent200 || {}, sIdx.inline_recent200 || {});
    var offsetMap = {};
    Object.keys(rawSeries).forEach(function (m) { offsetMap[m] = sIdx.recent_offset || 0; });

    if (needFullWindow()) {
      var pFull = pc.shards[state.suite + "|primary|full"];
      if (pFull) {
        Object.assign(descs, pFull.descriptors || {});
        Object.assign(cps, pFull.changepoints || {});
        Object.assign(budgets, pFull.budgets || {});
        Object.keys(pFull.series || {}).forEach(function (m) {
          rawSeries[m] = pFull.series[m];
          offsetMap[m] = pFull.offset || 0;
        });
      }
    }
    if (state.group && state.group !== "primary") {
      var primarySeries = rawSeries;
      var primaryOffsets = offsetMap;
      var stackIds = {};
      (sIdx.phase_stacks || []).forEach(function (st) {
        (st.segments || []).forEach(function (sg) {
          if (sg && sg.metric) stackIds[sg.metric] = true;
        });
      });
      var wk = needFullWindow() ? "full" : "recent200";
      var gShard = pc.shards[state.suite + "|" + state.group + "|" + wk];
      if (gShard) {
        descs = Object.assign({}, gShard.descriptors || {});
        cps = Object.assign({}, gShard.changepoints || {});
        budgets = Object.assign({}, budgets, gShard.budgets || {});
        rawSeries = {};
        offsetMap = {};
        Object.keys(gShard.series || {}).forEach(function (m) {
          rawSeries[m] = gShard.series[m];
          offsetMap[m] = gShard.offset || 0;
        });
        Object.keys(stackIds).forEach(function (sm) {
          if (primarySeries[sm] && !rawSeries[sm]) {
            rawSeries[sm] = primarySeries[sm];
            offsetMap[sm] = primaryOffsets[sm] || 0;
          }
        });
      }
    }
    function alignedSeries(m) {
      var arr = rawSeries[m];
      if (!arr) return [];
      var off = offsetMap[m] || 0;
      if (off === 0 && arr.length === totalN) return arr;
      var out = new Array(totalN);
      for (var i = 0; i < totalN; i++) out[i] = null;
      for (var j = 0; j < arr.length; j++) {
        if (off + j < totalN) out[off + j] = arr[j];
      }
      return out;
    }
    return {
      sIdx: sIdx,
      descs: descs,
      cps: cps,
      budgets: budgets,
      totalN: totalN,
      alignedSeries: alignedSeries
    };
  }

  function renderHeader() {
    var pc = profCache(state.profile);
    var m = state.manifest;
    var sum = pc.summary;
    var latest = (sum && sum.latest_commit) || (m && m.latest_commit) || {};
    var link = document.getElementById("hdr-commit");
    link.textContent = latest.short_sha || "-";
    var href = safeCommitHref(latest.sha);
    if (href) { link.href = href; } else { link.removeAttribute("href"); }
    document.getElementById("hdr-ts").textContent = latest.timestamp || "-";
    var depth = sum ? sum.history_depth : (pc.commits ? pc.commits.sha.length : 0);
    document.getElementById("hdr-depth").textContent = depth + " commits";

    var openCnt = sum ? (sum.latest_budget_violations || []).length : 0;
    var badge = document.getElementById("hdr-anomalies");
    badge.textContent = openCnt + " open breach" + (openCnt === 1 ? "" : "es");
    badge.className = "pill " + (openCnt > 0 ? "err" : "ok");

    var sel = document.getElementById("profile-select");
    clearEl(sel);
    ((m && m.profiles) || []).forEach(function (p) {
      var opt = mk("option", "", p);
      opt.value = p;
      sel.appendChild(opt);
    });
    sel.value = state.profile;

    document.getElementById("nav-overview").className = state.view === "overview" ? "active" : "";
    document.getElementById("nav-compare").className = state.view === "compare" ? "active" : "";
    document.getElementById("view-overview").classList.toggle("hidden", state.view !== "overview");
    document.getElementById("view-compare").classList.toggle("hidden", state.view !== "compare");

    var winBtns = document.querySelectorAll("#window-bar button");
    for (var i = 0; i < winBtns.length; i++) {
      winBtns[i].classList.toggle("active", winBtns[i].getAttribute("data-win") === state.window);
    }
    document.getElementById("det-select").value = state.det;
    document.getElementById("retired-chk").checked = state.retired;
  }

  function renderKpis() {
    var grid = document.getElementById("kpi-grid");
    clearEl(grid);
    var pc = profCache(state.profile);
    var subs = (state.manifest && state.manifest.subsystems) || [];
    var kpis = (pc.summary && pc.summary.subsystem_kpis) || {};
    subs.forEach(function (s) {
      var k = kpis[s.id] || {};
      var card = mk("button", "kpi-card" + (s.id === state.subsystem ? " active" : ""));
      card.type = "button";
      card.appendChild(mk("div", "kpi-title", s.title || s.id));
      var ratio = k.geomean_vs_baseline;
      if (ratio !== null && ratio !== undefined) {
        var pct = ((ratio - 1) * 100).toFixed(2);
        var sign = ratio >= 1 ? "+" : "";
        card.appendChild(mk("div", "kpi-val", ratio.toFixed(3) + "x (" + sign + pct + "%)"));
      } else {
        card.appendChild(mk("div", "kpi-val", "Awaiting baseline"));
      }
      var meta = mk("div", "kpi-meta");
      var br = k.open_breaches || 0;
      meta.appendChild(mk("span", "pill " + (br > 0 ? "err" : "ok"), br + " breaches"));
      if (k.debt_ratchets && k.debt_ratchets.count > 0) {
        var dr = k.debt_ratchets;
        var drCls = dr.breaches > 0 ? "err" : "warn";
        meta.appendChild(mk(
          "span",
          "pill " + drCls,
          "Debt ratchet min " + dr.min_headroom_pct + "% headroom"
        ));
      }
      card.appendChild(meta);
      card.addEventListener("click", function () {
        state.subsystem = s.id;
        var sl = suiteListForSubsystem(s.id);
        if (sl.length) { state.suite = sl[0]; state.group = "primary"; state.metric = ""; }
        refreshActiveView();
      });
      grid.appendChild(card);
    });
  }

  function clearIncompatibleFiltersForDesc(desc) {
    if (!desc) return;
    if (desc.retired && !state.retired) state.retired = true;
    if (state.det === "det" && !desc.deterministic) state.det = "all";
    if (state.det === "primary" && desc.display_tier !== "primary") {
      state.det = "all";
    }
  }

  function jumpToMetric(metricId, suiteId) {
    state.view = "overview";
    state.stack = "";
    state.q = "";
    var qInp = document.getElementById("global-search");
    if (qInp) qInp.value = "";
    var suites = activeSuitesMap();
    if (suiteId && suites[suiteId]) {
      state.suite = suiteId;
      state.subsystem = suites[suiteId].subsystem;
    }
    state.metric = metricId;
    var prof = state.profile;
    loadSuiteIndex(prof, state.suite).then(function (sIdx) {
      if (state.profile !== prof || state.metric !== metricId) return;
      var inPrimary = (sIdx.primary_descriptors && sIdx.primary_descriptors[metricId]) ||
        (sIdx.inline_descriptors && sIdx.inline_descriptors[metricId]);
      if (inPrimary) {
        state.group = "primary";
        clearIncompatibleFiltersForDesc(inPrimary);
        refreshActiveView();
        var dp = document.getElementById("detail-panel");
        if (dp && dp.scrollIntoView) dp.scrollIntoView({ behavior: "smooth", block: "nearest" });
        return;
      }
      var gid = (sIdx.metric_groups && sIdx.metric_groups[metricId]) || "";
      if (!gid) {
        var hit = (sIdx.groups || []).filter(function (g) {
          return metricId >= g.first && metricId <= g.last;
        });
        gid = hit.length ? hit[0].id : "primary";
      }
      state.group = gid;
      return ensureActiveSeriesLoaded().then(function () {
        if (state.profile !== prof || state.metric !== metricId) return;
        var b = activeSuiteBundle();
        var desc = b && b.descs && b.descs[metricId];
        if (desc) {
          clearIncompatibleFiltersForDesc(desc);
        } else if (state.det !== "all") {
          state.det = "all";
        }
        refreshActiveView();
        var dp2 = document.getElementById("detail-panel");
        if (dp2 && dp2.scrollIntoView) dp2.scrollIntoView({ behavior: "smooth", block: "nearest" });
      });
    }).catch(function (err) {
      if (state.profile !== prof) return;
      showError(String(err), refreshActiveView);
    });
  }

  function renderSpotlight() {
    var pc = profCache(state.profile);
    var sum = pc.summary;
    if (!sum) return;
    var feedTotal = sum.feed_total || 0;
    var impTotal = sum.improvements_total || 0;
    var regBtn = document.getElementById("spot-tab-reg");
    var impBtn = document.getElementById("spot-tab-imp");
    regBtn.textContent = "Active Regressions (" + feedTotal + ")";
    impBtn.textContent = "Improvements (" + impTotal + ")";
    regBtn.className = state.spotTab === "reg" ? "active" : "";
    impBtn.className = state.spotTab === "imp" ? "active" : "";

    var listEl = document.getElementById("spotlight-list");
    clearEl(listEl);
    var items = state.spotTab === "imp"
      ? (sum.improvements || [])
      : (state.loadedFeedItems || sum.spotlight_feed || []);
    if (!items.length) {
      listEl.appendChild(mk("div", "muted small", "No active items in this category."));
    } else {
      items.forEach(function (ev) {
        var row = mk("div", "spot-row");
        var left = mk("div", "spot-main");
        var topLine = mk("div", "");
        var sev = ev.severity || "info";
        var sevCls = sev === "error" ? "err" : (sev === "warning" ? "warn" : "ok");
        topLine.appendChild(mk("span", "pill " + sevCls, ev.kind));
        topLine.appendChild(mk("span", "", " "));
        var btn = mk("button", "link-btn", ev.metric);
        btn.type = "button";
        btn.addEventListener("click", function () { jumpToMetric(ev.metric, ev.suite); });
        topLine.appendChild(btn);
        left.appendChild(topLine);

        if (ev.kind === "changepoint") {
          var detShort = ev.short_sha || (ev.detected_sha || "").slice(0, 12);
          var loShort = (ev.suspect_lo_sha || "").slice(0, 12);
          var hiShort = (ev.suspect_hi_sha || "").slice(0, 12);
          var cpTxt = "Point estimate: " + detShort + " | Suspect range: [" +
            loShort + ".." + hiShort + "] (" +
            (ev.rel_delta >= 0 ? "+" : "") + (ev.rel_delta * 100).toFixed(1) +
            "%, SKUs=" + (ev.skus || []).join(",") + ")";
          left.appendChild(mk("div", "small", cpTxt));
          left.appendChild(mk(
            "div",
            "spot-note",
            ev.suspect_range_note || "approximate suspect range — noisy shared-cloud estimate, not an exact CI"
          ));
        } else {
          var rel = ev.rel_delta !== undefined && ev.rel_delta !== null
            ? " (" + (ev.rel_delta >= 0 ? "+" : "") + (ev.rel_delta * 100).toFixed(1) + "%)"
            : "";
          var lim = ev.limit !== undefined ? " vs limit " + ev.limit : "";
          left.appendChild(mk(
            "div",
            "small",
            (ev.short_sha || "") + " — value=" + ev.value + lim + rel
          ));
        }
        row.appendChild(left);

        var right = mk("div", "");
        if (ev.suite) right.appendChild(mk("span", "pill", ev.suite));
        row.appendChild(right);
        listEl.appendChild(row);
      });
    }

    var moreBtn = document.getElementById("spot-load-more");
    var hasMore = state.spotTab === "reg" && state.loadedFeedItems &&
      state.loadedFeedItems.length < feedTotal && state.loadedFeedNextPage <= (sum.feed_pages || 0);
    moreBtn.classList.toggle("hidden", !hasMore);
    moreBtn.disabled = !!pc.feedLoading;
  }

  function renderExplorerNav(bundle) {
    var subTabs = document.getElementById("sub-tabs");
    clearEl(subTabs);
    ((state.manifest && state.manifest.subsystems) || []).forEach(function (s) {
      if (!suiteListForSubsystem(s.id).length) return;
      var b = mk("button", s.id === state.subsystem ? "active" : "", s.title || s.id);
      b.type = "button";
      b.addEventListener("click", function () {
        state.subsystem = s.id;
        var sl = suiteListForSubsystem(s.id);
        state.suite = sl[0] || "";
        state.group = "primary";
        state.metric = "";
        state.stack = "";
        refreshActiveView();
      });
      subTabs.appendChild(b);
    });

    var sTabs = document.getElementById("suite-tabs");
    clearEl(sTabs);
    var activeSuites = activeSuitesMap();
    suiteListForSubsystem(state.subsystem).forEach(function (sid) {
      var sm = activeSuites[sid] || {};
      var b = mk("button", sid === state.suite ? "active" : "",
        (sm.title || sid) + " (" + sm.n_metrics + ")");
      b.type = "button";
      b.addEventListener("click", function () {
        state.suite = sid;
        state.group = "primary";
        state.metric = "";
        state.stack = "";
        refreshActiveView();
      });
      sTabs.appendChild(b);
    });

    var gPills = document.getElementById("group-pills");
    clearEl(gPills);
    if (!bundle) return;
    var pBtn = mk("button", state.group === "primary" ? "active" : "", "Primary");
    pBtn.type = "button";
    pBtn.addEventListener("click", function () {
      state.group = "primary";
      refreshActiveView();
    });
    gPills.appendChild(pBtn);

    (bundle.sIdx.groups || []).forEach(function (g) {
      var lbl = g.id + " (" + g.n + ")";
      var gb = mk("button", state.group === g.id ? "active" : "", lbl);
      gb.type = "button";
      gb.title = g.first + " .. " + g.last;
      gb.addEventListener("click", function () {
        state.group = g.id;
        state.metric = "";
        refreshActiveView();
      });
      gPills.appendChild(gb);
    });
  }

  function filterMetricIds(descs) {
    var q = state.q.toLowerCase();
    return Object.keys(descs).sort().filter(function (id) {
      var d = descs[id];
      if (!state.retired && d.retired) return false;
      if (state.det === "det" && !d.deterministic) return false;
      if (state.det === "primary" && d.display_tier !== "primary") return false;
      if (q && id.toLowerCase().indexOf(q) === -1 &&
          (d.label || "").toLowerCase().indexOf(q) === -1) {
        return false;
      }
      return true;
    });
  }

  function computeWindowSlice(totalN) {
    if (state.window === "all") return [0, totalN];
    var w = parseInt(state.window, 10) || 200;
    return [Math.max(0, totalN - w), totalN];
  }

  function computePerSkuBands(vals, commitsCol, cpsForMetric) {
    var finByCpu = {};
    (cpsForMetric || []).forEach(function (cp) {
      if (cp.status !== "finalized") return;
      var k = cp.sku || "";
      if (!finByCpu[k]) finByCpu[k] = [];
      finByCpu[k].push(cp.global_index);
    });
    Object.keys(finByCpu).forEach(function (k) {
      finByCpu[k].sort(function (a, b) { return a - b; });
    });

    var skuVals = {};
    var out = new Array(vals.length);
    for (var i = 0; i < vals.length; i++) {
      var cpu = commitCpu(commitsCol, i);
      var fins = finByCpu[cpu] || [];
      var anchor = 0;
      for (var f = 0; f < fins.length; f++) {
        if (fins[f] <= i) anchor = fins[f]; else break;
      }
      var hist = (skuVals[cpu] || []).filter(function (p) { return p[0] >= anchor; }).slice(-25);
      if (hist.length >= 5) {
        var nums = hist.map(function (p) { return p[1]; });
        var med = fastMedian(nums);
        var mad = fastMedian(nums.map(function (y) { return Math.abs(y - med); }));
        var sigma = med === 0 ? Math.max(1.4826 * mad, 1) : Math.max(1.4826 * mad, 0.015 * med, 1e-9);
        var loBand = med - 2 * sigma;
        if (med >= 0) loBand = Math.max(0, loBand);
        out[i] = { med: med, lo: loBand, hi: med + 2 * sigma, sigma: sigma };
      } else {
        out[i] = null;
      }
      var v = vals[i];
      if (v !== null && v !== undefined && typeof v === "number") {
        if (!skuVals[cpu]) skuVals[cpu] = [];
        skuVals[cpu].push([i, v]);
      }
    }
    return out;
  }

  function renderAnnToggles(bundle) {
    var bar = document.getElementById("ann-bar");
    clearEl(bar);
    bar.appendChild(mk("span", "muted", "Markers:"));
    Object.keys(ANN_LABELS).forEach(function (kind) {
      var lbl = mk("label", "chk-lbl");
      var cb = mk("input", "");
      cb.type = "checkbox";
      cb.checked = !!state.ann[kind];
      cb.addEventListener("change", function () {
        state.ann[kind] = cb.checked;
        renderDetailChart(bundle);
      });
      lbl.appendChild(cb);
      lbl.appendChild(document.createTextNode(ANN_LABELS[kind]));
      bar.appendChild(lbl);
    });
  }

  function renderDetailChart(bundle) {
    var titleEl = document.getElementById("detail-title");
    var idEl = document.getElementById("detail-id");
    var statsEl = document.getElementById("detail-stats");
    var legendEl = document.getElementById("detail-legend");
    var canvas = document.getElementById("detail-canvas");
    var tooltip = document.getElementById("chart-tooltip");
    clearEl(statsEl);
    clearEl(legendEl);

    if (!bundle || !state.metric || !bundle.descs[state.metric]) {
      titleEl.textContent = "No metric selected";
      idEl.textContent = "";
      if (tooltip) tooltip.classList.add("hidden");
      canvas.onmousemove = null;
      canvas.onmouseleave = null;
      canvas.onclick = null;
      var clearCtx = canvas.getContext("2d");
      if (clearCtx) clearCtx.clearRect(0, 0, canvas.width, canvas.height);
      var stackBtnEmpty = document.getElementById("stack-btn");
      var stackSelEmpty = document.getElementById("stack-select");
      if (stackBtnEmpty) stackBtnEmpty.classList.add("hidden");
      if (stackSelEmpty) stackSelEmpty.classList.add("hidden");
      return;
    }
    var id = state.metric;
    var desc = bundle.descs[id];
    var pc = profCache(state.profile);
    var commitsCol = pc.commits;
    titleEl.textContent = desc.label || id;
    idEl.textContent = id + " (" + desc.unit + ", " + desc.direction + ", " + (desc.signal_class || "") + ")";

    var ovBtn = document.getElementById("overlay-btn");
    ovBtn.textContent = "Overlay Siblings: " + (state.overlaySiblings ? "On" : "Off");
    ovBtn.className = state.overlaySiblings ? "active" : "";

    var stacks = bundle.sIdx.phase_stacks || [];
    var stackBtn = document.getElementById("stack-btn");
    var stackSel = document.getElementById("stack-select");
    stackBtn.classList.toggle("hidden", stacks.length === 0);
    stackSel.classList.toggle("hidden", stacks.length === 0);
    if (stacks.length > 0) {
      clearEl(stackSel);
      stacks.forEach(function (st) {
        var opt = mk("option", "", st.title || st.id);
        opt.value = st.id;
        stackSel.appendChild(opt);
      });
      if (state.stack && stacks.some(function (s) { return s.id === state.stack; })) {
        stackSel.value = state.stack;
      } else {
        stackSel.value = stacks[0].id;
      }
      stackBtn.textContent = "Stacked Breakdown: " + (state.stack ? "On" : "Off");
      stackBtn.className = state.stack ? "active" : "";
    } else {
      state.stack = "";
    }

    var range = computeWindowSlice(bundle.totalN);
    var start = range[0];
    var end = range[1];
    var count = Math.max(1, end - start);

    var dpr = window.devicePixelRatio || 1;
    var rect = canvas.getBoundingClientRect();
    var width = Math.max(360, rect.width || 800);
    var height = Math.max(240, rect.height || 310);
    canvas.width = Math.round(width * dpr);
    canvas.height = Math.round(height * dpr);
    var ctx = canvas.getContext("2d");
    ctx.scale(dpr, dpr);
    ctx.clearRect(0, 0, width, height);

    var pad = { left: 74, right: 20, top: 18, bottom: 28 };
    var plotW = width - pad.left - pad.right;
    var plotH = height - pad.top - pad.bottom;

    function xAt(i) {
      if (count <= 1) return pad.left + plotW / 2;
      return pad.left + (i / (count - 1)) * plotW;
    }

    var cs = getComputedStyle(document.documentElement);
    var gridColor = cs.getPropertyValue("--border").trim();
    var mutedColor = cs.getPropertyValue("--muted").trim();
    var bandColor = cs.getPropertyValue("--band").trim();
    var suspectColor = cs.getPropertyValue("--suspect").trim();

    if (state.stack) {
      var activeStack = stacks.filter(function (s) { return s.id === state.stack; })[0] || stacks[0];
      var segs = (activeStack && activeStack.segments) || [];
      var stackVals = segs.map(function (sg) {
        return bundle.alignedSeries(sg.metric).slice(start, end);
      });
      var maxSum = 1;
      for (var si = 0; si < end - start; si++) {
        var sm = 0;
        for (var sj = 0; sj < segs.length; sj++) {
          var sv = stackVals[sj][si];
          if (typeof sv === "number") sm += sv;
        }
        if (sm > maxSum) maxSum = sm;
      }
      var yMax = maxSum * 1.08;
      ctx.strokeStyle = gridColor;
      ctx.fillStyle = mutedColor;
      ctx.font = "11px monospace";
      for (var g = 0; g <= 4; g++) {
        var gv = (yMax * g) / 4;
        var gy = pad.top + plotH - (gv / yMax) * plotH;
        ctx.beginPath();
        ctx.moveTo(pad.left, gy);
        ctx.lineTo(pad.left + plotW, gy);
        ctx.stroke();
        ctx.fillText(formatValue(gv, activeStack.unit || desc.unit), 4, gy + 4);
      }
      var slotW = plotW / Math.max(1, count);
      var barW = Math.max(2, slotW * 0.8);
      for (var bi = 0; bi < end - start; bi++) {
        var accY = 0;
        var bx = pad.left + bi * slotW + (slotW - barW) / 2;
        for (var bj = 0; bj < segs.length; bj++) {
          var vSeg = stackVals[bj][bi];
          if (typeof vSeg !== "number" || vSeg <= 0) continue;
          var hSeg = (vSeg / yMax) * plotH;
          var yTop = pad.top + plotH - ((accY + vSeg) / yMax) * plotH;
          ctx.fillStyle = PALETTE[bj % PALETTE.length];
          ctx.fillRect(bx, yTop, barW, Math.max(1, hSeg));
          accY += vSeg;
        }
      }
      segs.forEach(function (sg, idx) {
        var item = mk("span", "legend-item");
        var sw = mk("span", "swatch");
        sw.style.background = PALETTE[idx % PALETTE.length];
        item.appendChild(sw);
        item.appendChild(mk("span", "", sg.label || sg.metric));
        legendEl.appendChild(item);
      });
      statsEl.appendChild(mk("span", "", "Mode: Stacked (" + activeStack.title + ")"));
      canvas.onmousemove = function () {};
      canvas.onclick = function () {};
      return;
    }

    var primarySeries = bundle.alignedSeries(id);
    var lastObsIdx = -1;
    var curVal = null;
    for (var li = primarySeries.length - 1; li >= 0; li--) {
      if (primarySeries[li] !== null && primarySeries[li] !== undefined) {
        curVal = primarySeries[li];
        lastObsIdx = li;
        break;
      }
    }
    var bMeta = bundle.budgets[id] || {};
    var metricCps = bundle.cps[id] || [];
    var bands = computePerSkuBands(primarySeries, commitsCol, metricCps);
    var latestBand = bands.length ? bands[bands.length - 1] : null;
    var hvbRow = (pc.cmpBase && pc.cmpBase.rows && pc.cmpBase.rows[id]) || null;
    if (curVal === null && hvbRow && hvbRow.head !== undefined) {
      curVal = hvbRow.head;
    }
    var baseVal = hvbRow ? hvbRow.base : (latestBand ? latestBand.med : null);
    var obsTag = "";
    if (hvbRow && hvbRow.observed_short) {
      obsTag = " (@" + hvbRow.observed_short + ")";
    } else if (
      lastObsIdx >= 0 &&
      lastObsIdx < primarySeries.length - 1 &&
      commitsCol &&
      commitsCol.short_sha &&
      commitsCol.short_sha[lastObsIdx]
    ) {
      obsTag = " (@" + commitsCol.short_sha[lastObsIdx] + ")";
    }

    statsEl.appendChild(mk("span", "", "Current: " + formatValue(curVal, desc.unit) + obsTag));
    statsEl.appendChild(mk("span", "", "Baseline: " + formatValue(baseVal, desc.unit)));
    if (curVal !== null && baseVal !== null && baseVal > 0 && typeof curVal === "number") {
      var dp = ((curVal - baseVal) / baseVal * 100).toFixed(2);
      statsEl.appendChild(mk("span", "", "Delta: " + (Number(dp) >= 0 ? "+" : "") + dp + "%"));
    }
    if (bMeta.max !== undefined) {
      statsEl.appendChild(mk("span", "", "Budget max: " + formatValue(bMeta.max, desc.unit)));
    }
    if (bMeta.ratchet !== undefined) {
      statsEl.appendChild(mk("span", "", "Ratchet cap: " + formatValue(bMeta.ratchet, desc.unit)));
    }
    var finCps = metricCps.filter(function (c) { return c.status === "finalized"; });
    if (finCps.length) {
      statsEl.appendChild(mk("span", "", "Changepoints: " + finCps.length));
    }

    var activeIds = [id];
    if (state.overlaySiblings) {
      Object.keys(bundle.descs).sort().forEach(function (other) {
        if (other !== id && bundle.descs[other].group === desc.group &&
            bundle.descs[other].unit === desc.unit && activeIds.length < 8) {
          activeIds.push(other);
        }
      });
    }

    var activeSlice = primarySeries.slice(start, end);
    var activeSku = "";
    for (var siSku = activeSlice.length - 1; siSku >= 0; siSku--) {
      if (typeof activeSlice[siSku] === "number") {
        activeSku = commitCpu(commitsCol, start + siSku);
        if (activeSku) break;
      }
    }
    var sortedCps = metricCps.filter(function (cp) {
      return cp.status === "finalized" && (!activeSku || !cp.sku || cp.sku === activeSku);
    }).sort(function (a, b) { return a.global_index - b.global_index; });

    var allVals = [];
    activeIds.forEach(function (sid) {
      bundle.alignedSeries(sid).slice(start, end).forEach(function (v) {
        if (typeof v === "number") allVals.push(v);
      });
    });
    var sliceBands = bands.slice(start, end);
    sliceBands.forEach(function (b) { if (b) allVals.push(b.lo, b.hi); });
    var visLastCpForAxis = null;
    sortedCps.forEach(function (cpObj) {
      if (cpObj.global_index >= start && cpObj.global_index < end) {
        if (typeof cpObj.before_median === "number") allVals.push(cpObj.before_median);
      }
      if (cpObj.global_index < end) visLastCpForAxis = cpObj;
    });
    if (visLastCpForAxis && typeof visLastCpForAxis.after_median === "number") {
      allVals.push(visLastCpForAxis.after_median);
    }
    if (bMeta.max !== undefined) allVals.push(bMeta.max);
    if (bMeta.ratchet !== undefined) allVals.push(bMeta.ratchet);
    if (!allVals.length) allVals = [0, 1];
    var minY = Math.min.apply(null, allVals);
    var maxY = Math.max.apply(null, allVals);
    if (minY === maxY) { minY *= 0.9; maxY = maxY * 1.1 + 1; }
    var spanY = maxY - minY;
    minY = minY >= 0 ? Math.max(0, minY - spanY * 0.06) : (minY - spanY * 0.06);
    maxY = maxY + spanY * 0.06;

    function yAt(v) {
      return pad.top + plotH - ((v - minY) / Math.max(1e-9, maxY - minY)) * plotH;
    }

    ctx.strokeStyle = gridColor;
    ctx.fillStyle = mutedColor;
    ctx.font = "11px monospace";
    for (var g2 = 0; g2 <= 4; g2++) {
      var gv2 = minY + ((maxY - minY) * g2) / 4;
      var gy2 = yAt(gv2);
      ctx.beginPath();
      ctx.moveTo(pad.left, gy2);
      ctx.lineTo(pad.left + plotW, gy2);
      ctx.stroke();
      ctx.fillText(formatValue(gv2, desc.unit), 4, gy2 + 4);
    }

    // Clip all plot-region fills and strokes so plateaus/bands cannot bleed into margins.
    ctx.save();
    ctx.beginPath();
    ctx.rect(pad.left, pad.top, plotW, plotH);
    ctx.clip();

    // E-Divisive suspect range shading & non-overlapping step-median plateaus.
    sortedCps.forEach(function (cp) {
      var lo = Math.max(start, cp.suspect_lo_global) - start;
      var hi = Math.min(end - 1, cp.suspect_hi_global) - start;
      if (lo <= hi && hi >= 0 && lo < count) {
        ctx.fillStyle = suspectColor;
        var xL = xAt(lo);
        var xR = Math.max(xL + 4, xAt(hi));
        ctx.fillRect(xL, pad.top, xR - xL, plotH);
      }
    });
    if (sortedCps.length) {
      ctx.save();
      ctx.setLineDash([4, 3]);
      ctx.strokeStyle = "#7b1fa2";
      ctx.lineWidth = 1.4;
      ctx.beginPath();
      var segLeftG = start;
      for (var cpi = 0; cpi < sortedCps.length; cpi++) {
        var cpObj = sortedCps[cpi];
        if (cpObj.global_index >= start && cpObj.global_index < end) {
          ctx.moveTo(xAt(Math.max(0, segLeftG - start)), yAt(cpObj.before_median));
          ctx.lineTo(xAt(cpObj.global_index - start), yAt(cpObj.before_median));
          segLeftG = cpObj.global_index;
        }
      }
      var lastVisCp = null;
      for (var lp = sortedCps.length - 1; lp >= 0; lp--) {
        if (sortedCps[lp].global_index < end) { lastVisCp = sortedCps[lp]; break; }
      }
      if (lastVisCp && segLeftG < end) {
        ctx.moveTo(xAt(Math.max(0, segLeftG - start)), yAt(lastVisCp.after_median));
        ctx.lineTo(xAt(count - 1), yAt(lastVisCp.after_median));
      }
      ctx.stroke();
      ctx.restore();
    }

    // Shaded post-changepoint MAD band (separate polygon per non-null run).
    ctx.fillStyle = bandColor;
    var bIdx = 0;
    while (bIdx < sliceBands.length) {
      while (bIdx < sliceBands.length && !sliceBands[bIdx]) bIdx++;
      if (bIdx >= sliceBands.length) break;
      var runStart = bIdx;
      while (bIdx < sliceBands.length && sliceBands[bIdx]) bIdx++;
      var runEnd = bIdx - 1;
      if (runStart === runEnd) {
        var bxSingle = xAt(runStart);
        var yHi = yAt(sliceBands[runStart].hi);
        var yLo = yAt(sliceBands[runStart].lo);
        ctx.fillRect(
          bxSingle - 1.5,
          Math.min(yHi, yLo),
          3,
          Math.max(1, Math.abs(yLo - yHi))
        );
      } else {
        ctx.beginPath();
        for (var rf = runStart; rf <= runEnd; rf++) {
          var bx1 = xAt(rf);
          if (rf === runStart) ctx.moveTo(bx1, yAt(sliceBands[rf].hi));
          else ctx.lineTo(bx1, yAt(sliceBands[rf].hi));
        }
        for (var rb = runEnd; rb >= runStart; rb--) {
          ctx.lineTo(xAt(rb), yAt(sliceBands[rb].lo));
        }
        ctx.closePath();
        ctx.fill();
      }
    }

    // Toggleable vertical environment/scale annotations.
    var anns = (commitsCol && commitsCol.annotations) || [];
    var annByIdx = {};
    anns.forEach(function (a) {
      if (!state.ann[a.kind]) return;
      if (a.metric && a.metric !== id) return;
      if (a.commit_index < start || a.commit_index >= end) return;
      if (!annByIdx[a.commit_index]) annByIdx[a.commit_index] = [];
      annByIdx[a.commit_index].push(a);
    });
    Object.keys(annByIdx).forEach(function (ciStr) {
      var ci = Number(ciStr);
      ctx.save();
      ctx.setLineDash([3, 4]);
      ctx.strokeStyle = "#b06000";
      ctx.beginPath();
      ctx.moveTo(xAt(ci - start), pad.top);
      ctx.lineTo(xAt(ci - start), pad.top + plotH);
      ctx.stroke();
      ctx.restore();
    });

    // Budget Max and Debt Ratchet dashed ceilings.
    [["Budget", bMeta.max, "#c5221f", [6, 4]], ["Ratchet", bMeta.ratchet, "#b06000", [3, 3]]].forEach(function (lineCfg) {
      if (lineCfg[1] === undefined || lineCfg[1] === null) return;
      ctx.save();
      ctx.setLineDash(lineCfg[3]);
      ctx.strokeStyle = lineCfg[2];
      ctx.lineWidth = 1.5;
      var ly = yAt(lineCfg[1]);
      ctx.beginPath();
      ctx.moveTo(pad.left, ly);
      ctx.lineTo(pad.left + plotW, ly);
      ctx.stroke();
      ctx.restore();
    });

    activeIds.forEach(function (sid, sIdx) {
      var color = PALETTE[sIdx % PALETTE.length];
      var sVals = bundle.alignedSeries(sid).slice(start, end);
      ctx.strokeStyle = color;
      ctx.lineWidth = sIdx === 0 ? 2 : 1.4;
      ctx.beginPath();
      var penDown = false;
      sVals.forEach(function (val, idx) {
        if (typeof val !== "number") { penDown = false; return; }
        var px = xAt(idx);
        var py = yAt(val);
        if (!penDown) { ctx.moveTo(px, py); penDown = true; }
        else ctx.lineTo(px, py);
      });
      ctx.stroke();
      ctx.fillStyle = color;
      if (count <= 260) {
        sVals.forEach(function (val, idx) {
          if (typeof val !== "number") return;
          ctx.beginPath();
          ctx.arc(xAt(idx), yAt(val), sIdx === 0 ? 2.6 : 2, 0, Math.PI * 2);
          ctx.fill();
        });
      }
      var lItem = mk("span", "legend-item");
      var sw2 = mk("span", "swatch");
      sw2.style.background = color;
      lItem.appendChild(sw2);
      lItem.appendChild(mk("span", "", sid));
      legendEl.appendChild(lItem);
    });
    ctx.restore();

    canvas.onmousemove = function (ev) {
      if (!commitsCol || end <= start) return;
      var r = canvas.getBoundingClientRect();
      var rel = Math.max(0, Math.min(1, (ev.clientX - r.left - pad.left) / Math.max(1, plotW)));
      var localIdx = Math.round(rel * (end - start - 1));
      var gIdx = start + localIdx;
      clearEl(tooltip);
      tooltip.appendChild(mk("div", "mono", commitsCol.short_sha[gIdx] + " — " + (commitsCol.subject[gIdx] || "")));
      tooltip.appendChild(mk("div", "", "Value: " + formatValue(primarySeries[gIdx], desc.unit)));
      var b = sliceBands[localIdx];
      if (b && typeof primarySeries[gIdx] === "number") {
        var z = ((primarySeries[gIdx] - b.med) / b.sigma).toFixed(2);
        tooltip.appendChild(mk("div", "", "Baseline med: " + formatValue(b.med, desc.unit) + " (z=" + z + ")"));
      }
      tooltip.appendChild(mk("div", "", "CPU: " + commitCpu(commitsCol, gIdx) + " | Lean " + commitVocabVal(commitsCol.lean_version, gIdx)));
      if (annByIdx[gIdx]) {
        annByIdx[gIdx].forEach(function (a) {
          tooltip.appendChild(mk("div", "pill warn", a.kind + ": " + a.detail));
        });
      }
      tooltip.classList.remove("hidden");
      tooltip.style.left = Math.min(r.width - 280, Math.max(8, xAt(localIdx) + 12)) + "px";
      tooltip.style.top = "12px";
    };
    canvas.onmouseleave = function () { tooltip.classList.add("hidden"); };
    canvas.onclick = function (ev) {
      if (!commitsCol || end <= start) return;
      var r = canvas.getBoundingClientRect();
      var rel = Math.max(0, Math.min(1, (ev.clientX - r.left - pad.left) / Math.max(1, plotW)));
      var gIdx = start + Math.round(rel * (end - start - 1));
      var href = safeCommitHref(commitsCol.sha[gIdx]);
      if (href) window.open(href, "_blank", "noopener,noreferrer");
    };
  }

  function renderVirtualTable(scrollEl, tbodyEl, rows, colSpan, renderRow) {
    var topIdx = Math.floor((scrollEl.scrollTop || 0) / ROW_HEIGHT);
    var start = Math.max(0, Math.min(topIdx, Math.max(0, rows.length - VISIBLE_ROWS)));
    var end = Math.min(rows.length, start + VISIBLE_ROWS);
    clearEl(tbodyEl);
    if (start > 0) {
      var topTr = mk("tr", "");
      var topTd = mk("td", "");
      topTd.colSpan = colSpan;
      topTd.style.height = (start * ROW_HEIGHT) + "px";
      topTr.appendChild(topTd);
      tbodyEl.appendChild(topTr);
    }
    for (var i = start; i < end; i++) {
      tbodyEl.appendChild(renderRow(rows[i]));
    }
    var rem = rows.length - end;
    if (rem > 0) {
      var botTr = mk("tr", "");
      var botTd = mk("td", "");
      botTd.colSpan = colSpan;
      botTd.style.height = (rem * ROW_HEIGHT) + "px";
      botTr.appendChild(botTd);
      tbodyEl.appendChild(botTr);
    }
  }

  function renderSuiteTable(bundle) {
    var scrollEl = document.getElementById("suite-scroll");
    var tbody = document.getElementById("suite-tbody");
    if (!bundle) { clearEl(tbody); return; }
    var ids = filterMetricIds(bundle.descs);
    if (!ids.length) {
      state.metric = "";
    } else if (ids.indexOf(state.metric) === -1) {
      state.metric = ids[0];
    }
    var pc = profCache(state.profile);
    var hvb = (pc.cmpBase && pc.cmpBase.rows) || {};
    var byGrp = {};
    ids.forEach(function (id) {
      var grp = bundle.descs[id].group || state.suite;
      if (!byGrp[grp]) byGrp[grp] = [];
      byGrp[grp].push(id);
    });
    var flatRows = [];
    Object.keys(byGrp).sort().forEach(function (grp) {
      var collapsed = !!state.collapsedGroups["suite:" + grp];
      flatRows.push({ type: "hdr", group: grp, n: byGrp[grp].length, collapsed: collapsed });
      if (!collapsed) {
        byGrp[grp].forEach(function (id) { flatRows.push({ type: "metric", id: id }); });
      }
    });
    var activeSuitesTbl = activeSuitesMap();
    document.getElementById("suite-table-title").textContent =
      (activeSuitesTbl[state.suite] ? activeSuitesTbl[state.suite].title : state.suite) +
      " [" + state.group + "]";
    document.getElementById("suite-table-count").textContent = ids.length + " metrics";

    function paint() {
      renderVirtualTable(scrollEl, tbody, flatRows, 8, function (item) {
        if (item.type === "hdr") {
          var gtr = mk("tr", "grp-row");
          var gtd = mk("td", "", (item.collapsed ? "[+] " : "[-] ") + item.group + " (" + item.n + ")");
          gtd.colSpan = 8;
          gtr.appendChild(gtd);
          gtr.addEventListener("click", function () {
            state.collapsedGroups["suite:" + item.group] = !item.collapsed;
            renderSuiteTable(bundle);
          });
          return gtr;
        }
        var id = item.id;
        var d = bundle.descs[id];
        var s = bundle.alignedSeries(id);
        var cur = null;
        for (var si = s.length - 1; si >= 0; si--) {
          if (s[si] !== null && s[si] !== undefined) {
            cur = s[si];
            break;
          }
        }
        var rowStats = hvb[id] || {};
        if (cur === null && rowStats.head !== undefined) {
          cur = rowStats.head;
        }
        var base = rowStats.base !== undefined ? rowStats.base : null;
        var deltaPct = rowStats.delta_pct;
        var bm = bundle.budgets[id] || {};
        var cap = bm.ratchet !== undefined ? bm.ratchet : bm.max;
        var minHit = bm.min !== undefined && typeof cur === "number" && cur < bm.min;
        var hasFinalizedCp = (bundle.cps[id] || []).some(function (c) {
          return c.status === "finalized";
        });
        var status = (bm.max !== undefined && typeof cur === "number" && cur > bm.max) ||
          (bm.ratchet !== undefined && typeof cur === "number" && cur > bm.ratchet + 1e-12) ||
          minHit
          ? "budget_breach" : (hasFinalizedCp ? "changepoint" : "ok");

        var tr = mk("tr", id === state.metric ? "selected" : "");
        var tdM = mk("td", "");
        var mBtn = mk("button", "link-btn", id);
        mBtn.type = "button";
        mBtn.addEventListener("click", function () {
          state.metric = id;
          writeHash();
          renderDetailChart(bundle);
          paint();
        });
        tdM.appendChild(mBtn);
        tr.appendChild(tdM);
        tr.appendChild(mk("td", "small muted", d.group || "-"));
        tr.appendChild(mk("td", "small", d.signal_class || "-"));
        var curTd = mk("td", "num", formatValue(cur, d.unit));
        if (rowStats.observed_short) {
          curTd.title = "Last observed at " + rowStats.observed_short;
        }
        tr.appendChild(curTd);
        tr.appendChild(mk("td", "num", formatValue(base, d.unit)));
        tr.appendChild(mk("td", "num",
          deltaPct !== null && deltaPct !== undefined
            ? (deltaPct >= 0 ? "+" : "") + deltaPct.toFixed(2) + "%" : "-"));
        var capParts = [];
        if (cap !== undefined) capParts.push(formatValue(cap, d.unit));
        if (bm.min !== undefined) capParts.push(">= " + formatValue(bm.min, d.unit));
        tr.appendChild(mk("td", "num", capParts.length ? capParts.join(" / ") : "-"));
        tr.appendChild(mk("td", "", status));
        return tr;
      });
    }
    paint();
    scrollEl.onscroll = function () { window.requestAnimationFrame(paint); };
  }

  function renderCompareView() {
    var pc = profCache(state.profile);
    var commits = pc.commits;
    var hvb = pc.cmpBase;
    var recent = pc.cmpRecent;
    if (!commits || !hvb || !recent) return;

    var baseSel = document.getElementById("cmp-base-select");
    var headSel = document.getElementById("cmp-head-select");
    clearEl(baseSel);
    clearEl(headSel);
    baseSel.appendChild(mk("option", "", "Rolling Same-SKU Baseline")).value = "rolling";
    baseSel.appendChild(mk("option", "", "Previous Commit")).value = "prev";
    var optH = mk("option", "", "HEAD (" + (hvb.head_short || "") + ")");
    optH.value = "head";
    headSel.appendChild(optH);
    var nC = commits.sha.length;
    for (var i = nC - 1; i >= Math.max(0, nC - 200); i--) {
      var lbl = commits.short_sha[i] + " (" + (commits.subject[i] || "").slice(0, 26) + ")";
      var o1 = mk("option", "", lbl); o1.value = commits.sha[i]; baseSel.appendChild(o1);
      var o2 = mk("option", "", lbl); o2.value = commits.sha[i]; headSel.appendChild(o2);
    }
    baseSel.value = state.base;
    headSel.value = state.head;

    // Populate secondary group loader across suites.
    var grpSel = document.getElementById("cmp-group-select");
    clearEl(grpSel);
    var loadedKeys = [];
    var suites = activeSuitesMap();
    Object.keys(suites).sort().forEach(function (sid) {
      var nGrp = suites[sid].n_groups || 0;
      for (var gi = 0; gi < nGrp; gi++) {
        var gid = "g" + String(gi).padStart(3, "0");
        var val = sid + "|" + gid;
        var opt = mk("option", "", sid + " / " + gid);
        opt.value = val;
        grpSel.appendChild(opt);
        if (pc.shards[val + "|recent200"]) loadedKeys.push(val);
      }
    });
    document.getElementById("cmp-loaded-groups").textContent =
      loadedKeys.length ? "Loaded: " + loadedKeys.join(", ") : "Primary + inline metrics loaded (<= 250 KB)";

    var chips = document.querySelectorAll("#cmp-chips button");
    for (var c = 0; c < chips.length; c++) {
      chips[c].classList.toggle("active", chips[c].getAttribute("data-chip") === state.cmpChip);
    }
    document.getElementById("cmp-sort-select").value = state.cmpSort;
    document.getElementById("cmp-filter-input").value = state.cmpQuery;

    var q = (state.cmpQuery || state.q || "").toLowerCase();
    var shaToIdx = {};
    commits.sha.forEach(function (s, idx) { shaToIdx[s] = idx; });
    var headIdx = state.head === "head" ? nC - 1 : (shaToIdx[state.head] !== undefined ? shaToIdx[state.head] : nC - 1);
    var baseIdx = state.base === "prev" ? Math.max(0, headIdx - 1) : (shaToIdx[state.base] !== undefined ? shaToIdx[state.base] : -1);

    var combinedDescs = Object.assign({}, recent.descriptors || {});
    var seriesLookup = {};
    var offsetLookup = {};
    Object.keys(recent.series || {}).forEach(function (m) {
      seriesLookup[m] = recent.series[m];
      offsetLookup[m] = recent.offset || 0;
    });
    // Merge any already-loaded suite indexes so small-suite inline secondary
    // series (`inline_recent200`) remain comparable at arbitrary Base/Head.
    Object.keys(pc.suites || {}).forEach(function (sid) {
      var sIdxC = pc.suites[sid];
      if (!sIdxC) return;
      Object.assign(combinedDescs, sIdxC.primary_descriptors || {}, sIdxC.inline_descriptors || {});
      var inl = Object.assign({}, sIdxC.primary_recent200 || {}, sIdxC.inline_recent200 || {});
      Object.keys(inl).forEach(function (m) {
        if (seriesLookup[m]) return;
        seriesLookup[m] = inl[m];
        offsetLookup[m] = sIdxC.recent_offset || 0;
      });
    });
    Object.keys(pc.shards).forEach(function (k) {
      if (k.slice(-10) !== "|recent200") return;
      var sh = pc.shards[k];
      Object.assign(combinedDescs, sh.descriptors || {});
      Object.keys(sh.series || {}).forEach(function (m) {
        seriesLookup[m] = sh.series[m];
        offsetLookup[m] = sh.offset || 0;
      });
    });

    function valAt(m, gi) {
      var arr = seriesLookup[m];
      if (!arr) return null;
      var off = offsetLookup[m] || 0;
      var pos = gi - off;
      return pos >= 0 && pos < arr.length ? arr[pos] : null;
    }

    function lastObsAtOrBefore(m, maxGi) {
      var arr = seriesLookup[m];
      if (!arr) return null;
      var off = offsetLookup[m] || 0;
      var hi = Math.min(arr.length - 1, maxGi - off);
      for (var p = hi; p >= 0; p--) {
        var v = arr[p];
        if (v !== null && v !== undefined && typeof v !== "string") {
          return { val: v, idx: p + off };
        }
      }
      return null;
    }

    var isHeadSel = state.head === "head" ||
      (nC > 0 && state.head === commits.sha[nC - 1]);
    var built = [];
    var allIds = Array.from(new Set(
      Object.keys(hvb.rows || {}).concat(Object.keys(combinedDescs))
    ));
    allIds.forEach(function (id) {
      var hvRow = hvb.rows[id];
      var d = combinedDescs[id] || {
        unit: (hvRow && hvRow.unit) || "",
        suite: (hvRow && hvRow.suite) || id.split(".")[0],
        signal_class: (hvRow && hvRow.signal_class) || "",
        deterministic: Boolean(hvRow && hvRow.deterministic),
        direction: (hvRow && hvRow.direction) || "lower_is_better",
        display_tier: "secondary",
        retired: Boolean(hvRow && hvRow.retired)
      };
      if (!state.retired && d.retired) return;
      if (state.det === "det" && !d.deterministic) return;
      if (state.det === "primary" && d.display_tier !== "primary") return;
      if (q && id.toLowerCase().indexOf(q) === -1) return;
      var hVal = null;
      var bVal = null;
      if (state.base === "rolling") {
        // The rolling baseline in `head-vs-baseline.json` is anchored at HEAD
        // (including selecting HEAD's explicit SHA).
        hVal = (isHeadSel && hvRow) ? hvRow.head : valAt(id, headIdx);
        bVal = (isHeadSel && hvRow) ? hvRow.base : null;
      } else if (state.base === "prev") {
        var hObs = isHeadSel ? lastObsAtOrBefore(id, headIdx) : null;
        if (!isHeadSel) {
          var directH = valAt(id, headIdx);
          hObs = (directH !== null && directH !== undefined && typeof directH !== "string")
            ? { val: directH, idx: headIdx } : null;
        }
        hVal = hObs ? hObs.val : ((isHeadSel && hvRow) ? hvRow.head : null);
        var prevLim = hObs ? (hObs.idx - 1) : (headIdx - 1);
        var prevObs = prevLim >= 0 ? lastObsAtOrBefore(id, prevLim) : null;
        bVal = prevObs ? prevObs.val : null;
      } else {
        hVal = valAt(id, headIdx);
        bVal = baseIdx >= 0 ? valAt(id, baseIdx) : null;
      }
      if (hVal === null || hVal === undefined || typeof hVal === "string") return;
      var isDefaultCompare = state.base === "rolling" && isHeadSel;
      var dp = (bVal !== null && bVal !== undefined && bVal > 0)
        ? ((hVal - bVal) / bVal) * 100
        : (isDefaultCompare && hvRow && hvRow.delta_pct !== undefined ? hvRow.delta_pct : null);

      var sig = "ok";
      var score = 0;
      if (hvRow && ((hvRow.budget_max !== undefined && hVal > hvRow.budget_max) ||
          (hvRow.budget_min !== undefined && hVal < hvRow.budget_min) ||
          (hvRow.ratchet_cap !== undefined && hVal > hvRow.ratchet_cap + 1e-12))) {
        sig = "budget_breach"; score = 5;
      } else if (d.signal_class === "deterministic_counter" && dp !== null && Math.abs(dp) >= 2) {
        sig = "deterministic_step"; score = 4;
      } else if (dp !== null && Math.abs(dp) >= 8) {
        sig = "shift"; score = 2;
      } else if (d.deterministic) {
        score = 1;
      }

      var isHigherBetter = d.direction === "higher_is_better";
      var isInfo = d.direction === "informational" || d.signal_class === "informational";
      var isReg = !isInfo && dp !== null && (isHigherBetter ? dp < 0 : dp > 0);
      var isImp = !isInfo && dp !== null && (isHigherBetter ? dp > 0 : dp < 0);
      if (state.cmpChip === "reg" && !isReg) return;
      if (state.cmpChip === "imp" && !isImp) return;
      if (state.cmpChip === "gt2" && !(dp !== null && Math.abs(dp) > 2)) return;

      built.push({
        id: id,
        suite: d.suite || id.split(".")[0],
        unit: d.unit || "",
        signal: d.signal_class || "",
        base: bVal,
        head: hVal,
        delta: dp,
        sig: sig,
        score: score
      });
    });

    built.sort(function (a, b) {
      if (state.cmpSort === "id") return a.id < b.id ? -1 : (a.id > b.id ? 1 : 0);
      if (state.cmpSort === "sig" && b.score !== a.score) return b.score - a.score;
      return Math.abs(b.delta || 0) - Math.abs(a.delta || 0);
    });

    document.getElementById("cmp-count").textContent = built.length + " metrics matched (rendering <= " + VISIBLE_ROWS + " visible DOM rows)";
    var scrollEl = document.getElementById("cmp-scroll");
    var tbody = document.getElementById("cmp-tbody");
    function paintCmp() {
      renderVirtualTable(scrollEl, tbody, built, 7, function (r) {
        var tr = mk("tr", "");
        var tdM = mk("td", "");
        var btn = mk("button", "link-btn", r.id);
        btn.type = "button";
        btn.addEventListener("click", function () { jumpToMetric(r.id, r.suite); });
        tdM.appendChild(btn);
        tr.appendChild(tdM);
        tr.appendChild(mk("td", "small", r.suite));
        tr.appendChild(mk("td", "small", r.signal));
        tr.appendChild(mk("td", "num", formatValue(r.base, r.unit)));
        tr.appendChild(mk("td", "num", formatValue(r.head, r.unit)));
        tr.appendChild(mk("td", "num",
          r.delta !== null && r.delta !== undefined
            ? (r.delta >= 0 ? "+" : "") + r.delta.toFixed(2) + "%" : "-"));
        tr.appendChild(mk("td", "", r.sig));
        return tr;
      });
    }
    paintCmp();
    scrollEl.onscroll = function () { window.requestAnimationFrame(paintCmp); };
  }

  var _refreshGen = 0;

  function refreshActiveView() {
    var gen = ++_refreshGen;
    hideError();
    ensureSelectionDefaults();
    writeHash();
    renderHeader();

    var prof = state.profile;
    loadProfileBase(prof).then(function () {
      if (gen !== _refreshGen) return;
      renderHeader();
      renderKpis();
      renderSpotlight();
      if (state.view === "compare") {
        return loadCompareData(prof).then(function () {
          if (gen !== _refreshGen) return;
          renderCompareView();
        });
      }
      return Promise.all([
        loadHeadVsBaseline(prof).catch(function () { return null; }),
        ensureActiveSeriesLoaded()
      ]).then(function () {
        if (gen !== _refreshGen) return;
        var bundle = activeSuiteBundle();
        renderExplorerNav(bundle);
        renderAnnToggles(bundle);
        renderSuiteTable(bundle);
        renderDetailChart(bundle);
      });
    }).catch(function (err) {
      if (gen !== _refreshGen) return;
      showError(String(err), refreshActiveView);
    });
  }

  function renderSearchDropdown(query) {
    var box = document.getElementById("search-results");
    var q = (query || "").trim().toLowerCase();
    var mIdx = profCache(state.profile).metricIndex;
    clearEl(box);
    if (!q || !mIdx) {
      box.classList.add("hidden");
      return;
    }
    var hits = [];
    for (var i = 0; i < mIdx.length && hits.length < 30; i++) {
      var row = mIdx[i];
      if (!state.retired && row[6]) continue;
      if (row[0].toLowerCase().indexOf(q) !== -1 || row[2].toLowerCase().indexOf(q) !== -1) {
        hits.push(row);
      }
    }
    if (!hits.length) {
      box.classList.add("hidden");
      return;
    }
    hits.forEach(function (h) {
      var btn = mk("button", "search-item");
      btn.type = "button";
      btn.appendChild(mk("span", "mono", h[0]));
      btn.appendChild(mk("span", "muted small", h[1] + " [" + h[5] + "]"));
      btn.addEventListener("click", function () {
        box.classList.add("hidden");
        var inp = document.getElementById("global-search");
        if (inp) inp.value = "";
        state.q = "";
        jumpToMetric(h[0], h[1]);
      });
      box.appendChild(btn);
    });
    box.classList.remove("hidden");
  }

  function bindEvents() {
    document.getElementById("error-retry-btn").addEventListener("click", function () {
      if (state.lastRetry) state.lastRetry(); else refreshActiveView();
    });
    document.getElementById("nav-overview").addEventListener("click", function () {
      state.view = "overview"; refreshActiveView();
    });
    document.getElementById("nav-compare").addEventListener("click", function () {
      state.view = "compare"; refreshActiveView();
    });
    document.getElementById("profile-select").addEventListener("change", function (ev) {
      state.profile = ev.target.value;
      state.group = "primary";
      state.metric = "";
      state.stack = "";
      state.base = "rolling";
      state.head = "head";
      var sr = document.getElementById("search-results");
      if (sr) sr.classList.add("hidden");
      refreshActiveView();
    });
    document.getElementById("theme-toggle").addEventListener("click", function () {
      var cur = document.documentElement.getAttribute("data-theme");
      applyTheme(cur === "dark" ? "light" : "dark");
      renderDetailChart(activeSuiteBundle());
    });
    var wBtns = document.querySelectorAll("#window-bar button");
    for (var i = 0; i < wBtns.length; i++) {
      wBtns[i].addEventListener("click", function (ev) {
        state.window = ev.currentTarget.getAttribute("data-win");
        refreshActiveView();
      });
    }
    document.getElementById("det-select").addEventListener("change", function (ev) {
      state.det = ev.target.value; refreshActiveView();
    });
    document.getElementById("retired-chk").addEventListener("change", function (ev) {
      state.retired = ev.target.checked; refreshActiveView();
    });
    document.getElementById("spot-tab-reg").addEventListener("click", function () {
      state.spotTab = "reg"; renderSpotlight();
    });
    document.getElementById("spot-tab-imp").addEventListener("click", function () {
      state.spotTab = "imp"; renderSpotlight();
    });
    var spotMoreBtn = document.getElementById("spot-load-more");
    spotMoreBtn.addEventListener("click", function () {
      var reqProf = state.profile;
      var pc = profCache(reqProf);
      var sum = pc.summary;
      if (!sum || pc.feedLoading || spotMoreBtn.disabled) return;
      var page = pc.loadedFeedNextPage || state.loadedFeedNextPage || 1;
      var path = "profiles/" + encodeURIComponent(reqProf) + "/feed/page-" +
        String(page).padStart(4, "0") + ".json";
      pc.feedLoading = true;
      spotMoreBtn.disabled = true;
      fetchJson(path).then(function (d) {
        pc.feedLoading = false;
        if ((pc.loadedFeedNextPage || 1) === page) {
          var nextItems = (pc.loadedFeedItems || []).concat(d.items || []);
          pc.loadedFeedItems = nextItems;
          pc.loadedFeedNextPage = page + 1;
        }
        if (state.profile !== reqProf) return;
        spotMoreBtn.disabled = false;
        state.loadedFeedItems = (pc.loadedFeedItems || []).slice();
        state.loadedFeedNextPage = pc.loadedFeedNextPage;
        renderSpotlight();
      }).catch(function (err) {
        pc.feedLoading = false;
        if (state.profile !== reqProf) return;
        spotMoreBtn.disabled = false;
        showError(String(err), refreshActiveView);
      });
    });
    document.getElementById("overlay-btn").addEventListener("click", function () {
      state.overlaySiblings = !state.overlaySiblings;
      renderDetailChart(activeSuiteBundle());
    });
    document.getElementById("stack-btn").addEventListener("click", function () {
      if (state.stack) {
        state.stack = "";
      } else {
        state.stack = document.getElementById("stack-select").value || "default";
      }
      writeHash();
      renderDetailChart(activeSuiteBundle());
    });
    document.getElementById("stack-select").addEventListener("change", function (ev) {
      if (state.stack) {
        state.stack = ev.target.value;
        writeHash();
        renderDetailChart(activeSuiteBundle());
      }
    });

    var searchInput = document.getElementById("global-search");
    searchInput.addEventListener("focus", function () {
      loadMetricIndex(state.profile).then(function () {
        renderSearchDropdown(searchInput.value);
      }).catch(function (err) { showError(String(err), null); });
    });
    searchInput.addEventListener("input", function () {
      loadMetricIndex(state.profile).then(function () {
        renderSearchDropdown(searchInput.value);
      }).catch(function () {});
    });
    document.addEventListener("keydown", function (ev) {
      if (ev.key === "/" && document.activeElement !== searchInput &&
          document.activeElement.tagName !== "INPUT") {
        ev.preventDefault();
        searchInput.focus();
      } else if (ev.key === "Escape") {
        document.getElementById("search-results").classList.add("hidden");
      }
    });

    document.getElementById("cmp-base-select").addEventListener("change", function (ev) {
      state.base = ev.target.value; writeHash(); renderCompareView();
    });
    document.getElementById("cmp-head-select").addEventListener("change", function (ev) {
      state.head = ev.target.value; writeHash(); renderCompareView();
    });
    document.getElementById("cmp-sort-select").addEventListener("change", function (ev) {
      state.cmpSort = ev.target.value; renderCompareView();
    });
    document.getElementById("cmp-filter-input").addEventListener("input", function (ev) {
      state.cmpQuery = ev.target.value; renderCompareView();
    });
    var chipBtns = document.querySelectorAll("#cmp-chips button");
    for (var ci = 0; ci < chipBtns.length; ci++) {
      chipBtns[ci].addEventListener("click", function (ev) {
        state.cmpChip = ev.currentTarget.getAttribute("data-chip");
        renderCompareView();
      });
    }
    document.getElementById("cmp-load-group-btn").addEventListener("click", function () {
      var val = document.getElementById("cmp-group-select").value;
      if (!val || val.indexOf("|") < 0) return;
      var parts = val.split("|");
      var reqProf = state.profile;
      loadGroupShard(reqProf, parts[0], parts[1], "recent200")
        .then(function () {
          if (state.profile === reqProf && state.view === "compare") {
            renderCompareView();
          }
        })
        .catch(function (err) {
          if (state.profile !== reqProf) return;
          showError(String(err), refreshActiveView);
        });
    });

    document.getElementById("download-json-btn").addEventListener("click", function () {
      var pc = profCache(state.profile);
      var payload = pc.summary || state.manifest || {};
      var blob = new Blob([JSON.stringify(payload, null, 2)], { type: "application/json" });
      var url = URL.createObjectURL(blob);
      var a = document.createElement("a");
      a.href = url;
      a.download = "anneal-perf-summary.json";
      document.body.appendChild(a);
      a.click();
      document.body.removeChild(a);
      URL.revokeObjectURL(url);
    });

    window.addEventListener("resize", function () {
      if (state.view === "overview") renderDetailChart(activeSuiteBundle());
    });
    window.addEventListener("hashchange", function () {
      parseHash();
      refreshActiveView();
    });
  }

  function loadManifest() {
    hideError();
    fetchJson("manifest.json").then(function (manifest) {
      state.manifest = manifest;
      var profs = manifest.profiles || [];
      if (!profs.length) {
        showError("No benchmark records published yet.", loadManifest);
        return;
      }
      if (!state.profile || profs.indexOf(state.profile) === -1) {
        state.profile = manifest.default_profile || profs[0];
      }
      refreshActiveView();
    }).catch(function (err) {
      // Retry re-fetches the manifest only; listeners stay bound once.
      showError(String(err), loadManifest);
    });
  }

  function boot() {
    initTheme();
    parseHash();
    bindEvents();
    loadManifest();
  }

  boot();
})();
"""


def render_spa_html() -> str:
    """Return zero-CDN static HTML shell referencing `./style.css` and `./app.js`."""
    return _SPA_HTML


def render_spa_style_css() -> str:
    """Return static CSS theme and layout stylesheet."""
    return _SPA_CSS


def render_spa_app_js() -> str:
    """Return static client-side SPA script for `/bench`."""
    return (
        "\n".join(
            line
            for line in _SPA_JS.splitlines()
            if not line.lstrip().startswith("//")
        )
        + "\n"
    )


def render_html(bundle: dict[str, Any] | None = None) -> str:
    """Return static SPA HTML shell (legacy bundle arg accepted as no-op)."""
    _ = bundle
    return render_spa_html()


def _write_public_text(path: Path, text: str) -> None:
    anneal_ci_lib.atomic_write_text(
        path, text, mode=0o644, exc_type=perf_tracking.ValidationError
    )


def write_spa_assets(output_dir: Path) -> None:
    """Atomically write zero-CDN `index.html`, `style.css`, and `app.js`."""
    anneal_ci_lib.ensure_not_symlink(
        output_dir, "output directory", exc_type=perf_tracking.ValidationError
    )
    output_dir.mkdir(parents=True, exist_ok=True)
    _write_public_text(output_dir / "index.html", render_spa_html())
    _write_public_text(output_dir / "style.css", render_spa_style_css())
    _write_public_text(output_dir / "app.js", render_spa_app_js())


def write_dashboard(
    *,
    records_jsonl: Path,
    output_dir: Path,
    budgets_path: Path | None,
    profile: str | None = None,
    repo_url: str = DEFAULT_REPO_URL,
    max_commits: int = 1000,
    generated_at: str | None = None,
) -> dict[str, Any]:
    """Compile sharded dashboard and zero-CDN SPA shell into `output_dir`."""
    import bench_compile  # noqa: E402

    _ = generated_at
    safe_repo_url = validate_repo_url(repo_url)
    anneal_ci_lib.ensure_not_symlink(
        output_dir, "output directory", exc_type=perf_tracking.ValidationError
    )
    records = perf_tracking.load_records_jsonl(records_jsonl)
    if max_commits < 1:
        raise perf_tracking.ValidationError("max_commits must be >= 1")
    budgets_cfg = (
        perf_tracking.load_budgets(budgets_path)
        if budgets_path is not None
        else None
    )
    if not records:
        write_spa_assets(output_dir)
        # Empty-state manifest so the SPA boots to a "no data" view instead
        # of failing on a missing `manifest.json`.
        empty_manifest = {
            "schema": bench_compile.MANIFEST_SCHEMA,
            "zone": "z2-public",
            "repo_url": safe_repo_url.rstrip("/"),
            "default_profile": "",
            "profiles": [],
            "latest_commit": None,
            "subsystems": [],
            "suites": {},
            "profile_suites": {},
        }
        output_dir.mkdir(parents=True, exist_ok=True)
        _write_public_text(
            output_dir / "manifest.json",
            json.dumps(empty_manifest, sort_keys=True, separators=(",", ":")) + "\n",
        )
        return build_dashboard_bundle(
            [],
            budgets_cfg,
            profile=profile,
            repo_url=safe_repo_url,
            max_commits=max_commits,
        )
    by_prof_idxs: dict[str, list[int]] = {}
    for idx, rec in enumerate(records):
        prof_key = str(rec["environment"]["profile"])
        by_prof_idxs.setdefault(prof_key, []).append(idx)
    keep_idxs: set[int] = set()
    for idxs in by_prof_idxs.values():
        keep_idxs.update(idxs[-max_commits:])
    bounded_records = [rec for idx, rec in enumerate(records) if idx in keep_idxs]
    return bench_compile.compile_dashboard(
        bounded_records,
        output_dir,
        budgets_cfg=budgets_cfg,
        profile=profile,
        repo_url=safe_repo_url,
        write_legacy_bundle=False,
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "records_pos",
        nargs="?",
        type=Path,
        help="Path to anneal/records.jsonl",
    )
    parser.add_argument(
        "--records",
        type=Path,
        help="Path to anneal/records.jsonl (overrides positional)",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=Path("dashboard"),
    )
    parser.add_argument(
        "--budgets",
        type=Path,
        default=None,
    )
    parser.add_argument("--profile")
    parser.add_argument("--repo-url", default=DEFAULT_REPO_URL)
    parser.add_argument("--max-commits", type=int, default=1000)
    parser.add_argument("--generated-at")

    args = parser.parse_args(argv)
    records_path = args.records or args.records_pos or Path("anneal/records.jsonl")
    budgets_path = args.budgets
    if budgets_path is None and (
        perf_tracking.DEFAULT_BUDGETS_PATH.exists()
        or perf_tracking.DEFAULT_BUDGETS_PATH.is_symlink()
    ):
        budgets_path = perf_tracking.DEFAULT_BUDGETS_PATH
    manifest = write_dashboard(
        records_jsonl=records_path,
        output_dir=args.output_dir,
        budgets_path=budgets_path,
        profile=args.profile,
        repo_url=args.repo_url,
        max_commits=args.max_commits,
        generated_at=args.generated_at,
    )
    print(
        f"Rendered sharded SPA ({manifest.get('schema', DASHBOARD_SCHEMA)}) "
        f"into {args.output_dir}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
