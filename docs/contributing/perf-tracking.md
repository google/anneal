<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal Performance Tracking and Dashboard Architecture

Anneal's continuous performance-tracking pipeline collects deterministic
signals and wall-clock telemetry, evaluates hard Tier A budgets and downward
debt ratchets, detects sustained regressions via non-parametric changepoint
analysis, and publishes an unlinked developer dashboard at
`https://anneal.rs/bench`.

---

## 1. Design Principles & Non-Goals

### 1.1 Core Principles

1. **Zero Ambient Repo Inference & Strict Trust Isolation:** Collection uses
   explicit `--anneal-root`, `--git-repo`, and `--target-crate` flags with
   zero silent fallback to ambient `../zerocopy` or host directories. PR
   workflows stay `contents: read`; only the isolated `collect-and-publish` job
   (no repository checkout) holds `contents: write` on `benchmark-data`.
2. **Zero-TCB Isolation:** All benchmark suites, collection scripts, E-Divisive
   analysis, dashboard compilation, and sanitization live outside `trusted/`
   under `ci/` (`ci/bench/`), adding zero production Cargo dependencies.
3. **Dual Deterministic Counters and Noise-Calibrated Wall-Clock:** Every
   workload pairs zero-variance structural counters (Callgrind `Ir`, 3-part
   `.olean` / `.olean.server` / `.olean.private` byte sizes, binary bytes) and
   `>= 32 MiB` child `ru_maxrss` with per-SKU re-baselined noisy wall-clock
   metrics.
4. **Uncontaminated Memory Accounting:** Per-child peak RSS (`ru_maxrss` in
   `KiB`) is captured via a fresh-`exec` `/usr/bin/time` wrapper rather than
   direct `posix_spawn` parent `wait4` calls, preventing parent high-water RSS
   from polluting small child measurements.
5. **Zero-SaaS, Zero-CDN Static Sharded Dashboard:** Raw records reside on
   `benchmark-data` under ISO-weekly compressed archives
   (`anneal/records/YYYY-Www.jsonl.zst`, with a 3-day dual-write transition for
   `anneal/records.jsonl`) alongside sub-sharded SPA files under `dashboard/`,
   copied by `.github/workflows/docs.yml` to `target/pages/bench/` at
   `https://anneal.rs/bench`. By design, `/bench` is an unlinked developer-only
   tool with zero navigation links from `anneal.rs`.

### 1.2 Explicit Non-Goals

- **No Merge-Blocking PR Gates on Noisy Wall-Clock Micro-Shifts:** Shared cloud
  CI VMs exhibit `3%–12%` run-to-run wall-clock variance across CPU SKUs. PR
  gates enforce deterministic byte/instruction budgets and generous catastrophic
  timeout/OOM ceilings; statistical step detection runs over continuous `main`
  history.
- **No External SaaS Telemetry or Third-Party CDNs:** Storage and browser
  rendering require zero external SaaS APIs, databases, or CDN scripts/fonts.
- **No In-Process Rust Microbenchmark Replacement:** Sub-microsecond micro-
  benchmarks remain in `Criterion`; Anneal's tracker measures multi-process
  verification, Lean elaboration, memory, and artifact footprints.

---

## 2. Schema v2, Suites Registry & Weekly Archives

- **Declarative Registry (`ci/bench/suites.toml`):** Defines the `7` dashboard
  subsystems and every `zone = "z2-public"` suite (`verify_scalar`,
  `zerocopy_proofs`, `theory_elab`, `artifact_footprints`,
  `differential_oracle`, `mir_eval_probes`, `anneal_lsp_warm`,
  `verify_memory_cgroup`, `theory_preflight`), metric ownership prefixes,
  signal classes (`deterministic_exact`, `low_variance_artifact_bytes`,
  `deterministic_counter`, `low_variance_memory`, `noisy_wall_clock`), and
  `phase_stacks[]`.
- **Metric Units & Differential Oracle:** Core descriptor `unit` values:
  One of `"ms"`, `"ms/fn"`, `"KiB"`, `"B"`, `"count"`, `"%"`, `"x"`. Schema v2
  extends this with `"instructions"`, `"heartbeats"`, `"depth"`, `"ratio"`, and
  `"enum"`. The `differential_oracle` suite records semantic and fuzz metrics
  (`differential_oracle.fuzz.*`) generated from `anneal-diff fuzz --json`.
- **Record Schema (`anneal-perf-record/v2`):** Records `environment.target_pins`
  and suite provenance alongside `metrics`. `perf_tracking.py` losslessly
  upcasts legacy v1 rows at read/compile time.
- **ISO-Weekly Archives (`ci/bench_compile.py`):** Stores history in
  `anneal/records/YYYY-Www.jsonl.zst` keyed by `commit.unix_ts` plus
  `anneal/records/index.json`. Only touched week archives are rewritten on
  `benchmark-data`. During the 3-day dual-write transition window,
  `anneal/records.jsonl` mirrors sorted records before permanent retirement
  (retaining compact `dashboard/latest.json`).

---

## 3. Two-Detector Regression Analysis & Debt Ratchets

`ci/perf_changepoints.py` and `ci/perf_tracking.py` split detection by signal
class while grouping observations non-contiguously by `(profile, cpu_model)`:

1. **Immediate Deterministic Steps:** On `lower_is_better` metrics,
   `deterministic_exact` alerts on positive regressions `> 5%` (`>= 4,096 B`
   floor for byte metrics); `low_variance_artifact_bytes` checks pure
   `> 1,024 B` deltas; and `deterministic_counter` alerts on positive
   regressions `>= 2%` (`>= 1,000,000 Ir` or `>= 10,000` heartbeat floors).
2. **Downward Debt Ratchets (`ci/perf_budgets.json:ratchets[]`):** Every ratchet
   must declare numeric `tolerance_pct`. Zero-tolerance (`0.0%`) ratchets
   require `debt_metric: true`, `signal_class == "deterministic_exact"`, and
   membership in the auto-tightened debt-ratchet allowlist
   (`auto_tighten = true`).
3. **E-Divisive With Tail-Margin Guard (`confirmed_z = 3.75`):** Per-SKU
   non-parametric E-Divisive detects sustained noisy shifts, finalizes split
   indices when `tau <= n - min_seg - 2` (at least `7` post-change runs) **or**
   across `2` consecutive series-appending runs, slices subsequent searches to
   `[last_finalized_cp_idx .. n)`, re-baselines MAD windows cleanly after each
   finalized split, applies BH-FDR (`q = 0.05`) on primary noisy metrics,
   coalesces tail alerts, and renders widened approximate suspect ranges.

---

## 4. Two-Lane Zone-2 Sanitizer

Before staging artifacts onto `benchmark-data` (and inside `--render-preview`),
`ci/check_perf_zone2_clean.py` enforces public Zone-2 hygiene (explicit CLI
policy flags `--hashed-denylist`, `--extra-denylist-file`, and
`--extra-subject-exemptions-file` always take precedence over ambient
`ANNEAL_ZONE2_*` environment variables):

- **Lane 1 (Structural Telemetry & Dashboard Assets — Fail-Closed `rc = 3`):**
  Rejects any `zone != "z2-public"` suite, `USD` cost figures, internal
  shortlinks/URIs (underscore-safe, scheme/protocol-relative anchored), generic
  internal/private domains, duplicate JSON keys, extra denylist patterns, and
  salted SHA-256-hashed internal tokens in `ci/zone2_hashed_tokens.toml`,
  deleting the stage directory without echoing raw JSON keys, duplicate keys,
  raw `zone` values, or matches to stderr.
- **Lane 2 (Public `commit.subject` Text — Precision Redaction):** Redacts only
  a triggering `commit.subject` to `"[redacted-by-zone2-sanitizer]"` and logs a
  step warning without wedging dashboard publication.

---

## 5. Sub-Sharded Zero-CDN SPA (`https://anneal.rs/bench`)

`ci/render_perf_dashboard.py` emits zero-CDN static `index.html`, `style.css`,
and `app.js` paired with `ci/bench_compile.py` shards:

- Initial boot fetches only `manifest.json`, `commits.json`, and capped
  `summary.json` (`<= 100` Spotlight items, paging overflow via
  `feed/page-NNNN.json`) plus the active `suites/<suite>.json` (`Window = 200`
  default, lazy `primary-full.json` / `groups/*-full.json` for `Window = All`).
- `/` triggers lazy `metric-index.json` autocomplete search across all suites.
- `#view=compare` loads compact `compare/head-vs-baseline.json` and
  `compare/primary-recent200.json` with virtualized tables (`<= 60` visible DOM
  rows) and lazy per-group shard expansion.

---

## 6. Coverage Enforcement (`ci/bench/coverage_map.toml`) & Scaffolding

1. **`bench-coverage` (`ci/check_pr_hygiene.py`, 3-day advisory burn-in):**
   Uses zero-brace POSIX/PathSpec rules in `ci/bench/coverage_map.toml` across
   pure Git objects: Rule A (new crates, new `theory/`/`correspondence/`
   families or `>= 300`-LOC modules, graduated `experimental/` prototypes, new
   Clap `Subcommand` variants or `tools/**/src/main.rs` modes, new `anneal-lsp`
   handlers), Rule B (`>= 450`-LOC new `.rs` source modules in mapped
   subsystems), and Rule C (unmapped non-exempt `.rs`/`.lean` files outside
   `experimental/**`). Satisfy via `ci/bench/` updates or a single-line
   tip-commit `Bench-Exempt: <reason>` trailer (`>= 12` non-whitespace chars).
2. **`bench-manifest-integrity` (`ci/fast_checks.toml`, `budget_sec = 5`):**
   Validates `ci/bench/suites.toml`, `ci/bench/coverage_map.toml` (zero
   `{...}` braces, zero dead globs, 100% live non-test `[package]` crate
   mapping), Z2 zone invariant, and debt `ratchets[]` rules.
3. **One-Command Scaffolding (`ci/bench_scaffold.py`):**

```bash
python3 -I -B ci/bench_scaffold.py add my_new_suite \
  --subsystem backends_frontends --cadence main --zone z2-public \
  --adapter exec --path-glob "tools/my_new_suite/src/**"

python3 -I -B ci/perf_tracking.py collect --suite my_new_suite \
  --smoke --render-preview /tmp/bench-preview
```

All `exec:` adapters accept `--out-json <path>`, write
`anneal-bench-adapter-output/v1` JSON (`metrics` and singular `receipt_ref`),
pass `ci/check_perf_zone2_clean.py`, and render automatically in `/bench`
without HTML or JavaScript changes.
