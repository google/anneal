<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal Performance Tracking and Benchmark Dashboard Architecture

> **Scope in This Tree:** This document specifies Anneal's continuous
> performance tracking, budget enforcement, Zone-2 public sanitization, static
> dashboard, and fork-safe CI architecture. This tree implements the complete
> pipeline across `ci/perf_tracking.py`, `ci/perf_budgets.json`,
> `ci/render_perf_dashboard.py`, `ci/check_perf_zone2_clean.py`,
> `.github/workflows/anneal-perf.yml`, and their unit test suites.

## 1. Purpose, Scope, Guarantees, and Non-Goals

Anneal's verification pipeline spans Rust MIR extraction
(`anneal-rustc-capture`), staged Lean 4 elaboration and prebuilt `.olean`
caching (`cargo-anneal`), trust-boundary and proof-kernel auditing
(`anneal-audit`, `TrustedBoundary.lean`, `SpecPreflight.lean`, and external
NDJSON proof checkers), bundled proof libraries (`theory/`), and pinned
external production crate proofs (such as `zerocopy/proofs/`, fetched via
`ci/pins/zerocopy-dogfood.json`). Performance regressions
in this stack manifest across multiple resource dimensions: end-to-end CLI
latency, cold single-threaded `lean -j1` elaboration cliffs, subprocess peak
resident memory (`ru_maxrss`) approaching CI runner OOM limits, `.olean` /
`.olean.private` proof-term bloat, and packaged toolchain archive growth.

This architecture defines Anneal's continuous performance tracking, budget
enforcement, and interactive static dashboard pipeline.

### 1.1 Architectural Guarantees

1. **Fork-Safe Privilege Separation:** Pull-request checks execute strictly
   with read-only repository permissions (`contents: read`) and zero secret or
   deployment tokens. On `google/anneal` (`refs/heads/main` only, across `push`,
   scheduled cron, and `workflow_dispatch`), the `collect` job also runs with
   `contents: read`; only the isolated `collect-and-publish` job (with no
   repository checkout and no Python/Nix/Cargo/`sudo`) holds `contents: write`
   to append telemetry to the orphan `benchmark-data` branch.
2. **Zero-TCB and Magnet-File Isolation:** All benchmark collection, schema
   validation, Zone-2 sanitization, regression evaluation, and dashboard
   generation live outside `trusted/` under `ci/`, introducing zero production
   Cargo dependencies and zero trust-boundary surface expansion. Collection uses
   explicit `--anneal-root`, `--git-repo`, and repeatable
   `--target-crate <name>=<dir>` inputs with zero silent fallback to ambient
   `../zerocopy` directories.
3. **Dual Wall-Clock and Zero-Variance Structural Telemetry:** Every collection
   run pairs noisy wall-clock measurements (`ms`) with zero-variance (`CV = 0%`)
   structural proxies—3-part `.olean` / `.olean.server` / `.olean.private` byte
   sizes, compiled Rust binary and prebuilt bundle sizes, and audited proof/unit
   cardinalities—so algorithmic proof-term blowups are caught deterministically
   regardless of shared-runner jitter.
4. **Uncontaminated Subprocess Memory Accounting:** On Linux, per-child peak
   resident set size (`ru_maxrss` in `KiB`) is measured through a lightweight
   fresh-`exec` wrapper (`/usr/bin/time`) rather than direct `posix_spawn`
   (`CLONE_VM`) parent `wait4` calls, preventing the collector's own historical
   `mm_struct` high-water RSS from contaminating small child measurements via
   `exec_mm_put_old`.
5. **Zero-SaaS, Zero-CDN Self-Contained Dashboard:** Historical records reside
   as canonical append-only JSON Lines (`anneal/records.jsonl`), latest
   `main` proof-unit snapshots (`anneal/proof-units.json`), and per-commit
   semantics rows (`anneal/semantics-detail.jsonl`) on `benchmark-data`
   alongside a generated, zero-CDN static HTML/JS/CSS bundle under `dashboard/`
   (copied by `.github/workflows/docs.yml` into `target/pages/bench/` and served
   at `https://anneal.rs/bench` with zero public landing-page links). Every
   staged artifact passes the fail-closed two-lane Zone-2 sanitizer
   (`ci/check_perf_zone2_clean.py`) prior to publication.

### 1.2 Explicit Non-Goals

- **No Merge-Blocking PR Gates on Noisy Wall-Clock Micro-Shifts:** Shared cloud
  CI VMs exhibit `3%–12%` run-to-run wall-clock variance and occasional
  noisy-neighbor spikes. Pull-request gates enforce only deterministic byte-size
  budgets and generous catastrophic timeout/OOM ceilings; sensitive
  step-regression detection runs over continuous `main` history.
- **No External SaaS Telemetry or Runtime Third-Party CDNs:** Neither benchmark
  storage nor browser rendering depends on external SaaS APIs, hosted databases,
  or third-party JavaScript/font CDNs.
- **No In-Process Rust Microbenchmark Replacement:** Sub-microsecond Rust
  library microbenchmarks for `zerocopy` remain the domain of `Criterion`;
  Anneal's tracker measures multi-process verification, elaboration, memory, and
  artifact-footprint behavior.

---

## 2. System Topology and Trust Boundaries

```text
  Untrusted PRs (pull_request / merge_group)       Trusted Default Branch (main: push/schedule/dispatch)
  ┌────────────────────────────────────────┐       ┌───────────────────────────────────────────────────┐
  │ permissions: { contents: read }        │       │ .github/workflows/anneal-perf.yml                 │
  │ - Deterministic .olean* & binary caps  │       │ permissions: {} (root)                            │
  │ - Per-child ru_maxrss OOM ceilings     │       │ concurrency: anneal-perf-tracking                 │
  │ - Zero writes to benchmark-data        │       ├───────────────────────────────────────────────────┤
  └────────────────────────────────────────┘       │ Job 1: collect (permissions: { contents: read })  │
                                                   │ 1. Guard main ref + --first-parent + fetch pin    │
                                                   │ 2. Collect (--target-crate), validate, render     │
                                                   │ 3. Run Zone-2 sanitizer, pack stage & check-budg. │
                                                   └────────────────────────┬──────────────────────────┘
                                                                            │ immutable artifact ID +
                                                                            │ SHA-256 + budget_outcome
                                                                            ▼
                                                   ┌───────────────────────────────────────────────────┐
                                                   │ Job 2: collect-and-publish (contents: write)      │
                                                   │ (fresh runner, no checkout/Python/Nix/Cargo/sudo) │
                                                   │ 1. Download artifact, verify SHA-256 & tar safety │
                                                   │ 2. env -i git push (fail closed on Anneal race)   │
                                                   │ 3. Enforce performance budgets (fail on breach)   │
                                                   └────────────────────────┬──────────────────────────┘
                                                                            │
                                                                            ▼
                                                   ┌───────────────────────────────────────────────────┐
                                                   │ Orphan Branch: refs/heads/benchmark-data          │
                                                   │ ├── anneal/records.jsonl   (canonical log)        │
                                                   │ ├── anneal/proof-units.json (latest main)         │
                                                   │ ├── anneal/semantics-detail.jsonl (v2 snapshots)  │
                                                   │ └── dashboard/                                    │
                                                   │     ├── index.html (zero-CDN SPA + inline)        │
                                                   │     └── data.json  (columnar series + reg)        │
                                                   └────────────────────────┬──────────────────────────┘
                                                                            │
                                                     Checked out read-only (`persist-credentials: false`)
                                                     by `.github/workflows/docs.yml` (`temp-bench`)
                                                                            │
                                                                            ▼
                                                   ┌───────────────────────────────────────────────────┐
                                                   │ GitHub Pages (`actions/deploy-pages`)             │
                                                   │ https://anneal.rs/bench/ (unlinked developer UI)  │
                                                   │   └── {index.html,data.json}                      │
                                                   └───────────────────────────────────────────────────┘
```

### 2.1 Layout on `refs/heads/benchmark-data`

`.github/workflows/docs.yml` checks out `ref: benchmark-data` into `temp-bench`
and copies `temp-bench/dashboard/*` into `target/pages/bench/` prior to
`actions/upload-pages-artifact`. `anneal-perf.yml` stores persisted artifacts
strictly under two disjoint path prefixes on `refs/heads/benchmark-data`:

- Raw telemetry logs and snapshots outside `dashboard/` so historical
  files do not bloat the deployed Pages artifact:
  - `anneal/records.jsonl`: canonical append-only per-commit telemetry log;
  - `anneal/proof-units.json`: latest `main` per-proof-unit verification and
    provenance snapshot (`anneal-proof-units/v1`);
  - `anneal/semantics-detail.jsonl`: per-commit build provenance,
    trusted-tree digest, and proof-unit rollup (`anneal-semantic-detail/v2`);
- `dashboard/{index.html,data.json}`: self-contained static dashboard mounted
  at `/bench/` on GitHub Pages (`https://anneal.rs/bench`) with zero navigation
  links from the public landing page. `.github/workflows/docs.yml` triggers on
  `workflow_run` completions of `CI (Trusted)` and
  `Anneal Performance Tracking` (`main`).

### 2.2 Two-Lane Zone-2 Public Sanitizer (`ci/check_perf_zone2_clean.py`)

Before packing `anneal-perf-stage.tar.gz` or appending `summary.md` to
`$GITHUB_STEP_SUMMARY`, `prepare-publish` invokes
`ci/check_perf_zone2_clean.py` configured with `ci/zone2_denylist.toml` and
`ci/zone2_hashed_tokens.toml` (plus optional out-of-tree overrides via
`--extra-denylist-file`, `--extra-subject-exemptions-file`, and
`--hashed-denylist`, where explicit CLI flags always take precedence over
ambient `ANNEAL_ZONE2_*` environment variables):

- **Lane 1 (Structural Telemetry & Dashboard Assets — Fail-Closed `rc = 3`):**
  Rejects any present `zone` field whose value is not `"z2-public"`, rejects
  missing `zone` fields on `zone`-bearing v2/sharded schemas
  (`anneal-perf-record/v2`, `anneal-perf-manifest/v2`,
  `anneal-perf-commits/v1`, etc.; legacy v1 records and dashboards omit
  `zone`), and rejects `USD` cost figures, internal shortlinks/URIs,
  internal/private domains, duplicate JSON keys, non-regular filesystem
  entries, extra denylist patterns, and salted SHA-256 hashed tokens in
  `ci/zone2_hashed_tokens.toml` (which ships with an empty `sha256_tokens`
  list by default, so standard CI enforces the generic policy rules unless
  hashed tokens or `--extra-denylist-file` are supplied; because a public salt
  provides obfuscation only and not confidentiality against dictionary
  guesses, sensitive terms must be supplied out of tree via
  `--hashed-denylist` or `--extra-denylist-file`). On any Lane-1
  finding, the sanitizer deletes the stage directory and exits `3` without
  echoing raw JSON keys, duplicate keys, raw `zone` values, or matched tokens
  to CI stderr.
- **Lane 2 (`commit.subject` Text — Precision Redaction):** Scrubs documented
  lexical false friends from `commit.subject` before scanning and replaces any
  remaining match with `[redacted-by-zone2-sanitizer]`, emitting a step warning
  without halting dashboard publication.

---

## 3. Canonical Telemetry and Dashboard Schemas

### 3.1 Uniform Metric Naming and Descriptor Model

Every scalar measurement is identified by a dot-separated ASCII key
`<category>.<subject>.<measure>` and governed by a static `MetricDescriptor`:

| Field | Type | Allowed Values & Semantics |
| :--- | :--- | :--- |
| `id` | `str` | Canonical dot-separated identifier matching `^[a-z0-9_]+(\.[a-z0-9_-]+){2,}$`. |
| `label` | `str` | Human-readable metric title displayed in charts and tables. |
| `category` | `str` | One of `"verify"`, `"theory_elab"`, `"memory_rss"`, `"artifact_size"`, `"zerocopy_proofs"`, `"differential_oracle"`. |
| `group` | `str` | Logical comparison group (for example, `"verify.scalar.total"` groups cold, prebuilt, and warm `scalar` verification times for single-click multi-series overlay). |
| `unit` | `str` | One of `"ms"`, `"ms/fn"`, `"KiB"`, `"B"`, `"count"`, `"%"`, `"x"`. |
| `direction` | `str` | `"lower_is_better"` (latencies, RSS, byte sizes), `"higher_is_better"` (verified item counts), or `"informational"`. |
| `deterministic` | `bool` | `true` for zero-variance structural metrics (`.olean*` bytes, binary sizes, counts); `false` for wall-clock timings and sampled RSS. |

### 3.2 Append-Only Per-Commit Record (`anneal-perf-record/v1`)

Each line of `anneal/records.jsonl` is a canonical, UTF-8, key-sorted
single-line JSON object:

```json
{
  "schema": "anneal-perf-record/v1",
  "commit": {
    "sha": "a68641199cdfa99f96cb62f0cde921c9d36bfb22",
    "short_sha": "a68641199cdf",
    "timestamp": "2026-11-23T06:45:43Z",
    "unix_ts": 1795416343,
    "subject": "Release Anneal 0.2.0-alpha.8",
    "branch": "main"
  },
  "environment": {
    "profile": "github-ubuntu-24.04-x86_64",
    "os": "Linux",
    "arch": "x86_64",
    "cpu_model": "AMD EPYC 7763 64-Core Processor",
    "vcpu_count": 4,
    "ram_total_kib": 16374212,
    "lean_version": "4.34.1",
    "rustc_version": "rustc 1.98.0-nightly (2026-05-31)"
  },
  "sampling": {
    "verify_repeats": 3,
    "aggregation": "median"
  },
  "metrics": {
    "verify.scalar.cold_no_cache_total_ms": 50070.0,
    "verify.scalar.cold_no_cache_capture_ms": 1316.0,
    "verify.scalar.cold_no_cache_proof_audit_ms": 48742.0,
    "verify.scalar.cold_prebuilt_total_ms": 10274.0,
    "verify.scalar.warm_disk_total_ms": 9217.0,
    "memory_rss.verify_scalar.cold_no_cache_maxrss_kib": 948120,
    "theory_elab.anneal_mirwp_execution.cold_j1_ms": 8850.0,
    "memory_rss.theory_anneal_mirwp_execution.cold_j1_maxrss_kib": 512400,
    "artifact_size.bundled_olean.public_bytes": 11842560,
    "artifact_size.bundled_olean.private_bytes": 24812032,
    "artifact_size.bundled_olean.total_bytes": 37870350,
    "artifact_size.bin.cargo_anneal_bytes": 8912448,
    "zerocopy_proofs.01_usize_pointer_metadata.warm_total_ms": 11420.0,
    "zerocopy_proofs.suite.verified_units_count": 4
  }
}
```

**Schema Invariants:**

1. Unknown top-level keys or unsupported `"schema"` strings are rejected
   fail-closed by `perf_tracking.py validate`. `commit` may carry an optional
   `"repo_url"` string validated fail-closed against
   `^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$` (rejecting `.` and
   `..` segments) so pre-split historical records retain their original
   repository link.
2. Numeric metric values must be finite (`!math.isnan(v) and !math.isinf(v)`)
   and non-negative (`v >= 0`), excluding booleans.
3. Records in `anneal/records.jsonl` are deduplicated by
   `(commit.sha, environment.profile)` in chronological order: rerunning the
   collector on an already-recorded `(sha, profile)` replaces that entry
   idempotently rather than appending a duplicate commit point.

### 3.3 Columnar Dashboard Bundle (`anneal-perf-dashboard/v1`)

To minimize HTTP transfer size and browser parse latency (`27.8 KiB` gzipped
across `2,000` commits and `60` metrics vs. `613.9 KiB` gzipped for
denormalized `github-action-benchmark` `data.js`), `render_perf_dashboard.py`
compiles `anneal/records.jsonl` into a dense columnar structure:

```json
{
  "schema": "anneal-perf-dashboard/v1",
  "repo_url": "https://github.com/google/anneal",
  "generated_at": "2026-11-23T07:00:00Z",
  "profile": "github-ubuntu-24.04-x86_64",
  "commits": [
    {
      "sha": "a68641199cdfa99f96cb62f0cde921c9d36bfb22",
      "short": "a68641199cdf",
      "ts": 1795416343,
      "subject": "Release Anneal 0.2.0-alpha.8",
      "cpu_model": "AMD EPYC 7763 64-Core Processor",
      "hw_changed": false
    }
  ],
  "metrics": {
    "verify.scalar.cold_prebuilt_total_ms": {
      "label": "scalar verify (cold prebuilt .olean)",
      "category": "verify",
      "group": "verify.scalar.total",
      "unit": "ms",
      "direction": "lower_is_better",
      "deterministic": false,
      "budget_max": 25000.0
    }
  },
  "series": {
    "verify.scalar.cold_prebuilt_total_ms": [10274.0]
  },
  "summaries": {
    "category_geomean_vs_prev": {
      "verify": 1.0,
      "theory_elab": 1.0,
      "memory_rss": 1.0,
      "artifact_size": 1.0,
      "zerocopy_proofs": 1.0
    }
  },
  "anomalies": []
}
```

**Alignment Invariant:** Every array `series[metric_id]` has exact length
`len(commits)`, using `null` at index `i` whenever commit `i` did not record
`metric_id`.

Each entry in `commits[]` may also include an optional validated `"repo_url"`
override that takes precedence over the top-level `"repo_url"` when rendering
commit links. `render_perf_dashboard.py` propagates any per-record
`commit.repo_url` and, when invoked with `--legacy-repo-url <url>` and
`--repo-root <git-dir>` (as in `.github/workflows/anneal-perf.yml`), classifies
commits absent from `--repo-root` under `--legacy-repo-url` so pre-split
commits link to their original repository while post-split commits link to
`google/anneal`.

---

## 4. Initial Metric Suite and Subprocess Measurement Protocol

### 4.1 Metric Categories and Catalog

| Category | Metric ID Pattern | Source & Collection Method | Variance Class |
| :--- | :--- | :--- | :--- |
| **`verify` (CLI End-to-End & Phases)** | `verify.scalar.{cold_no_cache,cold_prebuilt,warm_disk}_{total,capture,proof_audit}_ms`, `verify.scalar.{f1_total,t_incr}_ms`, `verify.scalar.<mode>_audit_<subphase>_ms`, `verify.scalar.{proof,spec,rust}_lines_count`, `verify.scalar.{proof,spec}_to_rust_ratio` | Runs `cargo-anneal verify` on `trusted/cargo-anneal/assets/scalar`: (1) `--no-cache`, (2) fresh empty `$XDG_CACHE_HOME` with prebuilt archive (`--no-rebuild-bundled --prebuilt-dir <install>/share/anneal/prebuilt`, when `share/anneal/prebuilt/manifest.json` exists), and (3) warm `$XDG_CACHE_HOME` (`--no-rebuild-bundled` without `--prebuilt-dir`), extracting Receipt v3 `timing_ms.{total,capture,proof_and_audit}` and all 10 `audit.timingMs` fields (`conRon`, `exportExpected`, `exportProof`, `initPrimitives`, `nanoda`, `paranoidQuorum`, `rustCompare`, `sysrootPins`, `targetConsts`, `total`) across $k$ repeats (median), recording 1-function floor `F_1` (`f1_total_ms`, capture included) and warm incremental time `T_incr` (`t_incr_ms`), plus authored proof/spec/Rust code lines and proof-to-Rust ratios. | Sampled (`CV ~3–8%`) + Deterministic (`count`/`x`) |
| **`theory_elab` (Cold Per-Module `lean -j1`)** | `theory_elab.<mod_slug>.cold_j1_ms` & `theory_elab.summary.{critical_path_ms,total_cpu_ms,slowest_module_ms}` | Compiles bundled `Trusted.*`, `Anneal.*` (`theory/bundle-manifest.json`), `TrustedBoundary.*` submodules, and `TrustedBoundary.lean` in topological order under `lean -j1 -t0 -DElab.async=false -Ddebug.skipKernelTC=false` (plus `-DwarningAsError=true` for `Anneal.*`). | Sampled (`CV ~2–6%`) |
| **`memory_rss` (Isolated Peak RSS)** | `memory_rss.<target>.maxrss_kib` | Captures per-child peak RSS (`KiB`) via fresh-`exec` `/usr/bin/time` wrapper across `cargo-anneal verify`, `TrustedBoundary.lean` (and its `TrustedBoundary.*` submodules), and every cold `lean -j1` module compile, plus `memory_rss.theory_elab.max_module_maxrss_kib`. | Low-noise (`CV < 2%`) |
| **`artifact_size` (Deterministic Footprints)** | `artifact_size.bundled_olean.{public,private,server,total}_bytes`, `artifact_size.module.<mod_slug>.{olean,olean_server,olean_private}_bytes`, `artifact_size.bin.{cargo_anneal,anneal_rustc_capture,anneal_audit}_bytes`, `artifact_size.archive.omnibus_tar_zst_bytes` | Exact `st_size` byte counts of compiled `.olean` / `.olean.server` / `.olean.private` artifacts, release Rust binaries, and (when built) the packaged `.tar.zst` toolchain archive. | Deterministic (`CV = 0%`) |
| **`zerocopy_proofs` (First-Customer Suite)** | `zerocopy_proofs.<unit>.{total,capture,proof_audit}_ms`, `zerocopy_proofs.<unit>.audit_<subphase>_ms`, `zerocopy_proofs.<unit>.{verified_functions,proof_lines,spec_lines}_count`, `zerocopy_proofs.suite.{total,capture,proof_audit,t_incr}_ms`, `zerocopy_proofs.suite.{t_batch,t_proof}_ms_per_fn`, `zerocopy_proofs.suite.audit_<subphase>_ms`, `zerocopy_proofs.suite.{verified_units,verified_functions,proof_lines,spec_lines}_count`; schema- and helper-supported (not yet populated by CI `collect`): `zerocopy_proofs.{suite,<unit>}.{proof,spec}_to_rust_ratio` | Invokes `cargo-anneal verify` across `zerocopy/proofs/*` supplied via explicit `--target-crate zerocopy=<dir>` (fetched from `ci/pins/zerocopy-dogfood.json` via `ci/scripts/fetch_zerocopy_dogfood.py`) with warm/prebuilt `.olean` cache against unmodified `zerocopy/src/`. Records amortized per-function wall time with capture included (`T_batch = sum(unit.total_ms) / verified_functions_count`) and capture excluded (`T_proof = sum(unit.proof_audit_ms) / verified_functions_count`), warm incremental 1-unit time (`T_incr`), per-unit and suite NDJSON comparator sub-timings from `receipt.audit.timingMs`, and non-blank non-comment Lean line counts (`Proof*` authored vs. `Spec*`; suite totals are `informational`). Proof-to-Rust ratio `R = authored_proof_lines / verified_rust_lines` (excluding CI-regenerated byte-for-byte generated proof files via `generated_paths`) and `spec_to_rust_ratio = spec_lines / verified_rust_lines` (marked `informational`, never gated) are supported in schema, dashboard, and helpers (`compute_proof_ratios`, `count_unit_lean_lines`, optional `collect_zerocopy_proofs` arguments) and are not yet populated by CI `collect` because verification receipts do not yet emit per-function Rust line spans. | Sampled (`ms`, `ms/fn`) + Deterministic (`count`, `x`) |
| **`differential_oracle` (MIR Differential & Mutant Counts)** | `differential_oracle.litmus.{compared,pass_agreed,ub_agreed,conservative_unsupported,kernel_checked_pass,kernel_checked_ub,unsound_missed_fault,value_mismatch,unexpected_conservative,leg_divergence}_count`, `differential_oracle.mutants.killed_pct`, `differential_oracle.red_flags.passed_count`, `differential_oracle.fuzz.{total_cases,bi_fault_equiv,ub_probes_agreed,conservative_over_approx,spurious_lean_ub,admitted_authority_ub,unsound_accept,authority_disagreement,admitted_cases,move_reinit_exercised}_count` | Schema- and renderer-supported (`RENDER_ONLY_CATEGORIES`) for `ci/check_mir_differential.py --perf-record-out` (`anneal-diff run --json --self-check-oracle` plus `anneal-diff fuzz --json` unless `--no-fuzz` is set) across Profile v1 litmus, AST mutants, and deterministic `SplitMix64` fuzzing; not yet collected by `anneal-perf.yml` (`ci-core` `anneal-ws-test` runs `check_mir_differential.py` as a correctness gate without artifact upload). | Deterministic (`CV = 0%`) |

### 4.2 Linux `exec_mm_put_old` `ru_maxrss` Isolation Rule

In the Linux kernel (`fs/exec.c:exec_mm_put_old`), `execve` calls
`setmax_mm_hiwater_rss(&current->signal->maxrss, old_mm)`, folding the
pre-`exec` address space's high-water RSS into the child's `signal->maxrss`.
When Python's `subprocess.Popen` spawns a child on Linux via `posix_spawn`
(`CLONE_VM | CLONE_VFORK`), `old_mm` is the Python parent's `mm_struct`,
contaminating every child's `wait4` `ru_maxrss` with the parent's all-time peak
RSS even after `munmap`.

`ci/perf_tracking.py` eliminates this contamination by launching timed
subprocesses on Linux through
`/usr/bin/time -f "__ANNEAL_TIME_MAXRSS_KIB__=%M" -o <tmpfile> -- <cmd...>`
(falling back to isolated `fork+exec` + `wait4` only when `/usr/bin/time` is
absent and recording `"rss_method": "fallback_wait4"`). Because `/usr/bin/time`
`execve`s into a `< 2 MiB` C binary before `fork + exec + wait4`ing `<cmd...>`,
the measured grandchild's `old_mm` carries `< 2 MiB` high-water RSS, preserving
accurate memory telemetry down to small verifier tools.

---

## 5. Two-Tier Regression Detection, Aggregation, and Budgets

### 5.1 Tier A — Deterministic and Catastrophic Budget Gate

`perf_tracking.py check-budgets` evaluates a single run record against
`ci/perf_budgets.json` (suitable for both `pull_request` validation and
`main` runs):

- **Hard Upper Ceilings (`max_value`):**
  - Deterministic artifact caps (`Trusted` / `Trusted.*` / `Anneal.*` public
    `.olean <= 3,145,728 B`, `TrustedBoundary.olean <= 25,165,824 B`,
    per-module `TrustedBoundary.*` public `.olean <= 10,485,760 B` (`10 MiB`),
    per-module `.olean.private <= 12,582,912 B`, bundled `.olean*` sum
    `<= 402,653,184 B` (`384 MiB`), compiled `cargo-anneal` /
    `anneal-rustc-capture` / `anneal-audit` binaries `<= 33,554,432 B` each).
  - Catastrophic memory and timeout caps calibrated with wide runner headroom
    (per-module `lean -j1` `maxrss_kib <= 2,621,440 KiB` [`2.5 GiB`], per-module
    cold `lean -j1 <= 75,000 ms` below `installed_smoke`'s `120 s` child
    timeout).
- **Monotone Ratchet Floors (`min_value`):**
  - `zerocopy_proofs.suite.verified_units_count >= 5` (non-backsliding
    first-customer coverage).
- **Trailing-Median Regression Gates (`max_regression_vs_trailing_median`):**
  - `zerocopy_proofs.suite.t_proof_ms_per_fn`: fails only when the amortized
    capture-excluded per-function verification time (`T_proof`) over a batch of
    `>= 20` verified functions regresses by strictly more than `+15%` against
    the trailing 25-commit same-SKU median (filtered by `cpu_model` across
    interleaved hosted-runner SKUs; minimum 5 baseline commits). Skipped gates
    emit explicit diagnostics (`skipped_regression_gates`), and passing a
    missing `--history` file fails closed. No absolute per-function ceiling is
    imposed; `T_batch`, `F_1`, `T_incr`, per-phase NDJSON sub-timings, and
    proof/spec line ratios are tracked as trends without budget ceilings.

### 5.2 Tier B — Rolling `Median / MAD` Continuous Time-Series Detector

Over historical `anneal/records.jsonl` commits matching the same
`environment.profile`, `perf_tracking.py analyze` partitions each
`lower_is_better` metric non-contiguously by `environment.cpu_model` and
evaluates observation $x_t$ against its trailing same-SKU baseline window
$W_t$ of up to $W = 25$ prior non-null observations on the same `cpu_model`
(minimum `5` same-SKU observations, matching
`evaluate_budgets_with_diagnostics` so alternating hosted CI runner SKUs do not
reset baselines). When a metric is governed by a Tier A
`max_regression_vs_trailing_median` rule whose minimum history and
`min_count_metric` preconditions are met for that commit, the Tier A
trailing-median rule supersedes Tier B MAD detection for that commit (so
changes within the configured Tier A margin, such as `<= +15%` on `T_proof`, do
not raise Tier B MAD alerts); whenever the Tier A rule is skipped (for example
below `min_count_value` or with insufficient history), Tier B MAD detection
remains active:

1. **Deterministic Metrics (`deterministic == true`):**
   - Baseline noise is zero. Any single-commit jump
     $\Delta_{\text{rel}} = (x_t - x_{t-1}) / \max(x_{t-1}, 1) > \tau_{\text{det}}$
     (default `+5.0%` and `>= 4,096 B` for byte metrics) emits a
     `"deterministic_growth"` notice; breaching `budget_max` emits a
     `"budget_breach"` error.
2. **Sampled Wall-Clock and RSS Metrics (`deterministic == false`):**
   - Compute rolling median $m_t = \text{median}(W_t)$ and scaled Median
     Absolute Deviation:
     $$\hat{\sigma}_t = \max\!\Bigl(1.4826 \cdot \text{median}_{y \in W_t}\lvert y - m_t\rvert,\; 0.015 \cdot m_t\Bigr)$$
   - Compute robust z-score $z_t = (x_t - m_t) / \hat{\sigma}_t$ and relative
     delta $\Delta_t = (x_t - m_t) / m_t$.
   - Classify commit $t$ (tracking the previous z-score $z_{\text{prev,SKU}}$
     per `cpu_model` across interleaved runner hardware):
     - **`confirmed_regression` (High confidence):**
       $(z_t > 3.5 \land z_{\text{prev,SKU}} > 3.5 \land \Delta_t > 0.08)$
       (sustained 2-observation step shift on the same CPU SKU) **or**
       $(z_t > 6.0 \land \Delta_t > 0.20)$.
     - **`candidate_spike` (Informational):** $z_t > 4.0 \land \Delta_t > 0.10$
       on a single commit (annotated on the dashboard, awaiting next same-SKU
       observation to confirm and suppress transient shared-runner spikes).
     - **`hardware_shift` (Contextual):**
       `commits[t].cpu_model != commits[t-1].cpu_model` (annotated with a
       vertical dashed marker on time-series charts so hypervisor CPU SKU
       changes remain visible without resetting same-SKU lookback baselines).
3. **Inversion-Symmetric Suite Summaries:**
   For any category or comparison commit pair $(A, B)$, multi-metric headline
   ratios use the **unfiltered geometric mean of ratios**:
   $$\text{GeoMean}(B / A) = \exp\!\left(\frac{1}{|M|}\sum_{i \in M} \ln\!\left(\frac{B_i}{A_i}\right)\right)$$
   preserving exact inversion symmetry
   $\text{GeoMean}(A / B) = \text{GeoMean}(B / A)^{-1}$.

---

## 6. Self-Contained Interactive Dashboard and Fork-Safe Workflow

### 6.1 Static Dashboard Architecture (`ci/render_perf_dashboard.py`)

`render_perf_dashboard.py` emits `dashboard/data.json` and
`dashboard/index.html` using pure Python 3.10+ standard-library code with
zero npm build steps and zero external runtime URLs:

1. **HTML5 `<script>` Breakout Neutralization:** When embedding `data.json`
   inside `<script id="anneal-perf-inline-data" type="application/json">`, all
   `<`, `>`, `&`, `U+2028`, and `U+2029` characters are escaped as `\u003c`,
   `\u003e`, `\u0026`, `\u2028`, and `\u2029`, neutralizing HTML5 script-tag
   breakouts from arbitrary commit messages while round-tripping identically
   through `JSON.parse`.
2. **Interactive Navigation and Drill-Down Views:**
   - **Header & KPI Summary Bar:** Latest commit link (`short_sha`), timestamp,
     runner hardware profile, active anomaly count badge, and 6 category
     cards (`Verify`, `Theory Cold Elab`, `Peak RSS`, `Artifact Sizes`,
     `Zerocopy Proofs`, `Differential Oracle`) against the rolling 25-commit
     baseline; because all `differential_oracle` `lower_is_better` failure
     counts are `0` on clean passing runs (and `compute_geomean_ratio` omits
     zero values and `higher_is_better` metrics), `Differential Oracle`
     remains at `awaiting baseline` on passing runs while its category filter
     pill and sparkline cards display all ingested `differential_oracle.*`
     series.
   - **Controls Toolbar:** Instant substring search, category filter pills,
     commit-window selector (`Last 50`, `Last 200`, `All`), baseline comparator
     selector (`Rolling 25-commit median`, `Previous commit`, or any pinned
     commit SHA), and `Download JSON` export button.
   - **Overview Sparkline Grid:** Compact responsive cards per metric showing
     current value, formatted unit, `%` delta vs. baseline,
     regression/deterministic badge, and inline SVG sparkline with budget
     ceiling line.
   - **Interactive Detail Chart Panel:** Clicking any sparkline card opens a
     high-DPI detail chart plotting the primary series, shaded rolling
     `Median ± 2σ_MAD` band, horizontal `budget_max` threshold line, automatic
     **Group Sibling Overlay** toggle, vertical markers for
     `confirmed_regression` and `hw_changed` transitions, hover crosshair
     tooltip, and click-through to
     `https://github.com/google/anneal/commit/<sha>`.

### 6.2 Fork-Safe GitHub Actions Workflow (`.github/workflows/anneal-perf.yml`)

`.github/workflows/anneal-perf.yml` satisfies `zizmor --persona pedantic` and
`action-validator`:

- **Triggers:**
  `on: { workflow_dispatch: {} }` (automatic `push` and daily `schedule`
  triggers are disabled during alpha MIR coverage expansion) — never
  `pull_request` or `pull_request_target`.
- **Permissions & Two-Job Isolation:** Workflow-level `permissions: {}`; two
  jobs both gated by
  `if: github.repository == 'google/anneal' && github.ref == 'refs/heads/main'`
  (with pre-step `test "$GITHUB_REF" = refs/heads/main` checks):
  1. `collect` runs with `permissions: { contents: read }`, checks out
     `ref: refs/heads/main` (`fetch-depth: 0`, `persist-credentials: false`),
     installs Nix with `github-token: ''` so no token is written to
     `/etc/nix/nix.conf`, builds release binaries and the omnibus archive,
     fetches the SHA-256-verified pinned `zerocopy` checkout from
     `ci/pins/zerocopy-dogfood.json` via
     `ci/scripts/fetch_zerocopy_dogfood.py`, runs `perf_tracking.py collect`
     inside a read-only `bwrap` sandbox (with only `$collect_out` and a
     disk-backed `$RUNNER_TEMP` `/tmp` bind writable) using explicit
     `--anneal-root`, `--git-repo`, and `--target-crate zerocopy=<dir>` flags,
     prepares updated `anneal/records.jsonl`, `anneal/proof-units.json`,
     `anneal/semantics-detail.jsonl`, and `dashboard/`, runs the fail-closed
     Zone-2 sanitizer (`ci/check_perf_zone2_clean.py`) on staged
     `anneal/records.jsonl`, `anneal/proof-units.json`,
     `anneal/semantics-detail.jsonl`, `dashboard/`, and `summary.md`, packs the
     sanitized stage into a gzipped
     tarball (`anneal-perf-stage.tar.gz`) with its SHA-256 digest and base git
     object IDs, uploads it via `./.github/actions/upload-file-artifact`, and
     evaluates `perf_tracking.py check-budgets` (`continue-on-error: true`) so
     its outcome is carried to the publish job.
  2. `collect-and-publish` (`needs: collect`, named
     `Collect and publish performance telemetry` for
     `.github/workflows/docs.yml`) runs on a fresh runner with
     `permissions: { contents: write }`, zero repository checkout, and zero
     Python/Nix/Cargo/`sudo` execution. It downloads the immutable artifact ID
     via pinned `actions/download-artifact`, verifies its SHA-256 digest and
     rejects non-regular or traversal tar entries before extraction.
- **Concurrency:**
  `concurrency: { group: anneal-perf-tracking, cancel-in-progress: false }` so
  rapid `main` merges serialize cleanly without aborting in-progress
  measurements.
- **Root TCB Manifest, First-Parent Ancestry, & Publish-Before-Gate Ordering:**
  In `collect`, `actions/checkout` is pinned by 40-hex commit SHA with
  `ref: refs/heads/main` and `persist-credentials: false`; `manifest` verifies
  both `HEAD` and `github.sha` appear in `refs/remotes/origin/main`'s
  `--first-parent` history, aligns local `main` to `github.sha`, and checks
  `trusted/root-manifest.sha256` plus symlink/override guards before building
  or invoking Anneal binaries. `Fetch pinned target crates` retrieves the
  SHA-256-verified `zerocopy` checkout declared in
  `ci/pins/zerocopy-dogfood.json` via `ci/scripts/fetch_zerocopy_dogfood.py`
  and passes it explicitly to `perf_tracking.py collect` via
  `--anneal-root`, `--git-repo`, and `--target-crate zerocopy=<dir>` (target
  resolution rejects symlinks and fails closed with `TargetCrateMissingError`
  with zero ambient `../zerocopy` fallback). After `perf_tracking.py collect`
  and `validate`/`validate-proof-units`/`validate-semantics-detail` succeed,
  `prepare-publish` runs `append`, `write-proof-units --main-only`,
  `append-semantics-detail`, and `render_perf_dashboard.py`, runs
  `ci/check_perf_zone2_clean.py` (`--policy ci/zone2_denylist.toml`,
  `--hashed-denylist ci/zone2_hashed_tokens.toml`, fail-closed `rc = 3`) over
  the staged `anneal/records.jsonl`, `anneal/proof-units.json`,
  `anneal/semantics-detail.jsonl`, and `dashboard/` outputs before packing
  `anneal-perf-stage.tar.gz`, sanitizes the generated Markdown summary in a
  staging directory before appending it to `$GITHUB_STEP_SUMMARY` (with
  `GITHUB_ENV`, `GITHUB_PATH`, and `GITHUB_OUTPUT` unset for the Python
  subprocesses), and copies the sanitized `records.jsonl` to `HISTORY_PATH`
  inside `$RUNNER_TEMP`; `Check performance budgets` (`continue-on-error: true`)
  then evaluates `perf_tracking.py check-budgets --history "$HISTORY_PATH"`
  (including Tier A ceilings and the `T_proof` trailing-median gate over the
  fetched `zerocopy/proofs/` units). In `collect-and-publish`,
  `Publish telemetry and dashboard` runs first—using `/usr/bin/env -i`
  allowlisted `/usr/bin/git` calls with `GIT_CONFIG_VALUE_0` scoped strictly
  to `git push`, treating already-landed payloads as idempotent on retry,
  retrying disjoint sibling `benchmark-data` updates up to 5 times, and failing
  closed if `anneal/records.jsonl`, `anneal/proof-units.json`,
  `anneal/semantics-detail.jsonl`, or `dashboard` diverged concurrently—so
  budget breaches remain visible in red on `dashboard/`.
  A final `Enforce performance budgets` step (with no `GH_TOKEN`) then checks
  `needs.collect.outputs.budget_outcome` and fails CI if any Tier A
  ceiling/floor or trailing-median regression gate was violated.
- **GitHub Pages Redeployment (`.github/workflows/docs.yml`):** `docs.yml`
  listens on `workflow_run` (`completed`, `branches: [main]`) for
  `Anneal Performance Tracking` in addition to `CI (Trusted)`. When triggered
  by `anneal-perf.yml`, `coordinate` verifies by workflow path/filename that
  the run belongs to `google/anneal` (`main`,
  `push`/`schedule`/`workflow_dispatch`) and that its
  `Publish telemetry and dashboard` step concluded `success` (even if the final
  `Enforce performance budgets` step failed), confirms `ci-core-trusted.yml`
  succeeded on `push` for the same commit, and verifies that commit still
  matches `refs/heads/main` before building the site and copying
  `temp-bench/dashboard/*` read-only (`persist-credentials: false`) to
  `target/pages/bench/` (published at `https://anneal.rs/bench` with zero
  public landing-page links).

### 6.3 Proof-Unit and Semantics Snapshots (`v1` and `v2`)

Alongside `anneal/records.jsonl`, `anneal-perf.yml` emits two fail-closed
validated snapshots:

- **`anneal/proof-units.json` (`anneal-proof-units/v1`):** Updated via
  `write-proof-units --main-only` (keeping the newest `main` snapshot without
  regression). Records each unit's `unit_role` (`anneal_builtin` or
  `downstream_canary`), verification status, manifest validity, specification
  and theorem names, source line counts, stripped `dsimp` and `rfl` counts,
  admitted axioms, verified function and census counts, peak RSS, wall time,
  `model_manifest_sha256`, and `olean_bytes` (`.olean*` footprint populated for
  `scalar` via an isolated post-timing `--export-lean-lib` pass, and `null`
  when `zerocopy_proofs` runs without `--export-lean-lib` to keep timed
  verification passes unmodified).
- **`anneal/semantics-detail.jsonl` (`anneal-semantic-detail/v2`):** Upserted
  per `(commit_sha, env_profile, stability_channel)` via
  `append-semantics-detail`. Records strictly measured facts: `assurance_tier`
  (`alpha_unaudited`), `alpha_notice`, `measured_categories`, `overall_status`,
  `trusted/` tracked-file SHA-256 digest, `vendor/lean-miri/UPSTREAM_PIN.json`
  patch count, `prototype_meta`, and `measured_proof_units` counts (including
  `lean_export_included_in_collect`), omitting unmeasured checks.
