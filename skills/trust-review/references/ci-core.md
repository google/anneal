<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# `ci-core` review rules

Zerocopy runs its declarative `ci-core` check graph as its required CI. These
surfaces trigger Pass 2:

- the caller workflows `ci-core-pr.yml`, `ci-core-trusted.yml`,
  `ci-review-signal.yml`, and `ci-review-rerun.yml` in Zerocopy's root
  `.github/workflows/`;
- `anneal-pr-hygiene.yml`, which reports the other required check;
- repository-root `ci/checks.toml`, which those workflows load as trusted
  config; and
- repository-root `.github/CODEOWNERS`, which `ci-core` enforces.

Apply the rules below in addition to the
[Code Review Rules](../../../AGENTS.md#code-review-rules) and
[Pass 2](../SKILL.md#pass-2-tcb-and-ci-surfaces). They relax no base rule
except the per-workflow `permissions:` scopes listed under
[Least privilege](#least-privilege) (which apply only to the workflows listed
there), the narrowed `.github/CODEOWNERS` boundary under
[Gate integrity and `CODEOWNERS`](#gate-integrity-and-codeowners), and the
non-audit write-boundary scopes documented under the
[`anneal-bundled-oleans-v1` cache](#attested-anneal-bundled-oleans-v1-cache)
and
[`anneal-rustc-capture-v1` / `anneal-ws-nextest-archive-v1` caches](#attested-anneal-rustc-capture-v1-and-anneal-ws-nextest-archive-v1-caches)
sections.

## Keep `ci-core / gate` and `PR hygiene` required

- The `main` ruleset requires exactly two checks: `ci-core / gate`
  (`[tcb.caller] gate_check_name`), which replaces `all-jobs-succeed`, and
  `PR hygiene` from `anneal-pr-hygiene.yml`. Reject dropping either.
- `ci-core` replaces the retired `anneal.yml` -> `anneal-current.yml`.
  Keep requiring every base CI gate that workflow ran. `check_pr_hygiene.py`
  reads Git history, which `ci-core` checks lack, so `PR hygiene` runs it.
- `ci-core-pr.yml` passes `shadow_mode: false`, so pull-request runs execute
  check shards. Reject re-enabling shadow mode, and never accept a `ci-core`
  change as grounds to drop or weaken a base CI gate.
- `ci-core-pr.yml` cancels superseded PR runs on initial push attempts
  (`github.run_attempt == '1'`, keyed by `github.event.pull_request.number`)
  while isolating re-runs (`github.run_attempt != '1'`, including
  `ci-review-rerun.yml`) into a per-run-attempt group with
  `cancel-in-progress: false` so a delayed re-run of a superseded head cannot
  cancel the current head's run. `ci-core-trusted.yml` must not set
  `concurrency` (enforced by `ci_core_workflows.py`, since
  `ci-core verify-repo`'s `forbid_cancel_in_progress` only rejects literal
  boolean `true`), so `merge_group` and `main` `push` runs are never cancelled.
- `PR hygiene` is soft-blocking: a `Skip-pr-hygiene:` trailer on the PR's
  `HEAD` commit may waive named checks, as
  [`docs/contributing/scaffolding.md`](../../../docs/contributing/scaffolding.md)
  describes. Report each waiver so the Gate 5 approver can accept it, and reject
  one that hides a trust or soundness defect. The tree invariants
  `agents-budget` and `code-review-rules-parity` run in `ci-core`'s
  `skills-check` and are never waivable.
- `anneal-pr-hygiene.yml` holds only `contents: read` and
  `pull-requests: read` and runs `check_pr_hygiene.py` on every `opened`,
  `synchronize`, `reopened`, and `edited` pull-request event; only
  `merge_group` runs skip checkout and exit 0. Reject any fast path that
  reports success for a pull-request event without running the check.
- On a PR from a fork, before any checked-out code runs, the same job reads
  `ci/check_fork_approval.py` and `ci/checks.toml` from the base branch and
  runs the script with `python3 -I -B`; it fails unless a user in
  `[tcb].owner_user_ids` approved the head commit and no owner's latest
  review requests changes. Reject running either file from the PR's
  checkout, dropping `-I`, or skipping the step for any fork PR.

## SHA pinning

- Each caller pins its `joshlf/ci-core` reusable workflow to a full 40-char
  commit SHA. `[repo] trusted_engine_shas` in `ci/checks.toml` lists the
  engine workflow SHAs whose signed claims, images, and caches `ci-core`
  accepts; keep it in lockstep with the callers' pin.
- On every pin or `trusted_engine_shas` change, audit the engine source at the
  new SHA, the release-archive SHA-256 digests (`CORE_ARCHIVE_SHA256_*`) that
  the reusable workflows verify before running the engine binary, and the
  provenance of those archives.

## Least privilege

Every caller, and `anneal-pr-hygiene.yml`, sets workflow-level
`permissions: {}` and grants only these scopes to its single job:

| Workflow | Triggers | Job scopes |
| :--- | :--- | :--- |
| `ci-core-pr.yml` | `pull_request` | `actions`, `contents`, `packages`, `pull-requests`: `read` |
| `ci-core-trusted.yml` | `merge_group`, `push` to `main` | `actions`, `contents`, `pull-requests`: `read`; `packages`, `id-token`: `write` |
| `ci-review-signal.yml` | `pull_request_review` | `{}` |
| `ci-review-rerun.yml` | `workflow_run` of `CI Review Signal` | `actions`: `write`; `contents`, `pull-requests`: `read` |
| `anneal-pr-hygiene.yml` | `pull_request`, `merge_group` | `contents`, `pull-requests`: `read` |

- The pinned reusable workflows narrow these scopes per job. In
  `ci-core-trusted.yml`, only the `publish` job holds `packages: write` and
  `id-token: write`; `plan`, `build-images`, `execute`, and `gate` stay
  read-only. No reusable job uses `actions/checkout`.
- `ci-review-signal.yml` runs no code beyond `true` and uploads no artifacts.
  `ci-review-rerun.yml` consumes no artifacts and passes `workflow_run` fields
  to the engine only through `env:`, never by interpolation into `run:`.
- `anneal-pr-hygiene.yml` uses `pull-requests: read` only to list a fork
  PR's reviews for the owner-approval step. A job's scopes cannot vary by
  event, so `merge_group` runs hold the scope too but never use it.
- These scopes are the only exceptions, for these five workflows, to the base
  rules that keep `permissions: contents: read` on PR- and comment-triggered
  jobs and reserve write or OIDC scopes for release jobs in `release.yml`.
  Reject any broader or additional scope, and any job that runs PR-controlled
  code while holding a write or OIDC token.

## Gate integrity and `CODEOWNERS`

- `ci-core verify-repo` rejects sibling jobs and caller-job names that could
  spoof `ci-core / gate`. Never add a job whose check name could collide with
  it.
- `ci-core` requires an unoverridden recursive `/.github/**` rule owned by
  `[tcb.caller] codeowners` and checks that those owners dominate consumer-TCB
  paths under last-match-wins. Keep `.github/CODEOWNERS` rules free of
  backslashes, negations, and character classes.
- `.github/CODEOWNERS` owns paths with positive rules only, so it does not
  own all of `trusted/` and `ci/`. The human review
  [boundary](../../../docs/review-policy-design.md#human-review-boundary)
  lists what stays owned and what is candidate, and
  `ci/check_codeowners_boundary.py` enforces it. Never narrow owner coverage
  beyond that boundary without a PR that edits both `.github/CODEOWNERS` and
  that check's allowlist, updates the boundary list, and discloses the
  release as a policy relaxation. Reject releasing any path that an owned
  crate depends on, or any module that declares
  `-- anneal-trust-tier: vetted`. Reject vetting any Lean module besides
  `trusted/lean/Trusted.lean` while the `src/` trees of `rustc-capture` or
  `mir-ir` are unowned, and reject weakening that check unless the same PR
  makes receipts report a tier for capture code.
- `[tcb] non_tcb_workflows` is empty, so `ci-core` treats every workflow as
  TCB. Reject any entry: `ci-core` cannot prove that a workflow reads no
  secrets, uses no OIDC token, and spoofs no required check name. Reject
  additions to `non_tcb_subtrees` that would cover an Anneal-trusted surface.

## Sandboxing and environment

- Anneal checks in `ci/checks.toml` run under `sandbox = "nested_bwrap"`
  (`NestedBwrap`), except `anneal-clippy` and `anneal-cargo-boundary`, which
  run on `anneal-rust` under the default `Container` sandbox. `anneal-clippy`
  lints `cargo-anneal` and `cargo-anneal-tests` with locked dependencies
  (`tests/` crates may not declare build scripts or proc-macros, so no non-TCB
  repository code executes); `anneal-cargo-boundary` compiles `anneal-audit`
  with locked dependencies and inspects only Cargo manifests, metadata, and
  tree hygiene without invoking Lean or target code. Reject any other downgrade
  from `nested_bwrap`.
- `ci-core` starts every check from a cleared environment and drops all
  `GITHUB_*`, `ACTIONS_*`, and `RUNNER_*` keys from image and check `env`, so
  check commands never receive `ACTIONS_CACHE_URL`, `ACTIONS_RESULTS_URL`,
  `ACTIONS_RUNTIME_TOKEN`, or `GITHUB_TOKEN`. Keep that guarantee.

## Attested `miri-v1` cache and `anneal-audit-lite` provenance

- `[caches.miri-v1]` is a `public_cas` slot mounted at `/ci-cache/miri`,
  outside the checkout. Its key binds the `anneal-audit-lite` image manifest
  digest and `flake.nix`, `flake.lock`, `trusted/lean/lean-toolchain`,
  `trusted/lean/foundation-lock.json`, and
  `vendor/lean-miri/UPSTREAM_PIN.json`.
- `anneal-audit` builds on `anneal-audit-lite` using the version-pinned minimal
  stable Rust toolchain (`ci/pins/rust-toolchains.toml`, installed by
  SHA-256-pinned `rustup-init` with toolchain integrity resting on TLS to
  `static.rust-lang.org`, matching `anneal-rust`/`anneal-arm64`) and read-only
  image-baked crates vendored at `/opt/anneal-cargo-vendor` via
  `cargo vendor --locked --versioned-dirs` during the trusted image build (the
  same vendoring model as `anneal-tc`). Because `anneal-audit` runs unsandboxed
  Pass 1 `theory/` elaboration in the same check, it must never mount a
  writable, publishable Cargo cache slot such as `anneal-cargo-v1`. Reject
  mounting any Cargo cache on `anneal-audit` or adding other checks to
  `anneal-audit-lite`.
- Only the checkout-free `publish` job of `ci-core-trusted.yml` (on
  `merge_group` and `main` `push`) can push and keyless-sign `miri-v1` cache
  entries. Pull-request runs hold no `packages: write`.
- `anneal-audit` still verifies every restored `miri-v1` file against
  `UPSTREAM_PIN.json` and replays the vendored closure in the standalone
  kernel on every run, as described in
  [`docs/trust-model.md`](../../../docs/trust-model.md). Reject removing
  `miri-v1` key inputs, switching `miri-v1` to cross-image scope, or granting
  cache writes to PR-triggered runs.

## Attested `anneal-bundled-oleans-v1` cache

- `[caches.anneal-bundled-oleans-v1]` (`mount = "/ci-cache/bundled-oleans"`) and
  `[caches.anneal-bundled-oleans-base-v1]`
  (`mount = "/ci-cache/bundled-oleans-base"`) are `public_cas` slots mounted
  outside the checkout on `anneal-ws-test`, `anneal-installed-smoke`, and
  `anneal-dogfood-full` only (`anneal-audit` and release builds must never
  mount them). `anneal-bundled-oleans-v1`'s key binds the `anneal-tc` image
  manifest digest and `flake.nix`, `flake.lock`, `trusted/lean/**`,
  `theory/bundle-manifest.json`, `trusted/audit/SpecPreflight.lean`,
  `trusted/audit/TrustedBoundary.lean`, `trusted/audit/TrustedBoundary/**`,
  `trusted/audit/library-lock.json`,
  `trusted/cargo-anneal/src/trusted_bundle.rs`, `ci/anneal_ci_lib.py`,
  `ci/pack_omnibus_archive.sh`, `ci/prebuild_bundled_oleans.py`,
  `ci/run_anneal_check.sh`, and `ci/workflow_yaml.py`.
  `anneal-bundled-oleans-base-v1` is a partial `main`-base fallback slot keyed
  only on the `anneal-tc` image manifest digest, `flake.nix`, `flake.lock`,
  `trusted/lean/lean-toolchain`, `trusted/lean/foundation-lock.json`,
  `trusted/audit/library-lock.json`, and the same `ci/` prebuild scripts so
  source changes to bundled Lean files still hit clean upstream `.olean`s.
- Unlike `miri-v1` (whose sole mounting check is `anneal-audit` and whose
  restored `.olean` files are verified against `UPSTREAM_PIN.json` and
  kernel-replayed on every run), compiled auditor (`TrustedBoundary`,
  `SpecPreflight`), `Trusted.*`, and bundled `Anneal.*` `.olean` files have no
  in-repo `.olean` digest pin and are not re-elaborated or kernel-replayed on
  cache hit; `prebuild_bundled_oleans.py` (`--cache-dir`, `--base-cache-dir`)
  re-derives source, toolchain, `--lean-exec` wrapper (`lean-exec.sha256`),
  canonical flags, schema version, and sysroot digests fail-closed, validates
  `.olean` parts via `O_NOFOLLOW` + SHA-256 against each cache's own
  `manifest.json`, and on partial misses restores only topologically closed
  clean dependency cones (`part_sha256s` + recomputed `transitive_sha256`).
- Only the checkout-free `publish` job of `ci-core-trusted.yml` (on
  `merge_group` and `main` `push`) can push and keyless-sign cache entries
  (PR runs hold no `packages: write`), but `publish` signs whatever the
  mounting checks leave in `/ci-cache/bundled-oleans` and
  `/ci-cache/bundled-oleans-base`. Because `anneal-ws-test` executes the
  non-TCB workspace test suite in the same container after populating the
  slots, all code running inside `anneal-ws-test`, `anneal-installed-smoke`, or
  `anneal-dogfood-full` on `merge_group`/`main` runs is within both slots'
  write boundaries; because writer code outside a slot key (`tests/**`,
  `crates/**`, etc., and for `anneal-bundled-oleans-base-v1` also bundled Lean
  sources) is not hashed into the key, a published entry persists across later
  runs with matching key inputs even after the writing commit is reverted. Blast
  radius is confined to those three checks and excludes `anneal-audit` and
  releases (this is the explicit non-audit exception recorded in `AGENTS.md`).
- Reject removing key inputs (including `theory/bundle-manifest.json` or any
  `trusted/` input on `anneal-bundled-oleans-v1`, or toolchain/lock/script
  inputs on `anneal-bundled-oleans-base-v1`), mounting either slot on
  `anneal-audit` or release jobs, expanding the mounting check set beyond
  `anneal-ws-test`, `anneal-installed-smoke`, and `anneal-dogfood-full`,
  removing `--cache-dir`/`--base-cache-dir` checkout-overlap refusal, switching
  either slot to cross-image scope, or granting cache publication to
  PR-triggered runs.

## Attested `anneal-rustc-capture-v1` and `anneal-ws-nextest-archive-v1` caches

- `[caches.anneal-rustc-capture-v1]` (`mount = "/ci-cache/rustc-capture"`) is
  a `public_cas` `PerImage` slot mounted outside the checkout on
  `anneal-ws-test`, `anneal-installed-smoke`, and `anneal-dogfood-full` only
  (never `anneal-audit` or release builds). Its key binds the `anneal-tc` image
  manifest digest and `flake.nix`, `flake.lock`, `Cargo.toml`, `Cargo.lock`,
  `trusted/rustc-capture/**`, `ci/anneal_ci_lib.py`, `ci/run_anneal_check.sh`,
  `ci/workflow_yaml.py`, and `ci/ws_build_cache.py`.
- `[caches.anneal-ws-nextest-archive-v1]`
  (`mount = "/ci-cache/ws-nextest-archive"`) is a `public_cas` `PerImage` slot
  mounted outside the checkout exclusively on `anneal-ws-test` (never
  `anneal-audit`, `anneal-installed-smoke`, `anneal-dogfood-full`, or release
  builds). Its key binds the `anneal-tc` image manifest digest and `tier2`
  build inputs (`flake.nix`, `flake.lock`, `Cargo.toml`, `Cargo.lock`,
  `trusted/**`, `theory/bundle-manifest.json`, test crate `Cargo.toml`
  manifests, and the CI cache scripts) so `.config/nextest.toml`,
  `tests/**/*.rs`, and `theory/**/*.lean` remain `tier1_code`.
- Before restoring either artifact, `ci/ws_build_cache.py` refuses checkout
  overlap or symlinks, re-derives a fail-closed SHA-256 `input_digest` across
  all workspace manifests, `Cargo.lock`, `.config/nextest.toml`, workspace
  member Rust sources (including workspace member test crates and
  `tests/corpora`),
  build scripts, bundled Lean/theory sources, compiler/driver/nextest binaries,
  `RUSTFLAGS`, and Cargo config flags, verifies the cached payload via
  `O_NOFOLLOW` + exact byte length + SHA-256 (+ ELF header on Linux for
  `rustc-capture`, and single-pass tar inspection rejecting symlinks,
  hardlinks, path traversal, special files, and missing nextest metadata for
  `ws-nextest-archive`), and falls back cleanly to a full local build on any
  mismatch or corruption. `run_anneal_check.sh` unsets
  `ANNEAL_CI_RUSTC_CAPTURE_CACHE_DIR` and `ANNEAL_CI_WS_ARCHIVE_CACHE_DIR`
  before executing tests.
- Only the checkout-free `publish` job of `ci-core-trusted.yml` (on
  `merge_group` and `main` `push`) can push and keyless-sign cache entries (PR
  runs hold no `packages: write`); write boundaries and revert persistence match
  the non-audit `anneal-bundled-oleans-*` slots above, with blast radius
  confined to the mounting non-audit checks and strictly isolated from
  `anneal-audit` and releases.
- Reject removing key inputs, mounting either slot on `anneal-audit` or release
  jobs, expanding `anneal-ws-nextest-archive-v1` beyond `anneal-ws-test` or
  `anneal-rustc-capture-v1` beyond the three `anneal-tc` test checks, removing
  `O_NOFOLLOW`/digest/archive-member checks or checkout-overlap refusal,
  switching either slot to cross-image scope, or granting cache publication to
  PR-triggered runs.
