<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# `cargo-anneal` CLI Reference

`cargo anneal` (also invocable directly as `cargo-anneal <COMMAND>`) manages
toolchain setup, starter scaffolding, formal verification, and offline Receipt
Schema v3 inspection. For a guided walkthrough, see the
[Quickstart](quickstart.md).

## Subcommands

| Subcommand | Purpose |
| :--- | :--- |
| `cargo anneal setup` | Install or reuse the pinned `x86_64` Linux omnibus toolchain archive (`--local-archive <path>`, `--clear-old`). |
| `cargo anneal init` | Scaffold `Spec.lean` and `Proof.lean` for a Cargo package (`--manifest-path`, `--proof-dir`, `--select`, `--profile v1\|v2`), or a self-contained runnable example (`--standalone`). |
| `cargo anneal verify` | Capture MIR and formally verify proofs via `--request`, `--manifest-path`, `--batch`, or `verify rustc`. |
| `cargo anneal inspect` | Validate Receipt Schema v3 JSON offline, compute the 6-axis assurance profile, diff receipts, or check retained artifacts. |
| `cargo anneal skill` | Print the bundled `cargo-anneal` `SKILL.md` (`list`, `cargo-anneal`, `spec-authoring`, `proof-scaling`, `boundary-audit`, or `--example [--profile v2]`). |
| `cargo anneal shard-plan` | Compute, write, or check a static-DAG `anneal-shards.json` plan. |

## Global options

- `--color auto|always|never` — Control ANSI color output on human-formatted
  streams (default: `auto`).
- `-q`, `--quiet` — Reduce human output to verdicts and mandatory security
  caveats (conflicts with `--verbose`).
- `-v`, `--verbose` — Show expanded details, timing, and phase progress
  (`inspect` keeps 12-char digests unless `--full-digests` is passed).
- `-Z <FEATURE>`, `--anneal-unstable <FEATURE>` — Enable an opt-in Anneal
  unstable feature (repeatable; pass `-Z help` to list registered features).

## Exit codes

| Exit code | Meaning |
| :---: | :--- |
| `0` | Verification passed (or `inspect` / `setup` / `init` / `skill` succeeded). |
| `1` | Verification failed (`proof_failed`, capture refusal, or `inspect` policy/invariant gate failure). |
| `2` | Operational, CLI argument, sandbox unavailability, or tool failure (`tool_failed`). |
| `3` | `verify --fast-check` completed elaboration (always unverified dev-only; never exits `0`). |

## Verification input modes (`cargo anneal verify`)

### 1. `--request <request.json>`

In `request.json`, each `source_root` resolves relative to the directory
containing the request file or to an existing out-of-tree directory, and
declared inputs must be clean relative regular-file paths inside their
canonicalized `source_root`.

- **Selected-unit scope (`UnitTheorem` / `UnitTheoremV2`):** Set `scope` to
  `{"kind": "selected_unit", "roots": ["module::function"]}` (with optional
  `"instantiations": [{"path": "module::generic", "args": ["usize"]}]` for
  explicit concrete monomorphizations, or `"roots": []` with a non-empty
  `"instantiations"` list when targeting only generic items). Returns
  `selected_unit_verified` (`[SCOPED]`).
- **Whole-crate scope (`CrateTheorem` / `CrateTheoremV2`):** Set `scope` to
  `{"kind": "crate"}`. Returns `crate_verified` (`[OK]` when untainted). Crate
  scope also accepts an optional `"excluded_traits"` list (or repeatable
  `--exclude-trait`) from the closed allowlist `core::fmt::Debug`,
  `core::fmt::Display`, and `core::error::Error`, excluding local impls of
  those traits only after proving them unreachable from all verified bodies
  (items containing `unsafe` code or inline assembly stay required) and
  disclosing them in Receipt v3 `excluded_items` and `assumptions`.
- **Proof sources and spec closure:** List the `specification` and `proof` Lean
  modules under `proof.sources`. Optionally set `proof.spec_closure` to a clean
  relative `spec-surface.golden.json` (or `<name>.spec-surface.golden.json`)
  path inside `proof.source_root` to verify a structured
  `Trusted.Framework.MirEnvelopeSpec` against
  `Trusted.Framework.{Crate,Unit}MirEnvelopeTheorem`. `verify` checks strict
  duplicate-free JSON on the root golden and every companion listed in
  `imported_spec_modules`, matches their reconstructed source lines and SHA-256
  digests byte-for-byte against the compiled `specification` modules,
  cross-checks `user_declarations` and `envelope_summary` against
  `TrustedBoundary`'s audited metadata, rejects non-empty `refutations` and
  fatal envelope warnings (`unsatisfiable_safety`, `vacuity_check_truncated`),
  and binds `spec_closure_sha256` into the receipt.

See [Supported Rust: Concrete instantiation paths][instantiation-paths] for
exact path resolution rules on `instantiations` and `--instantiate`.

### 2. `--manifest-path <Cargo.toml> --proof-dir <dir>`

For a Cargo crate with a single library or binary target and no required normal
or build dependencies (dev-dependencies and inactive optional dependencies are
ignored), `--manifest-path` constructs the request automatically. Supported
options:

- `--no-default-features`, `-F`/`--features <list>`, `--all-features`
- `--panic unwind|abort`
- `--overflow-checks` (captures with `-Coverflow-checks=yes`; selects Profile
  v2; see [Supported Rust](supported-rust.md#runtime-overflow-checks))
- `--exclude-trait <trait>`
- `--select <path>` and `--instantiate <JSON>`

#### Fail-closed Cargo configuration checks

`--manifest-path` fails closed on Cargo configuration that could alter how the
crate is compiled:

- Inside the package and its workspace (from the package directory up to the
  workspace root), a `.cargo/config` or `.cargo/config.toml` may contain only
  `[alias]`, `[term]`, `[doc]`, `[cargo-new]`, and `[future-incompat-report]`.
- Ancestor directories strictly above the workspace root and the active
  `$CARGO_HOME/config{,.toml}` fail closed on compilation, toolchain, and
  download overrides (`[build]`, `[target]`, `[profile]`, `[env]`, `[patch]`,
  `[http]`, `[install]`, and so on) while admitting `[net]`, `[registries]`,
  `[registry]`, and `[source]` so offline and vendored host setups keep
  working. Child `cargo metadata` processes are pinned to that exact inspected
  `$CARGO_HOME`.
- Package and workspace `Cargo.toml` manifests containing `[profile.*]`,
  `[patch.*]`, `[replace]`, `[lints]`, `[workspace.lints]`, `cargo-features`,
  `package.forced-target`, or `package.default-target` (or symlinked or
  unparseable manifests) are refused.
- A `rust-toolchain`, `rust-toolchain.toml`, or disallowed `.cargo/config*`
  file in the resolved ancestry of `$TMPDIR` is also refused.

If your ambient `~/.cargo/config.toml` configures global tools such as
`sccache`, `mold`, `lld`, or `jobs`, run with an isolated `CARGO_HOME` or write
an explicit `request.json`:

```sh
CARGO_HOME="$(mktemp -d)" cargo anneal verify \
  --manifest-path Cargo.toml --proof-dir proof
```

### 3. `verify rustc` (build-system integration)

Build systems such as Bazel or GN that already resolve crate inputs and Lean
module mappings can invoke `verify rustc` directly instead of writing a
`request.json` file:

```sh
cargo anneal verify rustc /path/to/src/lib.rs \
  --crate-name scalar --edition 2024 \
  --source-file /path/to/src/helper.rs \
  --spec-file Spec=/path/to/spec/Spec.lean \
  --proof-file Proof=/path/to/proof/Proof.lean \
  --spec-decl Spec:Spec.specs --theorem Proof:Proof.verify \
  --select module::function --artifacts /path/to/evidence
```

Pass `--spec-closure /path/to/spec-surface.golden.json` (with each imported
`specification` module's `<name>.spec-surface.golden.json` companion resolved
next to the root golden or as a sibling `<SpecFile>.spec-surface.golden.json`)
to select `Trusted.Framework.{Crate,Unit}MirEnvelopeTheorem`. `verify rustc`
dereferences symlinks when staging regular source files so symlinked runfiles
trees work directly, while rejecting special files and concurrent source edits.

## Output, artifacts, and resource controls

- `--receipt-out <path>` — Atomically write the canonical Receipt Schema v3
  JSON to `<path>` alongside human output on stdout.
- `--format human|json` — Emit human cards (default) or Receipt v3 JSON
  directly on stdout.
- `--artifacts <new-directory>` — Retain the captured Lean program, bound
  claim, and diagnostic evidence for proof development. Rejects an existing
  path or missing parent directory before verification starts.
- `--overwrite-artifacts` — Safely replace an earlier artifact directory that
  carries a `.cargo-anneal-artifacts` marker, contains no verification inputs
  or working directory, and holds only expected `verify` outputs. Previous
  `result.json`, `lean-lib/`, and `spec-surface.golden.json` files are removed
  before rerunning, and replacements are staged into a sibling directory before
  swapping.
- `--export-lean-lib` (requires `--artifacts <directory>`) — Atomically stages
  Door-1-verified target `.olean` files under `<artifacts>/lean-lib/` after
  target audit passes; omits authored `proof` `.olean`s on `proof_failed`
  (exit `1`, including deterministic `"heartbeat_limit_exceeded"` or
  `"recursion_depth_exceeded"` failures) and exports nothing on `tool_failed`
  (exit `2`).
- `--lean-memory-mb <MB>` — Set Lean's `-M<MB>` memory limit (`resolve-imports`
  enforces a `4096` MiB floor).
- `--max-inspector-output-bytes <BYTES>` — Maximum Lean inspector `result.json`
  size (`67108864` / `64 MiB` default, up to `1073741824` / `1 GiB`; raises
  child `RLIMIT_FSIZE` when set above `256 MiB`).
- `--child-timeout-secs <SECS>` — Wall-clock limit per Lean child process
  (`600` default, `1` to `86400`; not recorded in the receipt and does not
  taint it).
- **Parallel Lean workers:** By default, Lean compilation uses the smaller of
  available parallelism and a built-in cap. `ANNEAL_COMPILE_WORKERS=<n>`
  requests `n` workers (bounded by available parallelism; standalone NDJSON
  kernel verification with `con-ron` and `con-leche` remains hard-capped at `2`
  jobs). Worker count is also capped at one worker per `4096` MiB using the
  tighter of `ANNEAL_LEAN_RUN_MEM_MB=<MB>` and Linux cgroup v2 `memory.max`
  (minimum `1`).
- **`--no-default-features` when building `cargo-anneal`:** Building
  `cargo-anneal` itself with `--no-default-features` omits the `setup` feature
  and remote archive download support (`exocrate`), so pass explicit
  `--capture`, `--sysroot`, and `--lean` paths to `verify`. On
  `cargo anneal verify --manifest-path`, `--no-default-features` instead
  disables default features of the target crate being verified.

## Replay kernels, taint flags, and `--fast-check`

### Default replay and `--paranoid-quorum`

With the bundled Lean `v4.35.0` toolchain (and on unpinned Lean `v4.35.0+`
toolchains bundling `leanexport`, `nanoda_bin`, and `con-ron`), `cargo-anneal`
verifies proofs by default through the out-of-process Universal NDJSON
Comparator using `con-ron` (plus target audit in pinned mode, with `nanoda_bin`
substituting for `con-ron` under `--allow-sorry-in-proof`). Pass
`--paranoid-quorum` to cross-check with `con-ron`, `nanoda_bin`, `con-leche`,
and `lean4lean`.

### Uniform Flag-Driven Taint Law (`--allow-*`)

Passing any `--allow-*` relaxation flag prints a `TAINTED` warning banner on
stderr, records its sorted entry in Receipt v3 `taint_reasons` even on clean
runs, and switches passing status to `tainted_crate_verified` or
`tainted_selected_unit_verified`:

- `--allow-unpinned-lean` (requires explicit `--lean <path>`): adds
  `"unpinned_lean"`, dynamically discovers and hashes the minimal `Init.*` and
  `Std.*` sysroot import closure (`unpinned_lean` and `audit.unpinnedLean`),
  and marks `correspondence_provenance.applicable` as `false`.
- `--allow-unsandboxed-elaboration`: adds `"unsandboxed_elaboration"`, disables
  `ExecSeal` (`"elaboration_sandbox": "none"`), and retains
  `"hostile Lean elaborator effects"` in `deferred`.
- `--allow-sorry-in-proof`: adds `"sorry_in_proof"`, permits `sorry` strictly
  in authored `proof` modules outside Phase 1 (never in `specification`,
  `Model`, `Capture`, or `Expected` modules; `"spec-preflight"` enforces pure
  declarative syntax on `specification` modules), and records `sorry`-using
  declarations in `sorry_declarations`.
- `--allow-unstable-feature <NAME>` (repeat or comma-separate; no wildcards):
  adds `"unmodeled_unstable_features"`, admits the named unstable
  `#![feature(...)]` gates on a normal crate (never with `--stdlib-crate`), and
  records top-level `unstable_features` (`allowed`, `observed`,
  `incomplete_observed`). Compiler-internal features, `ergonomic_clones`, and
  `rustc_private` stay refused. Gate CI with
  `cargo anneal inspect --allowed-unstable-features <NAME,...>` and optionally
  `--forbid-incomplete-unstable-features`.
<!-- FIXME: Interim opt-in taint gate pending pinned sysroot `library/core`
     source-hash authentication in capture. -->
- `--allow-stdlib-crate`: adds `"unauthenticated_stdlib_crate"` and permits
  `compilation.stdlib_crate` in `--request` JSON or `--stdlib-crate` on
  `verify rustc` (cannot be combined with `--allow-unstable-feature`).

### Fast inner-loop iteration (`--fast-check`)

`--fast-check` runs capture, toolchain admission, specification preflight, and
full Lean elaboration while skipping stage `[6/6]` kernel replay and target
auditing. Because stage `[6/6]` is skipped, `--fast-check` keeps
elaboration-time Lean kernel typechecking (`-Ddebug.skipKernelTC=false`)
enabled on authored proofs so kernel-level proof errors still surface during
iteration. It always prints `TAINTED` / `UNVERIFIED_DEV_ONLY`, exits with code
`3` (never `0`), never emits Receipt v3 JSON, and fails closed if combined with
`--receipt-out`, `--timing-sidecar-out`, `--batch`, `--artifacts`,
`--overwrite-artifacts`, `--export-lean-lib`, `--paranoid-quorum`, or
`--format json`. Re-run without `--fast-check` to emit a verification receipt.

## Batch verification and timing sidecars

Pass `--timing-sidecar-out <path>` on a single-unit `verify` run to write
per-phase wall-clock timings (`phases_ms`), process cache-hit flags
(`cache_hits`), and spawned subprocess count (`subprocess_count`) to a separate
JSON file kept strictly outside Receipt Schema v3.

To verify multiple request units in one `cargo-anneal` process and amortize
read-only toolchain caches (`sysroot-consts`, `init_primitives`, and compiled
inspector modules) while keeping every unit's `Checker`, staging directory, and
Receipt v3 output isolated, pass
`--batch <manifest.json> [--batch-jobs <k>]` (default `1` worker):

```json
{
  "schema_version": 1,
  "units": [
    {
      "id": "unit_a",
      "request": "unit_a/request.json",
      "receipt_out": "out/unit_a.receipt.json",
      "timing_sidecar_out": "out/unit_a.timing.json",
      "artifacts": "out/unit_a-artifacts"
    }
  ]
}
```

Relative unit paths resolve against the canonicalized manifest directory.
`--batch` validates the entire manifest and checks all aliasing rules before
touching any file or running any unit (exiting `2` on validation errors). Each
unit runs independently, streaming `[<id>]`-prefixed stderr on completion; the
batch exits `0` only if every unit verifies, `2` if any unit hits a tool error,
or `1` if any unit fails verification. `--batch` conflicts with single-unit
inputs and outputs (`--request`, `--manifest-path`, `--receipt-out`,
`--timing-sidecar-out`, `--artifacts`, `--fast-check`, and `verify rustc`).

## Inspect receipts offline (`cargo anneal inspect`)

Run `cargo anneal inspect <receipt.json>` (or `-` for stdin; works under
`--no-default-features`) to validate Receipt Schema v3 cross-checks, compute
the 6-axis assurance profile, compare two receipts, or verify retained
artifacts:

- **Default fail-closed gating:** Bare `inspect` exits `1` on failed, tainted,
  or warn-mode unknown-field receipts (`exit 2` with `--unknown-fields deny`),
  and on receipts listing Anneal unstable features not explicitly admitted via
  `--allow-anneal-unstable=...`. Every alpha receipt currently lists the
  unstable capture and candidate Lean semantics it used (`capture_alpha`,
  `mir_ast`, `mir_semantics`, and, for envelope roots, `refinement`; see
  [`docs/unstable/`](unstable/README.md)), so pass
  `--allow-anneal-unstable=capture_alpha,mir_ast,mir_semantics,refinement` to
  accept them.
- **Policy flags:** `--require-untainted`, `--require-crate-scope`,
  `--require-containment`, `--require-kernel-replay <N>`,
  `--allowed-axioms <AXIOM,...>`, `--allowed-unstable-features <NAME,...>`,
  `--forbid-incomplete-unstable-features`.
- **Diffing (`--diff <BASE> <HEAD>`):** Compares two receipts; add
  `--no-regressions` to fail closed on Tier A assurance downgrades or
  `--require-unchanged-specs` to require identical specification digests.
- **Artifact digest verification:** `--verify-artifacts <DIR>` (and
  `--require-exact-artifacts`) checks retained source, capture, golden
  `spec-surface.golden.json` (plus companion goldens when
  `spec_closure_sha256` is present), and `capture/ffi_exports.json` digests.
- **Passive viewing & formatting:** Pass `--passive` to inspect receipts
  without status, taint, or warn-mode extension gating (structural invariant,
  artifact, and `--compare-ledger <FILE>` mismatches still exit `1`). Format
  output with `--format human|ledger|markdown|json`, `--section <SECTION>`,
  `--full-digests`, `--output <FILE>`, and `--max-receipt-bytes <BYTES>`
  (`64 MiB` default, up to `1 GiB`).

Note that `inspect` checks internal consistency and local digests offline and
does not cryptographically authenticate external receipts.

## Bundled agent skills (`cargo anneal skill`)

Run `cargo anneal skill` to print the bundled `cargo-anneal` `SKILL.md` without
setting up the Anneal toolchain:

- `cargo anneal skill list` — List bundled skills (`cargo-anneal`,
  `spec-authoring`, `proof-scaling`, `boundary-audit`).
- `cargo anneal skill <topic>` — Print a specific companion skill.
- `cargo anneal skill --example [--profile v2]` — Print a complete worked Rust,
  `request.json`, `Spec.lean`, and `Proof.lean` example.

[instantiation-paths]: supported-rust.md#concrete-instantiation-paths
