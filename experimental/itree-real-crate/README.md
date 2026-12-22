<!--
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-->

# Real-Crate Differential Aliasing & Tree Borrows Driver (`itree-real-crate`)

> [!NOTE]
> **Experimental incubator — not audited, not shipped.**
> This crate lives in `experimental/` outside Anneal's trusted computing base
> (`trusted/`) and root Cargo workspace. It introduces zero external crate
> dependencies and zero edits to core verification rules.

## Goal & Approach

Differential testing of Rust compiler optimizations against Miri helps catch
subtle aliasing and memory bugs before formal verification models them.
Previously, differential harnesses tested mostly self-contained synthetic
kernels. Applying the same checks to real crates such as `google/zerocopy` hits
three practical obstacles:

1. **Crate visibility & build-script environment:** Unsafe helpers inside a real
   crate are often `pub(crate)` or module-private (for example
   `zerocopy::pointer::inner::PtrInner::split_at_unchecked` takes
   `pub(crate)` `MetadataOf<T>`, and `zerocopy::layout::add_scaled_metadata` is
   private), and compiling crates directly requires Cargo's `CARGO_PKG_*`
   metadata and `build.rs` `--cfg`/`--check-cfg` directives.
2. **Independent aliasing oracle parity:** Miri's Tree Borrows implementation
   tracks aliasing with rules we want to mirror against Anneal's Lean Tree
   Borrows model (`Anneal.MiriTreeBorrows.{Model,Retag}`) without borrowing
   runtime pointer tags from Miri itself.
3. **Orthogonal failure classification & boundary-locked shrinking:** When
   `rustc`, Miri, and Lean disagree, tests must separate spatial pointer bounds,
   bit-validity errors, borrow-aliasing violations, recursive entry-validation
   deltas, and layout-randomization effects, while shrinking witnesses without
   erasing the `#[inline(never)]` optimization boundary.

This prototype provides an isolated four-part toolkit:

- **Two-mode real-crate driver (`src/ingest.rs`):** Compiles unmodified
  crates as an `rlib` for public APIs, or isolated temporary copies with an
  injected `#[cfg(anneal_harness)] #[path = "..."]` child module and
  `--check-cfg` / `build.rs` emulation for private items.
- **Programmatic `TbTrace.v1` & external `ShadowTb` bridge
  (`src/tb_recorder.rs`, `src/shadow_tb.rs`, `lean/ShadowTbRunner.lean`):**
  Emits events from a `no_std`-compatible recorder (`rawInherit` reuses parent
  tags, overflow emits `"truncated"`, mixed freeze maps and `> 1` concurrent
  live allocations fail closed as unsupported) and replays them via
  `Anneal.MiriTreeBorrows.{Model,Retag}` (simplified dealloc check; Miri stays
  authoritative).
- **Orthogonal classifier (`src/classify.rs`):** Extracts Miri's final UB
  block separately from `rustc -Zub-checks=yes` panics, rejecting non-UB exits
  as `ToolError` (note: guest `panic!`/`eprintln!` share stderr with both tools,
  leaving forged headers unisolated). Precedence: `ToolError` -> precondition
  UB -> Miri TB -> `UnsoundAccept` -> `O0 != O3` -> deltas -> `DegradedNoLean`
  / `Agree` (`Agree` requires executed Lean or `ShadowTb` corroboration).
- **Boundary-locked shrinking & telemetry (`src/shrink.rs`,
  `src/telemetry.rs`):** Locks `#[inline(never)]`, atomically writes `0o700`
  owner-verified `--quarantine-dir` bundles, and emits `mir_v2_tree_borrows`
  telemetry with `miri_tree_borrows` naming (`UNVERIFIED` / `stale` until Lean
  v2 & `ShadowTb` run on real crates, or `FAIL` on failure counters).

## CLI & Reproduction

```bash
# Pair miri-setup toolchain with ANNEAL_ITREE_TOOLCHAIN if multiple nightlies
# have miri installed sharing $HOME/.cache/miri
cargo +nightly-2026-05-31 miri setup
ANNEAL_ITREE_TOOLCHAIN=nightly-2026-05-31 \
  ZEROCOPY_CRATE_DIR=/path/to/zerocopy \
  ./experimental/itree-real-crate/run_local_verify.sh
cargo run --offline --locked --manifest-path experimental/itree-real-crate/Cargo.toml -- \
  probe-shadow-tb . <olean_dir>
cargo run --offline --locked --manifest-path experimental/itree-real-crate/Cargo.toml -- \
  probe-zerocopy /path/to/zerocopy [--quarantine-dir <private_dir>]
```

Key environment variables:
- `ZEROCOPY_CRATE_DIR`: Unmodified `google/zerocopy` checkout (`Cargo.toml`).
- `ANNEAL_SHADOW_TB_OLEAN_DIR`: Prebuilt `Retag.olean` root directory
  (`Anneal/MiriTreeBorrows/Retag.olean`).
- `ANNEAL_ITREE_TOOLCHAIN`: Override Rust toolchain (`nightly-2026-09-30` if
  Miri is present, else `nightly-2026-05-31`).
- `ANNEAL_ITREE_MIRI_SYSROOT`: Override Miri sysroot (`$HOME/.cache/miri`).
- `ANNEAL_LEAN_BIN`: Override Lean `v4.35.0` binary path.
- `ANNEAL_REAL_CRATE_CHILD_TIMEOUT_SECS`: Child timeout (default `120`s).
- `ANNEAL_EXP_REQUIRE_LOCAL_ORACLES=1`: Fail instead of skipping missing tools.

## CI vs. Local Verification

- **Offline sandbox CI (`./ci.sh`):** Runs lightweight static checks inside
  `ci/run_experimental_ci.py`'s networkless `bwrap` sandbox (required files,
  zero Cargo deps, `EXPERIMENT.toml` schema, Stage 0 & safety anchors). It
  does not execute `rustc`, Miri, Lean, or behavioral test fixtures.
- **Full local verification (`./run_local_verify.sh`):** Builds the
  `Anneal.MiriTreeBorrows.Retag` `.olean` closure when
  `ANNEAL_SHADOW_TB_OLEAN_DIR` is unset and runs Rust, Miri, Lean `v4.35.0`,
  and unmodified `zerocopy` checks:

```bash
# Offline isolation + bwrap CI check
python3 -B ci/check_experimental_isolation.py
python3 -B ci/run_experimental_ci.py --mode changed --base main

# Full local Rust + Miri + Lean ShadowTb + zerocopy public-API/seam suite
./experimental/itree-real-crate/run_local_verify.sh
```

## Graduation Target

Once validated, core two-mode ingestion, classification, boundary-locked
shrinking, and telemetry extensions graduate into `tests/itree_diff/` with zero
additions to `trusted/`.
