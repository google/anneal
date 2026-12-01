<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Anneal Public Roadmap

This ledger summarizes Anneal's current public maturity across three clear
horizons. For exact machine-readable support on `main`, see
[`docs/generated/capabilities.json`](generated/capabilities.json) and the
live [recent changes feed](https://anneal.rs/recent-changes.md).

## Shipped on `main` (Stage 0 Alpha)

- **Pinned `rustc` MIR capture and Lean 4 kernel checking:** Deterministic
  transcription of `Runtime(PostCleanup)` MIR into Lean 4 (`v4.35.0`) with
  statement-origin separation, 3-axiom foundation lock (`Classical.choice`,
  `Quot.sound`, `propext`), and Receipt Schema v3 emission and offline diffing
  (`cargo anneal inspect --diff --no-regressions`).
- **Linux `ExecSeal` elaborator containment:** Default bubblewrap
  (`linux_bwrap`) and Landlock/seccomp (`linux_landlock_seccomp`) isolation for
  target Lean preflight, elaboration, and auditing, with fail-closed taint
  tracking (`--allow-*` flags recorded in receipts).
- **Profile v1 scalar verification:** Fixed-width signed/unsigned integers,
  `bool`, `unit`, control flow, loops, checked/wrapping `core::num` ops, and
  returning direct calls to non-generic intra-crate functions.
- **Bundled Pass-1 proof libraries:** Certificate-driven `Anneal.*` modules
  shipped with `cargo-anneal` (`Anneal.LinearArith`, `Anneal.BitTrieLrat`,
  `Anneal.AiPcc`, `Anneal.MirWp`, `Anneal.LoopInv`, `Anneal.ClassicalEm`,
  `Anneal.Firewall`, `Anneal.PTree`, `Anneal.SpineForce`, and Tarjan SCC
  sharding via `cargo anneal shard-plan`).
- **Out-of-tree extensibility & dogfood CI:** Custom specification models and
  witness checkers outside `trusted/`, plus continuous `google/zerocopy`
  dogfood verification and performance regression tracking.
- **Prebuilt `x86_64-unknown-linux-gnu` prereleases:** Commit-bound `crates.io`
  and GitHub Release packaging with SHA-256 verified omnibus archives.

## Experimental opt-in on `main`

- **Profile v2 memory & pointer subset (`--profile v2`):** Bounded caller
  memory supporting slices, raw pointers, `Box<T>`, `Vec<T>`, modeled `Drop`
  for `Box`/`Vec`, and modeled `core` contracts (`CoreCallOp` catalog in
  `capabilities.json`). Bodies mixing `&T` and `*const T` remain refused
  fail-closed until an aliasing model lands.
- **Independent external Lean kernel replay (`--allow-unpinned-lean`):**
  NDJSON proof-term export and replay through independent Lean kernels
  (`nanoda` and `con-ron`) for defense in depth against Lean kernel bugs.
- **Rust-syntax specification lowering (`tools/anneal-spec/`):** Experimental
  authoring tool translating Rust-like specification expressions into Lean
  `Spec.lean` modules.
- **Multi-language & interop bridges on `main`:** Early C/C++ frontend tooling
  (`tools/anneal-cpp/`), x86-64 ELF binary modeling (`Anneal.ElfX86`), and
  Aeneas safe/unsafe interop bridge (`docs/extending/aeneas-interop-bridge.md`).

## Target architecture (Stage 1 & Stage 2)

Maturity milestones are migrating from the original `google/zerocopy` tracking
issues
([Stage 0 `#4095`](https://github.com/google/zerocopy/issues/4095) ->
[Stage 1 `#4012`](https://github.com/google/zerocopy/issues/4012) ->
[Stage 2 `#4096`](https://github.com/google/zerocopy/issues/4096)) to
canonical `google/anneal` milestones:

- **Stage 1 (`stage1_audited`):** Independent audit of the four `trusted/`
  components, broader MIR-to-`lean-miri` / MiniRust correspondence coverage,
  complete two-surface review reporting (`Spec.lean` + receipt only), and
  exhaustive wildcard-match lints across `trusted/`.
- **Stage 2 (`stage2_hardened`):** Pointer aliasing semantics (Stacked/Tree
  Borrows alignment), broader `unsafe` Rust and external-dependency support,
  multi-platform prebuilt archives (`aarch64` Linux and macOS), and production
  CI assurance guarantees.
