<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Comparing Anneal with Peer Rust Verification Tools

Anneal is designed to complement—not replace—`rustc`, LLVM, and existing Rust
testing and verification tools. Every tool in the Rust assurance ecosystem
occupies a distinct point in the trade-off space between automation, trusted
computing base (TCB) size, source invasiveness, and `unsafe` Rust coverage.

Use this guide alongside the [alpha guide](../alpha.md) and
[`docs/generated/capabilities.json`](../generated/capabilities.json) to pick
the right tool for your crate today.

## Side-by-side overview

| Verification Axis | **Anneal** *(Stage 0 Alpha)* | **Miri** | **Kani** | **Verus** | **Creusot** | **Aeneas** | **Flux** |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Method & Target** | Captures `rustc` MIR and checks unbounded functional & UB proofs in Lean 4's kernel. | Dynamic MIR interpreter checking UB on concrete test inputs. | Bounded model checking (CBMC / SAT-SMT) over MIR with unwind bounds. | Source-level deductive verification via SMT (Z3) over `verus!{}` Rust subset. | Translates safe/annotated Rust MIR to Why3/Coma for SMT provers. | Translates safe Rust MIR (Charon) into pure functional Lean/Coq/F* terms via borrow elimination. | Liquid refinement types integrated into Rust type-checking via SMT. |
| **Spec Syntax & Crate Impact** | Out-of-line Lean `Spec.lean` (`tools/anneal-spec/` lowering); zero MSRV impact on unmodified Rust source. | Zero annotations; runs existing `cargo test` suites. | Lightweight `#[kani::proof]` harnesses alongside crate. | Invasive `verus!{}` DSL blocks and custom toolchain (high expressivity). | `#[requires]` / `#[ensures]` attributes (`creusot-contracts`). | Unmodified safe Rust translated to functional code; specs written in Lean/Coq/F*. | Refinement attributes (`#[flux::sig(...)]`) on Rust signatures. |
| **TCB & Checker Philosophy** | Small Lean 4 `Init`-only kernel + pinned `rustc` MIR capture + OS sandbox (`ExecSeal`); AI-authored proofs checked mechanically. | Dynamic interpreter (testing oracle, not an all-inputs soundness proof). | `rustc` MIR -> CBMC -> SAT/SMT solver (larger TCB, high automation). | Custom Verus frontend + Z3 SMT solver (no external proof-certificate replay). | Creusot + Why3 + SMT solvers (Alt-Ergo/Z3/CVC5). | Charon + Aeneas translator + Lean/Coq/F* kernel (no SMT in TCB). | `rustc` + Flux + Z3 liquid-type solver. |
| **`unsafe` & Pointer Aliasing Today** | **Profile v1:** scalar only. **Profile v2 (experimental):** slices, raw pointers, `Box`/`Vec`; **no Stacked/Tree Borrows aliasing model yet** (refuses mixed `&T` + `*const T`). | **Strongest dynamic UB oracle** (Stacked & Tree Borrows, provenance, concurrency). | Strong on bounded raw-pointer & slice arithmetic (`unsafe` supported). | Strongest mature Rust `unsafe` + ghost-permission (`PPtr`) verification today. | Focused primarily on safe Rust & interior-mutability contracts (`Ghost`). | Focused on safe Rust (borrow-checked functional translation); composes with Anneal for `unsafe` leaves. | Focused on safe Rust invariants (bounds, liquid refinements). |
| **When to Pick Peer Tool Over Anneal Today** | Pick Anneal when you want small-TCB kernel-checked proofs of `unsafe` leaf code without rewriting into a DSL (and accept Stage-0 alpha scope). | **Always run Miri first** for fast zero-effort UB testing on arbitrary Rust crates and aliasing checks. | Pick Kani for push-button bounded verification of existing crates with external deps or complex `unsafe` without writing Lean proofs. | Pick Verus today for production-scale verified systems code needing mature `unsafe`/concurrency/aliasing support now. | Pick Creusot for high-automation SMT proofs of safe Rust algorithms with ergonomic Rust-side contracts. | Pick Aeneas for ergonomic functional verification of safe Rust data structures (pair with Anneal at `unsafe` boundaries). | Pick Flux for lightweight, fast, type-level refinement checks integrated tightly into safe Rust ergonomics. |

## Choosing the right tool for your workload

### Start with Miri for every `unsafe` crate

Miri requires zero specifications, supports arbitrary external dependencies,
and checks Stacked Borrows, Tree Borrows, pointer provenance, alignment, and
data races dynamically across your existing test suite. Anneal itself grounds
its MIR semantics against upstream Miri and `lean-miri`; Miri should always be
your first line of defense before investing in formal proofs.

### Choose Kani for push-button bounded checks

Kani excels when you want automated bug finding or bounded exhaustion over
existing Rust crates—including crates with `crates.io` dependencies or complex
`unsafe` pointer manipulation—without maintaining Lean proof files. Kani trades
unbounded generality and a minimal proof-checking kernel for fast, low-effort
automation.

### Choose Verus for mature production `unsafe` verification today

Verus has a mature linear-ghost and permission model (`PPtr`, tracked tokens,
concurrency, and large verified systems codebases). If you are building a
verified systems component from scratch and can adopt the `verus!{}` syntax and
toolchain today, Verus covers far more real-world `unsafe` and concurrency
surface than Stage-0 Anneal.

### Choose Creusot, Aeneas, or Flux for safe Rust

- **Creusot** provides high-automation deductive proofs over safe Rust with
  concise Rust-side contract attributes.
- **Aeneas** translates borrow-checked safe Rust into clean pure functional
  Lean/Coq/F* code without an SMT solver in the TCB. Anneal and Aeneas are
  explicitly complementary: Aeneas handles safe Rust ergonomics while Anneal
  verifies `unsafe` leaf functions; see
  [`docs/extending/aeneas-interop-bridge.md`](../extending/aeneas-interop-bridge.md).
- **Flux** brings fast liquid refinement types directly into Rust function
  signatures for bounds, indexing, and safe-Rust invariants.

### Where Anneal fits

Anneal targets a specific niche: **kernel-checked, unbounded proofs of
unmodified Rust (especially `unsafe` leaf code) with a small proof-checking
TCB**, where AI agents can do the heavy lifting of Lean 4 proof construction
while Lean's kernel and Anneal's receipt audit reject flawed proofs
mechanically. Anneal never requires downstream crates to change their MSRV or
rewrite production code into a verification DSL. Because Anneal is currently
Stage 0 Alpha, verify your crate's exact constructs against the
[alpha guide](../alpha.md) and
[`capabilities.json`](../generated/capabilities.json) before committing to an
integration.
