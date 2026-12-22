<!--
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-->

# ISA-Generic Verified Live Template Specialization (`experimental/isa-generic-live-jit`)

> [!NOTE]
> **Experimental incubator — not audited, not shipped.**
> Code in this directory is isolated from the root Cargo workspace, core
> verification gates, and release artifacts. See
> [experimental/README.md](../README.md) for incubator isolation rules.

## Scope

This experiment incubates an **ISA-generic proof core and proof-carrying
executable-slab specialization framework** for verified runtime template
specialization across `x86` / `x86_64`, `ARM` / `AArch64`, and `RISC-V`
(`RV32` / `RV64`).

Rather than duplicating a verifier per architecture or merging every ISA's
instruction syntax into one monolithic Lean inductive (which would exceed
`.olean` and `_sparseCasesOn` budgets), the framework factors into:

1. **One parametric Lean 4 soundness core**
   (`Experimental.IsaGenericLiveJit.Generic`) built on `Anneal.Hybrid` and
   `Anneal.Backend.CtxFact` over an opaque `PatchableIsa` interface.
2. **Isolated per-ISA cartridges** (bounded modules that never import sibling
   ISAs) plus typed patch-slot codecs, trap-window checks, CFI/unwind
   validation, and weak-memory-safe immutable slab publication.
3. **Fail-closed total fallback** to unmodified AOT native code whenever any
   runtime precondition, encoding bound, CFI check, or OS exec policy rejects a
   candidate specialization.

## Milestone 0 Contents (This Initial Slice)

Milestone 0 delivers the kernel-checked, zero-axiom Lean 4 generic core, an
incubated parametric `IsaCore` interface, a concrete RV64I instantiation
(`zc_validate_pow2`-shaped layout validation stencil), an automated module
hygiene/axiom audit, negative controls, and offline CI verification:

- `EXPERIMENT.toml`, `README.md`, `ci.sh`
- `tests/check_milestone0.py`: Offline stdlib verification of incubator layout,
  metadata, Lean namespace/hygiene invariants, and public-sink checks (run in
  hardened offline `bwrap` CI).
- `tests/verify_lean.py`: Local Lean 4 kernel verification harness building the
  dependency closure, checking all positive modules under the
  `Experimental.IsaGenericLiveJit.*` module hierarchy, verifying `Audit.lean`,
  enforcing `.olean` size budgets (`< 1.0 MiB`), and confirming every negative
  control under `lean/Neg/` fails typechecking.
- `lean/IsaCore/`: Incubated zero-`_unsafe_rec` parametric `IsaSpec`,
  `EffectTree`, `OpDesc`, `Outcome`, `HardwareRefinesSpec`, and
  `PrefixUniqueDecode` (`Experimental.IsaGenericLiveJit.IsaCore.*`).
- `lean/Generic.lean`: `PatchableIsa`,
  `imageSemFuel`/`imageSem`, `PatchSlotDesc`, `ssdaStep`,
  `slotsSortedDisjointAligned`, `patchAt`, `instantiateBytes`, `slotPairs`,
  `CertifiedStencil` (with `noDiv` and strengthened `antiVacuity` witnessing a
  non-`faultUB` entry state), `StencilSpec`, `liveJitCheck`, `liveJitGate`,
  `liveJitGate_sound`, `liveJitWithFallback_total_sound`,
  `liveJitWithFallback_total_sound_tagged`, `hwRunFuel_in_imageSemFuel`,
  `liveJitHardware_transfer`, and `liveJitHardware_transfer_unbounded` (all
  proved with `0` axioms, `0` `sorry`, `0` `._unsafe_rec`, and `0`
  `_sparseCasesOn`).
- `lean/Riscv.lean`: Stratified 5-constructor RV64I `PatchableIsa` cartridge
  (`andi`, `or_`, `sltiu`, `srli`, `ret`), `PrefixUniqueDecode`, `RiscvImm12`
  and `RiscvShamt` codecs, and the `sem_to_run` bridge.
- `lean/RiscvStencil.lean`: Concrete `zc_validate_pow2`-shaped
  `zcStencil : CertifiedStencil rv64`, end-to-end gate, fallback, and
  hardware-transfer specializations, positive gate acceptance and adversarial
  rejection theorems,
  and `zeros_image_uncertifiable` (axioms `⊆ {propext}`, `0` `sorry`, `0`
  `._unsafe_rec`, `0` `_sparseCasesOn`).
- `lean/Audit.lean`: Module-wide kernel metaprogram that fails closed if any
  declaration across Milestone 0 modules is a custom axiom, introduces
  `_sparseCasesOn` or `._unsafe_rec`, transitively uses `sorryAx`, or exceeds
  its module axiom ceiling.
- `lean/Neg/*.lean`: 12 negative controls verifying fail-closed rejection of
  exact and partial overlapping, misaligned, out-of-bounds, and unsorted slots,
  CFI header clobbering, missing `antiVacuity`, vacuous `sideCond`, vacuous
  `entryPre`, `noDiv` violation, and reversed refinement direction.

## Multi-Milestone Roadmap

Subsequent follow-up PRs within this experiment will incrementally build toward
full production readiness and maximum runtime/proof performance across all six
targets (`x86`, `x86_64`, `ARM`, `AArch64`, `RV32`, `RV64`):

1. **Milestone 0 (this PR):** Zero-axiom Lean 4 generic soundness core,
   incubated `IsaCore`, RV64I instantiation, kernel audit, and negative
   controls.
2. **Milestone 1:** `#![no_std] #![forbid(unsafe_code)]` generic Rust
   verification gate, `ANLJIT02` sidecar schema, typed `PatchSlotKind` codecs
   (including atomic paired slots, `AArch64` bitmask encoding, fixed-width
   `RISC-V` default + opt-in `RVC` compact stencils, and width-preserving
   `Thumb-2` `IT`-block checks), KCFI-aware trap scanning, and cross-ISA unit
   and adversarial negative-control tests.
3. **Milestone 2:** Per-ISA Lean cartridges (`x86_64`, `AArch64`, `ARM32`, and
   expanded `RISC-V`) wrapping existing decoders without modifying `theory/`,
   plus end-to-end `zerocopy` layout specialization proofs.
4. **Milestone 3:** Feature-gated OS runtime shims (batched immutable sealed
   `W^X`/MDWE slabs with adjacent `PF_R` literal pools under per-ISA reach
   bounds, ISA-exact instruction-cache coherency, `128 B`-aligned
   acquire/release epoch reclamation, and DWARF / leaf-or-abort unwind
   registration), native and QEMU differential parity tests, and runtime +
   proof-latency benchmarks.

## Graduation Target

Once the generic core, per-ISA cartridges, and safe-Rust gate mature and pass
full review, reusable ISA specifications and the universal soundness core are
intended to graduate into `theory/` and runtime tooling into `crates/` /
`tools/` in a dedicated PR that removes `experimental/isa-generic-live-jit/`.

## Local Reproduction

### Offline CI Check (runs in `bwrap` without network or Lean)

```sh
cd experimental/isa-generic-live-jit
./ci.sh
```

### Full Lean 4 Kernel Verification (local host with Lean v4.35.0)

```sh
python3 experimental/isa-generic-live-jit/tests/verify_lean.py
```

By default `verify_lean.py` builds the minimal `Trusted` / `Anneal.Hybrid` /
`Anneal.Backend.CtxFact` closure into a temporary directory (or reuses an
existing `--olean-cache DIR`), compiles all modules in
`experimental/isa-generic-live-jit/lean/`, runs `Audit.lean`, checks `.olean`
budgets (`< 1.0 MiB`), and verifies that all 12 negative controls fail
typechecking as expected. When `anneal-lean-run` is available on `PATH`, each
Lean invocation is wrapped in `anneal-lean-run --mode file`.
