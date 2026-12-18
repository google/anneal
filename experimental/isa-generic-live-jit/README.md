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

## Milestone 1 Contents (`rust/` Safe Verification Gate)

Milestone 1 adds the zero-dependency `#![no_std] #![forbid(unsafe_code)]`
`ANLJIT02` verification gate and typed patch-slot codecs under `rust/`:

- `rust/Cargo.toml`: Standalone (`publish = false`, zero external `crates.io`
  dependencies) crate isolated from the root workspace.
- `rust/src/sidecar.rs`: 160-byte `ANLJIT02` header and 24-byte slot descriptor
  parsers enforcing `MAX_SLOTS_PER_STENCIL = 128`, reserved-byte zero checks,
  ShadowCallStack register checks, and the fail-closed ARM32 leaf/abort unwind
  policy (`ArmExidxLeafOnly` / `NoneOrAbort`).
- `rust/src/codecs.rs`: Pure, total, decode-after-encode verified codecs across
  all six ISAs (`X86Imm32`/`Imm64`/`Disp32`/`BlindedImm64Pair`/`Imm8Sx`/
  `Shift8`, `AArch64Bitmask13`/`MoveWide16`/`MoveWidePair`/`Imm12`/`Shift6`,
  `RiscvImm12`/`Shamt`/`Hi20Lo12Pair` + opt-in `RiscvRvcImm6`/`RiscvRvcShamt`,
  `Arm32ModImm12`/`Shift5`/`MovWT`, `Thumb2ModImm12`/`Thumb16LsrsImm5`/
  `Thumb2Shamt32Comp`/`Thumb2MovWT`, and `SlabRoPoolPtr64`/`SlabRoPoolPtr32`).
- `rust/src/profiles.rs`: Cross-ISA CFI/KCFI preamble verification (`endbr64`/
  `endbr32`, `bti c`/`paciasp` + `DW_CFA_AARCH64_negate_ra_state`, 4-byte
  aligned RISC-V KCFI), width-preserving Thumb-2 `IT`-block checks, Thumb-2
  dispatch pointer tagging (`entry | 1`), and ISA-exact trap-window scanning
  (excluding verified x86 KCFI tag bytes from false positives).
- `rust/src/gate.rs`: Two-phase zero-allocation `VerifiedSidecar::verify` and
  `VerifiedSidecar::instantiate`, segmented non-slot byte comparison,
  `zc_pow2_holes`, and per-ISA literal-pool reach checks.
- `rust/tests/gate_cross_isa.rs`: Positive oracle tests against compiled
  `clang-19` `zc_validate_pow2` and paired-constant byte vectors across all six
  ISA targets plus adversarial CFI, trap-window, IT-block, and reach controls.

## Multi-Milestone Roadmap

Subsequent follow-up PRs within this experiment will incrementally build toward
full production readiness and maximum runtime/proof performance across all six
targets (`x86`, `x86_64`, `ARM`, `AArch64`, `RV32`, `RV64`):

1. **Milestone 0 (landed):** Zero-axiom Lean 4 generic soundness core,
   incubated `IsaCore`, RV64I instantiation, kernel audit, and negative
   controls.
2. **Milestone 1 (landed):** `#![no_std] #![forbid(unsafe_code)]` generic Rust
   verification gate, `ANLJIT02` sidecar schema, typed `PatchSlotKind` codecs
   (including atomic paired slots, `AArch64` bitmask encoding, fixed-width
   `RISC-V` default + opt-in `RVC` compact stencils, and width-preserving
   `Thumb-2` `IT`-block checks), KCFI-aware trap scanning, and cross-ISA unit
   and adversarial negative-control tests.
3. **Milestone 2 (landed):** Isolated OS/architecture runtime shims
   (`runtime/`) — batched immutable sealed `W^X`/MDWE slabs with adjacent
   `PF_R` literal pools under per-ISA reach bounds, ISA-exact instruction-cache
   coherency, `128 B`-aligned acquire/release epoch reclamation, and DWARF /
   leaf-or-abort unwind registration.
4. **Milestone 3 (this PR):** Isolated per-ISA Lean 4 cartridges (`x86_64`,
   `AArch64`, `ARM32` alongside `RISC-V`) with concrete `zc_validate_pow2`
   `CertifiedStencil`s (zero sibling-ISA imports, `< 1.0 MiB` `.olean`s), live
   8-target cross-ISA QEMU differential parity testing, and native runtime and
   verification-gate microbenchmarks.

### Milestone 2 (`runtime/` — Isolated OS/Arch Runtime Shims)

- **`runtime/Cargo.toml` & `runtime/src/lib.rs`:** Standalone crate
  (`publish = false`, zero external `crates.io` deps) depending solely on the
  intra-slug `#![no_std]` `#![forbid(unsafe_code)]` verification gate (`rust/`),
  keeping all platform `unsafe` code cleanly isolated outside the verifier.
- **`runtime/src/slab.rs` (`SlabPublisher`):** Batched immutable split
  `[RX code][PF_R literal pool]` slab publication (`LinuxSealedMemfd` via
  `memfd_create` + `F_SEAL_WRITE|GROW|SHRINK|SEAL` + `MAP_SHARED | MAP_FIXED`
  inside a `PROT_NONE` reservation, with optional fresh anonymous `RW -> RX`
  degradation and per-ISA literal-pool reach checks before mapping).
- **`runtime/src/icache.rs` (`IcacheSyncProtocol`):** Per-ISA instruction-cache
  flushing (`CTR_EL0` `DC CVAU`/`IC IVAU`/`ISB` on AArch64,
  `__ARM_NR_cacheflush` on ARM32, `__NR_riscv_flush_icache` on RISC-V) paired
  with Linux `membarrier` (`MEMBARRIER_CMD_PRIVATE_EXPEDITED_SYNC_CORE`).
- **`runtime/src/unwind.rs` (`UnwindRegistrar`):** Fail-closed unwind policy
  enforcement (`Arm32LeafOrAbortGate` and `DwarfAbsptrRecord` `[CIE][FDE][0]`
  builder carrying `DW_EH_PE_absptr` and `DW_CFA_AARCH64_negate_ra_state`).
- **`runtime/src/epoch.rs` (`EpochReclaimer`):** `128 B`-aligned Acquire/Release
  `D1A_epoch_tls` reader quiescence slots and atomic `DispatchSlot` hot-swap
  reclamation barrier.
- **`runtime/tests/runtime_mdwe_and_dispatch.rs`:** Live Linux `x86_64`
  execution of 32 batched `zc_validate_pow2` stencils, split `[RX][PF_R]`
  RIP-relative tail jump under active `PR_SET_MDWE(PR_MDWE_REFUSE_EXEC_GAIN)`,
  8-thread `D1A_epoch_tls` hot-swap reclamation stress, and policy negative
  controls.

### Milestone 3 (Per-ISA Lean Cartridges, Live QEMU Parity, and Benchmarks)

- **`lean/X86_64.lean` & `lean/X86_64Stencil.lean`:** Variable-width (1–5 B)
  `x86_64` `PatchableIsa` cartridge (`PrefixUniqueDecode`, `X86Imm8Sx` /
  `X86Shift8`, `EffectTree.call (.writeMem ...)`, and `noTrapBytes` rejecting
  `syscall`/`sysenter`/`int 0x80`) paired with the exact 29-byte `clang-19 -O2`
  `zc_validate_pow2` `CertifiedStencil` (`int3_image_uncertifiable` negative
  boundary).
- **`lean/AArch64.lean` & `lean/AArch64Stencil.lean`:** Fixed-width 4-byte
  `AArch64` `PatchableIsa` cartridge (`AArch64Bitmask13` low-mask and
  `AArch64Shift6`, `noTrapWords` rejecting `SVC`/`HVC`/`SMC`/`BRK`/`HLT`)
  paired with the exact 36-byte `clang-19 -O2` `zc_validate_pow2`
  `CertifiedStencil` (`zeros_image_uncertifiable` negative boundary).
- **`lean/Arm32.lean` & `lean/Arm32Stencil.lean`:** Fixed-width 4-byte `ARM32`
  `PatchableIsa` cartridge (`Arm32ModImm12` / `Arm32Shift5`, `noTrapWords`
  rejecting `SVC`/`HVC`/`SMC`/`BKPT`/`HLT`) paired with the exact 32-byte
  predicated `clang-19 -O2` `zc_validate_pow2` `CertifiedStencil`
  (`udf_image_uncertifiable` negative boundary).
- **`lean/Audit.lean` & `tests/check_milestone0.py`:** Enforces module-wide
  hygiene across all 14 positive Lean modules (`0` custom axioms, `0`
  `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `_sparseCasesOn`,
  `0` `._unsafe_rec`, every `.olean < 1.0 MiB`) and statically forbids sibling
  ISA cartridge imports.
- **`runtime/examples/bench_and_emit.rs` & `tests/qemu_diff_and_bench.py`:**
  Zero-external-dependency stencil emitter, strict `W^X` static ELF64/ELF32
  harness, and live differential parity test across native `x86_64` and
  `qemu-{i386,aarch64,arm,riscv64,riscv32}` covering all 8 target encodings
  (`x86_64`, `x86_32`, `aarch64`, `arm32`, `thumb2`, `rv64`, `rv64c`, `rv32`;
  145 verified stencils, 24,360 live calls, 0 mismatches) alongside native
  `x86_64` gate, batched slab sealing, and hot-path call microbenchmarks.

## Graduation Target

Once the generic core, per-ISA cartridges, and safe-Rust gate mature and pass
full review, reusable ISA specifications and the universal soundness core are
intended to graduate into `theory/` and runtime tooling into `crates/` /
`tools/` in a dedicated PR that removes `experimental/isa-generic-live-jit/`.

## Local Reproduction

### Offline CI & Rust Gate Tests (`bwrap` and local `rustc`)

```sh
cd experimental/isa-generic-live-jit
./ci.sh
```

When `rustc` is on `PATH`, `./ci.sh` compiles and runs both
`rust/tests/gate_cross_isa.rs` and
`runtime/tests/runtime_mdwe_and_dispatch.rs` offline without network access.
You can also run via Cargo directly:

```sh
cargo test \
  --manifest-path experimental/isa-generic-live-jit/rust/Cargo.toml \
  --target-dir "${TMPDIR:-/tmp}/isa-generic-live-jit-target" \
  --offline
cargo test \
  --manifest-path experimental/isa-generic-live-jit/runtime/Cargo.toml \
  --target-dir "${TMPDIR:-/tmp}/isa-generic-live-jit-runtime-target" \
  --offline
```

### Cross-ISA Live QEMU Differential Parity & Native Benchmarks

```sh
python3 experimental/isa-generic-live-jit/tests/qemu_diff_and_bench.py \
  --require-all
```

Requires `rustc`, `llvm-mc-19`, `llvm-objcopy-19`, and QEMU user-mode emulators
(`qemu-{i386,aarch64,arm,riscv64,riscv32}`) on `PATH` (omit `--require-all` to
run whichever targets are installed on the local host).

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
