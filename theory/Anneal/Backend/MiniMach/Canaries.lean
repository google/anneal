-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.Backend.MiniMach

public section

/-!
# Positive and Negative Controls for `Anneal.Backend.MiniMach`
# (`Anneal.Backend.MiniMach.Canaries`)

Pass-1-pure (`prelude`, zero `sorryAx`, zero `._unsafe_rec`, zero
`_sparseCasesOn`, axioms `⊆ {propext}`) verification controls exercising:

1. **Multi-Iteration Cascading Branch Relaxation:** Uses a tight x86-64-shaped
   ISA (`shortJmp.maxPos := 5`, `shortBrIf.maxPos := 5`, `pcBias := 2`,
   `longJmp.byteLen := 5`, `longBrIf.byteLen := 6`) where block `1`'s short
   branch overflows first, widening by `+3` bytes and pushing block `0`'s
   previously in-range short branch over threshold so convergence requires
   **2 iterations**, reaches a fixed point, preserves exact `execMachFuel`
   execution, and round-trips its relaxed instructions through `x86VarLenCodec`.
2. **ISA-Exact Branch-Range Boundary Controls:** Verifies PC-base-aware and
   conditional-vs.-unconditional branch range checks for `x86_64Isa`,
   `aarch64Isa`, and `riscv64Isa` (rejecting backward `x86_64` `rel8`/`rel32`
   next-PC overflows, AArch64 `imm19<<2` `+1048576` forward overflow, and
   RISC-V `C.BEQZ` `+256` / `B`-type `+4096` conditional overflows).
3. **Prefix-Free Codec Round-Trip & Corruption Rejection:** Positive controls
   for both `x86VarLenCodec` (variable `2`/`3`/`5`/`6`-byte ops) and
   `aarch64FixedCodec` (`4`/`8`-byte ops); negative controls rejecting
   truncated/unknown opcodes.
4. **Multi-Format Relocations (`ELF64`, `Mach-O`, `COFF`):** Positive and
   negative controls for `R_X86_64_PC32`, `R_AARCH64_CALL26`,
   `R_AARCH64_ADR_PREL_PG_HI21`, asymmetric `R_RISCV_CALL_PLT`
   (`[-0x80000800, +0x7FFFF7FF]`), `ARM64_RELOC_PAGE21`, and
   `IMAGE_REL_ARM64_PAGEBASE_REL21`, signed two's-complement round-trip,
   little-endian slice extraction, and disjoint commutativity.
-/

namespace Anneal.Backend.MiniMach.Canaries

open Anneal.InitLemmas Anneal.Backend.MiniMach

/-! ## 1. Cascading 2-Iteration Branch Relaxation Canary -/

/-- Tight x86-64-shaped ISA (`shortJmp`/`shortBrIf` max forward offset `5`
from `srcOff + 2`) crafted so a 4-block cascade triggers widening across 2
iterations before reaching a fixed point. -/
@[expose] def cascadeIsa : IsaSpec where
  kind := .x86_64
  numPRegs := 16
  fixedInstBytes := 3
  shortJmp :=
    { byteLen := 2, pcBias := 2, minNeg := 5, maxPos := 5, dispAlign := 1 }
  longJmp :=
    { byteLen := 5, pcBias := 5, minNeg := 1024, maxPos := 1024
    , dispAlign := 1 }
  shortBrIf :=
    { byteLen := 2, pcBias := 2, minNeg := 5, maxPos := 5, dispAlign := 1 }
  longBrIf :=
    { byteLen := 6, pcBias := 6, minNeg := 1024, maxPos := 1024
    , dispAlign := 1 }
  hShortJmpLe := (nat_ble_iff 2 5).1 rfl
  hShortBrIfLe := (nat_ble_iff 2 6).1 rfl

/-- Four-block cascade program:
- Block `0` (`offset 0`): `brIf r0 2 .short_` (2B), `movImm r1 10` (3B) -> 5B
  (initially `pcBase = 2`, target block `2` at `7`: `fwd = 5 ≤ 5`, FITS!)
- Block `1` (`offset 5`): `jmp 3 .short_` (2B) -> 2B
  (initially `pcBase = 7`, target block `3` at `13`: `fwd = 6 > 5`, OVERFLOWS
  on iter 1 -> widens `2B -> 5B`!)
- Block `2` (`offset 7` -> `10`): `movImm r1 42` (3B), `ret r1` (3B) -> 6B
  (after iter 1, block `0`'s `brIf` has `fwd = 10 - 2 = 8 > 5`, OVERFLOWS on
  iter 2 -> widens `2B -> 6B`!)
- Block `3` (`offset 13` -> `16` -> `20`): `ret r1` (3B) -> 3B. -/
@[expose] def cascadeBlocks : List MachBlock :=
  [ { label := 0, ops := [.brIf 0 2 .short_, .movImm 1 10] }
  , { label := 1, ops := [.jmp 3 .short_] }
  , { label := 2, ops := [.movImm 1 42, .ret 1] }
  , { label := 3, ops := [.ret 1] } ]

@[expose] def cascadeProg : MachProg where
  isa := cascadeIsa
  form := .alloc
  entryBlock := 0
  blocks := cascadeBlocks

/-- Flattens all instructions across a list of `MachBlock`s. -/
@[expose] def flattenBlockOps : List MachBlock → List MachOp
  | [] => []
  | b :: rest => b.ops ++ flattenBlockOps rest

/-- Verifies the 2-iteration cascading widening, monotonicity, fixed-point
convergence, exact `allBranchesInRange`, semantic preservation, and
`x86VarLenCodec` round-trip on the relaxed cascade stream. -/
theorem canary_cascade_relaxation :
    let step1 := relaxStep cascadeIsa cascadeBlocks
    let relaxed := relaxProg cascadeProg
    let flatRelaxed := flattenBlockOps relaxed.blocks
    -- Initially out of range (block 1 overflows)
    allBranchesInRange cascadeIsa cascadeBlocks = false ∧
    -- After 1 step, block 0's branch was pushed over threshold (not yet fixed)
    anyShortBranchOutOfRange cascadeIsa step1 = true ∧
    totalBytes cascadeIsa cascadeBlocks = 16 ∧
    totalBytes cascadeIsa step1 = 19 ∧
    totalBytes cascadeIsa relaxed.blocks = 23 ∧
    -- Converges to fixed point with every branch in range
    anyShortBranchOutOfRange cascadeIsa relaxed.blocks = false ∧
    allBranchesInRange cascadeIsa relaxed.blocks = true ∧
    -- Relaxed cascade instructions round-trip losslessly through x86VarLenCodec
    decodeOps x86VarLenCodec (encodeOps x86VarLenCodec flatRelaxed) =
      some flatRelaxed ∧
    (encodeOps x86VarLenCodec flatRelaxed).length = 23 ∧
    -- Execution is bit-for-bit preserved on both taken (`r0 = 1`) and
    -- fallthrough (`r0 = 0`) paths
    execMachFuel cascadeProg.blocks 10
      { curLabel := 0, regs := fun r => if Nat.beq r 0 then 1 else 0 } =
      some 42 ∧
    execMachFuel relaxed.blocks 10
      { curLabel := 0, regs := fun r => if Nat.beq r 0 then 1 else 0 } =
      some 42 ∧
    execMachFuel cascadeProg.blocks 10
      { curLabel := 0, regs := fun _ => 0 } = some 10 ∧
    execMachFuel relaxed.blocks 10
      { curLabel := 0, regs := fun _ => 0 } = some 10 := by
  have hFix := relaxProg_reaches_fixpoint cascadeProg
  have hExec1 := relaxProg_preserves_exec cascadeProg 10
    { curLabel := 0, regs := fun r => if Nat.beq r 0 then 1 else 0 }
  have hExec0 := relaxProg_preserves_exec cascadeProg 10
    { curLabel := 0, regs := fun _ => 0 }
  refine ⟨rfl, rfl, rfl, rfl, rfl, hFix.1, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · rw [← hExec1]; rfl
  · rw [← hExec0]; rfl

/-! ## 2. Concrete ISA Branch-Range Boundary Controls -/

/-- Positive and negative PC-relative branch-range boundary controls across
`x86_64Isa`, `aarch64Isa`, and `riscv64Isa`. -/
theorem canary_isa_branch_range_bounds :
    -- x86-64: JMP rel8 at 127 -> 0 has rel8 = -129 (rejected); 126 -> 0 is -128
    branchSpecFits x86_64Isa.shortJmp 127 0 = false ∧
    branchSpecFits x86_64Isa.shortJmp 126 0 = true ∧
    branchSpecFits x86_64Isa.shortJmp 0 129 = true ∧
    branchSpecFits x86_64Isa.shortJmp 0 130 = false ∧
    -- x86-64: JMP rel32 at 2^31 - 1 -> 0 has rel32 = -2^31 - 4 (rejected)
    branchSpecFits x86_64Isa.longJmp 2147483647 0 = false ∧
    branchSpecFits x86_64Isa.longJmp 2147483643 0 = true ∧
    -- AArch64: B.cond imm19<<2 is [-1048576, +1048572], 4-byte aligned
    branchSpecFits aarch64Isa.shortBrIf 0 1048576 = false ∧
    branchSpecFits aarch64Isa.shortBrIf 0 1048572 = true ∧
    branchSpecFits aarch64Isa.shortBrIf 1048576 0 = true ∧
    branchSpecFits aarch64Isa.shortBrIf 0 2 = false ∧
    -- AArch64: B imm26<<2 is [-134217728, +134217724], 4-byte aligned
    branchSpecFits aarch64Isa.shortJmp 0 134217728 = false ∧
    branchSpecFits aarch64Isa.shortJmp 0 134217724 = true ∧
    -- RISC-V 64: C.BEQZ is [-256, +254], B-type is [-4096, +4094], C.J is 2046
    branchSpecFits riscv64Isa.shortBrIf 0 256 = false ∧
    branchSpecFits riscv64Isa.shortBrIf 0 254 = true ∧
    branchSpecFits riscv64Isa.longBrIf 0 4096 = false ∧
    branchSpecFits riscv64Isa.longBrIf 0 4094 = true ∧
    branchSpecFits riscv64Isa.shortJmp 0 2046 = true ∧
    branchSpecFits riscv64Isa.shortJmp 0 2048 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl⟩

/-! ## 3. Prefix-Free Variable-Length & Fixed-Width Codec Canaries -/

@[expose] def sampleMachOps : List MachOp :=
  [ .nop
  , .movImm 1 7
  , .addReg 2 1 1
  , .brIf 2 3 .short_
  , .brIf 2 5 .long_
  , .jmp 4 .long_
  , .ret 2 ]

theorem canary_codec_roundtrip_and_negative :
    decodeOps x86VarLenCodec (encodeOps x86VarLenCodec sampleMachOps) =
      some sampleMachOps ∧
    (encodeOps x86VarLenCodec sampleMachOps).length =
      opsBytes x86_64Isa sampleMachOps ∧
    decodeOps aarch64FixedCodec (encodeOps aarch64FixedCodec sampleMachOps) =
      some sampleMachOps ∧
    (encodeOps aarch64FixedCodec sampleMachOps).length =
      opsBytes aarch64Isa sampleMachOps ∧
    -- Negative controls: unknown opcode byte and truncated stream rejected
    decodeOps x86VarLenCodec [0xFF, 0x00] = none ∧
    decodeOps x86VarLenCodec [0xE9, 0x01, 0x00] = none ∧
    decodeOps x86VarLenCodec [0x0F, 0x85, 0x01, 0x02, 0x00] = none ∧
    decodeOps aarch64FixedCodec [0x17, 0x01, 0x00, 0x00] = none := by
  have hWfX86 : AllWfOps x86VarLenCodec.wfOp sampleMachOps :=
    ⟨True.intro, ⟨(nat_blt_iff 1 16).1 rfl, (nat_blt_iff 7 256).1 rfl⟩,
     ⟨(nat_blt_iff 2 16).1 rfl, (nat_blt_iff 1 16).1 rfl, (nat_blt_iff 1 16).1 rfl⟩,
     ⟨(nat_blt_iff 2 16).1 rfl, (nat_blt_iff 3 16).1 rfl⟩,
     ⟨(nat_blt_iff 2 16).1 rfl, (nat_blt_iff 5 256).1 rfl⟩,
     (nat_blt_iff 4 256).1 rfl,
     (nat_blt_iff 2 16).1 rfl, True.intro⟩
  have hWfArm : AllWfOps aarch64FixedCodec.wfOp sampleMachOps :=
    ⟨True.intro, ⟨(nat_blt_iff 1 31).1 rfl, (nat_blt_iff 7 256).1 rfl⟩,
     ⟨(nat_blt_iff 2 31).1 rfl, (nat_blt_iff 1 31).1 rfl, (nat_blt_iff 1 31).1 rfl⟩,
     ⟨(nat_blt_iff 2 31).1 rfl, (nat_blt_iff 3 256).1 rfl⟩,
     ⟨(nat_blt_iff 2 31).1 rfl, (nat_blt_iff 5 256).1 rfl⟩,
     (nat_blt_iff 4 256).1 rfl,
     (nat_blt_iff 2 31).1 rfl, True.intro⟩
  exact
    ⟨decodeOps_encodeOps_roundtrip x86VarLenCodec sampleMachOps hWfX86,
     encodeOps_len_eq_opsBytes x86VarLenCodec sampleMachOps hWfX86,
     decodeOps_encodeOps_roundtrip aarch64FixedCodec sampleMachOps hWfArm,
     encodeOps_len_eq_opsBytes aarch64FixedCodec sampleMachOps hWfArm,
     rfl, rfl, rfl, rfl⟩

/-! ## 4. Multi-Format Relocation Range, Patching & Commutativity Canaries -/

@[expose] def sampleReloc1 : RelocRecord where
  kind := .elfX86Pc32
  offset := 4
  payload := 0x12345678

@[expose] def sampleReloc2 : RelocRecord where
  kind := .coffArm64PagebaseRel21
  offset := 12
  payload := 0x000ABCDE

@[expose] def sampleRelocOverlap : RelocRecord where
  kind := .machoArm64Branch26
  offset := 6
  payload := 0x00000010

theorem canary_reloc_controls :
    let dNegPage : SignedDelta := { isNeg := true, mag := 5 }
    let dOobPage : SignedDelta := { isNeg := false, mag := halfRange21 }
    let dOobBr26 : SignedDelta := { isNeg := true, mag := halfRange26 + 1 }
    let dRiscvCallMaxPos : SignedDelta := { isNeg := false, mag := 0x7FFFF7FF }
    let dRiscvCallOobPos : SignedDelta := { isNeg := false, mag := 0x7FFFF800 }
    let dRiscvCallMaxNeg : SignedDelta := { isNeg := true, mag := 0x80000800 }
    let dRiscvCallOobNeg : SignedDelta := { isNeg := true, mag := 0x80000801 }
    let img0 : ByteImage := fun _ => 0xAA
    -- Positive: 21-bit page delta round-trip (COFF/ELF/Mach-O)
    fitsRelocKind .coffArm64PagebaseRel21 dNegPage = true ∧
    fitsRelocKind .machoArm64Page21 dNegPage = true ∧
    fitsRelocKind .elfAarch64AdrPrelPgHi21 dNegPage = true ∧
    decodeTwosComp halfRange21 (encodeTwosComp halfRange21 dNegPage) = dNegPage ∧
    pageDelta 0x5000 0x2080 = { isNeg := true, mag := 3 } ∧
    -- Unit-explicit helpers: 4-byte branch26Delta and +0x800 riscvHi20Delta
    branch26Delta 0x1000 0x1010 = some { isNeg := false, mag := 4 } ∧
    branch26Delta 0x1000 0x1002 = none ∧
    riscvHi20Delta 0x1000 0x1800 = { isNeg := false, mag := 1 } ∧
    riscvHi20Delta 0x2000 0x1800 = { isNeg := false, mag := 0 } ∧
    riscvHi20Delta 0x2000 0x17FF = { isNeg := true, mag := 1 } ∧
    -- Asymmetric R_RISCV_CALL_PLT bounds [-0x80000800, +0x7FFFF7FF]
    RelocKind.signedHalfRange .elfRiscvCallPlt = none ∧
    fitsRelocKind .elfRiscvCallPlt dRiscvCallMaxPos = true ∧
    fitsRelocKind .elfRiscvCallPlt dRiscvCallOobPos = false ∧
    fitsRelocKind .elfRiscvCallPlt dRiscvCallMaxNeg = true ∧
    fitsRelocKind .elfRiscvCallPlt dRiscvCallOobNeg = false ∧
    -- Positive: little-endian 4-byte patch/extract round-trip and preservation
    extractSlice (applyReloc img0 sampleReloc1) 4 4 = 0x12345678 ∧
    applyReloc img0 sampleReloc1 0 = 0xAA ∧
    -- Positive: disjoint relocations accepted and commute
    relocsDisjoint [sampleReloc1, sampleReloc2] = true ∧
    relocInBounds 16 sampleReloc1 = true ∧
    relocInBounds 16 sampleReloc2 = true ∧
    (∀ i, applyReloc (applyReloc img0 sampleReloc1) sampleReloc2 i =
          applyReloc (applyReloc img0 sampleReloc2) sampleReloc1 i) ∧
    -- Negative: out-of-range deltas, out-of-bounds, and overlaps rejected
    fitsRelocKind .coffArm64PagebaseRel21 dOobPage = false ∧
    fitsRelocKind .elfAarch64Call26 dOobBr26 = false ∧
    relocInBounds 14 sampleReloc2 = false ∧
    relocsDisjoint [sampleReloc1, sampleRelocOverlap] = false := by
  have hRt := decode_encode_twosComp_roundtrip halfRange21
    { isNeg := true, mag := 5 } rfl
  have hExt := extractSlice_patchSlice_roundtrip 4 (fun _ => 0xAA) 4 0x12345678
  have hComm : ∀ i,
      applyReloc (applyReloc (fun _ => 0xAA) sampleReloc1) sampleReloc2 i =
        applyReloc (applyReloc (fun _ => 0xAA) sampleReloc2) sampleReloc1 i :=
    applyReloc_disjoint_commute (fun _ => 0xAA) sampleReloc1 sampleReloc2 rfl
  exact
    ⟨rfl, rfl, rfl, hRt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, hExt, rfl, rfl, rfl, rfl, hComm, rfl, rfl, rfl, rfl⟩

end Anneal.Backend.MiniMach.Canaries

end
