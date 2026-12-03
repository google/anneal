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
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.IsaCore.Core

public section

/-!
# License-Clean RISC-V 64 ISA Specification (`Anneal.IsaCore.Riscv64`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) clean-room
`RV64IMA` + `RVC` architectural slice over `Anneal.IsaCore.Core`:

1. **Hardwired `x0` Zero Register (`RvRegs`, `rvReadReg`, `rvWriteReg`,
   `rvWriteReg_x0_invariant`):** Enforces `x0 = 0` on all reads and writes.
2. **Stratified `RvInsn` (`19` constructors across 4 families):** Covers
   32-bit `RV64I` base ALU (`addi`, `add`, `sub`, `xor`, `or`, `and`), 16-bit
   compressed `RVC` (`cNop`, `cAddi`, `cMv`, `cAdd`, `cJr`), 64-bit load/store
   (`ld`, `sd`), and `A`-extension atomics plus fences (`lrD`, `scD`,
   `amoaddD`, `amoswapD`, `fence`, `fenceI`).
3. **Mixed 16/32-Bit Little-Endian Decoder & Prefix Uniqueness (`decodeRv`,
   `decodeRv_prefixUnique`):** Distinguishes 16-bit `RVC` (`b0 % 4 ≠ 3`,
   `len = 2`) from 32-bit `RV64IMA` (`b0 % 4 = 3`, `len = 4`) via `lenCascade5`
   and proves `PrefixUniqueDecode` in one step.
4. **Effect-Tree & Flat-Step Equivalence (`evalRvTree`, `riscv64IsaSpec`,
   `rv_descCoherent`, `evalRvAmoAddFlat_eq_runEffectTree`,
   `evalRvScFlat_eq_runEffectTree`):** Proves zero-gap equivalence between
   `EffectTree` traces and flat sequential execution.
-/

namespace Anneal.IsaCore.Riscv64

open Anneal.InitLemmas Anneal.IsaCore

/-! ## 1. Architectural Register File and `x0` Zero Invariant -/

/-- RISC-V 64 register file (`x0..x31` + `pc`). -/
structure RvRegs where
  gprs : Nat → Nat
  pc : Nat

/-- Reads register `r` with `x0` hardwired to `0`. -/
@[expose] def rvReadReg (s : RvRegs) (r : Nat) : Nat :=
  if Nat.beq r 0 then 0 else word64 (s.gprs r)

/-- Writes register `r`, silently discarding writes to `x0`. -/
@[expose] def rvWriteReg (s : RvRegs) (r v : Nat) : RvRegs :=
  if Nat.beq r 0 then s
  else
    { s with
      gprs := fun r' =>
        match Nat.beq r' r with
        | true => word64 v
        | false => s.gprs r' }

theorem rvWriteReg_x0_invariant (s : RvRegs) (v : Nat) :
    rvReadReg (rvWriteReg s 0 v) 0 = 0 := rfl

@[expose] def rvAdvancePc (s : RvRegs) (step : Nat) : RvRegs :=
  { s with pc := word64 (s.pc + step) }

/-! ## 2. Stratified `RvInsn` AST and Flat `OpDesc` Table -/

/-- Stratified `RV64IMA` + `RVC` instruction slice (`19` constructors across 4
families, zero `_sparseCasesOn`). -/
inductive RvInsn where
  | addi (rd rs1 imm12 : Nat)
  | add (rd rs1 rs2 : Nat)
  | sub (rd rs1 rs2 : Nat)
  | xor (rd rs1 rs2 : Nat)
  | or (rd rs1 rs2 : Nat)
  | and (rd rs1 rs2 : Nat)
  | cNop
  | cAddi (rd imm6 : Nat)
  | cMv (rd rs2 : Nat)
  | cAdd (rd rs2 : Nat)
  | cJr (rs1 : Nat)
  | ld (rd rs1 imm12 : Nat)
  | sd (rs2 rs1 imm12 : Nat)
  | lrD (rd rs1 : Nat) (ord : MemOrd)
  | scD (rd rs2 rs1 : Nat) (ord : MemOrd)
  | amoaddD (rd rs2 rs1 : Nat) (ord : MemOrd)
  | amoswapD (rd rs2 rs1 : Nat) (ord : MemOrd)
  | fence (ord : MemOrd)
  | fenceI

@[expose] def rvFamilyOf : RvInsn → FamilyId
  | .addi _ _ _ => .baseAlu
  | .add _ _ _ => .baseAlu
  | .sub _ _ _ => .baseAlu
  | .xor _ _ _ => .baseAlu
  | .or _ _ _ => .baseAlu
  | .and _ _ _ => .baseAlu
  | .cNop => .baseAlu
  | .cAddi _ _ => .baseAlu
  | .cMv _ _ => .baseAlu
  | .cAdd _ _ => .baseAlu
  | .cJr _ => .controlFlow
  | .ld _ _ _ => .memLoadStore
  | .sd _ _ _ => .memLoadStore
  | .lrD _ _ _ => .atomics
  | .scD _ _ _ _ => .atomics
  | .amoaddD _ _ _ _ => .atomics
  | .amoswapD _ _ _ _ => .atomics
  | .fence _ => .atomics
  | .fenceI => .atomics

@[expose] def rvOpDescOf : RvInsn → OpDesc
  | .addi _ _ _ =>
    { opcodeId := 1, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .add _ _ _ =>
    { opcodeId := 2, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .sub _ _ _ =>
    { opcodeId := 3, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .xor _ _ _ =>
    { opcodeId := 4, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .or _ _ _ =>
    { opcodeId := 5, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .and _ _ _ =>
    { opcodeId := 6, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .cNop =>
    { opcodeId := 7, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .cAddi _ _ =>
    { opcodeId := 8, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .cMv _ _ =>
    { opcodeId := 9, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .cAdd _ _ =>
    { opcodeId := 10, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .cJr _ =>
    { opcodeId := 11, family := .controlFlow, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := true, isMem := false
    , isLockable := false }
  | .ld _ _ _ =>
    { opcodeId := 12, family := .memLoadStore, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .sd _ _ _ =>
    { opcodeId := 13, family := .memLoadStore, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .lrD _ _ _ =>
    { opcodeId := 14, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .scD _ _ _ _ =>
    { opcodeId := 15, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .amoaddD _ _ _ _ =>
    { opcodeId := 16, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .amoswapD _ _ _ _ =>
    { opcodeId := 17, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .fence _ =>
    { opcodeId := 18, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .fenceI =>
    { opcodeId := 19, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }

theorem rv_descCoherent : DescCoherent rvFamilyOf rvOpDescOf := by
  intro i
  cases i <;> rfl

/-! ## 3. Exact 16/32-Bit Little-Endian Decoder and `PrefixUniqueDecode` -/

/-- Decodes RISC-V atomic `(aq, rl)` bits `[26:25]` into `MemOrd`. -/
@[expose] def decodeRvAmoOrd (aq rl : Nat) : MemOrd :=
  if Nat.beq aq 1 then
    if Nat.beq rl 1 then .acqRel else .acquire
  else
    if Nat.beq rl 1 then .release else .plain

/-- Decodes one 16-bit compressed `RVC` halfword (`h < 65536`, `h % 4 ≠ 3`).
-/
@[expose] def decodeRv16Word (h : Nat) : Option RvInsn :=
  let quadrant := Nat.mod h 4
  let funct3 := Nat.mod (Nat.div h 8192) 8
  let bit12 := Nat.mod (Nat.div h 4096) 2
  let rd := Nat.mod (Nat.div h 128) 32
  let rs2 := Nat.mod (Nat.div h 4) 32
  if Nat.beq quadrant 1 && Nat.beq funct3 0 then
    let imm6 := bit12 * 32 + rs2
    if Nat.beq rd 0 && Nat.beq imm6 0 then some .cNop
    else if !Nat.beq rd 0 && !Nat.beq imm6 0 then some (.cAddi rd imm6)
    else none
  else if Nat.beq quadrant 2 && Nat.beq funct3 4 then
    if Nat.beq bit12 0 then
      if Nat.beq rs2 0 then
        if !Nat.beq rd 0 then some (.cJr rd) else none
      else
        if !Nat.beq rd 0 then some (.cMv rd rs2) else none
    else
      if !Nat.beq rd 0 && !Nat.beq rs2 0 then some (.cAdd rd rs2)
      else none
  else none

/-- Decodes one 32-bit `RV64IMA` word (`w < 2^32`, `w % 4 = 3`). -/
@[expose] def decodeRv32Word (w : Nat) : Option RvInsn :=
  let opcode := Nat.mod w 128
  let rd := Nat.mod (Nat.div w 128) 32
  let funct3 := Nat.mod (Nat.div w 4096) 8
  let rs1 := Nat.mod (Nat.div w 32768) 32
  let rs2 := Nat.mod (Nat.div w 1048576) 32
  let funct7 := Nat.div w 33554432
  let imm12I := Nat.div w 1048576
  let imm12S := funct7 * 32 + rd
  if Nat.beq opcode 0x13 && Nat.beq funct3 0 then
    some (.addi rd rs1 imm12I)
  else if Nat.beq opcode 0x33 then
    if Nat.beq funct3 0 && Nat.beq funct7 0x00 then some (.add rd rs1 rs2)
    else if Nat.beq funct3 0 && Nat.beq funct7 0x20 then some (.sub rd rs1 rs2)
    else if Nat.beq funct3 4 && Nat.beq funct7 0x00 then some (.xor rd rs1 rs2)
    else if Nat.beq funct3 6 && Nat.beq funct7 0x00 then some (.or rd rs1 rs2)
    else if Nat.beq funct3 7 && Nat.beq funct7 0x00 then some (.and rd rs1 rs2)
    else none
  else if Nat.beq opcode 0x03 && Nat.beq funct3 3 then
    some (.ld rd rs1 imm12I)
  else if Nat.beq opcode 0x23 && Nat.beq funct3 3 then
    some (.sd rs2 rs1 imm12S)
  else if Nat.beq opcode 0x2F && Nat.beq funct3 3 then
    let funct5 := Nat.div funct7 4
    let aq := Nat.mod (Nat.div funct7 2) 2
    let rl := Nat.mod funct7 2
    let ord := decodeRvAmoOrd aq rl
    if Nat.beq funct5 0x02 && Nat.beq rs2 0 then some (.lrD rd rs1 ord)
    else if Nat.beq funct5 0x03 then some (.scD rd rs2 rs1 ord)
    else if Nat.beq funct5 0x00 then some (.amoaddD rd rs2 rs1 ord)
    else if Nat.beq funct5 0x01 then some (.amoswapD rd rs2 rs1 ord)
    else none
  else if Nat.beq opcode 0x0F then
    if Nat.beq w 0x0000100F then some .fenceI
    else if Nat.beq funct3 0 && Nat.beq rd 0 && Nat.beq rs1 0 &&
            Nat.beq (Nat.div w 268435456) 0 then
      let pred := Nat.mod (Nat.div w 16777216) 16
      let succ := Nat.mod (Nat.div w 1048576) 16
      if (Nat.beq pred 3 && Nat.beq succ 3) ||
         (Nat.beq pred 15 && Nat.beq succ 15) then
        some (.fence .seqCst)
      else if Nat.beq pred 2 && Nat.beq succ 3 then
        some (.fence .acquire)
      else if Nat.beq pred 3 && Nat.beq succ 1 then
        some (.fence .release)
      else
        none
    else none
  else none

@[expose] def decodeRvLen2 (b0 b1 : Nat) : Option RvInsn :=
  if Nat.blt b0 256 && Nat.blt b1 256 && !Nat.beq (Nat.mod b0 4) 3 then
    decodeRv16Word (leU16 b0 b1)
  else none

@[expose] def decodeRvLen4 (b0 b1 b2 b3 : Nat) : Option RvInsn :=
  if Nat.blt b0 256 && Nat.blt b1 256 && Nat.blt b2 256 && Nat.blt b3 256 &&
     Nat.beq (Nat.mod b0 4) 3 then
    decodeRv32Word (leU32 b0 b1 b2 b3)
  else none

/-- Decodes a mixed 16-bit (`RVC`) / 32-bit (`RV64IMA`) byte stream (`0`
`_sparseCasesOn`, fails closed on non-byte `Nat ≥ 256` or truncated input). -/
@[expose] def decodeRv (xs : List Nat) : DecodeResult RvInsn :=
  lenCascade5
    (fun _ => none)
    decodeRvLen2
    (fun _ _ _ => none)
    decodeRvLen4
    (fun _ _ _ _ _ => none)
    xs

/-- **RISC-V Mixed 16/32-Bit Prefix Uniqueness (`decodeRv_prefixUnique`):**
Every valid RISC-V decode consumes either 2 bytes (`RVC`) or 4 bytes
(`RV64IMA`) regardless of any trailing bytes. -/
theorem decodeRv_prefixUnique : PrefixUniqueDecode decodeRv :=
  prefixUnique_of_lenCascade5 _ decodeRvLen2 _ decodeRvLen4 _

/-! ## 4. Effect-Tree Semantics, Flat Equivalence, and `IsaSpec` -/

/-- Demonic RISC-V choice parameters modeling architecturally legal spurious
`SC.D` failures and arbitrary non-zero 64-bit failure codes `1 .. 2^64 - 1`. -/
structure RvChoice where
  spuriousFail : Bool
  scFailCodeMinus1 : Nat

/-- Canonical non-zero 64-bit `SC.D` failure code derived from `RvChoice`. -/
@[expose] def rvScFailStatus (c : RvChoice) : Nat :=
  Nat.mod c.scFailCodeMinus1 (mod2_64 - 1) + 1

theorem rvScFailStatus_ne_zero (c : RvChoice) : rvScFailStatus c ≠ 0 := by
  intro h
  nomatch h

/-- Effect-tree semantics for `RvInsn`: 8-byte alignment is checked on `LD`,
`SD`, `LR.D`, `SC.D`, `AMOADD.D`, and `AMOSWAP.D`; `SC.D` writes `0` on success
and demonic non-zero `rvScFailStatus c` on failure (including spurious failure);
`AMOADD.D` and `AMOSWAP.D` emit single atomic `.atomicRmw` effects. -/
@[expose] def evalRvTree (s : RvRegs) (insn : RvInsn) (c : RvChoice) :
    EffectTree (StepOutcome RvRegs × List LeakObs) :=
  match insn with
  | .addi rd rs1 imm12 =>
    let res := word64 (rvReadReg s rs1 + signExt12To64 imm12)
    .pure (.step (rvAdvancePc (rvWriteReg s rd res) 4), [])
  | .add rd rs1 rs2 =>
    let res := word64 (rvReadReg s rs1 + rvReadReg s rs2)
    .pure (.step (rvAdvancePc (rvWriteReg s rd res) 4), [])
  | .sub rd rs1 rs2 =>
    let res := wordSub mod2_64 (rvReadReg s rs1) (rvReadReg s rs2)
    .pure (.step (rvAdvancePc (rvWriteReg s rd res) 4), [])
  | .xor rd rs1 rs2 =>
    let res := natBitXor 64 (rvReadReg s rs1) (rvReadReg s rs2)
    .pure (.step (rvAdvancePc (rvWriteReg s rd res) 4), [])
  | .or rd rs1 rs2 =>
    let res := natBitOr 64 (rvReadReg s rs1) (rvReadReg s rs2)
    .pure (.step (rvAdvancePc (rvWriteReg s rd res) 4), [])
  | .and rd rs1 rs2 =>
    let res := natBitAnd 64 (rvReadReg s rs1) (rvReadReg s rs2)
    .pure (.step (rvAdvancePc (rvWriteReg s rd res) 4), [])
  | .cNop => .pure (.step (rvAdvancePc s 2), [])
  | .cAddi rd imm6 =>
    let res := word64 (rvReadReg s rd + signExt6To64 imm6)
    .pure (.step (rvAdvancePc (rvWriteReg s rd res) 2), [])
  | .cMv rd rs2 =>
    .pure (.step (rvAdvancePc (rvWriteReg s rd (rvReadReg s rs2)) 2), [])
  | .cAdd rd rs2 =>
    let res := word64 (rvReadReg s rd + rvReadReg s rs2)
    .pure (.step (rvAdvancePc (rvWriteReg s rd res) 2), [])
  | .cJr rs1 =>
    let tgt := rvReadReg s rs1
    let alignedTgt := tgt - Nat.mod tgt 2
    .pure (.step { s with pc := alignedTgt }, [.branchPc alignedTgt])
  | .ld rd rs1 imm12 =>
    let addr := word64 (rvReadReg s rs1 + signExt12To64 imm12)
    if !Nat.beq (Nat.mod addr 8) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      .call (.readMem addr 8 .plain) fun val =>
        .pure (.step (rvAdvancePc (rvWriteReg s rd val) 4), [.memAddr addr])
  | .sd rs2 rs1 imm12 =>
    let addr := word64 (rvReadReg s rs1 + signExt12To64 imm12)
    if !Nat.beq (Nat.mod addr 8) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      .call (.writeMem addr 8 (rvReadReg s rs2) .plain) fun () =>
        .pure (.step (rvAdvancePc s 4), [.memAddr addr])
  | .lrD rd rs1 ord =>
    let addr := rvReadReg s rs1
    if !Nat.beq (Nat.mod addr 8) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      .call (.lrRead addr 8 ord) fun val =>
        .pure (.step (rvAdvancePc (rvWriteReg s rd val) 4), [.memAddr addr])
  | .scD rd rs2 rs1 ord =>
    let addr := rvReadReg s rs1
    if !Nat.beq (Nat.mod addr 8) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      .call (.scWrite addr 8 (rvReadReg s rs2) ord (!c.spuriousFail)) fun ok =>
        let status := if ok then 0 else rvScFailStatus c
        .pure (.step (rvAdvancePc (rvWriteReg s rd status) 4), [.memAddr addr])
  | .amoaddD rd rs2 rs1 ord =>
    let addr := rvReadReg s rs1
    if !Nat.beq (Nat.mod addr 8) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      let delta := rvReadReg s rs2
      .call (.atomicRmw addr 8 (.add delta) ord) fun p =>
        let old64 := word64 p.1
        .pure (.step (rvAdvancePc (rvWriteReg s rd old64) 4), [.memAddr addr])
  | .amoswapD rd rs2 rs1 ord =>
    let addr := rvReadReg s rs1
    if !Nat.beq (Nat.mod addr 8) 0 then
      .pure (.fault .unaligned, [.memAddr addr])
    else
      let newVal := rvReadReg s rs2
      .call (.atomicRmw addr 8 (.xchg newVal) ord) fun p =>
        let old64 := word64 p.1
        .pure (.step (rvAdvancePc (rvWriteReg s rd old64) 4), [.memAddr addr])
  | .fence ord =>
    .call (.barrier ord) fun () => .pure (.step (rvAdvancePc s 4), [])
  | .fenceI =>
    .call (.cacheOp (word64 s.pc)) fun () => .pure (.step (rvAdvancePc s 4), [])

/-- Direct flat interpreter for `AMOADD.D` proving zero-gap equivalence to
`evalRvTree`. -/
@[expose] def evalRvAmoAddFlat (H : MemHandler MemState) (m : MemState)
    (s : RvRegs) (rd rs2 rs1 : Nat) (ord : MemOrd) :
    (StepOutcome RvRegs × List LeakObs) × MemState × List AccessEvent :=
  let addr := rvReadReg s rs1
  if !Nat.beq (Nat.mod addr 8) 0 then
    ((.fault .unaligned, [.memAddr addr]), m, [])
  else
    let delta := rvReadReg s rs2
    let r1 := H.handle m (.atomicRmw addr 8 (.add delta) ord)
    let old64 := word64 r1.1.1
    ((.step (rvAdvancePc (rvWriteReg s rd old64) 4), [.memAddr addr]),
     r1.2,
     [.atomicRmw addr 8 r1.1.1 r1.1.2 ord])

theorem evalRvAmoAddFlat_eq_runEffectTree (H : MemHandler MemState)
    (m : MemState) (s : RvRegs) (rd rs2 rs1 : Nat) (ord : MemOrd)
    (c : RvChoice) :
    evalRvAmoAddFlat H m s rd rs2 rs1 ord =
      runEffectTree H m (evalRvTree s (.amoaddD rd rs2 rs1 ord) c) := by
  dsimp only [evalRvAmoAddFlat, evalRvTree]
  cases (!Nat.beq (Nat.mod (rvReadReg s rs1) 8) 0) <;> rfl

/-- Direct flat interpreter for `SC.D` proving zero-gap equivalence to
`evalRvTree`. -/
@[expose] def evalRvScFlat (H : MemHandler MemState) (m : MemState)
    (s : RvRegs) (rd rs2 rs1 : Nat) (ord : MemOrd) (c : RvChoice) :
    (StepOutcome RvRegs × List LeakObs) × MemState × List AccessEvent :=
  let addr := rvReadReg s rs1
  if !Nat.beq (Nat.mod addr 8) 0 then
    ((.fault .unaligned, [.memAddr addr]), m, [])
  else
    let r1 := H.handle m (.scWrite addr 8 (rvReadReg s rs2) ord (!c.spuriousFail))
    let status := if r1.1 then 0 else rvScFailStatus c
    ((.step (rvAdvancePc (rvWriteReg s rd status) 4), [.memAddr addr]),
     r1.2,
     [.scWrite addr 8 (rvReadReg s rs2) r1.1 ord])

theorem evalRvScFlat_eq_runEffectTree (H : MemHandler MemState)
    (m : MemState) (s : RvRegs) (rd rs2 rs1 : Nat) (ord : MemOrd)
    (c : RvChoice) :
    evalRvScFlat H m s rd rs2 rs1 ord c =
      runEffectTree H m (evalRvTree s (.scD rd rs2 rs1 ord) c) := by
  dsimp only [evalRvScFlat, evalRvTree]
  cases (!Nat.beq (Nat.mod (rvReadReg s rs1) 8) 0) <;> rfl

/-- Instantiated `IsaSpec` for RISC-V 64 (`Choice := RvChoice` models demonic
spurious `SC.D` failure and non-zero failure codes). -/
@[expose] def riscv64IsaSpec : IsaSpec RvRegs MemState RvInsn RvChoice where
  decodeTotal := decodeRv
  opDescOf := rvOpDescOf
  validChoice _ _ _ := True
  choiceNonEmpty _ _ := ⟨{ spuriousFail := false, scFailCodeMinus1 := 0 }, True.intro⟩
  evalTree := evalRvTree
  memHandler := seqMemHandler

end Anneal.IsaCore.Riscv64

end
