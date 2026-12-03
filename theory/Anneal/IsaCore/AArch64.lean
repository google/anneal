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
# License-Clean AArch64 ISA Specification (`Anneal.IsaCore.AArch64`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) clean-room
ARMv8.1-A (+LSE, +NEON) architectural slice over `Anneal.IsaCore.Core`:

1. **Architectural Register Discipline (`A64Regs`, `a64ReadGprOrZr`,
   `a64ReadBaseOrSp`, `a64WriteGprOrZr`, `a64WriteGprOrZr_xzr_invariant`):**
   Separates `x31` as `XZR` (hardwired zero on ALU/data operands and writes)
   from `x31` as `SP` (base address register on loads, stores, and atomics).
2. **4-Bit `NZCV` `MaskAlgebra` (`NzcvFlags`, `NzcvMask`,
   `nzcvMaskAlgebra`):** Concrete condition-flag liveness algebra over
   `{N, Z, C, V}`.
3. **Stratified `A64Insn` (`20` constructors across 5 families):** Covers
   64-bit ALU (`nop`, `addReg`, `subReg`, `eorReg`, `andReg`, `orrReg`,
   `addImm12`), control flow (`ret`), load/store (`ldr64`, `str64`), LL/SC and
   LSE atomics plus barriers (`ldaxr64`, `stlxr64`, `ldaddal64`, `casal64`,
   `dmbIsh`, `dsbIsh`, `isb`), and NEON SIMD128 (`addV4s`, `subV4s`, `eorV16b`).
4. **Exact 32-Bit Little-Endian Decoder & Prefix Uniqueness (`decodeA64`,
   `decodeA64_prefixUnique`):** Decodes ARMv8-A encodings via `fixed4Decode`
   and proves `PrefixUniqueDecode` in one step.
5. **Effect-Tree & Flat-Step Equivalence (`evalA64Tree`, `aarch64IsaSpec`,
   `a64_descCoherent`, `evalA64LdaddalFlat_eq_runEffectTree`,
   `evalA64CasalFlat_eq_runEffectTree`):** Proves zero-gap equivalence between
   `EffectTree` traces and flat sequential execution.
-/

namespace Anneal.IsaCore.AArch64

open Anneal.InitLemmas Anneal.IsaCore

/-! ## 1. Register File (`XZR` vs. `SP`) and 4-Bit `NZCV` `MaskAlgebra` -/

/-- Four ARMv8 `PSTATE` condition flags (`N`, `Z`, `C`, `V`). -/
structure NzcvFlags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool

/-- Four-bit mask selecting subsets of `NZCV`. -/
structure NzcvMask where
  n : Bool
  z : Bool
  c : Bool
  v : Bool

@[expose] def NzcvMask.empty : NzcvMask :=
  { n := false, z := false, c := false, v := false }

@[expose] def NzcvMask.all : NzcvMask :=
  { n := true, z := true, c := true, v := true }

@[expose] def NzcvMask.union (a b : NzcvMask) : NzcvMask :=
  { n := a.n || b.n, z := a.z || b.z, c := a.c || b.c, v := a.v || b.v }

@[expose] def NzcvMask.andNot (a b : NzcvMask) : NzcvMask :=
  { n := a.n && !b.n, z := a.z && !b.z, c := a.c && !b.c, v := a.v && !b.v }

@[expose] def NzcvMask.disjoint (a b : NzcvMask) : Bool :=
  !(a.n && b.n) && !(a.z && b.z) && !(a.c && b.c) && !(a.v && b.v)

@[expose] def NzcvMask.agree (m : NzcvMask) (f1 f2 : NzcvFlags) : Prop :=
  (m.n = true → f1.n = f2.n) ∧
  (m.z = true → f1.z = f2.z) ∧
  (m.c = true → f1.c = f2.c) ∧
  (m.v = true → f1.v = f2.v)

theorem bool_or_l {a b : Bool} (h : a = true) : (a || b) = true := by
  rw [h]; rfl

theorem bool_or_r {a b : Bool} (h : b = true) : (a || b) = true := by
  rw [h]; cases a <;> rfl

/-- Verified 4-bit `NZCV` `MaskAlgebra` instance (`0` `Quot.sound`). -/
@[expose] def nzcvMaskAlgebra : MaskAlgebra NzcvFlags NzcvMask where
  empty := NzcvMask.empty
  union := NzcvMask.union
  andNot := NzcvMask.andNot
  disjoint := NzcvMask.disjoint
  agree := NzcvMask.agree
  agree_empty _ _ :=
    ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
     (fun h => nomatch h)⟩
  agree_refl _ _ := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  agree_sub_left _ _ _ _ h :=
    ⟨fun hm => h.1 (bool_or_l hm), fun hm => h.2.1 (bool_or_l hm),
     fun hm => h.2.2.1 (bool_or_l hm), fun hm => h.2.2.2 (bool_or_l hm)⟩
  agree_sub_right _ _ _ _ h :=
    ⟨fun hm => h.1 (bool_or_r hm), fun hm => h.2.1 (bool_or_r hm),
     fun hm => h.2.2.1 (bool_or_r hm), fun hm => h.2.2.2 (bool_or_r hm)⟩

/-- AArch64 register file (`x0..x30`, dedicated `sp`, `v0..v31`, `pc`, `nzcv`).
-/
structure A64Regs where
  gprs : Nat → Nat
  sp : Nat
  vregs : Nat → Simd128
  pc : Nat
  nzcv : NzcvFlags

/-- Reads register `r` where `r = 31` denotes hardwired zero (`XZR`). -/
@[expose] def a64ReadGprOrZr (s : A64Regs) (r : Nat) : Nat :=
  if Nat.beq r 31 then 0 else word64 (s.gprs r)

/-- Reads base register `r` where `r = 31` denotes `SP`. -/
@[expose] def a64ReadBaseOrSp (s : A64Regs) (r : Nat) : Nat :=
  if Nat.beq r 31 then word64 s.sp else word64 (s.gprs r)

/-- Writes register `r` where writes to `r = 31` (`XZR`) are discarded. -/
@[expose] def a64WriteGprOrZr (s : A64Regs) (r v : Nat) : A64Regs :=
  if Nat.beq r 31 then s
  else
    { s with
      gprs := fun r' =>
        match Nat.beq r' r with
        | true => word64 v
        | false => s.gprs r' }

theorem a64WriteGprOrZr_xzr_invariant (s : A64Regs) (v : Nat) :
    a64ReadGprOrZr (a64WriteGprOrZr s 31 v) 31 = 0 := rfl

@[expose] def a64WriteVreg (s : A64Regs) (r : Nat) (v : Simd128) : A64Regs :=
  { s with
    vregs := fun r' =>
      match Nat.beq r' r with
      | true => v
      | false => s.vregs r' }

@[expose] def a64AdvancePc (s : A64Regs) : A64Regs :=
  { s with pc := word64 (s.pc + 4) }

/-! ## 2. Stratified `A64Insn` AST and Flat `OpDesc` Table -/

/-- Stratified AArch64 instruction slice (`20` constructors across 5 families,
zero `_sparseCasesOn`). -/
inductive A64Insn where
  | nop
  | addReg (rd rn rm : Nat)
  | subReg (rd rn rm : Nat)
  | eorReg (rd rn rm : Nat)
  | andReg (rd rn rm : Nat)
  | orrReg (rd rn rm : Nat)
  | addImm12 (rd rn imm12 : Nat)
  | ret (rn : Nat)
  | ldr64 (rt rn imm12 : Nat)
  | str64 (rt rn imm12 : Nat)
  | ldaxr64 (rt rn : Nat)
  | stlxr64 (rs rt rn : Nat)
  | ldaddal64 (rs rt rn : Nat)
  | casal64 (rs rt rn : Nat)
  | dmbIsh
  | dsbIsh
  | isb
  | addV4s (rd rn rm : Nat)
  | subV4s (rd rn rm : Nat)
  | eorV16b (rd rn rm : Nat)

@[expose] def a64FamilyOf : A64Insn → FamilyId
  | .nop => .baseAlu
  | .addReg _ _ _ => .baseAlu
  | .subReg _ _ _ => .baseAlu
  | .eorReg _ _ _ => .baseAlu
  | .andReg _ _ _ => .baseAlu
  | .orrReg _ _ _ => .baseAlu
  | .addImm12 _ _ _ => .baseAlu
  | .ret _ => .controlFlow
  | .ldr64 _ _ _ => .memLoadStore
  | .str64 _ _ _ => .memLoadStore
  | .ldaxr64 _ _ => .atomics
  | .stlxr64 _ _ _ => .atomics
  | .ldaddal64 _ _ _ => .atomics
  | .casal64 _ _ _ => .atomics
  | .dmbIsh => .atomics
  | .dsbIsh => .atomics
  | .isb => .atomics
  | .addV4s _ _ _ => .simd128
  | .subV4s _ _ _ => .simd128
  | .eorV16b _ _ _ => .simd128

@[expose] def a64OpDescOf : A64Insn → OpDesc
  | .nop =>
    { opcodeId := 1, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .addReg _ _ _ =>
    { opcodeId := 2, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .subReg _ _ _ =>
    { opcodeId := 3, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .eorReg _ _ _ =>
    { opcodeId := 4, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .andReg _ _ _ =>
    { opcodeId := 5, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .orrReg _ _ _ =>
    { opcodeId := 6, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .addImm12 _ _ _ =>
    { opcodeId := 7, family := .baseAlu, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .ret _ =>
    { opcodeId := 8, family := .controlFlow, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := true, isMem := false
    , isLockable := false }
  | .ldr64 _ _ _ =>
    { opcodeId := 9, family := .memLoadStore, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .str64 _ _ _ =>
    { opcodeId := 10, family := .memLoadStore, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .ldaxr64 _ _ =>
    { opcodeId := 11, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .stlxr64 _ _ _ =>
    { opcodeId := 12, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .ldaddal64 _ _ _ =>
    { opcodeId := 13, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .casal64 _ _ _ =>
    { opcodeId := 14, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := true }
  | .dmbIsh =>
    { opcodeId := 15, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .dsbIsh =>
    { opcodeId := 16, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .isb =>
    { opcodeId := 17, family := .atomics, vspTier := .vsp1, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := true
    , isLockable := false }
  | .addV4s _ _ _ =>
    { opcodeId := 18, family := .simd128, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .subV4s _ _ _ =>
    { opcodeId := 19, family := .simd128, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }
  | .eorV16b _ _ _ =>
    { opcodeId := 20, family := .simd128, vspTier := .vsp0, ctSafe := true
    , hasUndefFlags := false, isBranch := false, isMem := false
    , isLockable := false }

theorem a64_descCoherent : DescCoherent a64FamilyOf a64OpDescOf := by
  intro i
  cases i <;> rfl

/-! ## 3. Exact 32-Bit Little-Endian Decoder and `PrefixUniqueDecode` -/

/-- Decodes one 32-bit AArch64 instruction word (`w < 2^32`). -/
@[expose] def decodeA64Word (w : Nat) : Option A64Insn :=
  let rd := Nat.mod w 32
  let rn := Nat.mod (Nat.div w 32) 32
  let rm := Nat.mod (Nat.div w 65536) 32
  let imm12 := Nat.mod (Nat.div w 1024) 4096
  let bits10_15 := Nat.mod (Nat.div w 1024) 64
  let bits21_31 := Nat.div w 2097152
  let bits22_31 := Nat.div w 4194304
  if Nat.beq w 0xD503201F then some .nop
  else if Nat.beq w 0xD5033BBF then some .dmbIsh
  else if Nat.beq w 0xD5033B9F then some .dsbIsh
  else if Nat.beq w 0xD5033FDF then some .isb
  else if Nat.beq (Nat.div w 1024) 0x3597C0 && Nat.beq rd 0 then
    some (.ret rn)
  else if Nat.beq bits22_31 0x244 then
    some (.addImm12 rd rn imm12)
  else if Nat.beq bits22_31 0x3E5 then
    some (.ldr64 rd rn imm12)
  else if Nat.beq bits22_31 0x3E4 then
    some (.str64 rd rn imm12)
  else if Nat.beq bits21_31 0x458 && Nat.beq bits10_15 0 then
    some (.addReg rd rn rm)
  else if Nat.beq bits21_31 0x658 && Nat.beq bits10_15 0 then
    some (.subReg rd rn rm)
  else if Nat.beq bits21_31 0x650 && Nat.beq bits10_15 0 then
    some (.eorReg rd rn rm)
  else if Nat.beq bits21_31 0x450 && Nat.beq bits10_15 0 then
    some (.andReg rd rn rm)
  else if Nat.beq bits21_31 0x550 && Nat.beq bits10_15 0 then
    some (.orrReg rd rn rm)
  else if Nat.beq bits21_31 0x642 && Nat.beq rm 31 && Nat.beq bits10_15 0x3F then
    some (.ldaxr64 rd rn)
  else if Nat.beq bits21_31 0x640 && Nat.beq bits10_15 0x3F then
    some (.stlxr64 rm rd rn)
  else if Nat.beq bits21_31 0x7C7 && Nat.beq bits10_15 0x00 then
    some (.ldaddal64 rm rd rn)
  else if Nat.beq bits21_31 0x647 && Nat.beq bits10_15 0x3F then
    some (.casal64 rm rd rn)
  else if Nat.beq bits21_31 0x275 && Nat.beq bits10_15 0x21 then
    some (.addV4s rd rn rm)
  else if Nat.beq bits21_31 0x375 && Nat.beq bits10_15 0x21 then
    some (.subV4s rd rn rm)
  else if Nat.beq bits21_31 0x371 && Nat.beq bits10_15 0x07 then
    some (.eorV16b rd rn rm)
  else none

/-- Decodes 4 little-endian bytes into an `A64Insn` (fails closed on `< 4`
bytes or any `Nat ≥ 256`). -/
@[expose] def decodeA64 (xs : List Nat) : DecodeResult A64Insn :=
  fixed4Decode decodeA64Word xs

/-- **AArch64 Fixed-Width Prefix Uniqueness (`decodeA64_prefixUnique`):** Every
valid AArch64 decode consumes exactly 4 bytes regardless of trailing bytes. -/
theorem decodeA64_prefixUnique : PrefixUniqueDecode decodeA64 :=
  prefixUnique_of_fixed4 decodeA64Word

/-! ## 4. Effect-Tree Semantics, Flat Equivalence, and `IsaSpec` -/

/-- Checks ARMv8-A `CheckSPAlignment()`: when base register `rn = 31` (`SP`),
`word64 s.sp` must be 16-byte aligned before adding any offset. -/
@[expose] def a64SpUnaligned (s : A64Regs) (rn : Nat) : Bool :=
  Nat.beq rn 31 && !Nat.beq (Nat.mod (word64 s.sp) 16) 0

/-- Effect-tree semantics for `A64Insn`: atomics and loads/stores enforce
16-byte `SP` alignment when `rn = 31` (`CheckSPAlignment()`) and 8-byte
effective-address alignment, `x31` acts as `SP` on base addresses and `XZR` on
data/ALU operands, `STLXR` faults with `.constrainedUnpredictable` when
`rs = rt ∨ (rs ≠ 31 ∧ rs = rn)`, `spuriousFail : Bool` models architecturally
legal demonic `STLXR` failure, and LSE `LDADDAL`/`CASAL` lower through single
atomic `.atomicRmw` effects. -/
@[expose] def evalA64Tree (s : A64Regs) (insn : A64Insn) (spuriousFail : Bool) :
    EffectTree (StepOutcome A64Regs × List LeakObs) :=
  match insn with
  | .nop => .pure (.step (a64AdvancePc s), [])
  | .addReg rd rn rm =>
    let res := word64 (a64ReadGprOrZr s rn + a64ReadGprOrZr s rm)
    .pure (.step (a64AdvancePc (a64WriteGprOrZr s rd res)), [])
  | .subReg rd rn rm =>
    let res := wordSub mod2_64 (a64ReadGprOrZr s rn) (a64ReadGprOrZr s rm)
    .pure (.step (a64AdvancePc (a64WriteGprOrZr s rd res)), [])
  | .eorReg rd rn rm =>
    let res := natBitXor 64 (a64ReadGprOrZr s rn) (a64ReadGprOrZr s rm)
    .pure (.step (a64AdvancePc (a64WriteGprOrZr s rd res)), [])
  | .andReg rd rn rm =>
    let res := natBitAnd 64 (a64ReadGprOrZr s rn) (a64ReadGprOrZr s rm)
    .pure (.step (a64AdvancePc (a64WriteGprOrZr s rd res)), [])
  | .orrReg rd rn rm =>
    let res := natBitOr 64 (a64ReadGprOrZr s rn) (a64ReadGprOrZr s rm)
    .pure (.step (a64AdvancePc (a64WriteGprOrZr s rd res)), [])
  | .addImm12 rd rn imm12 =>
    let res := word64 (a64ReadBaseOrSp s rn + imm12)
    let s1 :=
      if Nat.beq rd 31 then { s with sp := res }
      else a64WriteGprOrZr s rd res
    .pure (.step (a64AdvancePc s1), [])
  | .ret rn =>
    let target := a64ReadGprOrZr s rn
    .pure (.step { s with pc := target }, [.branchPc target])
  | .ldr64 rt rn imm12 =>
    if a64SpUnaligned s rn then
      .pure (.fault .unaligned, [.memAddr (word64 s.sp)])
    else
      let addr := word64 (a64ReadBaseOrSp s rn + imm12 * 8)
      if !Nat.beq (Nat.mod addr 8) 0 then
        .pure (.fault .unaligned, [.memAddr addr])
      else
        .call (.readMem addr 8 .plain) fun val =>
          .pure (.step (a64AdvancePc (a64WriteGprOrZr s rt val)),
            [.memAddr addr])
  | .str64 rt rn imm12 =>
    if a64SpUnaligned s rn then
      .pure (.fault .unaligned, [.memAddr (word64 s.sp)])
    else
      let addr := word64 (a64ReadBaseOrSp s rn + imm12 * 8)
      if !Nat.beq (Nat.mod addr 8) 0 then
        .pure (.fault .unaligned, [.memAddr addr])
      else
        .call (.writeMem addr 8 (a64ReadGprOrZr s rt) .plain) fun () =>
          .pure (.step (a64AdvancePc s), [.memAddr addr])
  | .ldaxr64 rt rn =>
    if a64SpUnaligned s rn then
      .pure (.fault .unaligned, [.memAddr (word64 s.sp)])
    else
      let addr := a64ReadBaseOrSp s rn
      if !Nat.beq (Nat.mod addr 8) 0 then
        .pure (.fault .unaligned, [.memAddr addr])
      else
        .call (.lrRead addr 8 .acquire) fun val =>
          .pure (.step (a64AdvancePc (a64WriteGprOrZr s rt val)),
            [.memAddr addr])
  | .stlxr64 rs rt rn =>
    if Nat.beq rs rt || (!Nat.beq rs 31 && Nat.beq rs rn) then
      .pure (.fault .constrainedUnpredictable, [])
    else if a64SpUnaligned s rn then
      .pure (.fault .unaligned, [.memAddr (word64 s.sp)])
    else
      let addr := a64ReadBaseOrSp s rn
      if !Nat.beq (Nat.mod addr 8) 0 then
        .pure (.fault .unaligned, [.memAddr addr])
      else
        .call (.scWrite addr 8 (a64ReadGprOrZr s rt) .release (!spuriousFail))
          fun ok =>
            let status := if ok then 0 else 1
            .pure (.step (a64AdvancePc (a64WriteGprOrZr s rs status)),
              [.memAddr addr])
  | .ldaddal64 rs rt rn =>
    if a64SpUnaligned s rn then
      .pure (.fault .unaligned, [.memAddr (word64 s.sp)])
    else
      let addr := a64ReadBaseOrSp s rn
      if !Nat.beq (Nat.mod addr 8) 0 then
        .pure (.fault .unaligned, [.memAddr addr])
      else
        let delta := a64ReadGprOrZr s rs
        let ord : MemOrd := if Nat.beq rt 31 then .release else .acqRel
        .call (.atomicRmw addr 8 (.add delta) ord) fun p =>
          let old64 := word64 p.1
          .pure (.step (a64AdvancePc (a64WriteGprOrZr s rt old64)),
            [.memAddr addr])
  | .casal64 rs rt rn =>
    if a64SpUnaligned s rn then
      .pure (.fault .unaligned, [.memAddr (word64 s.sp)])
    else
      let addr := a64ReadBaseOrSp s rn
      if !Nat.beq (Nat.mod addr 8) 0 then
        .pure (.fault .unaligned, [.memAddr addr])
      else
        let expected := a64ReadGprOrZr s rs
        let desired := a64ReadGprOrZr s rt
        .call (.atomicRmw addr 8 (.cas expected desired false) .acqRel) fun p =>
          let old64 := word64 p.1
          .pure (.step (a64AdvancePc (a64WriteGprOrZr s rs old64)),
            [.memAddr addr])
  | .dmbIsh =>
    .call (.barrier .seqCst) fun () => .pure (.step (a64AdvancePc s), [])
  | .dsbIsh =>
    .call (.barrier .seqCst) fun () => .pure (.step (a64AdvancePc s), [])
  | .isb =>
    .call (.cacheOp (word64 s.pc)) fun () => .pure (.step (a64AdvancePc s), [])
  | .addV4s rd rn rm =>
    let v := Simd128.add4x32 (s.vregs rn) (s.vregs rm)
    .pure (.step (a64AdvancePc (a64WriteVreg s rd v)), [])
  | .subV4s rd rn rm =>
    let v := Simd128.sub4x32 (s.vregs rn) (s.vregs rm)
    .pure (.step (a64AdvancePc (a64WriteVreg s rd v)), [])
  | .eorV16b rd rn rm =>
    let v := Simd128.xor4x32 (s.vregs rn) (s.vregs rm)
    .pure (.step (a64AdvancePc (a64WriteVreg s rd v)), [])

/-- Direct flat interpreter for LSE `LDADDAL` proving zero-gap equivalence to
`evalA64Tree`. -/
@[expose] def evalA64LdaddalFlat (H : MemHandler MemState) (m : MemState)
    (s : A64Regs) (rs rt rn : Nat) :
    (StepOutcome A64Regs × List LeakObs) × MemState × List AccessEvent :=
  if a64SpUnaligned s rn then
    ((.fault .unaligned, [.memAddr (word64 s.sp)]), m, [])
  else
    let addr := a64ReadBaseOrSp s rn
    if !Nat.beq (Nat.mod addr 8) 0 then
      ((.fault .unaligned, [.memAddr addr]), m, [])
    else
      let delta := a64ReadGprOrZr s rs
      let ord : MemOrd := if Nat.beq rt 31 then .release else .acqRel
      let r1 := H.handle m (.atomicRmw addr 8 (.add delta) ord)
      let old64 := word64 r1.1.1
      ((.step (a64AdvancePc (a64WriteGprOrZr s rt old64)), [.memAddr addr]),
       r1.2,
       [.atomicRmw addr 8 r1.1.1 r1.1.2 ord])

theorem evalA64LdaddalFlat_eq_runEffectTree (H : MemHandler MemState)
    (m : MemState) (s : A64Regs) (rs rt rn : Nat) (c : Bool) :
    evalA64LdaddalFlat H m s rs rt rn =
      runEffectTree H m (evalA64Tree s (.ldaddal64 rs rt rn) c) := by
  dsimp only [evalA64LdaddalFlat, evalA64Tree]
  cases a64SpUnaligned s rn with
  | true => rfl
  | false =>
    cases (!Nat.beq (Nat.mod (a64ReadBaseOrSp s rn) 8) 0) <;> rfl

/-- Direct flat interpreter for LSE `CASAL` proving zero-gap equivalence to
`evalA64Tree`. -/
@[expose] def evalA64CasalFlat (H : MemHandler MemState) (m : MemState)
    (s : A64Regs) (rs rt rn : Nat) :
    (StepOutcome A64Regs × List LeakObs) × MemState × List AccessEvent :=
  if a64SpUnaligned s rn then
    ((.fault .unaligned, [.memAddr (word64 s.sp)]), m, [])
  else
    let addr := a64ReadBaseOrSp s rn
    if !Nat.beq (Nat.mod addr 8) 0 then
      ((.fault .unaligned, [.memAddr addr]), m, [])
    else
      let expected := a64ReadGprOrZr s rs
      let desired := a64ReadGprOrZr s rt
      let req : EffectReq := .atomicRmw addr 8 (.cas expected desired false) .acqRel
      let r1 := H.handle m req
      let old64 := word64 r1.1.1
      ((.step (a64AdvancePc (a64WriteGprOrZr s rs old64)), [.memAddr addr]),
       r1.2,
       [recordEvent req r1.1])

theorem evalA64CasalFlat_eq_runEffectTree (H : MemHandler MemState)
    (m : MemState) (s : A64Regs) (rs rt rn : Nat) (c : Bool) :
    evalA64CasalFlat H m s rs rt rn =
      runEffectTree H m (evalA64Tree s (.casal64 rs rt rn) c) := by
  dsimp only [evalA64CasalFlat, evalA64Tree]
  cases a64SpUnaligned s rn with
  | true => rfl
  | false =>
    cases (!Nat.beq (Nat.mod (a64ReadBaseOrSp s rn) 8) 0) <;> rfl

/-- Instantiated `IsaSpec` for AArch64 (`Choice := Bool` models demonic
spurious `STLXR` failure). -/
@[expose] def aarch64IsaSpec : IsaSpec A64Regs MemState A64Insn Bool where
  decodeTotal := decodeA64
  opDescOf := a64OpDescOf
  validChoice _ _ _ := True
  choiceNonEmpty _ _ := ⟨false, True.intro⟩
  evalTree := evalA64Tree
  memHandler := seqMemHandler

end Anneal.IsaCore.AArch64

end
