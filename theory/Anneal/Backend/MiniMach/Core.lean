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

public section

/-!
# ISA-Parameterized Machine IR Core (`Anneal.Backend.MiniMach.Core`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) core
representation for an ISA-parameterized 4-form machine IR:

1. **Four-Stage Form Tag (`MachForm`):** Distinguishes `virt` (virtual
   registers), `alloc` (allocated physical registers), `layout` (relaxed branch
   widths and concrete byte offsets), and `encoded` (lowered to byte streams).
2. **ISA Parameterization (`IsaKind`, `BranchEncodingSpec`, `IsaSpec`):**
   Parameterizes instruction sizes, separate unconditional (`jmp`) vs.
   conditional (`brIf`) branch widths (`short_` vs. `long_`), PC-base bias
   (`srcOff + pcBias`), asymmetric signed reachability bounds
   `[-minNeg, +maxPos]`, and displacement alignment across `x86_64Isa`,
   `aarch64Isa`, and `riscv64Isa`, with structural monotonicity invariants
   (`hShortJmpLe`, `hShortBrIfLe`).
3. **Structured Machine Programs & Byte Layout (`MachOp`, `MachBlock`,
   `MachProg`, `blockBytes`, `labelOffset`, `totalBytes`):** Computes exact
   prefix-sum block offsets and per-instruction byte sizes via total structural
   recursion.
4. **Operational Step Semantics (`MachState`, `stepMachBlocks`,
   `execMachFuel`):** Total `@Nat.rec` fuel-bounded CFG interpreter whose
   behavior depends only on logical `LabelId` branch targets and is invariant
   under `BranchSize` widening (`MachOp.eraseBranchSize`).
-/

namespace Anneal.Backend.MiniMach

open Anneal.InitLemmas

/-! ## 1. Form Tags, ISA Specs, and Branch Sizes -/

/-- Four-stage lifecycle tag for `MachProg` (`4` constructors). -/
inductive MachForm where
  | virt
  | alloc
  | layout
  | encoded

@[expose] def MachForm.toTag : MachForm → Nat
  | .virt => 0
  | .alloc => 1
  | .layout => 2
  | .encoded => 3

@[expose] def MachForm.beq (a b : MachForm) : Bool :=
  Nat.beq a.toTag b.toTag

theorem machForm_eq_of_beq {a b : MachForm} (h : MachForm.beq a b = true) :
    a = b := by
  cases a <;> cases b <;> first | rfl | nomatch h

/-- Target architecture selector (`3` constructors). -/
inductive IsaKind where
  | x86_64
  | aarch64
  | riscv64

@[expose] def IsaKind.toTag : IsaKind → Nat
  | .x86_64 => 0
  | .aarch64 => 1
  | .riscv64 => 2

@[expose] def IsaKind.beq (a b : IsaKind) : Bool :=
  Nat.beq a.toTag b.toTag

theorem isaKind_eq_of_beq {a b : IsaKind} (h : IsaKind.beq a b = true) :
    a = b := by
  cases a <;> cases b <;> first | rfl | nomatch h

/-- Branch encoding width class (`short_` can monotonically widen to `long_`).
 -/
inductive BranchSize where
  | short_
  | long_

@[expose] def BranchSize.beq : BranchSize → BranchSize → Bool
  | .short_, .short_ => true
  | .short_, .long_ => false
  | .long_, .short_ => false
  | .long_, .long_ => true

theorem branchSize_beq_refl (s : BranchSize) : BranchSize.beq s s = true := by
  cases s with
  | short_ => rfl
  | long_ => rfl

theorem branchSize_eq_of_beq {a b : BranchSize}
    (h : BranchSize.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | nomatch h

/-- Partial order on branch encodings (`short_ ≤ long_`). -/
@[expose] def BranchSize.le : BranchSize → BranchSize → Bool
  | .short_, .short_ => true
  | .short_, .long_ => true
  | .long_, .short_ => false
  | .long_, .long_ => true

/-- Signed PC-relative encoding specification for one branch form. A branch at
`srcOff` targeting `tgtOff` computes `delta = tgtOff - (srcOff + pcBias)` and
fits iff `-minNeg ≤ delta ≤ maxPos` and `|delta| % dispAlign = 0` (when
`dispAlign > 0`). -/
structure BranchEncodingSpec where
  byteLen : Nat
  pcBias : Nat
  minNeg : Nat
  maxPos : Nat
  dispAlign : Nat

/-- Target ISA sizing and branch-range specification, keeping unconditional
(`jmp`) and conditional (`brIf`) branch encodings distinct. -/
structure IsaSpec where
  kind : IsaKind
  numPRegs : Nat
  fixedInstBytes : Nat
  shortJmp : BranchEncodingSpec
  longJmp : BranchEncodingSpec
  shortBrIf : BranchEncodingSpec
  longBrIf : BranchEncodingSpec
  hShortJmpLe : shortJmp.byteLen ≤ longJmp.byteLen
  hShortBrIfLe : shortBrIf.byteLen ≤ longBrIf.byteLen

/-- Concrete x86-64 ISA specification (next-PC base `srcOff + byteLen`):
- `shortJmp`: `JMP rel8` (2B, `[-128, +127]`)
- `longJmp`: `JMP rel32` (5B, `[-2^31, +2^31 - 1]`)
- `shortBrIf`: `Jcc rel8` (2B, `[-128, +127]`)
- `longBrIf`: `Jcc rel32` (`0F 85 id`, 6B, `[-2^31, +2^31 - 1]`). -/
@[expose] def x86_64Isa : IsaSpec where
  kind := .x86_64
  numPRegs := 16
  fixedInstBytes := 3
  shortJmp :=
    { byteLen := 2, pcBias := 2, minNeg := 128, maxPos := 127, dispAlign := 1 }
  longJmp :=
    { byteLen := 5, pcBias := 5, minNeg := 2147483648, maxPos := 2147483647
    , dispAlign := 1 }
  shortBrIf :=
    { byteLen := 2, pcBias := 2, minNeg := 128, maxPos := 127, dispAlign := 1 }
  longBrIf :=
    { byteLen := 6, pcBias := 6, minNeg := 2147483648, maxPos := 2147483647
    , dispAlign := 1 }
  hShortJmpLe := (nat_ble_iff 2 5).1 rfl
  hShortBrIfLe := (nat_ble_iff 2 6).1 rfl

/-- Concrete AArch64 ISA specification (4-byte-aligned PC-relative offsets):
- `shortJmp`/`longJmp`: `B imm26` (4B, `pcBias = 0`, `[-2^27, +2^27 - 4]`, the
  widest direct unconditional branch modeled here)
- `shortBrIf`: `B.cond`/`CBZ` (4B, `pcBias = 0`, `[-2^20, +2^20 - 4]`)
- `longBrIf`: `B.!cond +8; B imm26` (8B, `pcBias = 4`, `[-2^27, +2^27 - 4]`). -/
@[expose] def aarch64Isa : IsaSpec where
  kind := .aarch64
  numPRegs := 31
  fixedInstBytes := 4
  shortJmp :=
    { byteLen := 4, pcBias := 0, minNeg := 134217728, maxPos := 134217724
    , dispAlign := 4 }
  longJmp :=
    { byteLen := 4, pcBias := 0, minNeg := 134217728, maxPos := 134217724
    , dispAlign := 4 }
  shortBrIf :=
    { byteLen := 4, pcBias := 0, minNeg := 1048576, maxPos := 1048572
    , dispAlign := 4 }
  longBrIf :=
    { byteLen := 8, pcBias := 4, minNeg := 134217728, maxPos := 134217724
    , dispAlign := 4 }
  hShortJmpLe := (nat_ble_iff 4 4).1 rfl
  hShortBrIfLe := (nat_ble_iff 4 8).1 rfl

/-- Concrete RISC-V 64 (`RV64GC`) ISA specification (2-byte-aligned):
- `shortJmp`: `C.J` (2B, `[-2048, +2046]`)
- `longJmp`: `JAL x0` (4B, `[-1048576, +1048574]`)
- `shortBrIf`: `C.BEQZ`/`C.BNEZ` (2B, `[-256, +254]`)
- `longBrIf`: single-instruction `B`-type `BEQ`/`BNE` (4B, `[-4096, +4094]`).
-/
@[expose] def riscv64Isa : IsaSpec where
  kind := .riscv64
  numPRegs := 32
  fixedInstBytes := 4
  shortJmp :=
    { byteLen := 2, pcBias := 0, minNeg := 2048, maxPos := 2046
    , dispAlign := 2 }
  longJmp :=
    { byteLen := 4, pcBias := 0, minNeg := 1048576, maxPos := 1048574
    , dispAlign := 2 }
  shortBrIf :=
    { byteLen := 2, pcBias := 0, minNeg := 256, maxPos := 254, dispAlign := 2 }
  longBrIf :=
    { byteLen := 4, pcBias := 0, minNeg := 4096, maxPos := 4094
    , dispAlign := 2 }
  hShortJmpLe := (nat_ble_iff 2 4).1 rfl
  hShortBrIfLe := (nat_ble_iff 2 4).1 rfl

/-! ## 2. Machine Operations, Blocks, and Byte Layout -/

/-- Bounded 6-constructor machine instruction set (`0` `_sparseCasesOn`). -/
inductive MachOp where
  | nop
  | movImm (dstReg imm : Nat)
  | addReg (dstReg lhsReg rhsReg : Nat)
  | jmp (target : Nat) (sz : BranchSize)
  | brIf (condReg target : Nat) (sz : BranchSize)
  | ret (srcReg : Nat)

@[expose] def MachOp.beq : MachOp → MachOp → Bool
  | .nop, .nop => true
  | .nop, .movImm _ _ => false
  | .nop, .addReg _ _ _ => false
  | .nop, .jmp _ _ => false
  | .nop, .brIf _ _ _ => false
  | .nop, .ret _ => false
  | .movImm _ _, .nop => false
  | .movImm d1 i1, .movImm d2 i2 => Nat.beq d1 d2 && Nat.beq i1 i2
  | .movImm _ _, .addReg _ _ _ => false
  | .movImm _ _, .jmp _ _ => false
  | .movImm _ _, .brIf _ _ _ => false
  | .movImm _ _, .ret _ => false
  | .addReg _ _ _, .nop => false
  | .addReg _ _ _, .movImm _ _ => false
  | .addReg d1 l1 r1, .addReg d2 l2 r2 =>
    Nat.beq d1 d2 && Nat.beq l1 l2 && Nat.beq r1 r2
  | .addReg _ _ _, .jmp _ _ => false
  | .addReg _ _ _, .brIf _ _ _ => false
  | .addReg _ _ _, .ret _ => false
  | .jmp _ _, .nop => false
  | .jmp _ _, .movImm _ _ => false
  | .jmp _ _, .addReg _ _ _ => false
  | .jmp t1 s1, .jmp t2 s2 => Nat.beq t1 t2 && BranchSize.beq s1 s2
  | .jmp _ _, .brIf _ _ _ => false
  | .jmp _ _, .ret _ => false
  | .brIf _ _ _, .nop => false
  | .brIf _ _ _, .movImm _ _ => false
  | .brIf _ _ _, .addReg _ _ _ => false
  | .brIf _ _ _, .jmp _ _ => false
  | .brIf c1 t1 s1, .brIf c2 t2 s2 =>
    Nat.beq c1 c2 && Nat.beq t1 t2 && BranchSize.beq s1 s2
  | .brIf _ _ _, .ret _ => false
  | .ret _, .nop => false
  | .ret _, .movImm _ _ => false
  | .ret _, .addReg _ _ _ => false
  | .ret _, .jmp _ _ => false
  | .ret _, .brIf _ _ _ => false
  | .ret r1, .ret r2 => Nat.beq r1 r2

theorem machOp_beq_refl (op : MachOp) : MachOp.beq op op = true := by
  cases op with
  | nop => rfl
  | movImm d i =>
    dsimp only [MachOp.beq]
    rw [nat_beq_refl d, nat_beq_refl i]
    rfl
  | addReg d l r =>
    dsimp only [MachOp.beq]
    rw [nat_beq_refl d, nat_beq_refl l, nat_beq_refl r]
    rfl
  | jmp t s =>
    dsimp only [MachOp.beq]
    rw [nat_beq_refl t, branchSize_beq_refl s]
    rfl
  | brIf c t s =>
    dsimp only [MachOp.beq]
    rw [nat_beq_refl c, nat_beq_refl t, branchSize_beq_refl s]
    rfl
  | ret r => exact nat_beq_refl r

theorem machOp_eq_of_beq : ∀ {a b : MachOp}, MachOp.beq a b = true → a = b
  | .nop, .nop, _ => rfl
  | .movImm d1 i1, .movImm d2 i2, h => by
    have hd := nat_eq_of_beq (bool_and_left h)
    have hi := nat_eq_of_beq (bool_and_right h)
    rw [hd, hi]
  | .addReg d1 l1 r1, .addReg d2 l2 r2, h => by
    have hdl := bool_and_left h
    have hd := nat_eq_of_beq (bool_and_left hdl)
    have hl := nat_eq_of_beq (bool_and_right hdl)
    have hr := nat_eq_of_beq (bool_and_right h)
    rw [hd, hl, hr]
  | .jmp t1 s1, .jmp t2 s2, h => by
    have ht := nat_eq_of_beq (bool_and_left h)
    have hs := branchSize_eq_of_beq (bool_and_right h)
    rw [ht, hs]
  | .brIf c1 t1 s1, .brIf c2 t2 s2, h => by
    have hct := bool_and_left h
    have hc := nat_eq_of_beq (bool_and_left hct)
    have ht := nat_eq_of_beq (bool_and_right hct)
    have hs := branchSize_eq_of_beq (bool_and_right h)
    rw [hc, ht, hs]
  | .ret r1, .ret r2, h => by
    rw [nat_eq_of_beq h]
  | .nop, .movImm _ _, h => nomatch h
  | .nop, .addReg _ _ _, h => nomatch h
  | .nop, .jmp _ _, h => nomatch h
  | .nop, .brIf _ _ _, h => nomatch h
  | .nop, .ret _, h => nomatch h
  | .movImm _ _, .nop, h => nomatch h
  | .movImm _ _, .addReg _ _ _, h => nomatch h
  | .movImm _ _, .jmp _ _, h => nomatch h
  | .movImm _ _, .brIf _ _ _, h => nomatch h
  | .movImm _ _, .ret _, h => nomatch h
  | .addReg _ _ _, .nop, h => nomatch h
  | .addReg _ _ _, .movImm _ _, h => nomatch h
  | .addReg _ _ _, .jmp _ _, h => nomatch h
  | .addReg _ _ _, .brIf _ _ _, h => nomatch h
  | .addReg _ _ _, .ret _, h => nomatch h
  | .jmp _ _, .nop, h => nomatch h
  | .jmp _ _, .movImm _ _, h => nomatch h
  | .jmp _ _, .addReg _ _ _, h => nomatch h
  | .jmp _ _, .brIf _ _ _, h => nomatch h
  | .jmp _ _, .ret _, h => nomatch h
  | .brIf _ _ _, .nop, h => nomatch h
  | .brIf _ _ _, .movImm _ _, h => nomatch h
  | .brIf _ _ _, .addReg _ _ _, h => nomatch h
  | .brIf _ _ _, .jmp _ _, h => nomatch h
  | .brIf _ _ _, .ret _, h => nomatch h
  | .ret _, .nop, h => nomatch h
  | .ret _, .movImm _ _, h => nomatch h
  | .ret _, .addReg _ _ _, h => nomatch h
  | .ret _, .jmp _ _, h => nomatch h
  | .ret _, .brIf _ _ _, h => nomatch h

/-- Canonicalizes `BranchSize` away for semantic equivalence proofs. -/
@[expose] def MachOp.eraseBranchSize : MachOp → MachOp
  | .nop => .nop
  | .movImm d i => .movImm d i
  | .addReg d l r => .addReg d l r
  | .jmp t _ => .jmp t .long_
  | .brIf c t _ => .brIf c t .long_
  | .ret r => .ret r

/-- Selects the unconditional-jump `BranchEncodingSpec` for `sz`. -/
@[expose] def jmpSpec (isa : IsaSpec) : BranchSize → BranchEncodingSpec
  | .short_ => isa.shortJmp
  | .long_ => isa.longJmp

/-- Selects the conditional-branch `BranchEncodingSpec` for `sz`. -/
@[expose] def brIfSpec (isa : IsaSpec) : BranchSize → BranchEncodingSpec
  | .short_ => isa.shortBrIf
  | .long_ => isa.longBrIf

/-- Encoded byte size of a single `MachOp` under `isa`. -/
@[expose] def instSize (isa : IsaSpec) : MachOp → Nat
  | .nop => isa.fixedInstBytes
  | .movImm _ _ => isa.fixedInstBytes
  | .addReg _ _ _ => isa.fixedInstBytes
  | .jmp _ sz => (jmpSpec isa sz).byteLen
  | .brIf _ _ sz => (brIfSpec isa sz).byteLen
  | .ret _ => isa.fixedInstBytes

/-- Basic block identified by `label` containing sequential instructions. -/
structure MachBlock where
  label : Nat
  ops : List MachOp

/-- Full ISA-parameterized machine program tagged with its `MachForm`. -/
structure MachProg where
  isa : IsaSpec
  form : MachForm
  entryBlock : Nat
  blocks : List MachBlock

/-- Exact encoded byte length of a list of instructions (`0` `._unsafe_rec`).
 -/
@[expose] def opsBytes (isa : IsaSpec) : List MachOp → Nat
  | [] => 0
  | op :: rest => instSize isa op + opsBytes isa rest

/-- Exact encoded byte length of a `MachBlock`. -/
@[expose] def blockBytes (isa : IsaSpec) (b : MachBlock) : Nat :=
  opsBytes isa b.ops

/-- Total encoded byte length of a sequence of blocks. -/
@[expose] def totalBytes (isa : IsaSpec) : List MachBlock → Nat
  | [] => 0
  | b :: rest => blockBytes isa b + totalBytes isa rest

/-- Byte offset of the first block matching `targetLabel` from base `acc` (or
`none` if absent). -/
@[expose] def labelOffsetAux (isa : IsaSpec) (targetLabel : Nat) :
    List MachBlock → Nat → Option Nat
  | [], _ => none
  | b :: rest, acc =>
    match Nat.beq b.label targetLabel with
    | true => some acc
    | false => labelOffsetAux isa targetLabel rest (acc + blockBytes isa b)

@[expose] def labelOffset (isa : IsaSpec) (blocks : List MachBlock)
    (targetLabel : Nat) : Option Nat :=
  labelOffsetAux isa targetLabel blocks 0

/-- Symmetric unsigned distance `|a - b|`. -/
@[expose] def absDiff (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b - a
  | false => a - b

theorem absDiff_le_of_le_bound {a b bound : Nat}
    (ha : a ≤ bound) (hb : b ≤ bound) : absDiff a b ≤ bound := by
  dsimp only [absDiff]
  cases Nat.ble a b with
  | true => exact Nat.le_trans (Nat.sub_le b a) hb
  | false => exact Nat.le_trans (Nat.sub_le a b) ha

/-- Checks whether a branch at `srcOff` targeting `tgtOff` fits in `spec`, using
signed PC-base-aware displacement `tgtOff - (srcOff + spec.pcBias)` in
`[-spec.minNeg, +spec.maxPos]` and alignment `spec.dispAlign`. -/
@[expose] def branchSpecFits (spec : BranchEncodingSpec)
    (srcOff tgtOff : Nat) : Bool :=
  let pcBase := srcOff + spec.pcBias
  let alignOk (mag : Nat) : Bool :=
    match spec.dispAlign with
    | 0 => true
    | a => Nat.beq (Nat.mod mag a) 0
  match Nat.ble pcBase tgtOff with
  | true =>
    let fwd := tgtOff - pcBase
    Nat.ble fwd spec.maxPos && alignOk fwd
  | false =>
    let bwd := pcBase - tgtOff
    Nat.ble bwd spec.minNeg && alignOk bwd

/-! ## 3. Operational Semantics (BranchSize-Invariant) -/

/-- Concrete register bank and current block label. -/
structure MachState where
  curLabel : Nat
  regs : Nat → Nat

/-- Updates register `r` to `v` in `regs`. -/
@[expose] def setReg (regs : Nat → Nat) (r v : Nat) : Nat → Nat :=
  fun r' =>
    match Nat.beq r' r with
    | true => v
    | false => regs r'

/-- Outcome of executing a block's instructions. -/
inductive BlockExecResult where
  | jump (nextLabel : Nat) (regs : Nat → Nat)
  | ret (val : Nat)
  | fallthrough (regs : Nat → Nat)

/-- Executes a block's instruction sequence (`0` `._unsafe_rec`), ignoring
`BranchSize` so short and long branches have identical semantics. -/
@[expose] def execOps : List MachOp → (Nat → Nat) → BlockExecResult
  | [], regs => .fallthrough regs
  | op :: rest, regs =>
    match op with
    | .nop => execOps rest regs
    | .movImm dst imm => execOps rest (setReg regs dst imm)
    | .addReg dst l r => execOps rest (setReg regs dst (regs l + regs r))
    | .jmp tgt _ => .jump tgt regs
    | .brIf cond tgt _ =>
      match Nat.beq (regs cond) 0 with
      | true => execOps rest regs
      | false => .jump tgt regs
    | .ret src => .ret (regs src)

/-- Looks up block by `label` along with the optional fallthrough label of the
immediately following block. -/
@[expose] def lookupBlockWithNext (lbl : Nat) :
    List MachBlock → Option (MachBlock × Option Nat)
  | [] => none
  | b :: rest =>
    match Nat.beq b.label lbl with
    | true =>
      match rest with
      | [] => some (b, none)
      | bNext :: _ => some (b, some bNext.label)
    | false => lookupBlockWithNext lbl rest

/-- Single-block step result of a `MachProg`. -/
inductive MachStepOutcome where
  | next (st : MachState)
  | halted (retVal : Nat)
  | stuck

/-- Executes one basic-block step of `blocks` from `st`. -/
@[expose] def stepMachBlocks (blocks : List MachBlock) (st : MachState) :
    MachStepOutcome :=
  match lookupBlockWithNext st.curLabel blocks with
  | none => .stuck
  | some (blk, nextLblOpt) =>
    match execOps blk.ops st.regs with
    | .jump tgt regs' => .next { curLabel := tgt, regs := regs' }
    | .ret v => .halted v
    | .fallthrough regs' =>
      match nextLblOpt with
      | none => .stuck
      | some nextLbl => .next { curLabel := nextLbl, regs := regs' }

/-- Fuel-bounded interpreter via `@Nat.rec` (`0` `._unsafe_rec`). -/
@[expose] def execMachFuel (blocks : List MachBlock) (fuel : Nat)
    (st : MachState) : Option Nat :=
  @Nat.rec (fun _ => MachState → Option Nat)
    (fun _ => none)
    (fun _ ih cur =>
      match stepMachBlocks blocks cur with
      | .next cur' => ih cur'
      | .halted v => some v
      | .stuck => none)
    fuel st

/-- Structural agreement up to `BranchSize` erasure on instruction lists. -/
@[expose] def opsSameSemantics : List MachOp → List MachOp → Prop
  | [], [] => True
  | op1 :: r1, op2 :: r2 =>
    op1.eraseBranchSize = op2.eraseBranchSize ∧ opsSameSemantics r1 r2
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- Structural agreement up to `BranchSize` erasure on block lists. -/
@[expose] def blocksSameSemantics : List MachBlock → List MachBlock → Prop
  | [], [] => True
  | b1 :: r1, b2 :: r2 =>
    b1.label = b2.label ∧ opsSameSemantics b1.ops b2.ops ∧
    blocksSameSemantics r1 r2
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem execOps_sameSemantics :
    ∀ {xs ys : List MachOp},
      opsSameSemantics xs ys →
      ∀ regs, execOps xs regs = execOps ys regs
  | [], [], _, _ => rfl
  | .nop :: xs, .nop :: ys, h, regs =>
    execOps_sameSemantics h.2 regs
  | .movImm d1 i1 :: xs, .movImm d2 i2 :: ys, h, regs => by
    have hOp := h.1
    dsimp only [MachOp.eraseBranchSize] at hOp
    injection hOp with hd hi
    rw [hd, hi]
    exact execOps_sameSemantics h.2 (setReg regs d2 i2)
  | .addReg d1 l1 r1 :: xs, .addReg d2 l2 r2 :: ys, h, regs => by
    have hOp := h.1
    dsimp only [MachOp.eraseBranchSize] at hOp
    injection hOp with hd hl hr
    rw [hd, hl, hr]
    exact execOps_sameSemantics h.2 (setReg regs d2 (regs l2 + regs r2))
  | .jmp t1 _ :: _, .jmp t2 _ :: _, h, _ => by
    have hOp := h.1
    dsimp only [MachOp.eraseBranchSize] at hOp
    injection hOp with ht _
    rw [ht]
    rfl
  | .brIf c1 t1 _ :: xs, .brIf c2 t2 _ :: ys, h, regs => by
    have hOp := h.1
    dsimp only [MachOp.eraseBranchSize] at hOp
    injection hOp with hc ht _
    rw [hc, ht]
    dsimp only [execOps]
    cases Nat.beq (regs c2) 0 with
    | true => exact execOps_sameSemantics h.2 regs
    | false => rfl
  | .ret r1 :: _, .ret r2 :: _, h, _ => by
    have hOp := h.1
    dsimp only [MachOp.eraseBranchSize] at hOp
    injection hOp with hr
    rw [hr]
    rfl
  | .nop :: _, .movImm _ _ :: _, h, _ => nomatch h.1
  | .nop :: _, .addReg _ _ _ :: _, h, _ => nomatch h.1
  | .nop :: _, .jmp _ _ :: _, h, _ => nomatch h.1
  | .nop :: _, .brIf _ _ _ :: _, h, _ => nomatch h.1
  | .nop :: _, .ret _ :: _, h, _ => nomatch h.1
  | .movImm _ _ :: _, .nop :: _, h, _ => nomatch h.1
  | .movImm _ _ :: _, .addReg _ _ _ :: _, h, _ => nomatch h.1
  | .movImm _ _ :: _, .jmp _ _ :: _, h, _ => nomatch h.1
  | .movImm _ _ :: _, .brIf _ _ _ :: _, h, _ => nomatch h.1
  | .movImm _ _ :: _, .ret _ :: _, h, _ => nomatch h.1
  | .addReg _ _ _ :: _, .nop :: _, h, _ => nomatch h.1
  | .addReg _ _ _ :: _, .movImm _ _ :: _, h, _ => nomatch h.1
  | .addReg _ _ _ :: _, .jmp _ _ :: _, h, _ => nomatch h.1
  | .addReg _ _ _ :: _, .brIf _ _ _ :: _, h, _ => nomatch h.1
  | .addReg _ _ _ :: _, .ret _ :: _, h, _ => nomatch h.1
  | .jmp _ _ :: _, .nop :: _, h, _ => nomatch h.1
  | .jmp _ _ :: _, .movImm _ _ :: _, h, _ => nomatch h.1
  | .jmp _ _ :: _, .addReg _ _ _ :: _, h, _ => nomatch h.1
  | .jmp _ _ :: _, .brIf _ _ _ :: _, h, _ => nomatch h.1
  | .jmp _ _ :: _, .ret _ :: _, h, _ => nomatch h.1
  | .brIf _ _ _ :: _, .nop :: _, h, _ => nomatch h.1
  | .brIf _ _ _ :: _, .movImm _ _ :: _, h, _ => nomatch h.1
  | .brIf _ _ _ :: _, .addReg _ _ _ :: _, h, _ => nomatch h.1
  | .brIf _ _ _ :: _, .jmp _ _ :: _, h, _ => nomatch h.1
  | .brIf _ _ _ :: _, .ret _ :: _, h, _ => nomatch h.1
  | .ret _ :: _, .nop :: _, h, _ => nomatch h.1
  | .ret _ :: _, .movImm _ _ :: _, h, _ => nomatch h.1
  | .ret _ :: _, .addReg _ _ _ :: _, h, _ => nomatch h.1
  | .ret _ :: _, .jmp _ _ :: _, h, _ => nomatch h.1
  | .ret _ :: _, .brIf _ _ _ :: _, h, _ => nomatch h.1
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h

theorem stepMachBlocks_sameSemantics :
    ∀ {bs1 bs2 : List MachBlock},
      blocksSameSemantics bs1 bs2 →
      ∀ st, stepMachBlocks bs1 st = stepMachBlocks bs2 st := by
  intro bs1 bs2 hSem st
  have hLkp : ∀ (l : Nat) (xs ys : List MachBlock),
      blocksSameSemantics xs ys →
      match lookupBlockWithNext l xs, lookupBlockWithNext l ys with
      | none, none => True
      | some (b1, n1), some (b2, n2) =>
        opsSameSemantics b1.ops b2.ops ∧ n1 = n2
      | none, some _ => False
      | some _, none => False := by
    intro l xs
    induction xs with
    | nil =>
      intro ys h
      cases ys with
      | nil => exact True.intro
      | cons _ _ => exact False.elim h
    | cons x xr ih =>
      intro ys h
      cases ys with
      | nil => exact False.elim h
      | cons y yr =>
        have hLbl := h.1
        have hOps := h.2.1
        have hTail := h.2.2
        dsimp only [lookupBlockWithNext]
        rw [hLbl]
        cases Nat.beq y.label l with
        | false => exact ih yr hTail
        | true =>
          cases xr with
          | nil =>
            cases yr with
            | nil => exact ⟨hOps, rfl⟩
            | cons _ _ => exact False.elim hTail
          | cons xn xrr =>
            cases yr with
            | nil => exact False.elim hTail
            | cons yn yrr =>
              exact ⟨hOps, congrArg some hTail.1⟩
  have hFound := hLkp st.curLabel bs1 bs2 hSem
  dsimp only [stepMachBlocks]
  cases h1 : lookupBlockWithNext st.curLabel bs1 with
  | none =>
    cases h2 : lookupBlockWithNext st.curLabel bs2 with
    | none => rfl
    | some _ => rw [h1, h2] at hFound; exact False.elim hFound
  | some p1 =>
    cases h2 : lookupBlockWithNext st.curLabel bs2 with
    | none => rw [h1, h2] at hFound; exact False.elim hFound
    | some p2 =>
      rw [h1, h2] at hFound
      dsimp only at hFound
      dsimp only
      rw [execOps_sameSemantics hFound.1 st.regs, hFound.2]

/-- Programs differing only in `BranchSize` execute identically for every fuel
bound and initial state. -/
theorem execMachFuel_sameSemantics {bs1 bs2 : List MachBlock}
    (hSem : blocksSameSemantics bs1 bs2) :
    ∀ fuel st, execMachFuel bs1 fuel st = execMachFuel bs2 fuel st
  | 0, _ => rfl
  | f + 1, st => by
    dsimp only [execMachFuel]
    rw [stepMachBlocks_sameSemantics hSem st]
    cases stepMachBlocks bs2 st with
    | next st' => exact execMachFuel_sameSemantics hSem f st'
    | halted _ => rfl
    | stuck => rfl

end Anneal.Backend.MiniMach

end
