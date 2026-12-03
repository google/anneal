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
public import Anneal.Backend.MiniMach.Core

public section

/-!
# Monotone Fixed-Point Branch Relaxation (`Anneal.Backend.MiniMach.Relax`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, zero `_sparseCasesOn`, axioms `⊆ {propext}`) verification
of iterative variable-length branch relaxation:

1. **One-Pass Widening (`relaxOp`, `relaxOps`, `relaxStep`):** Scans every
   instruction against the current block byte layout and widens any `.short_`
   branch whose signed PC-relative target displacement fails `branchSpecFits`
   (or whose target label is absent) to `.long_`, leaving `.long_` branches and
   non-branch instructions untouched.
2. **Monotonicity (`relaxOp_size_ge`, `relaxOps_bytes_ge`,
   `relaxStep_totalBytes_ge`, `relaxStep_labelOffset_ge`):** Proves every
   instruction size, block byte size, total code size, and block offset is
   monotonically non-decreasing across relaxation iterations.
3. **Bounded Fixed-Point Termination (`countShortBranches`, `relaxLoop`,
   `relaxLoop_reaches_fixpoint`, `fixpoint_allShortBranchesInRange`,
   `relaxProg_reaches_fixpoint`):** Proves each non-fixed-point step strictly
   decreases `countShortBranches`, so `@Nat.rec` fuel
   `countShortBranches blocks` guarantees convergence to an exact fixed point
   where `anyShortBranchOutOfRange = false` (every remaining `.short_` branch
   fits its signed PC-relative `BranchEncodingSpec`; `.long_` branches require
   separately that every target label exists in `blocks` and lies within
   `longJmp`/`longBrIf` bounds, checked by `allBranchesInRange`).
4. **Control-Flow Semantic Preservation (`relaxProg_preserves_exec`):** Proves
   branch relaxation preserves `blocksSameSemantics` and hence bit-for-bit
   identical `execMachFuel` behavior for every fuel bound and initial state.
-/

namespace Anneal.Backend.MiniMach

open Anneal.InitLemmas

/-! ## 1. One-Pass Branch Relaxation and Short-Branch Measure -/

/-- Checks whether a single `MachOp` at byte offset `srcOff` fits in its
selected `BranchSize` against `allBlocks`. -/
@[expose] def opBranchInRange (isa : IsaSpec) (allBlocks : List MachBlock)
    (srcOff : Nat) : MachOp → Bool
  | .nop => true
  | .movImm _ _ => true
  | .addReg _ _ _ => true
  | .jmp tgt sz =>
    match labelOffset isa allBlocks tgt with
    | none => false
    | some tgtOff => branchSpecFits (jmpSpec isa sz) srcOff tgtOff
  | .brIf _ tgt sz =>
    match labelOffset isa allBlocks tgt with
    | none => false
    | some tgtOff => branchSpecFits (brIfSpec isa sz) srcOff tgtOff
  | .ret _ => true

/-- Checks whether a `.short_` branch needs widening at `srcOff`. -/
@[expose] def needsWidening (isa : IsaSpec) (allBlocks : List MachBlock)
    (srcOff : Nat) : MachOp → Bool
  | .nop => false
  | .movImm _ _ => false
  | .addReg _ _ _ => false
  | .jmp tgt sz =>
    match sz with
    | .short_ => !opBranchInRange isa allBlocks srcOff (.jmp tgt .short_)
    | .long_ => false
  | .brIf c tgt sz =>
    match sz with
    | .short_ => !opBranchInRange isa allBlocks srcOff (.brIf c tgt .short_)
    | .long_ => false
  | .ret _ => false

/-- Widens one instruction from `.short_` to `.long_` iff `needsWidening`. -/
@[expose] def relaxOp (isa : IsaSpec) (allBlocks : List MachBlock)
    (srcOff : Nat) (op : MachOp) : MachOp :=
  match op with
  | .nop => .nop
  | .movImm d i => .movImm d i
  | .addReg d l r => .addReg d l r
  | .jmp tgt sz =>
    match sz with
    | .short_ =>
      match opBranchInRange isa allBlocks srcOff (.jmp tgt .short_) with
      | true => .jmp tgt .short_
      | false => .jmp tgt .long_
    | .long_ => .jmp tgt .long_
  | .brIf c tgt sz =>
    match sz with
    | .short_ =>
      match opBranchInRange isa allBlocks srcOff (.brIf c tgt .short_) with
      | true => .brIf c tgt .short_
      | false => .brIf c tgt .long_
    | .long_ => .brIf c tgt .long_
  | .ret r => .ret r

/-- Relaxes an instruction list starting at byte offset `curOff`. -/
@[expose] def relaxOps (isa : IsaSpec) (allBlocks : List MachBlock) :
    List MachOp → Nat → List MachOp
  | [], _ => []
  | op :: rest, curOff =>
    relaxOp isa allBlocks curOff op ::
      relaxOps isa allBlocks rest (curOff + instSize isa op)

/-- Relaxes all blocks in `blocks` against reference layout `allBlocks`. -/
@[expose] def relaxBlocksAux (isa : IsaSpec) (allBlocks : List MachBlock) :
    List MachBlock → Nat → List MachBlock
  | [], _ => []
  | b :: rest, curOff =>
    { label := b.label, ops := relaxOps isa allBlocks b.ops curOff } ::
      relaxBlocksAux isa allBlocks rest (curOff + blockBytes isa b)

/-- One full branch-relaxation pass over `blocks`. -/
@[expose] def relaxStep (isa : IsaSpec) (blocks : List MachBlock) :
    List MachBlock :=
  relaxBlocksAux isa blocks blocks 0

/-- Counts short branches in a single instruction (`0` or `1`). -/
@[expose] def opShortCount : MachOp → Nat
  | .nop => 0
  | .movImm _ _ => 0
  | .addReg _ _ _ => 0
  | .jmp _ sz =>
    match sz with
    | .short_ => 1
    | .long_ => 0
  | .brIf _ _ sz =>
    match sz with
    | .short_ => 1
    | .long_ => 0
  | .ret _ => 0

/-- Counts total `.short_` branches across an instruction list. -/
@[expose] def opsShortCount : List MachOp → Nat
  | [] => 0
  | op :: rest => opShortCount op + opsShortCount rest

/-- Counts total `.short_` branches across a block list. -/
@[expose] def countShortBranches : List MachBlock → Nat
  | [] => 0
  | b :: rest => opsShortCount b.ops + countShortBranches rest

/-- Checks whether any `.short_` branch in `ops` needs widening at `curOff`. -/
@[expose] def opsAnyNeedWiden (isa : IsaSpec) (allBlocks : List MachBlock) :
    List MachOp → Nat → Bool
  | [], _ => false
  | op :: rest, curOff =>
    needsWidening isa allBlocks curOff op ||
      opsAnyNeedWiden isa allBlocks rest (curOff + instSize isa op)

/-- Checks whether any `.short_` branch in `blocks` needs widening. -/
@[expose] def blocksAnyNeedWidenAux (isa : IsaSpec)
    (allBlocks : List MachBlock) : List MachBlock → Nat → Bool
  | [], _ => false
  | b :: rest, curOff =>
    opsAnyNeedWiden isa allBlocks b.ops curOff ||
      blocksAnyNeedWidenAux isa allBlocks rest (curOff + blockBytes isa b)

@[expose] def anyShortBranchOutOfRange (isa : IsaSpec)
    (blocks : List MachBlock) : Bool :=
  blocksAnyNeedWidenAux isa blocks blocks 0

/-- Checks whether EVERY branch (both `.short_` and `.long_`) in `ops` is in
range at `curOff`. -/
@[expose] def opsAllBranchesInRange (isa : IsaSpec)
    (allBlocks : List MachBlock) : List MachOp → Nat → Bool
  | [], _ => true
  | op :: rest, curOff =>
    opBranchInRange isa allBlocks curOff op &&
      opsAllBranchesInRange isa allBlocks rest (curOff + instSize isa op)

@[expose] def blocksAllBranchesInRangeAux (isa : IsaSpec)
    (allBlocks : List MachBlock) : List MachBlock → Nat → Bool
  | [], _ => true
  | b :: rest, curOff =>
    opsAllBranchesInRange isa allBlocks b.ops curOff &&
      blocksAllBranchesInRangeAux isa allBlocks rest (curOff + blockBytes isa b)

@[expose] def allBranchesInRange (isa : IsaSpec)
    (blocks : List MachBlock) : Bool :=
  blocksAllBranchesInRangeAux isa blocks blocks 0

/-- Fuel-bounded monotone relaxation loop (`@Nat.rec`, `0` `._unsafe_rec`). -/
@[expose] def relaxLoop (isa : IsaSpec) (fuel : Nat)
    (blocks : List MachBlock) : List MachBlock :=
  @Nat.rec (fun _ => List MachBlock → List MachBlock)
    (fun bs => bs)
    (fun _ ih bs =>
      match anyShortBranchOutOfRange isa bs with
      | false => bs
      | true => ih (relaxStep isa bs))
    fuel blocks

/-- Top-level total branch-relaxation pass running at most
`countShortBranches p.blocks` iterations and advancing `MachForm` to `.layout`.
 -/
@[expose] def relaxProg (p : MachProg) : MachProg :=
  { p with
    form := .layout
    blocks := relaxLoop p.isa (countShortBranches p.blocks) p.blocks }

/-! ## 2. Monotonicity of Instruction Sizes and Block Offsets -/

theorem relaxOp_size_ge (isa : IsaSpec) (allBlocks : List MachBlock)
    (srcOff : Nat) (op : MachOp) :
    instSize isa op ≤ instSize isa (relaxOp isa allBlocks srcOff op) := by
  cases op with
  | nop => exact Nat.le_refl _
  | movImm _ _ => exact Nat.le_refl _
  | addReg _ _ _ => exact Nat.le_refl _
  | ret _ => exact Nat.le_refl _
  | jmp tgt sz =>
    cases sz with
    | long_ => exact Nat.le_refl _
    | short_ =>
      dsimp only [relaxOp]
      cases opBranchInRange isa allBlocks srcOff (.jmp tgt .short_) with
      | true => exact Nat.le_refl _
      | false => exact isa.hShortJmpLe
  | brIf c tgt sz =>
    cases sz with
    | long_ => exact Nat.le_refl _
    | short_ =>
      dsimp only [relaxOp]
      cases opBranchInRange isa allBlocks srcOff (.brIf c tgt .short_) with
      | true => exact Nat.le_refl _
      | false => exact isa.hShortBrIfLe

theorem relaxOps_bytes_ge (isa : IsaSpec) (allBlocks : List MachBlock) :
    ∀ (ops : List MachOp) (curOff : Nat),
      opsBytes isa ops ≤ opsBytes isa (relaxOps isa allBlocks ops curOff)
  | [], _ => Nat.le_refl 0
  | op :: rest, curOff => by
    dsimp only [relaxOps, opsBytes]
    exact Nat.add_le_add (relaxOp_size_ge isa allBlocks curOff op)
      (relaxOps_bytes_ge isa allBlocks rest (curOff + instSize isa op))

theorem relaxBlocksAux_totalBytes_ge (isa : IsaSpec)
    (allBlocks : List MachBlock) :
    ∀ (bs : List MachBlock) (curOff : Nat),
      totalBytes isa bs ≤ totalBytes isa (relaxBlocksAux isa allBlocks bs curOff)
  | [], _ => Nat.le_refl 0
  | b :: rest, curOff => by
    dsimp only [relaxBlocksAux, totalBytes, blockBytes]
    exact Nat.add_le_add (relaxOps_bytes_ge isa allBlocks b.ops curOff)
      (relaxBlocksAux_totalBytes_ge isa allBlocks rest
        (curOff + blockBytes isa b))

/-- **Monotonicity of Total Code Size (`relaxStep_totalBytes_ge`):** One
relaxation pass never shrinks total code size. -/
theorem relaxStep_totalBytes_ge (isa : IsaSpec) (blocks : List MachBlock) :
    totalBytes isa blocks ≤ totalBytes isa (relaxStep isa blocks) :=
  relaxBlocksAux_totalBytes_ge isa blocks blocks 0

private theorem labelOffsetAux_mono (isa : IsaSpec) (targetLabel : Nat) :
    ∀ (allBlocks bs : List MachBlock) (curOff acc1 acc2 : Nat),
      acc1 ≤ acc2 →
      match labelOffsetAux isa targetLabel bs acc1,
            labelOffsetAux isa targetLabel (relaxBlocksAux isa allBlocks bs curOff) acc2 with
      | none, none => True
      | some o1, some o2 => o1 ≤ o2
      | none, some _ => False
      | some _, none => False
  | _, [], _, _, _, _ => True.intro
  | allBlocks, b :: rest, curOff, acc1, acc2, hAcc => by
    dsimp only [relaxBlocksAux, labelOffsetAux]
    cases Nat.beq b.label targetLabel with
    | true => exact hAcc
    | false =>
      have hBlk : blockBytes isa b ≤
          blockBytes isa { label := b.label, ops := relaxOps isa allBlocks b.ops curOff } :=
        relaxOps_bytes_ge isa allBlocks b.ops curOff
      exact labelOffsetAux_mono isa targetLabel allBlocks rest
        (curOff + blockBytes isa b) (acc1 + blockBytes isa b)
        (acc2 + blockBytes isa { label := b.label, ops := relaxOps isa allBlocks b.ops curOff })
        (Nat.add_le_add hAcc hBlk)

/-- **Monotonicity of Label Offsets (`relaxStep_labelOffset_ge`):** Every
existing block label remains present after `relaxStep` at a monotonically
non-decreasing byte offset. -/
theorem relaxStep_labelOffset_ge (isa : IsaSpec) (blocks : List MachBlock)
    (lbl ofs : Nat) (hOfs : labelOffset isa blocks lbl = some ofs) :
    ∃ ofs', labelOffset isa (relaxStep isa blocks) lbl = some ofs' ∧
      ofs ≤ ofs' := by
  have hM := labelOffsetAux_mono isa lbl blocks blocks 0 0 0 (Nat.le_refl 0)
  dsimp only [labelOffset] at hOfs
  dsimp only [labelOffset, relaxStep]
  rw [hOfs] at hM
  cases hNew : labelOffsetAux isa lbl (relaxBlocksAux isa blocks blocks 0) 0 with
  | none => rw [hNew] at hM; exact False.elim hM
  | some ofs' =>
    rw [hNew] at hM
    exact ⟨ofs', rfl, hM⟩

/-! ## 3. Strict Measure Descent and Guaranteed Fixed-Point Convergence -/

private theorem relaxOp_shortCount_le (isa : IsaSpec)
    (allBlocks : List MachBlock) (srcOff : Nat) (op : MachOp) :
    opShortCount (relaxOp isa allBlocks srcOff op) ≤ opShortCount op := by
  cases op with
  | nop => exact Nat.le_refl 0
  | movImm _ _ => exact Nat.le_refl 0
  | addReg _ _ _ => exact Nat.le_refl 0
  | ret _ => exact Nat.le_refl 0
  | jmp tgt sz =>
    cases sz with
    | long_ => exact Nat.le_refl 0
    | short_ =>
      dsimp only [relaxOp, opShortCount]
      cases opBranchInRange isa allBlocks srcOff (.jmp tgt .short_) with
      | true => exact Nat.le_refl 1
      | false => exact Nat.zero_le 1
  | brIf c tgt sz =>
    cases sz with
    | long_ => exact Nat.le_refl 0
    | short_ =>
      dsimp only [relaxOp, opShortCount]
      cases opBranchInRange isa allBlocks srcOff (.brIf c tgt .short_) with
      | true => exact Nat.le_refl 1
      | false => exact Nat.zero_le 1

private theorem relaxOp_shortCount_lt_of_needs (isa : IsaSpec)
    (allBlocks : List MachBlock) (srcOff : Nat) (op : MachOp)
    (hNeed : needsWidening isa allBlocks srcOff op = true) :
    opShortCount (relaxOp isa allBlocks srcOff op) < opShortCount op := by
  cases op with
  | nop => nomatch hNeed
  | movImm _ _ => nomatch hNeed
  | addReg _ _ _ => nomatch hNeed
  | ret _ => nomatch hNeed
  | jmp tgt sz =>
    cases sz with
    | long_ => nomatch hNeed
    | short_ =>
      dsimp only [needsWidening] at hNeed
      cases hFit : opBranchInRange isa allBlocks srcOff (.jmp tgt .short_) with
      | true => rw [hFit] at hNeed; nomatch hNeed
      | false =>
        dsimp only [relaxOp]
        rw [hFit]
        exact Nat.zero_lt_one
  | brIf c tgt sz =>
    cases sz with
    | long_ => nomatch hNeed
    | short_ =>
      dsimp only [needsWidening] at hNeed
      cases hFit : opBranchInRange isa allBlocks srcOff (.brIf c tgt .short_) with
      | true => rw [hFit] at hNeed; nomatch hNeed
      | false =>
        dsimp only [relaxOp]
        rw [hFit]
        exact Nat.zero_lt_one

private theorem relaxOps_shortCount_le (isa : IsaSpec)
    (allBlocks : List MachBlock) :
    ∀ (ops : List MachOp) (curOff : Nat),
      opsShortCount (relaxOps isa allBlocks ops curOff) ≤ opsShortCount ops
  | [], _ => Nat.le_refl 0
  | op :: rest, curOff => by
    dsimp only [relaxOps, opsShortCount]
    exact Nat.add_le_add (relaxOp_shortCount_le isa allBlocks curOff op)
      (relaxOps_shortCount_le isa allBlocks rest (curOff + instSize isa op))

private theorem nat_add_lt_of_lt_le {a b c d : Nat} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 c) (Nat.add_le_add_left h2 b)

private theorem nat_add_lt_of_le_lt {a b c d : Nat} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 c) (Nat.add_lt_add_left h2 b)

private theorem relaxOps_shortCount_lt_of_need (isa : IsaSpec)
    (allBlocks : List MachBlock) :
    ∀ (ops : List MachOp) (curOff : Nat),
      opsAnyNeedWiden isa allBlocks ops curOff = true →
      opsShortCount (relaxOps isa allBlocks ops curOff) < opsShortCount ops
  | [], _, h => nomatch h
  | op :: rest, curOff, h => by
    dsimp only [opsAnyNeedWiden] at h
    dsimp only [relaxOps, opsShortCount]
    cases (bool_or_eq_true_iff _ _).1 h with
    | inl hHead =>
      exact nat_add_lt_of_lt_le
        (relaxOp_shortCount_lt_of_needs isa allBlocks curOff op hHead)
        (relaxOps_shortCount_le isa allBlocks rest (curOff + instSize isa op))
    | inr hTail =>
      exact nat_add_lt_of_le_lt
        (relaxOp_shortCount_le isa allBlocks curOff op)
        (relaxOps_shortCount_lt_of_need isa allBlocks rest
          (curOff + instSize isa op) hTail)

private theorem relaxBlocksAux_shortCount_le (isa : IsaSpec)
    (allBlocks : List MachBlock) :
    ∀ (bs : List MachBlock) (curOff : Nat),
      countShortBranches (relaxBlocksAux isa allBlocks bs curOff) ≤
        countShortBranches bs
  | [], _ => Nat.le_refl 0
  | b :: rest, curOff => by
    dsimp only [relaxBlocksAux, countShortBranches]
    exact Nat.add_le_add (relaxOps_shortCount_le isa allBlocks b.ops curOff)
      (relaxBlocksAux_shortCount_le isa allBlocks rest
        (curOff + blockBytes isa b))

private theorem relaxBlocksAux_shortCount_lt_of_need (isa : IsaSpec)
    (allBlocks : List MachBlock) :
    ∀ (bs : List MachBlock) (curOff : Nat),
      blocksAnyNeedWidenAux isa allBlocks bs curOff = true →
      countShortBranches (relaxBlocksAux isa allBlocks bs curOff) <
        countShortBranches bs
  | [], _, h => nomatch h
  | b :: rest, curOff, h => by
    dsimp only [blocksAnyNeedWidenAux] at h
    dsimp only [relaxBlocksAux, countShortBranches]
    cases (bool_or_eq_true_iff _ _).1 h with
    | inl hHead =>
      exact nat_add_lt_of_lt_le
        (relaxOps_shortCount_lt_of_need isa allBlocks b.ops curOff hHead)
        (relaxBlocksAux_shortCount_le isa allBlocks rest
          (curOff + blockBytes isa b))
    | inr hTail =>
      exact nat_add_lt_of_le_lt
        (relaxOps_shortCount_le isa allBlocks b.ops curOff)
        (relaxBlocksAux_shortCount_lt_of_need isa allBlocks rest
          (curOff + blockBytes isa b) hTail)

theorem relaxStep_shortCount_lt (isa : IsaSpec) (blocks : List MachBlock)
    (hNeed : anyShortBranchOutOfRange isa blocks = true) :
    countShortBranches (relaxStep isa blocks) < countShortBranches blocks :=
  relaxBlocksAux_shortCount_lt_of_need isa blocks blocks 0 hNeed

private theorem relaxOp_eq_self_of_not_need (isa : IsaSpec)
    (allBlocks : List MachBlock) (srcOff : Nat) (op : MachOp)
    (hNo : needsWidening isa allBlocks srcOff op = false) :
    relaxOp isa allBlocks srcOff op = op := by
  cases op with
  | nop => rfl
  | movImm _ _ => rfl
  | addReg _ _ _ => rfl
  | ret _ => rfl
  | jmp tgt sz =>
    cases sz with
    | long_ => rfl
    | short_ =>
      dsimp only [needsWidening] at hNo
      cases hFit : opBranchInRange isa allBlocks srcOff (.jmp tgt .short_) with
      | false => rw [hFit] at hNo; nomatch hNo
      | true => dsimp only [relaxOp]; rw [hFit]
  | brIf c tgt sz =>
    cases sz with
    | long_ => rfl
    | short_ =>
      dsimp only [needsWidening] at hNo
      cases hFit : opBranchInRange isa allBlocks srcOff (.brIf c tgt .short_) with
      | false => rw [hFit] at hNo; nomatch hNo
      | true => dsimp only [relaxOp]; rw [hFit]

private theorem relaxOps_eq_self_of_not_need (isa : IsaSpec)
    (allBlocks : List MachBlock) :
    ∀ (ops : List MachOp) (curOff : Nat),
      opsAnyNeedWiden isa allBlocks ops curOff = false →
      relaxOps isa allBlocks ops curOff = ops
  | [], _, _ => rfl
  | op :: rest, curOff, hNo => by
    dsimp only [opsAnyNeedWiden] at hNo
    have hHead : needsWidening isa allBlocks curOff op = false := by
      cases h1 : needsWidening isa allBlocks curOff op with
      | false => rfl
      | true => rw [h1] at hNo; nomatch hNo
    have hTail : opsAnyNeedWiden isa allBlocks rest (curOff + instSize isa op) = false := by
      rw [hHead] at hNo
      exact hNo
    dsimp only [relaxOps]
    rw [relaxOp_eq_self_of_not_need isa allBlocks curOff op hHead,
        relaxOps_eq_self_of_not_need isa allBlocks rest _ hTail]

private theorem relaxBlocksAux_eq_self_of_not_need (isa : IsaSpec)
    (allBlocks : List MachBlock) :
    ∀ (bs : List MachBlock) (curOff : Nat),
      blocksAnyNeedWidenAux isa allBlocks bs curOff = false →
      relaxBlocksAux isa allBlocks bs curOff = bs
  | [], _, _ => rfl
  | b :: rest, curOff, hNo => by
    dsimp only [blocksAnyNeedWidenAux] at hNo
    have hHead : opsAnyNeedWiden isa allBlocks b.ops curOff = false := by
      cases h1 : opsAnyNeedWiden isa allBlocks b.ops curOff with
      | false => rfl
      | true => rw [h1] at hNo; nomatch hNo
    have hTail : blocksAnyNeedWidenAux isa allBlocks rest
        (curOff + blockBytes isa b) = false := by
      rw [hHead] at hNo
      exact hNo
    dsimp only [relaxBlocksAux]
    rw [relaxOps_eq_self_of_not_need isa allBlocks b.ops curOff hHead,
        relaxBlocksAux_eq_self_of_not_need isa allBlocks rest _ hTail]

theorem relaxStep_fixpoint_of_no_widen (isa : IsaSpec)
    (blocks : List MachBlock)
    (hNo : anyShortBranchOutOfRange isa blocks = false) :
    relaxStep isa blocks = blocks :=
  relaxBlocksAux_eq_self_of_not_need isa blocks blocks 0 hNo

/-- **Guaranteed Fixed-Point Convergence (`relaxLoop_reaches_fixpoint`):** For
any fuel `fuel ≥ countShortBranches blocks`, `relaxLoop` converges to a fixed
point where `anyShortBranchOutOfRange = false` and `relaxStep = id`. -/
theorem relaxLoop_reaches_fixpoint (isa : IsaSpec) :
    ∀ (fuel : Nat) (blocks : List MachBlock),
      countShortBranches blocks ≤ fuel →
      anyShortBranchOutOfRange isa (relaxLoop isa fuel blocks) = false ∧
      relaxStep isa (relaxLoop isa fuel blocks) = relaxLoop isa fuel blocks
  | 0, blocks, hLe => by
    dsimp only [relaxLoop]
    cases hNeed : anyShortBranchOutOfRange isa blocks with
    | false => exact ⟨rfl, relaxStep_fixpoint_of_no_widen isa blocks hNeed⟩
    | true =>
      have hLt := relaxStep_shortCount_lt isa blocks hNeed
      have hLt0 : countShortBranches (relaxStep isa blocks) < 0 :=
        Nat.lt_of_lt_of_le hLt hLe
      exact False.elim (Nat.not_lt_zero _ hLt0)
  | f + 1, blocks, hLe => by
    dsimp only [relaxLoop]
    cases hNeed : anyShortBranchOutOfRange isa blocks with
    | false =>
      dsimp only
      exact ⟨hNeed, relaxStep_fixpoint_of_no_widen isa blocks hNeed⟩
    | true =>
      have hLt := relaxStep_shortCount_lt isa blocks hNeed
      have hNextLe : countShortBranches (relaxStep isa blocks) ≤ f :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)
      exact relaxLoop_reaches_fixpoint isa f (relaxStep isa blocks) hNextLe

/-- Every fixed point of `relaxStep` has zero out-of-range `.short_` branches.
-/
theorem fixpoint_allShortBranchesInRange (isa : IsaSpec)
    (blocks : List MachBlock)
    (hFix : relaxStep isa blocks = blocks) :
    anyShortBranchOutOfRange isa blocks = false := by
  cases hNeed : anyShortBranchOutOfRange isa blocks with
  | false => rfl
  | true =>
    have hLt := relaxStep_shortCount_lt isa blocks hNeed
    rw [hFix] at hLt
    exact False.elim (Nat.lt_irrefl _ hLt)

/-- Top-level termination and fixed-point theorem for `relaxProg`. -/
theorem relaxProg_reaches_fixpoint (p : MachProg) :
    anyShortBranchOutOfRange p.isa (relaxProg p).blocks = false ∧
    relaxStep p.isa (relaxProg p).blocks = (relaxProg p).blocks :=
  relaxLoop_reaches_fixpoint p.isa (countShortBranches p.blocks) p.blocks
    (Nat.le_refl _)

/-! ## 4. Control-Flow & Execution Semantics Preservation -/

private theorem relaxOp_eraseBranchSize (isa : IsaSpec)
    (allBlocks : List MachBlock) (srcOff : Nat) (op : MachOp) :
    op.eraseBranchSize = (relaxOp isa allBlocks srcOff op).eraseBranchSize := by
  cases op with
  | nop => rfl
  | movImm _ _ => rfl
  | addReg _ _ _ => rfl
  | ret _ => rfl
  | jmp tgt sz =>
    cases sz with
    | long_ => rfl
    | short_ =>
      dsimp only [relaxOp]
      cases opBranchInRange isa allBlocks srcOff (.jmp tgt .short_) <;> rfl
  | brIf c tgt sz =>
    cases sz with
    | long_ => rfl
    | short_ =>
      dsimp only [relaxOp]
      cases opBranchInRange isa allBlocks srcOff (.brIf c tgt .short_) <;> rfl

private theorem relaxOps_sameSemantics (isa : IsaSpec)
    (allBlocks : List MachBlock) :
    ∀ (ops : List MachOp) (curOff : Nat),
      opsSameSemantics ops (relaxOps isa allBlocks ops curOff)
  | [], _ => True.intro
  | op :: rest, curOff =>
    ⟨relaxOp_eraseBranchSize isa allBlocks curOff op,
     relaxOps_sameSemantics isa allBlocks rest (curOff + instSize isa op)⟩

private theorem relaxBlocksAux_sameSemantics (isa : IsaSpec)
    (allBlocks : List MachBlock) :
    ∀ (bs : List MachBlock) (curOff : Nat),
      blocksSameSemantics bs (relaxBlocksAux isa allBlocks bs curOff)
  | [], _ => True.intro
  | b :: rest, curOff =>
    ⟨rfl,
     relaxOps_sameSemantics isa allBlocks b.ops curOff,
     relaxBlocksAux_sameSemantics isa allBlocks rest (curOff + blockBytes isa b)⟩

theorem relaxStep_sameSemantics (isa : IsaSpec) (blocks : List MachBlock) :
    blocksSameSemantics blocks (relaxStep isa blocks) :=
  relaxBlocksAux_sameSemantics isa blocks blocks 0

private theorem opsSameSemantics_refl : ∀ (ops : List MachOp), opsSameSemantics ops ops
  | [] => True.intro
  | _ :: rest => ⟨rfl, opsSameSemantics_refl rest⟩

private theorem blocksSameSemantics_refl :
    ∀ (bs : List MachBlock), blocksSameSemantics bs bs
  | [] => True.intro
  | b :: rest => ⟨rfl, opsSameSemantics_refl b.ops, blocksSameSemantics_refl rest⟩

private theorem opsSameSemantics_trans :
    ∀ {xs ys zs : List MachOp},
      opsSameSemantics xs ys → opsSameSemantics ys zs → opsSameSemantics xs zs
  | [], [], [], _, _ => True.intro
  | _ :: _, _ :: _, _ :: _, h1, h2 =>
    ⟨Eq.trans h1.1 h2.1, opsSameSemantics_trans h1.2 h2.2⟩
  | [], _ :: _, _, h1, _ => False.elim h1
  | _ :: _, [], _, h1, _ => False.elim h1
  | [], [], _ :: _, _, h2 => False.elim h2
  | _ :: _, _ :: _, [], _, h2 => False.elim h2

private theorem blocksSameSemantics_trans :
    ∀ {xs ys zs : List MachBlock},
      blocksSameSemantics xs ys →
      blocksSameSemantics ys zs →
      blocksSameSemantics xs zs
  | [], [], [], _, _ => True.intro
  | _ :: _, _ :: _, _ :: _, h1, h2 =>
    ⟨Eq.trans h1.1 h2.1,
     opsSameSemantics_trans h1.2.1 h2.2.1,
     blocksSameSemantics_trans h1.2.2 h2.2.2⟩
  | [], _ :: _, _, h1, _ => False.elim h1
  | _ :: _, [], _, h1, _ => False.elim h1
  | [], [], _ :: _, _, h2 => False.elim h2
  | _ :: _, _ :: _, [], _, h2 => False.elim h2

theorem relaxLoop_sameSemantics (isa : IsaSpec) :
    ∀ (fuel : Nat) (blocks : List MachBlock),
      blocksSameSemantics blocks (relaxLoop isa fuel blocks)
  | 0, blocks => blocksSameSemantics_refl blocks
  | f + 1, blocks => by
    dsimp only [relaxLoop]
    cases anyShortBranchOutOfRange isa blocks with
    | false => exact blocksSameSemantics_refl blocks
    | true =>
      exact blocksSameSemantics_trans
        (relaxStep_sameSemantics isa blocks)
        (relaxLoop_sameSemantics isa f (relaxStep isa blocks))

/-- **Semantic Preservation of Branch Relaxation (`relaxProg_preserves_exec`):**
Relaxing branches never alters program execution for any fuel bound or initial
machine state. -/
theorem relaxProg_preserves_exec (p : MachProg) (fuel : Nat) (st : MachState) :
    execMachFuel p.blocks fuel st = execMachFuel (relaxProg p).blocks fuel st :=
  execMachFuel_sameSemantics
    (relaxLoop_sameSemantics p.isa (countShortBranches p.blocks) p.blocks)
    fuel st

end Anneal.Backend.MiniMach

end
