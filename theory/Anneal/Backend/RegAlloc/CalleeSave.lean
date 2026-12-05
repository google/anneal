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
public import Anneal.Backend.RegAlloc.LaneView
public import Anneal.Backend.RegAlloc.Checker

public section

/-!
# Callee-Saved Register Protocol and Shrink-Wrapping (`Anneal.Backend.RegAlloc.CalleeSave`)

Models callee-saved register preservation over `Anneal.Backend.RegAlloc.Checker`
via entry/exit virtual-register tokens:

1. **Entry Seeding (`calleeSaveToken`, `initialCalleeSaveState`,
   `calleeSaveAbi`):**
   Seeds each callee-saved register `r ∈ calleeSaved` at function entry with
   virtual-register token `calleeSaveToken r` at `.w64` (exact entry state,
   never `Top`), and installs the matching return obligation in
   `AbiConfig.retRequired`.
2. **Call Clobber Preservation (`applyPRegClobbers_preserves_non_clobbered`,
   `killPRegFamilies_preserves_calleeSaved`):** Proves that caller-saved call
   clobbers leave non-clobbered callee-saved registers and their symbolic
   tokens untouched.
3. **Shrink-Wrap Save/Restore Moves (`shrinkWrapSaveMove`,
   `shrinkWrapRestoreMove`,
   `shrinkWrap_save_clobber_restore_preserves_value`):**
   Supports zero-overhead fast paths (where callee-saved registers remain
   untouched) paired with slow paths that spill and reload callee-saved
   registers only when needed.
4. **Multi-Block Return Preservation
   (`callee_saved_preserved_of_checkRegAlloc`):**
   Proves that for every multi-block CFG accepted by `checkRegAlloc` under
   `calleeSaveAbi entryParams calleeSaved callerSaved` that additionally
   satisfies `vfuncPreservesTokens calleeSaved vf = true` (ensuring `vf` does
   not overwrite reserved `calleeSaveToken r = 10000 + r.idx` virtual
   registers), every terminating execution preserves the 64-bit entry value of
   every `r ∈ calleeSaved` upon return.
-/

namespace Anneal.Backend.RegAlloc

open Anneal.InitLemmas

/-! ## 1. Callee-Save Tokens, Entry Seeding, and Return Checking -/

/-- Base virtual-register index reserved for callee-saved entry tokens. -/
@[expose] def calleeSaveTokenBase : Nat := 10000

/-- Virtual-register token representing the caller's entry 64-bit value of
callee-saved physical register `r`. -/
@[expose] def calleeSaveToken (r : PReg) : VReg :=
  calleeSaveTokenBase + r.idx

theorem calleeSaveToken_inj {r1 r2 : PReg}
    (h : calleeSaveToken r1 = calleeSaveToken r2) : r1 = r2 := by
  cases r1 with
  | mk i1 =>
    cases r2 with
    | mk i2 =>
      have hIdx : i1 = i2 := Nat.add_left_cancel h
      subst hIdx
      rfl

/-- Initial width-tagged bindings seeding each `r ∈ calleeSaved` with its
64-bit entry token `calleeSaveToken r`. -/
@[expose] noncomputable def initialCalleeSaveState (calleeSaved : List PReg) : SymState :=
  listMap (fun r => { alloc := .preg r, width := .w64, vreg := calleeSaveToken r })
    calleeSaved

/-- Checks at return that every `r ∈ calleeSaved` holds `calleeSaveToken r`
at `.w64`. -/
@[expose] noncomputable def checkCalleeSavedAtReturn (calleeSaved : List PReg)
    (st : SymState) : Bool :=
  listAll (fun r => hasVRegWidth st (.preg r) .w64 (calleeSaveToken r)) calleeSaved

/-- Builds an `AbiConfig` seeding `entryParams` plus `calleeSaved` tokens at
entry, requiring all `calleeSaved` tokens at every return terminator, enforcing
`callerSaved` call clobbers, and bounding the trusted physical register file at
`numPRegs`. -/
@[expose] noncomputable def calleeSaveAbi (entryParams : SymState)
    (calleeSaved : List PReg) (callerSaved : List PReg := [])
    (numPRegs : Nat := 16) : AbiConfig where
  entryBindings := entryParams ++ initialCalleeSaveState calleeSaved
  retRequired := initialCalleeSaveState calleeSaved
  callerSaved := callerSaved
  numPRegs := numPRegs

theorem checkCalleeSavedAtReturn_eq_subState :
    ∀ (calleeSaved : List PReg) (st : SymState),
      checkCalleeSavedAtReturn calleeSaved st =
        subState (initialCalleeSaveState calleeSaved) st
  | [], _ => rfl
  | r :: rs, st => by
    change (hasVRegWidth st (.preg r) .w64 (calleeSaveToken r) &&
        checkCalleeSavedAtReturn rs st) =
      (hasVRegWidth st (.preg r) .w64 (calleeSaveToken r) &&
        subState (initialCalleeSaveState rs) st)
    rw [checkCalleeSavedAtReturn_eq_subState rs st]

theorem initialCalleeSaveState_compat (calleeSaved : List PReg)
    (vregs : VReg → Nat) (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (hTokens : ∀ r, r ∈ calleeSaved → vregs (calleeSaveToken r) = pregs r) :
    StateCompat (initialCalleeSaveState calleeSaved) vregs pregs spills := by
  intro b hMem
  have ⟨r, hIn, hEq⟩ := mem_listMap hMem
  subst hEq
  change readSubReg64 (pregs r) .w64 = truncateWidth .w64 (vregs (calleeSaveToken r))
  rw [hTokens r hIn]
  rfl

theorem calleeSaveAbi_entry_compat (entryParams : SymState)
    (calleeSaved : List PReg) (callerSaved : List PReg := [])
    {numPRegs : Nat}
    (vregs : VReg → Nat) (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (hParams : StateCompat entryParams vregs pregs spills)
    (hTokens : ∀ r, r ∈ calleeSaved → vregs (calleeSaveToken r) = pregs r) :
    StateCompat (calleeSaveAbi entryParams calleeSaved callerSaved numPRegs).entryBindings
      vregs pregs spills := by
  intro b hMem
  cases mem_append_cases hMem with
  | inl hP => exact hParams b hP
  | inr hC => exact initialCalleeSaveState_compat calleeSaved vregs pregs spills hTokens b hC

/-! ## 2. Call-Clobber Non-Interference for Callee-Saved Registers -/

/-- Checks that `r` does not appear in `rs` (e.g., caller-saved clobber list).
 -/
@[expose] noncomputable def pregNotIn (r : PReg) (rs : List PReg) : Bool :=
  listAll (fun c => !(PReg.beq c r)) rs

theorem applyPRegClobbers_preserves_non_clobbered (clobberVal : PReg → Nat)
    (r : PReg) :
    ∀ (callerSaved : List PReg) (pregs : PReg → Nat),
      pregNotIn r callerSaved = true →
      applyPRegClobbers pregs clobberVal callerSaved r = pregs r
  | [], _, _ => rfl
  | c :: cs, pregs, hNotIn => by
    have hNeB : PReg.beq c r = false := bool_not_true_eq_false (bool_and_left hNotIn)
    have hNe : r ≠ c := fun hEq => by
      subst hEq; rw [preg_beq_refl] at hNeB; nomatch hNeB
    have hRest := bool_and_right hNotIn
    change applyPRegClobbers (updatePReg pregs c (clobberVal c)) clobberVal cs r = pregs r
    rw [applyPRegClobbers_preserves_non_clobbered clobberVal r cs _ hRest]
    exact updatePReg_ne pregs hNe (clobberVal c)

theorem killPRegFamilies_preserves_calleeSaved (r : PReg) (w : LaneView) (v : VReg) :
    ∀ (callerSaved : List PReg) (st : SymState),
      pregNotIn r callerSaved = true →
      { alloc := .preg r, width := w, vreg := v } ∈ st →
      { alloc := .preg r, width := w, vreg := v } ∈ killPRegFamilies st callerSaved
  | [], _, _, hMem => hMem
  | c :: cs, st, hNotIn, hMem => by
    have hNeB : PReg.beq c r = false := bool_not_true_eq_false (bool_and_left hNotIn)
    have hNeRev : PReg.beq r c = false := by
      cases hR : PReg.beq r c with
      | false => rfl
      | true =>
        have hEq := preg_eq_of_beq hR
        subst hEq
        rw [preg_beq_refl] at hNeB
        nomatch hNeB
    have hKeep : { alloc := .preg r, width := w, vreg := v } ∈ killAllocFamily st (.preg c) := by
      apply mem_listFilter_of hMem
      change !(PReg.beq r c) = true
      rw [hNeRev]
      rfl
    exact killPRegFamilies_preserves_calleeSaved r w v cs _ (bool_and_right hNotIn) hKeep

/-! ## 3. Shrink-Wrap Save and Restore Moves -/

/-- Shrink-wrap save move: spills callee-saved register `r` into private spill
slot `slot` at `.w64` only on paths that actually overwrite `r`. -/
@[expose] def shrinkWrapSaveMove (r : PReg) (slot : SpillSlot) : EditMove where
  into := .spill slot
  from_ := .preg r
  width := .w64

/-- Shrink-wrap restore move: reloads callee-saved register `r` from `slot` at
`.w64` before returning or rejoining paths where `r` was untouched. -/
@[expose] def shrinkWrapRestoreMove (r : PReg) (slot : SpillSlot) : EditMove where
  into := .preg r
  from_ := .spill slot
  width := .w64

/-- Symbolic soundness of a shrink-wrap save move: if `r` holds
`calleeSaveToken r` at `.w64`, then after `shrinkWrapSaveMove r slot` the spill
slot `slot` holds `calleeSaveToken r` at `.w64`. -/
theorem shrinkWrapSaveMove_records_token (st : SymState) (r : PReg)
    (slot : SpillSlot)
    (hHas : hasVRegWidth st (.preg r) .w64 (calleeSaveToken r) = true) :
    hasVRegWidth (updateEditMove st (shrinkWrapSaveMove r slot))
      (.spill slot) .w64 (calleeSaveToken r) = true := by
  have hInSt := hasVRegWidth_mem hHas
  have hFilter : ({ alloc := .preg r, width := .w64, vreg := calleeSaveToken r } : SymBinding) ∈
      listFilter (fun b => Allocation.beq b.alloc (.preg r) && LaneView.beq b.width .w64) st := by
    apply mem_listFilter_of hInSt
    change (PReg.beq r r && true) = true
    rw [preg_beq_refl]
    rfl
  have hCopied : ({ alloc := .spill slot, width := .w64, vreg := calleeSaveToken r } : SymBinding) ∈
      listMap (fun b => ({ alloc := .spill slot, width := .w64, vreg := b.vreg } : SymBinding))
        (listFilter (fun b => Allocation.beq b.alloc (.preg r) && LaneView.beq b.width .w64) st) :=
    mem_listMap_of hFilter
  have hInUpd : ({ alloc := .spill slot, width := .w64, vreg := calleeSaveToken r } : SymBinding) ∈
      updateEditMove st (shrinkWrapSaveMove r slot) :=
    mem_append_right _ hCopied
  exact listAny_of_mem hInUpd (symBinding_beq_refl _)

/-- Symbolic soundness of a shrink-wrap restore move: if `slot` holds
`calleeSaveToken r` at `.w64`, then after `shrinkWrapRestoreMove r slot`
physical register `r` again holds `calleeSaveToken r` at `.w64`. -/
theorem shrinkWrapRestoreMove_restores_token (st : SymState) (r : PReg)
    (slot : SpillSlot)
    (hHas : hasVRegWidth st (.spill slot) .w64 (calleeSaveToken r) = true) :
    hasVRegWidth (updateEditMove st (shrinkWrapRestoreMove r slot))
      (.preg r) .w64 (calleeSaveToken r) = true := by
  have hInSt := hasVRegWidth_mem hHas
  have hFilter : ({ alloc := .spill slot, width := .w64, vreg := calleeSaveToken r } : SymBinding) ∈
      listFilter (fun b => Allocation.beq b.alloc (.spill slot) && LaneView.beq b.width .w64) st := by
    apply mem_listFilter_of hInSt
    change (Nat.beq slot slot && true) = true
    rw [nat_beq_refl]
    rfl
  have hCopied : ({ alloc := .preg r, width := .w64, vreg := calleeSaveToken r } : SymBinding) ∈
      listMap (fun b => ({ alloc := .preg r, width := .w64, vreg := b.vreg } : SymBinding))
        (listFilter (fun b => Allocation.beq b.alloc (.spill slot) && LaneView.beq b.width .w64) st) :=
    mem_listMap_of hFilter
  have hInUpd : ({ alloc := .preg r, width := .w64, vreg := calleeSaveToken r } : SymBinding) ∈
      updateEditMove st (shrinkWrapRestoreMove r slot) :=
    mem_append_right _ hCopied
  exact listAny_of_mem hInUpd (symBinding_beq_refl _)

/-- Concrete shrink-wrap round-trip: saving `r` to `slot`, clobbering any
register list `clobbers` (even including `r` itself!), and restoring `r` from
`slot` recovers the exact 64-bit entry value of `r`. -/
theorem shrinkWrap_save_clobber_restore_preserves_value
    (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (clobberVal : PReg → Nat) (clobbers : List PReg)
    (r : PReg) (slot : SpillSlot) :
    let ps1 := execEditMove pregs spills (shrinkWrapSaveMove r slot)
    let pregsMid := applyPRegClobbers ps1.1 clobberVal clobbers
    let ps2 := execEditMove pregsMid ps1.2 (shrinkWrapRestoreMove r slot)
    readSubReg64 (ps2.1 r) .w64 = readSubReg64 (pregs r) .w64 := by
  dsimp only [execEditMove, shrinkWrapSaveMove, shrinkWrapRestoreMove,
    writeAllocWidth, readAllocWidth]
  rw [updatePReg_eq, updateSpill_eq]
  rw [readSubReg64_writeSubReg64_same, truncateWidth_idem, truncateWidth_idem]
  exact truncateWidth_idem .w64 (pregs r)

/-! ## 4. Source Token Preservation and `callee_saved_preserved_of_checkRegAlloc` -/

/-- Checks that virtual instruction `vi` never defines virtual register `tok`.
 -/
@[expose] noncomputable def vinstPreservesToken (tok : VReg) (vi : VInst) : Bool :=
  match vi with
  | .scalar sop =>
    match sop with
    | .const _ dst _ _ => !(Nat.beq dst tok)
    | .mov _ dst _ _ => !(Nat.beq dst tok)
    | .zext _ _ dst _ _ => !(Nat.beq dst tok)
  | .mem mop =>
    match mop with
    | .binop _ _ dst _ _ _ => !(Nat.beq dst tok)
    | .loadLocal _ dst _ _ => !(Nat.beq dst tok)
    | .storeLocal _ _ _ _ => true
  | .ext eop =>
    match eop with
    | .call retDst _ _ => !(Nat.beq retDst tok)
    | .multiOp _ _ earlyDefs _ lateDefs _ =>
      listAll (fun o => !(Nat.beq o.vreg tok)) earlyDefs &&
      listAll (fun o => !(Nat.beq o.vreg tok)) lateDefs

/-- Checks that every instruction in block `blk` preserves `tok`. -/
@[expose] noncomputable def vblockPreservesToken (tok : VReg) (blk : VBlock) : Bool :=
  listAll (vinstPreservesToken tok) blk.insts

/-- Checks that no instruction anywhere in `vf` overwrites any
`calleeSaveToken r` for `r ∈ calleeSaved`. -/
@[expose] noncomputable def vfuncPreservesTokens (calleeSaved : List PReg) (vf : VFunc) : Bool :=
  listAll (fun r => listAll (vblockPreservesToken (calleeSaveToken r)) vf.blocks)
    calleeSaved

private theorem writeVOperands_preserves_token (tok : VReg) :
    ∀ (ops : List VOperand) (vals : List Nat) (vregs : VReg → Nat),
      listAll (fun o => !(Nat.beq o.vreg tok)) ops = true →
      writeVOperands vregs ops vals tok = vregs tok
  | [], _, _, _ => rfl
  | o :: os, vals, vregs, hAll => by
    have hNeB : Nat.beq o.vreg tok = false := bool_not_true_eq_false (bool_and_left hAll)
    have hNe : tok ≠ o.vreg := fun hEq => by
      subst hEq; rw [nat_beq_refl] at hNeB; nomatch hNeB
    have hTail := bool_and_right hAll
    cases vals with
    | nil =>
      rw [writeVOperands_cons]
      dsimp only
      rw [writeVOperands_preserves_token tok os [] _ hTail]
      exact updateVReg_ne vregs hNe _
    | cons v vs' =>
      rw [writeVOperands_cons]
      dsimp only
      rw [writeVOperands_preserves_token tok os vs' _ hTail]
      exact updateVReg_ne vregs hNe _

theorem execVInst_preserves_token {sem : MultiOpSemantics} {tok : VReg}
    {vregs : VReg → Nat} {locals : LocalSlot → Nat} {vi : VInst}
    (hPres : vinstPreservesToken tok vi = true) :
    (execVInst sem vregs locals vi).1 tok = vregs tok := by
  cases vi with
  | scalar sop =>
    cases sop with
    | const w dst val _ =>
      have hNeB := bool_not_true_eq_false hPres
      have hNe : tok ≠ dst := fun hEq => by subst hEq; rw [nat_beq_refl] at hNeB; nomatch hNeB
      exact updateVReg_ne vregs hNe (truncateWidth w val)
    | mov w dst src _ =>
      have hNeB := bool_not_true_eq_false hPres
      have hNe : tok ≠ dst := fun hEq => by subst hEq; rw [nat_beq_refl] at hNeB; nomatch hNeB
      exact updateVReg_ne vregs hNe (truncateWidth w (vregs src))
    | zext wDst wSrc dst src _ =>
      have hNeB := bool_not_true_eq_false hPres
      have hNe : tok ≠ dst := fun hEq => by subst hEq; rw [nat_beq_refl] at hNeB; nomatch hNeB
      exact updateVReg_ne vregs hNe (truncateWidth wDst (truncateWidth wSrc (vregs src)))
  | mem mop =>
    cases mop with
    | binop op w dst lhs rhs _ =>
      have hNeB := bool_not_true_eq_false hPres
      have hNe : tok ≠ dst := fun hEq => by subst hEq; rw [nat_beq_refl] at hNeB; nomatch hNeB
      exact updateVReg_ne vregs hNe _
    | loadLocal w dst slot _ =>
      have hNeB := bool_not_true_eq_false hPres
      have hNe : tok ≠ dst := fun hEq => by subst hEq; rw [nat_beq_refl] at hNeB; nomatch hNeB
      exact updateVReg_ne vregs hNe _
    | storeLocal _ _ _ _ => rfl
  | ext eop =>
    cases eop with
    | call retDst _ _ =>
      have hNeB := bool_not_true_eq_false hPres
      have hNe : tok ≠ retDst := fun hEq => by subst hEq; rw [nat_beq_refl] at hNeB; nomatch hNeB
      exact updateVReg_ne vregs hNe _
    | multiOp tag earlyUses earlyDefs lateUses lateDefs _ =>
      have hED := bool_and_left hPres
      have hLD := bool_and_right hPres
      dsimp only [execVInst]
      rw [writeVOperands_preserves_token tok lateDefs _ _ hLD]
      exact writeVOperands_preserves_token tok earlyDefs _ _ hED

theorem execVInsts_preserves_token {sem : MultiOpSemantics} {tok : VReg} :
    ∀ (vis : List VInst) (vregs : VReg → Nat) (locals : LocalSlot → Nat),
      listAll (vinstPreservesToken tok) vis = true →
      (execVInsts sem vregs locals vis).1 tok = vregs tok
  | [], _, _, _ => rfl
  | vi :: vis, vregs, locals, hAll => by
    have hHead := bool_and_left hAll
    have hTail := bool_and_right hAll
    change (execVInsts sem (execVInst sem vregs locals vi).1
      (execVInst sem vregs locals vi).2 vis).1 tok = vregs tok
    rw [execVInsts_preserves_token vis _ _ hTail]
    exact execVInst_preserves_token hHead

private theorem listNth_mem {α : Type} :
    ∀ (xs : List α) (i : Nat) {x : α}, listNth xs i = some x → x ∈ xs
  | [], i, _, h => by cases i <;> nomatch h
  | a :: as, 0, x, h => by
    injection h with hEq
    subst hEq
    exact List.Mem.head as
  | a :: as, i + 1, x, h => List.Mem.tail a (listNth_mem as i h)

theorem stepVFuncFull_preserves_token {sem : MultiOpSemantics} {vf : VFunc}
    {tok : VReg}
    (hPres : listAll (vblockPreservesToken tok) vf.blocks = true)
    (s : VState) :
    match stepVFuncFull sem vf s with
    | .continue_ s' => s'.vregs tok = s.vregs tok
    | .terminal vo => vo.vregs tok = s.vregs tok
    | .stuck => True := by
  unfold stepVFuncFull
  cases hBlk : listNth vf.blocks s.block with
  | none => exact True.intro
  | some blk =>
    have hBlkPres : vblockPreservesToken tok blk = true :=
      listAll_mem hPres blk (listNth_mem vf.blocks s.block hBlk)
    have hEq := execVInsts_preserves_token (sem := sem) blk.insts s.vregs s.locals hBlkPres
    dsimp only
    cases blk.term with
    | ret _ => exact hEq
    | br _ => exact hEq
    | condBr _ _ _ => exact hEq

theorem evalSteps_vfuncFull_preserves_token {sem : MultiOpSemantics} {vf : VFunc}
    {tok : VReg}
    (hPres : listAll (vblockPreservesToken tok) vf.blocks = true) :
    ∀ (fuel : Nat) (s : VState),
      match evalSteps (anVRegMachineFull sem vf) fuel s with
      | .continue_ s' => s'.vregs tok = s.vregs tok
      | .terminal vo => vo.vregs tok = s.vregs tok
      | .stuck => True
  | 0, _ => rfl
  | fuel + 1, s => by
    rw [evalSteps_succ]
    dsimp only [anVRegMachineFull]
    have hStep := stepVFuncFull_preserves_token (sem := sem) hPres s
    cases hS : stepVFuncFull sem vf s with
    | continue_ s' =>
      rw [hS] at hStep
      dsimp only
      have hRest := evalSteps_vfuncFull_preserves_token (sem := sem) hPres fuel s'
      dsimp only [anVRegMachineFull] at hRest
      cases hE : evalSteps { step := stepVFuncFull sem vf } fuel s' with
      | continue_ s'' =>
        rw [hE] at hRest
        exact Eq.trans hRest hStep
      | terminal vo =>
        rw [hE] at hRest
        exact Eq.trans hRest hStep
      | stuck => exact True.intro
    | terminal vo =>
      rw [hS] at hStep
      exact hStep
    | stuck => exact True.intro

/-- **Multi-Block Callee-Saved Preservation Theorem
(`callee_saved_preserved_of_checkRegAlloc`):**
For any multi-block CFG function `(vf, af)` accepted by `checkRegAlloc` under
`calleeSaveAbi entryParams calleeSaved callerSaved` (including arbitrary loops,
calls, and shrink-wrapped fast/slow paths) such that
`vfuncPreservesTokens calleeSaved vf = true` (so `vf` never redefines any
reserved entry token `calleeSaveToken r = 10000 + r.idx`), whenever execution
terminates at any `.ret` block:
1. The allocated machine terminates with the exact same 64-bit return value as
   the source virtual-register program, and
2. Every callee-saved physical register `r ∈ calleeSaved` holds its original
   64-bit entry value `readSubReg64 (as0.pregs r) .w64`. -/
theorem callee_saved_preserved_of_checkRegAlloc
    (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (entryParams : SymState) (calleeSaved : List PReg)
    (callerSaved : List PReg := [])
    {numPRegs : Nat}
    (vf : VFunc) (af : AllocFunc) (blockIn : List SymState)
    (hCheck : checkRegAlloc
      (calleeSaveAbi entryParams calleeSaved callerSaved numPRegs)
      vf af blockIn = true)
    (hPresTokens : vfuncPreservesTokens calleeSaved vf = true)
    (fuel : Nat) (vs0 : VState) (as0 : AllocState) (vo : VRetObs)
    (hVBlk : vs0.block = vf.entry) (hABlk : as0.block = af.entry)
    (hLoc : LocalCompat vf.numLocals vs0.locals as0.locals)
    (hParams : StateCompat entryParams vs0.vregs as0.pregs as0.spills)
    (hTokensInit : ∀ r, r ∈ calleeSaved → vs0.vregs (calleeSaveToken r) = as0.pregs r)
    (hTerm : evalSteps (anVRegMachineFull sem vf) fuel vs0 = .terminal vo) :
    ∃ ao : AllocRetObs,
      evalSteps (anAllocMachineFull sem clobberVal
        (calleeSaveAbi entryParams calleeSaved callerSaved numPRegs) af)
        fuel as0 = .terminal ao ∧
      ao.retVal = vo.retVal ∧
      (∀ r, r ∈ calleeSaved →
        readSubReg64 (ao.pregs r) .w64 = readSubReg64 (as0.pregs r) .w64) := by
  have hEntryCompat :=
    calleeSaveAbi_entry_compat entryParams calleeSaved callerSaved
      (numPRegs := numPRegs)
      vs0.vregs as0.pregs as0.spills hParams hTokensInit
  have hRel0 :=
    checkRegAlloc_entry_rel hCheck vs0 as0 hVBlk hABlk hLoc hEntryCompat
  have hSim :=
    checkRegAlloc_sound_full sem clobberVal
      (calleeSaveAbi entryParams calleeSaved callerSaved numPRegs)
      vf af blockIn hCheck
  have hMulti := refinesWith_evalSteps hSim fuel hRel0
  rw [hTerm] at hMulti
  have ⟨ao, hATerm, hRetEq, hRetCompat⟩ := hMulti
  refine ⟨ao, hATerm, hRetEq, ?_⟩
  intro r hrIn
  have hBindIn : { alloc := .preg r, width := .w64, vreg := calleeSaveToken r } ∈
      (calleeSaveAbi entryParams calleeSaved callerSaved numPRegs).retRequired :=
    mem_listMap_of hrIn
  have hValR := hRetCompat { alloc := .preg r, width := .w64, vreg := calleeSaveToken r } hBindIn
  change readSubReg64 (ao.pregs r) .w64 =
    truncateWidth .w64 (vo.vregs (calleeSaveToken r)) at hValR
  have hTokPresBlk : listAll (vblockPreservesToken (calleeSaveToken r)) vf.blocks = true :=
    listAll_mem hPresTokens r hrIn
  have hTokPres := evalSteps_vfuncFull_preserves_token (sem := sem) hTokPresBlk fuel vs0
  rw [hTerm] at hTokPres
  rw [hValR, hTokPres, hTokensInit r hrIn]
  rfl

end Anneal.Backend.RegAlloc
