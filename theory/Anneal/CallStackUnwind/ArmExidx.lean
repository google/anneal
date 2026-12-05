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

public section

/-!
# ARM EHABI `.ARM.exidx` and `.ARM.extab` Unwind Verifier
# (`Anneal.CallStackUnwind.ArmExidx`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, total `@Nat.rec`/`List.foldr`/`List.foldl`, zero
`_sparseCasesOn`, axioms `⊆ {propext}`) formalization of ARM 32-bit EHABI
exception index and unwinding opcodes:

1. **`.ARM.exidx` Table Structure & Unique Sorted Lookup (`ExidxEntry`,
   `ExidxKind`, `exidxTableSorted`, `lookupExidxEntry`,
   `lookupExidxEntry_unique_of_sorted`):** Models sorted non-overlapping
   function-start intervals terminating in `EXIDX_CANTUNWIND` (`cantUnwind`),
   inline compact model entries (`inlineCompact`), and `.ARM.extab` references
   (`extabRef`).
2. **ARM EHABI Compact Unwind Interpreter (`ArmUnwindOp`, `execArmUnwindOps`):**
   Models `vspAdd`, `vspSub`, `popRegs`, `setVspFromReg`, `finish`, and
   `refuse` (`0x80 0x00` / reserved opcodes failing closed). Rejects reserved
   register encodings (`r = 13`, `r = 15`, `r ≥ 16`) in `setVspFromReg` and
   fails closed on `r = 13` / `r ≥ 16` in `popRegs` to prevent `vsp`/`r13`
   aliasing split-brain.
3. **Soundness Theorems:**
   - `lookupExidxEntry_unique_of_sorted`: any sorted `.ARM.exidx` table maps a
     covered PC to its unique entry.
   - `cantUnwind_fails_closed`: any PC covered by `EXIDX_CANTUNWIND` returns
     `ArmUnwindOutcome.cantUnwind` (never fabricates a caller frame).
   - `armUnwind_vsp_pop_restores_caller`: pushing callee-saved registers and
     adjusting `sp` in a prologue is exactly inverted by the matching
     `vspAdd` + `popRegs` unwind program, restoring both caller `vsp` and every
     saved register including `lr`.
-/

namespace Anneal.CallStackUnwind.ArmExidx

open Anneal.InitLemmas

/-! ## 1. ARM EHABI Compact Unwind Opcodes and Machine State -/

/-- ARM EHABI compact unwinding instruction (`6` constructors, `0`
`_sparseCasesOn`). -/
inductive ArmUnwindOp where
  | vspAdd (bytes : Nat)
  | vspSub (bytes : Nat)
  | popRegs (regs : List Nat)
  | setVspFromReg (reg : Nat)
  | finish
  | refuse

/-- ARM 32-bit unwinding register snapshot (`vsp` = architectural `r13`,
`regs` for general registers `0..15` excluding `13`, word RAM `mem`). -/
structure ArmState where
  vsp : Nat
  regs : Nat → Nat
  mem : Nat → Nat

/-- Functional register update. -/
@[expose] def setArmReg (regs : Nat → Nat) (r val : Nat) : Nat → Nat :=
  fun r' =>
    match Nat.beq r' r with
    | true => val
    | false => regs r'

theorem setArmReg_same (regs : Nat → Nat) (r val : Nat) :
    setArmReg regs r val r = val := by
  dsimp only [setArmReg]
  rw [nat_beq_refl]

theorem setArmReg_other (regs : Nat → Nat) {r r' : Nat} (hNe : r' ≠ r)
    (val : Nat) : setArmReg regs r val r' = regs r' := by
  dsimp only [setArmReg]
  cases hEq : Nat.beq r' r with
  | false => rfl
  | true => exact False.elim (hNe (nat_eq_of_beq hEq))

/-- Pops one 4-byte word per register in non-empty strictly ascending `regs`
from `[vsp, vsp + 4 * len)`, failing closed (`none`) on empty `regs = []`
(ARM EHABI §9.3 `0x80 0x00` / `0xb1 0x00` refuse-to-unwind masks), duplicate or
non-ascending register lists, `r = 13` (avoiding `vsp`/`r13` writeback
aliasing), or out-of-range registers (`r ≥ 16`), and tracking whether `r15`
(`pc`) was explicitly popped (`List.foldl`, zero `._unsafe_rec`). -/
@[expose] def popArmRegList (st : ArmState) (wrotePc0 : Bool)
    (regs : List Nat) : Option (ArmState × Bool) :=
  match regs with
  | [] => none
  | _ :: _ =>
    let res :=
      List.foldl
        (fun acc r =>
          match acc with
          | none => none
          | some (cur, wrotePc, minNext) =>
            match Nat.blt r minNext || Nat.beq r 13 || !Nat.blt r 16 with
            | true => none
            | false =>
              some
                ( { cur with
                    vsp := cur.vsp + 4
                    regs := setArmReg cur.regs r (cur.mem cur.vsp) }
                , wrotePc || Nat.beq r 15
                , r + 1 ))
        (some (st, wrotePc0, 0)) regs
    match res with
    | none => none
    | some (st', wrotePc', _) => some (st', wrotePc')

/-- Mandatory ARM EHABI §9.3 completion rule: if `r15` (`pc`) was not directly
written by a pop instruction (`wrotePc = false`), copy `r14` (`lr`) into `r15`
(`pc`). -/
@[expose] def finalizeArmUnwind (st : ArmState) (wrotePc : Bool) : ArmState :=
  match wrotePc with
  | true => st
  | false => { st with regs := setArmReg st.regs 15 (st.regs 14) }

/-- Result of executing an ARM EHABI unwind program. -/
inductive ArmUnwindOutcome where
  | unwound (next : ArmState)
  | cantUnwind
  | refused

/-- Steps a single `ArmUnwindOp` (`0` `_sparseCasesOn`), threading `wrotePc`.
Rejects reserved encodings `r = 13` (`0x9d`), `r = 15` (`0x9f`), and `r ≥ 16`
in `setVspFromReg`. -/
@[expose] def stepArmUnwindOp (st : ArmState) (wrotePc : Bool) :
    ArmUnwindOp → Option (Bool × ArmState × Bool)
  | .vspAdd n => some (false, { st with vsp := st.vsp + n }, wrotePc)
  | .vspSub n =>
    match Nat.ble n st.vsp with
    | true => some (false, { st with vsp := st.vsp - n }, wrotePc)
    | false => none
  | .popRegs rs =>
    match popArmRegList st wrotePc rs with
    | none => none
    | some (st', wrotePc') => some (false, st', wrotePc')
  | .setVspFromReg r =>
    match Nat.beq r 13 || Nat.beq r 15 || !Nat.blt r 16 with
    | true => none
    | false => some (false, { st with vsp := st.regs r }, wrotePc)
  | .finish => some (true, st, wrotePc)
  | .refuse => none

/-- Executes a sequence of ARM EHABI unwind opcodes, stopping immediately on
`.finish`, copying `r14` (`lr`) to `r15` (`pc`) on completion whenever `r15`
was not popped directly (ARM EHABI §9.3), and failing closed on `.refuse`,
empty/unsorted `popRegs`, reserved register encodings, or stack underflow
(`List.foldr`, zero `._unsafe_rec`). -/
@[expose] noncomputable def execArmUnwindOpsAux (ops : List ArmUnwindOp) (st0 : ArmState)
    (wrotePc0 : Bool) : ArmUnwindOutcome :=
  List.foldr
    (fun op ih st wrotePc =>
      match stepArmUnwindOp st wrotePc op with
      | none => .refused
      | some (true, st', wrotePc') =>
        .unwound (finalizeArmUnwind st' wrotePc')
      | some (false, st', wrotePc') => ih st' wrotePc')
    (fun st wrotePc => .unwound (finalizeArmUnwind st wrotePc))
    ops st0 wrotePc0

@[expose] noncomputable def execArmUnwindOps (ops : List ArmUnwindOp) (st0 : ArmState) :
    ArmUnwindOutcome :=
  execArmUnwindOpsAux ops st0 false

theorem execArmUnwindOps_nil (st : ArmState) :
    execArmUnwindOps [] st = .unwound (finalizeArmUnwind st false) := rfl

/-! ## 2. `.ARM.exidx` Sorted Index Table and Unique Lookup -/

/-- Entry payload kind in `.ARM.exidx`. -/
inductive ExidxKind where
  | cantUnwind
  | inlineCompact (ops : List ArmUnwindOp)
  | extabRef (extabIdx : Nat)

/-- Single `.ARM.exidx` table entry covering `[fnStart, fnEnd)`. -/
structure ExidxEntry where
  fnStart : Nat
  fnEnd : Nat
  kind : ExidxKind

/-- Verifies `.ARM.exidx` entries are non-empty, sorted, and non-overlapping.
 -/
@[expose] noncomputable def exidxTableSortedAux (prevEnd : Nat) (entries : List ExidxEntry) :
    Bool :=
  List.foldr
    (fun e ih cur =>
      Nat.ble cur e.fnStart && Nat.blt e.fnStart e.fnEnd && ih e.fnEnd)
    (fun _ => true)
    entries prevEnd

@[expose] noncomputable def exidxTableSorted (entries : List ExidxEntry) : Bool :=
  exidxTableSortedAux 0 entries

/-- Looks up the `.ARM.exidx` entry covering `pc`. -/
@[expose] noncomputable def lookupExidxEntry (entries : List ExidxEntry) (pc : Nat) :
    Option ExidxEntry :=
  List.foldr
    (fun e ih =>
      match Nat.ble e.fnStart pc && Nat.blt pc e.fnEnd with
      | true => some e
      | false => ih)
    none entries

private theorem lookupExidxEntry_none_of_lt_prevEnd (pc : Nat) :
    ∀ (entries : List ExidxEntry) (prevEnd : Nat),
      exidxTableSortedAux prevEnd entries = true →
      pc < prevEnd →
      lookupExidxEntry entries pc = none
  | [], _, _, _ => rfl
  | e :: rest, prevEnd, hSort, hLt => by
    have hTail := bool_and_right hSort
    have hHead := bool_and_left hSort
    have hLeStart : prevEnd ≤ e.fnStart :=
      (nat_ble_iff prevEnd e.fnStart).1 (bool_and_left hHead)
    have hStartLtEnd : e.fnStart < e.fnEnd :=
      (nat_blt_iff e.fnStart e.fnEnd).1 (bool_and_right hHead)
    have hPcLtStart : pc < e.fnStart := Nat.lt_of_lt_of_le hLt hLeStart
    have hBleFalse : Nat.ble e.fnStart pc = false :=
      (nat_ble_false_iff e.fnStart pc).2 hPcLtStart
    have hPcLtEnd : pc < e.fnEnd := Nat.lt_trans hPcLtStart hStartLtEnd
    dsimp only [lookupExidxEntry, List.foldr]
    rw [hBleFalse]
    exact lookupExidxEntry_none_of_lt_prevEnd pc rest e.fnEnd hTail hPcLtEnd

/-- Uniqueness of sorted `.ARM.exidx` lookup: in any sorted table, every
covered PC maps uniquely to its covering `ExidxEntry`. -/
theorem lookupExidxEntry_unique_of_sorted (pc : Nat) :
    ∀ (entries : List ExidxEntry) (prevEnd : Nat) (e : ExidxEntry),
      exidxTableSortedAux prevEnd entries = true →
      e ∈ entries →
      e.fnStart ≤ pc →
      pc < e.fnEnd →
      lookupExidxEntry entries pc = some e
  | [], _, _, _, hMem, _, _ => nomatch hMem
  | e0 :: rest, prevEnd, e, hSort, hMem, hGe, hLt => by
    have hTail := bool_and_right hSort
    cases hMem with
    | head =>
      dsimp only [lookupExidxEntry, List.foldr]
      rw [(nat_ble_iff e0.fnStart pc).2 hGe, (nat_blt_iff pc e0.fnEnd).2 hLt]
      rfl
    | tail _ hInRest =>
      have hPcGeEnd : e0.fnEnd ≤ pc := by
        cases Nat.lt_or_ge pc e0.fnEnd with
        | inr hGe' => exact hGe'
        | inl hLt' =>
          have hNone := lookupExidxEntry_none_of_lt_prevEnd pc rest e0.fnEnd hTail hLt'
          have hSome := lookupExidxEntry_unique_of_sorted pc rest e0.fnEnd e hTail hInRest hGe hLt
          rw [hNone] at hSome
          nomatch hSome
      have hBltFalse : Nat.blt pc e0.fnEnd = false :=
        (nat_blt_false_iff pc e0.fnEnd).2 hPcGeEnd
      dsimp only [lookupExidxEntry, List.foldr]
      rw [hBltFalse]
      have hAndF : (Nat.ble e0.fnStart pc && false) = false := by
        cases Nat.ble e0.fnStart pc <;> rfl
      rw [hAndF]
      exact lookupExidxEntry_unique_of_sorted pc rest e0.fnEnd e hTail hInRest hGe hLt

/-- Looks up an `.ARM.extab` opcode list by index (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] noncomputable def lookupExtab (extab : List (List ArmUnwindOp)) (idx : Nat) :
    Option (List ArmUnwindOp) :=
  List.foldr
    (fun ops ih k =>
      match k with
      | 0 => some ops
      | k' + 1 => ih k')
    (fun _ => none)
    extab idx

/-- Full `.ARM.exidx` + `.ARM.extab` unwind resolution at `pc`. Fails closed
with `.refused` if the table is not sorted, `pc` is uncovered, or an opcode
refuses. -/
@[expose] noncomputable def unwindArmExidx (entries : List ExidxEntry)
    (extab : List (List ArmUnwindOp)) (pc : Nat) (st : ArmState) :
    ArmUnwindOutcome :=
  match exidxTableSorted entries with
  | false => .refused
  | true =>
    match lookupExidxEntry entries pc with
    | none => .refused
    | some e =>
      match e.kind with
      | .cantUnwind => .cantUnwind
      | .inlineCompact ops => execArmUnwindOps ops st
      | .extabRef idx =>
        match lookupExtab extab idx with
        | none => .refused
        | some ops => execArmUnwindOps ops st

/-! ## 3. Soundness Theorems -/

/-- `EXIDX_CANTUNWIND` in a sorted table fails closed to `.cantUnwind` without
fabricating a caller frame. -/
theorem cantUnwind_fails_closed (entries : List ExidxEntry)
    (extab : List (List ArmUnwindOp)) (pc : Nat) (st : ArmState)
    (e : ExidxEntry)
    (hSort : exidxTableSorted entries = true)
    (hMem : e ∈ entries) (hGe : e.fnStart ≤ pc) (hLt : pc < e.fnEnd)
    (hCant : e.kind = .cantUnwind) :
    unwindArmExidx entries extab pc st = .cantUnwind := by
  have hFind := lookupExidxEntry_unique_of_sorted pc entries 0 e hSort hMem hGe hLt
  dsimp only [unwindArmExidx]
  rw [hSort]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hCant]

/-- Standard ARM prologue inverse: unwinding
`[.vspAdd localBytes, .popRegs [r4Reg, 14], .finish]` for any general-purpose
register `r4Reg < 13` from `sp = callerSp - 8 - localBytes` where
`[callerSp - 8]` holds `savedR4` and `[callerSp - 4]` holds `savedLr` recovers
exact `callerSp`, `r4 = savedR4`, `r14 = savedLr`, and copies
`r15 (pc) = savedLr` per ARM EHABI §9.3. -/
theorem armUnwind_vsp_pop_restores_caller
    (callerSp localBytes r4Reg savedR4 savedLr : Nat)
    (hR4Lt : r4Reg < 13)
    (hSpGe : localBytes + 8 ≤ callerSp)
    (regs : Nat → Nat) (mem : Nat → Nat)
    (hMemR4 : mem (callerSp - 8) = savedR4)
    (hMemLr : mem (callerSp - 4) = savedLr) :
    let st0 : ArmState :=
      { vsp := callerSp - 8 - localBytes, regs := regs, mem := mem }
    ∃ st',
      execArmUnwindOps [.vspAdd localBytes, .popRegs [r4Reg, 14], .finish] st0 =
        .unwound st' ∧
      st'.vsp = callerSp ∧
      st'.regs r4Reg = savedR4 ∧
      st'.regs 14 = savedLr ∧
      st'.regs 15 = savedLr := by
  have hR4Ne13 : r4Reg ≠ 13 := Nat.ne_of_lt hR4Lt
  have hR4Lt14 : r4Reg < 14 := Nat.lt_trans hR4Lt (by decide : 13 < 14)
  have hR4Ne14 : r4Reg ≠ 14 := Nat.ne_of_lt hR4Lt14
  have hR4Lt15 : r4Reg < 15 := Nat.lt_trans hR4Lt14 (by decide : 14 < 15)
  have hR4Ne15 : r4Reg ≠ 15 := Nat.ne_of_lt hR4Lt15
  have hR4Lt16 : r4Reg < 16 := Nat.lt_trans hR4Lt15 (by decide : 15 < 16)
  have hBlt0 : Nat.blt r4Reg 0 = false :=
    (nat_blt_false_iff r4Reg 0).2 (Nat.zero_le r4Reg)
  have hBeq13 : Nat.beq r4Reg 13 = false := by
    cases h : Nat.beq r4Reg 13 with
    | false => rfl
    | true => exact False.elim (hR4Ne13 (nat_eq_of_beq h))
  have hBlt16 : Nat.blt r4Reg 16 = true := (nat_blt_iff r4Reg 16).2 hR4Lt16
  have hR4Valid : (Nat.blt r4Reg 0 || Nat.beq r4Reg 13 || !Nat.blt r4Reg 16) = false := by
    rw [hBlt0, hBeq13, hBlt16]
    rfl
  have hR4Not15 : Nat.beq r4Reg 15 = false := by
    cases h : Nat.beq r4Reg 15 with
    | false => rfl
    | true => exact False.elim (hR4Ne15 (nat_eq_of_beq h))
  have hR4SuccLe14 : r4Reg + 1 ≤ 14 := Nat.le_trans hR4Lt (by decide : 13 ≤ 14)
  have hBlt14 : Nat.blt 14 (r4Reg + 1) = false :=
    (nat_blt_false_iff 14 (r4Reg + 1)).2 hR4SuccLe14
  have hAsc : (Nat.blt 14 (r4Reg + 1) || Nat.beq 14 13 || !Nat.blt 14 16) = false := by
    rw [hBlt14]
    rfl
  have h8Le : 8 ≤ callerSp :=
    Nat.le_trans (Nat.le_add_left 8 localBytes) hSpGe
  have hLocalLe : localBytes ≤ callerSp - 8 := by
    have hAdd : localBytes + 8 ≤ (callerSp - 8) + 8 := by
      rw [Nat.sub_add_cancel h8Le]
      exact hSpGe
    exact Nat.le_of_add_le_add_right hAdd
  have hAfterAdd : (callerSp - 8 - localBytes) + localBytes = callerSp - 8 :=
    Nat.sub_add_cancel hLocalLe
  have hPlus4 : (callerSp - 8) + 4 = callerSp - 4 := by
    have h4Le : 4 ≤ callerSp := Nat.le_trans (by decide : 4 ≤ 8) h8Le
    have hStep : ((callerSp - 8) + 4) + 4 = (callerSp - 4) + 4 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel h8Le, Nat.sub_add_cancel h4Le]
    exact Nat.add_right_cancel hStep
  have hPlus8 : (callerSp - 4) + 4 = callerSp :=
    Nat.sub_add_cancel (Nat.le_trans (by decide : 4 ≤ 8) h8Le)
  dsimp only [execArmUnwindOps, execArmUnwindOpsAux, List.foldr,
    stepArmUnwindOp, popArmRegList, List.foldl]
  rw [hR4Valid, hR4Not15]
  dsimp only
  rw [hAsc]
  have h14Not15 : (false || false || Nat.beq 14 15) = false := rfl
  dsimp only [finalizeArmUnwind]
  rw [h14Not15]
  dsimp only
  rw [hAfterAdd, hMemR4, hPlus4, hMemLr, hPlus8]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_⟩
  · dsimp only
    rw [setArmReg_other _ hR4Ne15, setArmReg_other _ hR4Ne14, setArmReg_same]
  · dsimp only
    rw [setArmReg_other _ (by decide : 14 ≠ 15), setArmReg_same]
  · dsimp only
    rw [setArmReg_same, setArmReg_same]

end Anneal.CallStackUnwind.ArmExidx

end
