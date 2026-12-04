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
# Windows x64 SEH (`.pdata`/`.xdata`) & Win32 SafeSEH Verifier
# (`Anneal.CallStackUnwind.WinSeh`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, total `List.foldr`/`List.foldl`, zero `_sparseCasesOn`,
axioms `⊆ {propext}`) formalization of Windows exception-handling tables:

1. **Win64 `.pdata` `RUNTIME_FUNCTION` Table (`RuntimeFunction`,
   `pdataTableSorted`, `lookupRuntimeFunction`,
   `lookupRuntimeFunction_unique_of_sorted`):** Models sorted non-overlapping
   `[beginRva, endRva)` intervals paired with `.xdata` unwind-info descriptors.
2. **Win64 `.xdata` `UNWIND_CODE` Validation & Simulator (`winUnwindCodesValid`,
   `WinUnwindOp`, `resolveWinFrameBase`, `execWinUnwindCodes`,
   `unwindWin64Seh`):** Enforces descending `codeOffset` order
   (`0 < codeOffset ≤ prologSize`) with no `.invalid` entries, pre-computes the
   immutable establisher frame base upfront from any active `setFpreg` (default
   `st0.rsp`) so canonical descending-offset `saveNonvol` entries resolve
   relative to the establisher frame base even before `setFpreg` is visited,
   executes only codes with `codeOffset ≤ relPc`, and suppresses `handlerRva`
   to `none` whenever `relPc < prologSize` (Win64 `RtlVirtualUnwind`
   mid-prologue suppression). Scope note: `unwindWin64Seh` models prologue and
   function-body RVAs; instruction-stream epilogue detection/forward-emulation
   and `UNW_FLAG_CHAININFO` chained unwind descriptors are unmodeled (callers
   must query pre-epilogue RVAs).
3. **Full, FP-Frame, and Partial-Prologue Soundness
   (`win64_prologue_unwind_restores_caller`,
   `win64_fp_frame_saveNonvol_restores_caller`,
   `win64_partial_prologue_unwind_restores_caller`):** Quantified over symbolic
   sorted `.pdata` tables and arbitrary RVAs post-prologue
   (`beginRva + prologSize ≤ rva < endRva`, including canonical descending
   FP-frame `saveNonvol` under arbitrary dynamic `rsp`) and mid-prologue
   (`relPc = 2`, proving exact stack/register recovery AND `handlerRva = none`).
4. **Win32 SafeSEH (`fs:[0]` Handler Table Gate):** Models the PE
   `IMAGE_LOAD_CONFIG_DIRECTORY` SafeSEH table (`SafeSehTable`,
   `checkSafeSehHandler`) and proves `safeSeh_rejects_unregistered_handler`.
-/

namespace Anneal.CallStackUnwind.WinSeh

open Anneal.InitLemmas

/-! ## 1. Win64 `.pdata` / `.xdata` Structures and Partial-Prologue Simulator -/

/-- Win64 `.xdata` `UNWIND_CODE` operation (`6` constructors, `0`
`_sparseCasesOn`). -/
inductive WinUnwindOp where
  | pushNonvol (reg : Nat)
  | allocSmall (bytes : Nat)
  | allocLarge (bytes : Nat)
  | setFpreg (frameReg : Nat) (frameOff : Nat)
  | saveNonvol (reg : Nat) (rspOffset : Nat)
  | invalid

/-- Single `.xdata` unwind code paired with its offset from function start. -/
structure UnwindCode where
  codeOffset : Nat
  op : WinUnwindOp

/-- `.xdata` `UNWIND_INFO` descriptor for a function. -/
structure UnwindInfo where
  prologSize : Nat
  codes : List UnwindCode
  hasHandler : Bool
  handlerRva : Nat

/-- `.pdata` `RUNTIME_FUNCTION` entry covering `[beginRva, endRva)`. -/
structure RuntimeFunction where
  beginRva : Nat
  endRva : Nat
  unwindInfo : UnwindInfo

/-- Concrete Win64 register and stack snapshot. -/
structure Win64State where
  rsp : Nat
  regs : Nat → Nat
  mem : Nat → Nat

/-- Recovered Win64 caller frame after one `.xdata` unwind step. -/
structure Win64Unwound where
  callerRsp : Nat
  callerRa : Nat
  callerRegs : Nat → Nat
  handlerRva : Option Nat

@[expose] def setWinReg (regs : Nat → Nat) (r val : Nat) : Nat → Nat :=
  fun r' =>
    match Nat.beq r' r with
    | true => val
    | false => regs r'

theorem setWinReg_same (regs : Nat → Nat) (r val : Nat) :
    setWinReg regs r val r = val := by
  dsimp only [setWinReg]
  rw [nat_beq_refl]

theorem setWinReg_other (regs : Nat → Nat) {r r' : Nat} (hNe : r' ≠ r)
    (val : Nat) : setWinReg regs r val r' = regs r' := by
  dsimp only [setWinReg]
  cases hEq : Nat.beq r' r with
  | false => rfl
  | true => exact False.elim (hNe (nat_eq_of_beq hEq))

/-- Checks whether `r` is a valid non-`RSP` x86-64 GPR index (`r < 16` and
`r ≠ 4`), preventing `rsp` / `regs 4` aliasing split-brain. -/
@[expose] def validWinNonvolReg (r : Nat) : Bool :=
  !Nat.beq r 4 && Nat.blt r 16

/-- Checks whether `r` is a valid Win64 `.xdata` frame-pointer register
(`0 < r < 16` and `r ≠ 4`, matching `UNWIND_INFO.FrameRegister != 0`). -/
@[expose] def validWinFrameReg (r : Nat) : Bool :=
  !Nat.beq r 0 && !Nat.beq r 4 && Nat.blt r 16

/-- Checks whether a single `WinUnwindOp` is valid (not `.invalid`, and register
indices lie in range without `RSP` aliasing). -/
@[expose] def winUnwindOpValid : WinUnwindOp → Bool
  | .pushNonvol r => validWinNonvolReg r
  | .allocSmall _ => true
  | .allocLarge _ => true
  | .setFpreg r _ => validWinFrameReg r
  | .saveNonvol r _ => validWinNonvolReg r
  | .invalid => false

@[expose] def isWinSetFpreg : WinUnwindOp → Bool
  | .setFpreg _ _ => true
  | .pushNonvol _ => false
  | .allocSmall _ => false
  | .allocLarge _ => false
  | .saveNonvol _ _ => false
  | .invalid => false

@[expose] def isWinPushOrAlloc : WinUnwindOp → Bool
  | .pushNonvol _ => true
  | .allocSmall _ => true
  | .allocLarge _ => true
  | .setFpreg _ _ => false
  | .saveNonvol _ _ => false
  | .invalid => false

@[expose] def isWinSaveNonvol : WinUnwindOp → Bool
  | .saveNonvol _ _ => true
  | .pushNonvol _ => false
  | .allocSmall _ => false
  | .allocLarge _ => false
  | .setFpreg _ _ => false
  | .invalid => false

@[expose] def winOpFrameReg : WinUnwindOp → Option Nat
  | .setFpreg r _ => some r
  | .pushNonvol _ => none
  | .allocSmall _ => none
  | .allocLarge _ => none
  | .saveNonvol _ _ => none
  | .invalid => none

@[expose] def winOpConflictsFrameReg (optFp : Option Nat) :
    WinUnwindOp → Bool
  | .saveNonvol r _ =>
    match optFp with
    | none => false
    | some fpReg => Nat.beq r fpReg
  | .pushNonvol _ => false
  | .allocSmall _ => false
  | .allocLarge _ => false
  | .setFpreg _ _ => false
  | .invalid => false

@[expose] noncomputable def winCodesHasSetFpreg (codes : List UnwindCode) : Bool :=
  List.foldr (fun c acc => isWinSetFpreg c.op || acc) false codes

@[expose] noncomputable def winCodesFrameReg (codes : List UnwindCode) : Option Nat :=
  List.foldr
    (fun c acc =>
      match winOpFrameReg c.op with
      | some r => some r
      | none => acc)
    none codes

/-- Validates `.xdata` `codes` are in descending `codeOffset` order with
`0 < codeOffset ≤ prologSize`, zero `.invalid` entries, valid non-`RSP` register
numbers, at most one `.setFpreg` entry, no `.saveNonvol` targeting the frame
pointer register `optFp`, and canonical Win64 `.xdata` ordering (no
`.pushNonvol`/`.alloc*` before `.setFpreg` and no `.saveNonvol` after
`.setFpreg` or after `.pushNonvol`/`.alloc*` in descending `.xdata` order). -/
@[expose] noncomputable def winUnwindCodesValidAux (maxOff : Nat) (hasFp : Bool)
    (optFp : Option Nat) (seenFp0 seenPushAlloc0 : Bool)
    (codes : List UnwindCode) : Bool :=
  List.foldr
    (fun c ih curMax seenFp seenPushAlloc =>
      let isFp := isWinSetFpreg c.op
      let isPushAlloc := isWinPushOrAlloc c.op
      let isSave := isWinSaveNonvol c.op
      Nat.blt 0 c.codeOffset &&
      Nat.ble c.codeOffset curMax &&
      winUnwindOpValid c.op &&
      !winOpConflictsFrameReg optFp c.op &&
      !(seenFp && isFp) &&
      !(hasFp && !seenFp && isPushAlloc) &&
      !(seenFp && isSave) &&
      !(seenPushAlloc && isSave) &&
      ih c.codeOffset (seenFp || isFp) (seenPushAlloc || isPushAlloc))
    (fun _ _ _ => true)
    codes maxOff seenFp0 seenPushAlloc0

@[expose] noncomputable def winUnwindCodesValid (prologSize : Nat)
    (codes : List UnwindCode) : Bool :=
  winUnwindCodesValidAux prologSize (winCodesHasSetFpreg codes)
    (winCodesFrameReg codes) false false codes

/-- Pre-scans active `.xdata` codes (`c.codeOffset ≤ relPc`) to compute the
optional frame-pointer establisher base (`Option (Option Nat)`):
- `some none` when no active `.setFpreg` is present (so the fixed establisher
  frame base defaults to initial `st0.rsp` before any unwind codes execute,
  matching Windows AMD64 `RtlVirtualUnwind`),
- `some (some fb)` when a single valid active `.setFpreg frameReg frameOff`
  (`validWinFrameReg frameReg` and `frameOff ≤ st0.regs frameReg`) is present
  (`fb = st0.regs frameReg - frameOff`), or
- `none` if an active `.setFpreg` has an invalid register, underflows, or
  conflicts with another active `.setFpreg`. -/
@[expose] noncomputable def resolveWinFrameBase (relPc : Nat) (codes : List UnwindCode)
    (st0 : Win64State) : Option (Option Nat) :=
  List.foldr
    (fun c ih =>
      match Nat.ble c.codeOffset relPc with
      | false => ih
      | true =>
        match c.op with
        | .setFpreg frameReg frameOff =>
          match ih with
          | none => none
          | some (some _) => none
          | some none =>
            match validWinFrameReg frameReg &&
                  Nat.ble frameOff (st0.regs frameReg) with
            | true => some (some (st0.regs frameReg - frameOff))
            | false => none
        | .pushNonvol _ => ih
        | .allocSmall _ => ih
        | .allocLarge _ => ih
        | .saveNonvol _ _ => ih
        | .invalid => ih)
    (some none)
    codes

/-- Applies one Win64 `WinUnwindOp` in unwind order (reverse of prologue) with
the immutable establisher frame base `frameBase : Nat` fixed upfront before any
unwind code executes (`st0.regs frameReg - frameOff` when an active `.setFpreg`
is present, or `st0.rsp` when `FrameRegister == 0`). `.saveNonvol` always reads
from `st.mem (frameBase + rspOff)`, and `.setFpreg` restores `rsp := frameBase`.
Defense-in-depth register validation rejects `r = 4` (`RSP`), `r ≥ 16`, and
`frameReg = 0`. -/
@[expose] def stepWinUnwindOp (frameBase : Nat) (st : Win64State) :
    WinUnwindOp → Option Win64State
  | .pushNonvol r =>
    match validWinNonvolReg r with
    | false => none
    | true =>
      some
        { st with
          rsp := st.rsp + 8
          regs := setWinReg st.regs r (st.mem st.rsp) }
  | .allocSmall bytes =>
    some { st with rsp := st.rsp + bytes }
  | .allocLarge bytes =>
    some { st with rsp := st.rsp + bytes }
  | .setFpreg frameReg _ =>
    match validWinFrameReg frameReg with
    | false => none
    | true =>
      some { st with rsp := frameBase }
  | .saveNonvol r rspOff =>
    match validWinNonvolReg r with
    | false => none
    | true =>
      some { st with regs := setWinReg st.regs r (st.mem (frameBase + rspOff)) }
  | .invalid => none

/-- Executes all `.xdata` `codes` active at function-relative PC `relPc`
(`c.codeOffset ≤ relPc`) via `List.foldr` (`0` `._unsafe_rec`), fixing the
establisher `frameBase : Nat` upfront (`fb` when `resolveWinFrameBase` yields
`some (some fb)`, or `st0.rsp` when `some none`). -/
@[expose] noncomputable def execWinUnwindCodes (relPc : Nat) (codes : List UnwindCode)
    (st0 : Win64State) : Option Win64State :=
  match resolveWinFrameBase relPc codes st0 with
  | none => none
  | some optFrameBase0 =>
    let frameBase :=
      match optFrameBase0 with
      | some fb => fb
      | none => st0.rsp
    List.foldr
      (fun c ih st =>
        match Nat.ble c.codeOffset relPc with
        | false => ih st
        | true =>
          match stepWinUnwindOp frameBase st c.op with
          | none => none
          | some st' => ih st')
      (fun st => some st)
      codes st0

/-- Verifies `.pdata` `RUNTIME_FUNCTION` entries are non-empty, sorted, and
non-overlapping. -/
@[expose] noncomputable def pdataTableSortedAux (prevEnd : Nat)
    (entries : List RuntimeFunction) : Bool :=
  List.foldr
    (fun rf ih cur =>
      Nat.ble cur rf.beginRva && Nat.blt rf.beginRva rf.endRva && ih rf.endRva)
    (fun _ => true)
    entries prevEnd

@[expose] noncomputable def pdataTableSorted (entries : List RuntimeFunction) : Bool :=
  pdataTableSortedAux 0 entries

/-- Looks up the `.pdata` `RUNTIME_FUNCTION` covering `rva`. -/
@[expose] noncomputable def lookupRuntimeFunction (entries : List RuntimeFunction)
    (rva : Nat) : Option RuntimeFunction :=
  List.foldr
    (fun rf ih =>
      match Nat.ble rf.beginRva rva && Nat.blt rva rf.endRva with
      | true => some rf
      | false => ih)
    none entries

private theorem lookupRuntimeFunction_none_of_lt_prevEnd (rva : Nat) :
    ∀ (entries : List RuntimeFunction) (prevEnd : Nat),
      pdataTableSortedAux prevEnd entries = true →
      rva < prevEnd →
      lookupRuntimeFunction entries rva = none
  | [], _, _, _ => rfl
  | rf :: rest, prevEnd, hSort, hLt => by
    have hTail := bool_and_right hSort
    have hHead := bool_and_left hSort
    have hLeBeg : prevEnd ≤ rf.beginRva :=
      (nat_ble_iff prevEnd rf.beginRva).1 (bool_and_left hHead)
    have hBegLtEnd : rf.beginRva < rf.endRva :=
      (nat_blt_iff rf.beginRva rf.endRva).1 (bool_and_right hHead)
    have hRvaLtBeg : rva < rf.beginRva := Nat.lt_of_lt_of_le hLt hLeBeg
    have hBleFalse : Nat.ble rf.beginRva rva = false :=
      (nat_ble_false_iff rf.beginRva rva).2 hRvaLtBeg
    have hRvaLtEnd : rva < rf.endRva := Nat.lt_trans hRvaLtBeg hBegLtEnd
    dsimp only [lookupRuntimeFunction, List.foldr]
    rw [hBleFalse]
    exact lookupRuntimeFunction_none_of_lt_prevEnd rva rest rf.endRva hTail hRvaLtEnd

/-- Uniqueness of sorted `.pdata` lookup: in any sorted `RUNTIME_FUNCTION`
table, every covered RVA resolves uniquely to its owning `RuntimeFunction`. -/
theorem lookupRuntimeFunction_unique_of_sorted (rva : Nat) :
    ∀ (entries : List RuntimeFunction) (prevEnd : Nat) (rf : RuntimeFunction),
      pdataTableSortedAux prevEnd entries = true →
      rf ∈ entries →
      rf.beginRva ≤ rva →
      rva < rf.endRva →
      lookupRuntimeFunction entries rva = some rf
  | [], _, _, _, hMem, _, _ => nomatch hMem
  | rf0 :: rest, prevEnd, rf, hSort, hMem, hGe, hLt => by
    have hTail := bool_and_right hSort
    cases hMem with
    | head =>
      dsimp only [lookupRuntimeFunction, List.foldr]
      rw [(nat_ble_iff rf0.beginRva rva).2 hGe, (nat_blt_iff rva rf0.endRva).2 hLt]
      rfl
    | tail _ hInRest =>
      have hRvaGeEnd : rf0.endRva ≤ rva := by
        cases Nat.lt_or_ge rva rf0.endRva with
        | inr hGe' => exact hGe'
        | inl hLt' =>
          have hNone := lookupRuntimeFunction_none_of_lt_prevEnd rva rest rf0.endRva hTail hLt'
          have hSome :=
            lookupRuntimeFunction_unique_of_sorted rva rest rf0.endRva rf hTail hInRest hGe hLt
          rw [hNone] at hSome
          nomatch hSome
      have hBltFalse : Nat.blt rva rf0.endRva = false :=
        (nat_blt_false_iff rva rf0.endRva).2 hRvaGeEnd
      dsimp only [lookupRuntimeFunction, List.foldr]
      rw [hBltFalse]
      have hAndF : (Nat.ble rf0.beginRva rva && false) = false := by
        cases Nat.ble rf0.beginRva rva <;> rfl
      rw [hAndF]
      exact lookupRuntimeFunction_unique_of_sorted rva rest rf0.endRva rf hTail hInRest hGe hLt

/-- Full Win64 SEH unwind step at a prologue or function-body `rva` (callers
must query pre-epilogue instruction addresses; instruction-stream epilogue
detection/forward-emulation and `UNW_FLAG_CHAININFO` chained unwind descriptors
are out of scope): checks `.pdata` sortedness, resolves `rf`, validates
`.xdata` `codes` (`winUnwindCodesValid`), executes active unwind codes
(`codeOffset ≤ relPc`), suppresses `handlerRva` during prologue
(`relPc < prologSize`), pops the saved return address at `[rsp']`, and advances
`callerRsp := rsp' + 8`. Fails closed with `none` on any malformed table or
unwind code. -/
@[expose] noncomputable def unwindWin64Seh (entries : List RuntimeFunction) (rva : Nat)
    (st : Win64State) : Option Win64Unwound :=
  match pdataTableSorted entries with
  | false => none
  | true =>
    match lookupRuntimeFunction entries rva with
    | none => none
    | some rf =>
      match winUnwindCodesValid rf.unwindInfo.prologSize rf.unwindInfo.codes with
      | false => none
      | true =>
        let relPc := rva - rf.beginRva
        match execWinUnwindCodes relPc rf.unwindInfo.codes st with
        | none => none
        | some stAfter =>
          let hOpt :=
            match Nat.ble rf.unwindInfo.prologSize relPc &&
                  rf.unwindInfo.hasHandler with
            | true => some rf.unwindInfo.handlerRva
            | false => none
          some
            { callerRsp := stAfter.rsp + 8
            , callerRa := stAfter.mem stAfter.rsp
            , callerRegs := stAfter.regs
            , handlerRva := hOpt }

/-- **Symbolic Win64 Post-Prologue Inverse Soundness
(`win64_prologue_unwind_restores_caller`):** For any sorted `.pdata` table
`entries` containing `rf` (`beginRva..endRva`, `prologSize = 8`, codes
`[(6, .allocSmall frameBytes), (2, .pushNonvol rbxReg)]`) and ANY post-prologue
`rva` (`beginRva + 8 ≤ rva < endRva`), `unwindWin64Seh` recovers exact
`callerRsp`, `rbx = savedRbx`, `callerRa`, and exposes `handlerRva` iff
`hasHandler = true`. -/
theorem win64_prologue_unwind_restores_caller
    (entries : List RuntimeFunction)
    (beginRva endRva rva callerRsp frameBytes rbxReg savedRbx callerRa : Nat)
    (hasH : Bool) (hRva : Nat)
    (hSort : pdataTableSorted entries = true)
    (hRbxValid : validWinNonvolReg rbxReg = true)
    (hMem :
      { beginRva := beginRva
      , endRva := endRva
      , unwindInfo :=
          { prologSize := 8
          , codes :=
              [ { codeOffset := 6, op := .allocSmall frameBytes }
              , { codeOffset := 2, op := .pushNonvol rbxReg } ]
          , hasHandler := hasH
          , handlerRva := hRva } } ∈ entries)
    (hPostProlog : beginRva + 8 ≤ rva)
    (hLtEnd : rva < endRva)
    (hSpGe : frameBytes + 16 ≤ callerRsp)
    (regs : Nat → Nat) (mem : Nat → Nat)
    (hMemRbx : mem (callerRsp - 16) = savedRbx)
    (hMemRa : mem (callerRsp - 8) = callerRa) :
    let st0 : Win64State :=
      { rsp := callerRsp - 16 - frameBytes, regs := regs, mem := mem }
    ∃ u,
      unwindWin64Seh entries rva st0 = some u ∧
      u.callerRsp = callerRsp ∧
      u.callerRa = callerRa ∧
      u.callerRegs rbxReg = savedRbx ∧
      u.handlerRva = (if hasH then some hRva else none) := by
  let rf : RuntimeFunction :=
    { beginRva := beginRva
    , endRva := endRva
    , unwindInfo :=
        { prologSize := 8
        , codes :=
            [ { codeOffset := 6, op := .allocSmall frameBytes }
            , { codeOffset := 2, op := .pushNonvol rbxReg } ]
        , hasHandler := hasH
        , handlerRva := hRva } }
  have hGeBeg : beginRva ≤ rva :=
    Nat.le_trans (Nat.le_add_right beginRva 8) hPostProlog
  have hRelGe8 : 8 ≤ rva - beginRva := by
    have hAdd : 8 + beginRva ≤ (rva - beginRva) + beginRva := by
      rw [Nat.sub_add_cancel hGeBeg, Nat.add_comm]
      exact hPostProlog
    exact Nat.le_of_add_le_add_right hAdd
  have hRelGe6 : 6 ≤ rva - beginRva := Nat.le_trans (by decide : 6 ≤ 8) hRelGe8
  have hRelGe2 : 2 ≤ rva - beginRva := Nat.le_trans (by decide : 2 ≤ 8) hRelGe8
  have hFind : lookupRuntimeFunction entries rva = some rf :=
    lookupRuntimeFunction_unique_of_sorted rva entries 0 rf hSort hMem hGeBeg hLtEnd
  have hCodesOk : winUnwindCodesValid rf.unwindInfo.prologSize rf.unwindInfo.codes = true := by
    dsimp only [rf, winUnwindCodesValid, winUnwindCodesValidAux,
      winCodesHasSetFpreg, winCodesFrameReg, winOpFrameReg,
      winOpConflictsFrameReg, isWinSetFpreg, isWinPushOrAlloc, isWinSaveNonvol,
      List.foldr, winUnwindOpValid]
    rw [hRbxValid]
    rfl
  have h16Le : 16 ≤ callerRsp :=
    Nat.le_trans (Nat.le_add_left 16 frameBytes) hSpGe
  have h8Le : 8 ≤ callerRsp := Nat.le_trans (by decide : 8 ≤ 16) h16Le
  have hFrameLe : frameBytes ≤ callerRsp - 16 := by
    have hAdd : frameBytes + 16 ≤ (callerRsp - 16) + 16 := by
      rw [Nat.sub_add_cancel h16Le]
      exact hSpGe
    exact Nat.le_of_add_le_add_right hAdd
  have hAfterAlloc : (callerRsp - 16 - frameBytes) + frameBytes = callerRsp - 16 :=
    Nat.sub_add_cancel hFrameLe
  have hPlus8 : (callerRsp - 16) + 8 = callerRsp - 8 := by
    have hStep : ((callerRsp - 16) + 8) + 8 = (callerRsp - 8) + 8 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel h16Le, Nat.sub_add_cancel h8Le]
    exact Nat.add_right_cancel hStep
  have hPlus16 : (callerRsp - 8) + 8 = callerRsp := Nat.sub_add_cancel h8Le
  dsimp only [unwindWin64Seh]
  rw [hSort]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hCodesOk]
  dsimp only [rf, execWinUnwindCodes, resolveWinFrameBase, List.foldr,
    stepWinUnwindOp, isWinSetFpreg]
  rw [(nat_ble_iff 6 (rva - beginRva)).2 hRelGe6]
  dsimp only
  rw [(nat_ble_iff 2 (rva - beginRva)).2 hRelGe2, hRbxValid]
  dsimp only
  rw [hAfterAlloc, hMemRbx, hPlus8, hMemRa, hPlus16,
      (nat_ble_iff 8 (rva - beginRva)).2 hRelGe8]
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only
    exact setWinReg_same regs rbxReg savedRbx
  · dsimp only
    cases hasH <;> rfl

/-- **Win64 Canonical Descending FP-Frame `saveNonvol` Soundness
(`win64_fp_frame_saveNonvol_restores_caller`):** For a canonical descending
`.xdata` FP-frame prologue `[(7, saveNonvol), (5, setFpreg), (2, allocSmall)]`,
where `UWOP_SAVE_NONVOL` executes after `UWOP_SET_FPREG` and therefore appears
before `.setFpreg` in `.xdata`, unwinding under an arbitrary dynamic stack
pointer `dynRsp` resolves `.saveNonvol` relative to the upfront establisher
frame base `regs fpReg - fpOff` and recovers exact `callerRsp`, `callerRa`,
and `savedVal`. -/
theorem win64_fp_frame_saveNonvol_restores_caller
    (entries : List RuntimeFunction)
    (beginRva endRva rva callerRsp frameBytes fpReg fpOff saveReg saveOff
      savedVal callerRa dynRsp : Nat)
    (hSort : pdataTableSorted entries = true)
    (hSaveValid : validWinNonvolReg saveReg = true)
    (hFpValid : validWinFrameReg fpReg = true)
    (hSaveNeFp : Nat.beq saveReg fpReg = false)
    (hMem :
      { beginRva := beginRva
      , endRva := endRva
      , unwindInfo :=
          { prologSize := 8
          , codes :=
              [ { codeOffset := 7, op := .saveNonvol saveReg saveOff }
              , { codeOffset := 5, op := .setFpreg fpReg fpOff }
              , { codeOffset := 2, op := .allocSmall frameBytes } ]
          , hasHandler := false
          , handlerRva := 0 } } ∈ entries)
    (hGeProlog : beginRva + 8 ≤ rva) (hLtEnd : rva < endRva)
    (hSpGe : frameBytes + 8 ≤ callerRsp)
    (regs : Nat → Nat) (mem : Nat → Nat)
    (hFpVal : regs fpReg = (callerRsp - 8 - frameBytes) + fpOff)
    (hMemSave : mem ((callerRsp - 8 - frameBytes) + saveOff) = savedVal)
    (hMemRa : mem (callerRsp - 8) = callerRa) :
    let stDyn : Win64State := { rsp := dynRsp, regs := regs, mem := mem }
    ∃ u,
      unwindWin64Seh entries rva stDyn = some u ∧
      u.callerRsp = callerRsp ∧
      u.callerRa = callerRa ∧
      u.callerRegs saveReg = savedVal ∧
      u.handlerRva = none := by
  let rf : RuntimeFunction :=
    { beginRva := beginRva
    , endRva := endRva
    , unwindInfo :=
        { prologSize := 8
        , codes :=
            [ { codeOffset := 7, op := .saveNonvol saveReg saveOff }
            , { codeOffset := 5, op := .setFpreg fpReg fpOff }
            , { codeOffset := 2, op := .allocSmall frameBytes } ]
        , hasHandler := false
        , handlerRva := 0 } }
  have hGeBeg : beginRva ≤ rva :=
    Nat.le_trans (Nat.le_add_right beginRva 8) hGeProlog
  have hRelGe8 : 8 ≤ rva - beginRva := by
    have hAdd : 8 + beginRva ≤ (rva - beginRva) + beginRva := by
      rw [Nat.sub_add_cancel hGeBeg, Nat.add_comm]
      exact hGeProlog
    exact Nat.le_of_add_le_add_right hAdd
  have hRelGe7 : 7 ≤ rva - beginRva := Nat.le_trans (by decide : 7 ≤ 8) hRelGe8
  have hRelGe5 : 5 ≤ rva - beginRva := Nat.le_trans (by decide : 5 ≤ 8) hRelGe8
  have hRelGe2 : 2 ≤ rva - beginRva := Nat.le_trans (by decide : 2 ≤ 8) hRelGe8
  have hFind : lookupRuntimeFunction entries rva = some rf :=
    lookupRuntimeFunction_unique_of_sorted rva entries 0 rf hSort hMem hGeBeg hLtEnd
  have hCodesOk : winUnwindCodesValid rf.unwindInfo.prologSize rf.unwindInfo.codes = true := by
    dsimp only [rf, winUnwindCodesValid, winUnwindCodesValidAux,
      winCodesHasSetFpreg, winCodesFrameReg, winOpFrameReg,
      winOpConflictsFrameReg, isWinSetFpreg, isWinPushOrAlloc, isWinSaveNonvol,
      List.foldr, winUnwindOpValid]
    rw [hSaveValid, hFpValid, hSaveNeFp]
    rfl
  have h8Le : 8 ≤ callerRsp :=
    Nat.le_trans (Nat.le_add_left 8 frameBytes) hSpGe
  have hFrameLe : frameBytes ≤ callerRsp - 8 := by
    have hAdd : frameBytes + 8 ≤ (callerRsp - 8) + 8 := by
      rw [Nat.sub_add_cancel h8Le]
      exact hSpGe
    exact Nat.le_of_add_le_add_right hAdd
  have hAfterAlloc : (callerRsp - 8 - frameBytes) + frameBytes = callerRsp - 8 :=
    Nat.sub_add_cancel hFrameLe
  have hPlus8 : (callerRsp - 8) + 8 = callerRsp := Nat.sub_add_cancel h8Le
  have hFpLe : fpOff ≤ (callerRsp - 8 - frameBytes) + fpOff :=
    Nat.le_add_left fpOff (callerRsp - 8 - frameBytes)
  have hFpBle : Nat.ble fpOff ((callerRsp - 8 - frameBytes) + fpOff) = true :=
    (nat_ble_iff _ _).2 hFpLe
  have hFpSub : ((callerRsp - 8 - frameBytes) + fpOff) - fpOff =
      callerRsp - 8 - frameBytes :=
    Nat.add_sub_cancel (callerRsp - 8 - frameBytes) fpOff
  dsimp only [unwindWin64Seh]
  rw [hSort]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hCodesOk]
  dsimp only [rf, execWinUnwindCodes, resolveWinFrameBase, List.foldr,
    stepWinUnwindOp, isWinSetFpreg]
  rw [(nat_ble_iff 7 (rva - beginRva)).2 hRelGe7,
      (nat_ble_iff 5 (rva - beginRva)).2 hRelGe5,
      (nat_ble_iff 2 (rva - beginRva)).2 hRelGe2]
  have hTT : (true && true) = true := rfl
  dsimp only
  rw [hFpValid, hFpVal, hFpBle, hTT]
  dsimp only
  rw [hSaveValid]
  dsimp only
  rw [hFpSub, hMemSave, hAfterAlloc, hMemRa, hPlus8,
      (nat_ble_iff 8 (rva - beginRva)).2 hRelGe8]
  refine ⟨_, rfl, rfl, rfl, ?_, rfl⟩
  dsimp only
  exact setWinReg_same regs saveReg savedVal

/-- **Win64 Partial-Prologue Unwind & Handler Suppression
(`win64_partial_prologue_unwind_restores_caller`):** At mid-prologue offset
`relPc = 2` (after `push rbx` at offset 2, BEFORE `sub rsp, frameBytes` at
offset 6), only `.pushNonvol rbxReg` executes, exact `callerRsp`/`rbx`/`ra` are
recovered, AND `handlerRva` is suppressed to `none` even when
`hasHandler = true`. -/
theorem win64_partial_prologue_unwind_restores_caller
    (entries : List RuntimeFunction)
    (beginRva endRva callerRsp frameBytes rbxReg savedRbx callerRa hRva : Nat)
    (hSort : pdataTableSorted entries = true)
    (hRbxValid : validWinNonvolReg rbxReg = true)
    (hMem :
      { beginRva := beginRva
      , endRva := endRva
      , unwindInfo :=
          { prologSize := 8
          , codes :=
              [ { codeOffset := 6, op := .allocSmall frameBytes }
              , { codeOffset := 2, op := .pushNonvol rbxReg } ]
          , hasHandler := true
          , handlerRva := hRva } } ∈ entries)
    (hLtEnd : beginRva + 2 < endRva)
    (h16Le : 16 ≤ callerRsp)
    (regs : Nat → Nat) (mem : Nat → Nat)
    (hMemRbx : mem (callerRsp - 16) = savedRbx)
    (hMemRa : mem (callerRsp - 8) = callerRa) :
    let stMid : Win64State :=
      { rsp := callerRsp - 16, regs := regs, mem := mem }
    ∃ u,
      unwindWin64Seh entries (beginRva + 2) stMid = some u ∧
      u.callerRsp = callerRsp ∧
      u.callerRa = callerRa ∧
      u.callerRegs rbxReg = savedRbx ∧
      u.handlerRva = none := by
  let rf : RuntimeFunction :=
    { beginRva := beginRva
    , endRva := endRva
    , unwindInfo :=
        { prologSize := 8
        , codes :=
            [ { codeOffset := 6, op := .allocSmall frameBytes }
            , { codeOffset := 2, op := .pushNonvol rbxReg } ]
        , hasHandler := true
        , handlerRva := hRva } }
  have hGeBeg : beginRva ≤ beginRva + 2 := Nat.le_add_right beginRva 2
  have hRelEq : (beginRva + 2) - beginRva = 2 := by
    rw [Nat.add_comm, Nat.add_sub_cancel]
  have hFind : lookupRuntimeFunction entries (beginRva + 2) = some rf :=
    lookupRuntimeFunction_unique_of_sorted (beginRva + 2) entries 0 rf hSort hMem hGeBeg hLtEnd
  have hCodesOk : winUnwindCodesValid rf.unwindInfo.prologSize rf.unwindInfo.codes = true := by
    dsimp only [rf, winUnwindCodesValid, winUnwindCodesValidAux,
      winCodesHasSetFpreg, winCodesFrameReg, winOpFrameReg,
      winOpConflictsFrameReg, isWinSetFpreg, isWinPushOrAlloc, isWinSaveNonvol,
      List.foldr, winUnwindOpValid]
    rw [hRbxValid]
    rfl
  have h8Le : 8 ≤ callerRsp := Nat.le_trans (by decide : 8 ≤ 16) h16Le
  have hPlus8 : (callerRsp - 16) + 8 = callerRsp - 8 := by
    have hStep : ((callerRsp - 16) + 8) + 8 = (callerRsp - 8) + 8 := by
      rw [Nat.add_assoc, Nat.sub_add_cancel h16Le, Nat.sub_add_cancel h8Le]
    exact Nat.add_right_cancel hStep
  have hPlus16 : (callerRsp - 8) + 8 = callerRsp := Nat.sub_add_cancel h8Le
  dsimp only [unwindWin64Seh]
  rw [hSort]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hCodesOk]
  dsimp only [rf, execWinUnwindCodes, resolveWinFrameBase, List.foldr,
    stepWinUnwindOp, isWinSetFpreg]
  rw [hRelEq]
  have hBle62 : Nat.ble 6 2 = false := rfl
  have hBle82 : Nat.ble 8 2 = false := rfl
  rw [hBle62, hRbxValid]
  dsimp only
  rw [hMemRbx, hPlus8, hMemRa, hPlus16, hBle82]
  refine ⟨_, rfl, rfl, rfl, ?_, rfl⟩
  dsimp only
  exact setWinReg_same regs rbxReg savedRbx

/-! ## 2. Win32 SafeSEH (`fs:[0]`) Handler Registration Gate -/

/-- Static PE SafeSEH handler RVA table (`IMAGE_LOAD_CONFIG_DIRECTORY`). -/
structure SafeSehTable where
  handlerRvas : List Nat

/-- Checks whether `handlerRva` is explicitly registered in `tbl`. -/
@[expose] noncomputable def checkSafeSehHandler (tbl : SafeSehTable) (handlerRva : Nat) :
    Bool :=
  List.foldr (fun h acc => Nat.beq h handlerRva || acc) false tbl.handlerRvas

theorem checkSafeSehHandler_true_iff (tbl : SafeSehTable) (rva : Nat) :
    checkSafeSehHandler tbl rva = true ↔ rva ∈ tbl.handlerRvas := by
  cases tbl with
  | mk hs =>
    dsimp only [checkSafeSehHandler]
    induction hs with
    | nil =>
      constructor
      · intro h; nomatch h
      · intro h; nomatch h
    | cons x xs ih =>
      dsimp only [List.foldr]
      constructor
      · intro h
        cases (bool_or_eq_true_iff _ _).1 h with
        | inl hEq =>
          rw [nat_eq_of_beq hEq]
          exact List.Mem.head xs
        | inr hTail =>
          exact List.Mem.tail x (ih.1 hTail)
      · intro hMem
        cases hMem with
        | head =>
          rw [nat_beq_refl]
          rfl
        | tail _ hIn =>
          rw [ih.2 hIn]
          cases Nat.beq x rva <;> rfl

/-- Fail-closed SafeSEH gate: any handler RVA not listed in `tbl.handlerRvas` is
deterministically rejected (`checkSafeSehHandler = false`). -/
theorem safeSeh_rejects_unregistered_handler (tbl : SafeSehTable)
    (handlerRva : Nat) (hNotIn : ¬ handlerRva ∈ tbl.handlerRvas) :
    checkSafeSehHandler tbl handlerRva = false := by
  cases hChk : checkSafeSehHandler tbl handlerRva with
  | false => rfl
  | true => exact False.elim (hNotIn ((checkSafeSehHandler_true_iff tbl handlerRva).1 hChk))

end Anneal.CallStackUnwind.WinSeh

end
