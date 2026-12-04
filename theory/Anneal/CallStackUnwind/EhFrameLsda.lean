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
# DWARF `.eh_frame` CFI, LSDA Call-Site Tables, & `FnAbi` `PassMode`
# (`Anneal.CallStackUnwind.EhFrameLsda`)

Pass-1-pure (`prelude` + locked `Init.*` + `Anneal.InitLemmas`, zero `sorryAx`,
zero `._unsafe_rec`, total `@Nat.rec`/`List.foldr`/`List.foldl`, zero
`_sparseCasesOn`, axioms `⊆ {propext}`) formalization of:

1. **DWARF `.eh_frame` Call Frame Information (CFI):** Models CFA recovery
   (`CfaRule`), callee-saved register restoration (`RegRule`), sorted PC range
   tables (`CfiRow`, `lookupCfiRow`, `lookupCfiRow_unique_of_sorted`), and
   DWARF §6.4 frame unwinding (`unwindEhFrame`, setting caller `spReg := cfa`
   by default before applying explicit `savedRegs` overrides).
2. **Unrolled Straight-Line Probestack CFA Offset Arithmetic
   (`probestack_cfa_invariant`):** Pure arithmetic helper lemma proving that
   across an unrolled straight-line sequence of stack-probe steps where each
   step decrements `sp` by `stride` (`sp_k = sp0 - k * stride`) and increments
   the static CFA offset by `stride` (`cfaOff_k = cfaOff0 + k * stride`), the
   sum `sp_k + cfaOff_k` stays invariant at `sp0 + cfaOff0` (whereas loop-based
   `__rust_probestack` uses a frame-pointer CFA `.regOffset rbpReg off`).
3. **2-Step Outlined Cold-Thunk `spShift = 16` Unwind Composition
   (`outlined_thunk_two_step_unwind_sound`):** Proves over arbitrary sorted CFI
   tables and symbolic PCs that unwinding a `call`-entered cold thunk
   (`spShift = 16`, `cfa = sp + 16 = spHot`) first recovers the hot frame
   (`spReg := spHot`, `ra = hotPc`), and then unwinding the hot frame recovers
   the outer caller CFA, return address, and callee-saved registers.
4. **GCC `.gcc_except_table` LSDA Call-Site Dispatch (`LsdaCallSite`,
   `lsdaTableSorted`, `lookupLsdaCallSite_unique_of_sorted`,
   `resolveLsdaOutcome`):** Validates sorted non-overlapping call-site tables
   and deterministically resolves an unwinding PC into cleanup landing pad,
   propagate (`continue`), abort (`terminate`), or fail-closed `fault`.
5. **Cross-Boundary `FnAbi` `PassMode` Compatibility (`CallingConv`, `IntExt`,
   `PassMode`, `AbiParamSpec`, `FnAbiSpec`, `checkFnAbiCompat`):** Enforces
   exact caller/callee agreement on calling convention, variadic flag,
   parameter/return passing modes (`ignore`, `direct` with integer extension,
   `pair` with per-half integer extensions, `cast` with register-unit classes,
   `indirect`), sizes, alignments, and unwind contract.

*Module coupling note:* The four target-container unwind format modules
(`EhFrameLsda`, `ArmExidx`, `CompactUnwind`, `WinSeh`) are standalone leaf
modules importing only `prelude` + locked `Init.*` + `Anneal.InitLemmas`, while
`FormatCanaries` is the standalone bridge and canary module importing
`Trusted.MirAst`, `Trusted.MirSemantics`, `Anneal.RefFrame.Frame`, and
`Anneal.CallStackUnwind.SpecCut`. None of the five are re-exported by the core
`Anneal.CallStackUnwind` (`SpecCut`) aggregator so consumers can import specific
container formats on demand.
-/

namespace Anneal.CallStackUnwind.EhFrameLsda

open Anneal.InitLemmas

/-! ## 1. DWARF `.eh_frame` CFI Rules and Frame Unwinding -/

/-- Canonical Frame Address (CFA) computation rule at a PC location. -/
inductive CfaRule where
  | regOffset (reg : Nat) (offset : Nat)
  | invalid

/-- Restoration rule for a single physical register (including return address).
 -/
inductive RegRule where
  | undefined_
  | sameValue
  | cfaMinusOffset (negOff : Nat)
  | register (srcReg : Nat)

/-- Saved-register restoration entry pairing register index with its rule. -/
structure SavedRegRule where
  reg : Nat
  rule : RegRule

/-- Single `.eh_frame` FDE row covering half-open PC interval `[pcLo, pcHi)`.
 -/
structure CfiRow where
  pcLo : Nat
  pcHi : Nat
  cfa : CfaRule
  raRule : RegRule
  savedRegs : List SavedRegRule

/-- Concrete machine snapshot at an unwind point (register file + word RAM). -/
structure UnwindMachineState where
  regs : Nat → Nat
  mem : Nat → Nat

/-- Recovered caller state after one `.eh_frame` unwind step. -/
structure UnwoundFrame where
  callerCfa : Nat
  callerRa : Nat
  callerRegs : Nat → Nat

/-- Evaluates a `CfaRule` against register file `regs`. -/
@[expose] def evalCfaRule (regs : Nat → Nat) : CfaRule → Option Nat
  | .regOffset r off => some (regs r + off)
  | .invalid => none

/-- Evaluates a `RegRule` given computed `cfa` and current machine state. -/
@[expose] def evalRegRule (st : UnwindMachineState) (cfa : Nat)
    (reg : Nat) : RegRule → Option Nat
  | .undefined_ => none
  | .sameValue => some (st.regs reg)
  | .cfaMinusOffset negOff =>
    match Nat.ble negOff cfa with
    | true => some (st.mem (cfa - negOff))
    | false => none
  | .register srcReg => some (st.regs srcReg)

/-- Functional register update. -/
@[expose] def updateReg (regs : Nat → Nat) (r val : Nat) : Nat → Nat :=
  fun r' =>
    match Nat.beq r' r with
    | true => val
    | false => regs r'

theorem updateReg_same (regs : Nat → Nat) (r val : Nat) :
    updateReg regs r val r = val := by
  dsimp only [updateReg]
  rw [nat_beq_refl]

theorem updateReg_other (regs : Nat → Nat) {r r' : Nat} (hNe : r' ≠ r)
    (val : Nat) : updateReg regs r val r' = regs r' := by
  dsimp only [updateReg]
  cases hEq : Nat.beq r' r with
  | false => rfl
  | true => exact False.elim (hNe (nat_eq_of_beq hEq))

/-- Applies a list of `SavedRegRule`s starting from `baseRegs` (seeded with
`spReg := cfa` per DWARF CFI §6.4; `List.foldr`, zero `._unsafe_rec`). -/
@[expose] noncomputable def applySavedRegRules (st : UnwindMachineState) (cfa : Nat)
    (baseRegs : Nat → Nat) (rules : List SavedRegRule) : Option (Nat → Nat) :=
  List.foldr
    (fun entry ih acc =>
      match evalRegRule st cfa entry.reg entry.rule with
      | none => none
      | some v => ih (updateReg acc entry.reg v))
    (fun acc => some acc)
    rules baseRegs

/-- Checks that `rows` has strictly valid non-empty intervals `[pcLo, pcHi)`
sorted in non-overlapping ascending order (`0` `._unsafe_rec`). -/
@[expose] noncomputable def cfiTableSortedAux (prevHi : Nat) (rows : List CfiRow) : Bool :=
  List.foldr
    (fun row ih curHi =>
      Nat.ble curHi row.pcLo && Nat.blt row.pcLo row.pcHi && ih row.pcHi)
    (fun _ => true)
    rows prevHi

@[expose] noncomputable def cfiTableSorted (rows : List CfiRow) : Bool :=
  cfiTableSortedAux 0 rows

/-- Looks up the unique `CfiRow` whose interval `[pcLo, pcHi)` contains `pc`.
 -/
@[expose] noncomputable def lookupCfiRow (rows : List CfiRow) (pc : Nat) : Option CfiRow :=
  List.foldr
    (fun row ih =>
      match Nat.ble row.pcLo pc && Nat.blt pc row.pcHi with
      | true => some row
      | false => ih)
    none rows

/-- Executes one `.eh_frame` unwind step at `pc` using sorted `rows`, setting
`callerRegs spReg := cfa` per DWARF CFI §6.4 before applying explicit
`row.savedRegs` rules. Fails closed with `none` if `rows` is unsorted, `pc` is
uncovered, `cfa` is invalid, `raRule` fails, or any saved-register rule fails.
 -/
@[expose] noncomputable def unwindEhFrame (rows : List CfiRow) (pc : Nat)
    (st : UnwindMachineState) (spReg raReg : Nat) : Option UnwoundFrame :=
  match cfiTableSorted rows with
  | false => none
  | true =>
    match lookupCfiRow rows pc with
    | none => none
    | some row =>
      match evalCfaRule st.regs row.cfa with
      | none => none
      | some cfa =>
        match evalRegRule st cfa raReg row.raRule with
        | none => none
        | some ra =>
          let seededRegs := updateReg st.regs spReg cfa
          match applySavedRegRules st cfa seededRegs row.savedRegs with
          | none => none
          | some callerRegs =>
            some { callerCfa := cfa, callerRa := ra, callerRegs := callerRegs }

private theorem lookupCfiRow_none_of_lt_prevHi (pc : Nat) :
    ∀ (rows : List CfiRow) (prevHi : Nat),
      cfiTableSortedAux prevHi rows = true →
      pc < prevHi →
      lookupCfiRow rows pc = none
  | [], _, _, _ => rfl
  | row :: rest, prevHi, hSort, hLt => by
    have hTail := bool_and_right hSort
    have hHead := bool_and_left hSort
    have hLeLo : prevHi ≤ row.pcLo := (nat_ble_iff prevHi row.pcLo).1 (bool_and_left hHead)
    have hLoLtHi : row.pcLo < row.pcHi := (nat_blt_iff row.pcLo row.pcHi).1 (bool_and_right hHead)
    have hPcLtLo : pc < row.pcLo := Nat.lt_of_lt_of_le hLt hLeLo
    have hBleFalse : Nat.ble row.pcLo pc = false := (nat_ble_false_iff row.pcLo pc).2 hPcLtLo
    have hPcLtHi : pc < row.pcHi := Nat.lt_trans hPcLtLo hLoLtHi
    dsimp only [lookupCfiRow, List.foldr]
    rw [hBleFalse]
    exact lookupCfiRow_none_of_lt_prevHi pc rest row.pcHi hTail hPcLtHi

/-- Uniqueness of sorted `.eh_frame` lookup: in any sorted CFI table, at most
one row covers a given `pc`, and `lookupCfiRow` returns that exact row. -/
theorem lookupCfiRow_unique_of_sorted (pc : Nat) :
    ∀ (rows : List CfiRow) (prevHi : Nat) (row : CfiRow),
      cfiTableSortedAux prevHi rows = true →
      row ∈ rows →
      row.pcLo ≤ pc →
      pc < row.pcHi →
      lookupCfiRow rows pc = some row
  | [], _, _, _, hMem, _, _ => nomatch hMem
  | r0 :: rest, prevHi, row, hSort, hMem, hGe, hLt => by
    have hTail := bool_and_right hSort
    cases hMem with
    | head =>
      dsimp only [lookupCfiRow, List.foldr]
      rw [(nat_ble_iff r0.pcLo pc).2 hGe, (nat_blt_iff pc r0.pcHi).2 hLt]
      rfl
    | tail _ hInRest =>
      have hPcGeHi : r0.pcHi ≤ pc := by
        cases Nat.lt_or_ge pc r0.pcHi with
        | inr hGe' => exact hGe'
        | inl hLt' =>
          have hNone := lookupCfiRow_none_of_lt_prevHi pc rest r0.pcHi hTail hLt'
          have hSome := lookupCfiRow_unique_of_sorted pc rest r0.pcHi row hTail hInRest hGe hLt
          rw [hNone] at hSome
          nomatch hSome
      have hBltFalse : Nat.blt pc r0.pcHi = false := (nat_blt_false_iff pc r0.pcHi).2 hPcGeHi
      dsimp only [lookupCfiRow, List.foldr]
      rw [hBltFalse]
      have hAndF : (Nat.ble r0.pcLo pc && false) = false := by
        cases Nat.ble r0.pcLo pc <;> rfl
      rw [hAndF]
      exact lookupCfiRow_unique_of_sorted pc rest r0.pcHi row hTail hInRest hGe hLt

/-! ## 2. Unrolled Straight-Line Probestack Arithmetic & 2-Step Outlined Cold-Thunk Unwinding -/

/-- Arithmetic state of an unrolled straight-line stack-probing sequence
tracking current stack pointer `sp` and static CFA offset `cfaOff` (note:
loop-based `__rust_probestack` instead uses a fixed frame-pointer CFA). -/
structure ProbeCfaState where
  sp : Nat
  cfaOff : Nat

/-- One unrolled straight-line probe step, decrementing `sp` by `step` and
incrementing the static CFA offset by `+ step`. -/
@[expose] def probeCfaStep (st : ProbeCfaState) (step : Nat) : ProbeCfaState where
  sp := st.sp - step
  cfaOff := st.cfaOff + step

/-- Runs `k` uniform `stride`-byte arithmetic probe steps via `@Nat.rec` (`0`
`._unsafe_rec`). -/
@[expose] def runProbeCfaSteps (st0 : ProbeCfaState) (stride : Nat)
    (k : Nat) : ProbeCfaState :=
  @Nat.rec (fun _ => ProbeCfaState) st0 (fun _ ih => probeCfaStep ih stride) k

/-- **Unrolled Probestack Offset Arithmetic Invariance
(`probestack_cfa_invariant`):** Pure arithmetic helper lemma showing that as
long as `k * stride ≤ st0.sp`, every step of `runProbeCfaSteps` preserves the
sum `st_k.sp + st_k.cfaOff = st0.sp + st0.cfaOff`. -/
theorem probestack_cfa_invariant (st0 : ProbeCfaState) (stride : Nat) :
    ∀ k : Nat,
      k * stride ≤ st0.sp →
      let stK := runProbeCfaSteps st0 stride k
      stK.sp = st0.sp - k * stride ∧
      stK.cfaOff = st0.cfaOff + k * stride ∧
      stK.sp + stK.cfaOff = st0.sp + st0.cfaOff
  | 0, _ => by
    dsimp only [runProbeCfaSteps]
    rw [Nat.zero_mul, Nat.sub_zero, Nat.add_zero]
    exact ⟨rfl, rfl, rfl⟩
  | k + 1, hLe => by
    have hMulSucc : (k + 1) * stride = k * stride + stride := by
      rw [Nat.add_mul, Nat.one_mul]
    have hKLe : k * stride ≤ st0.sp :=
      Nat.le_trans (Nat.le_add_right (k * stride) stride) (by rw [← hMulSucc]; exact hLe)
    have ih := probestack_cfa_invariant st0 stride k hKLe
    have hStep :
        runProbeCfaSteps st0 stride (k + 1) =
          probeCfaStep (runProbeCfaSteps st0 stride k) stride := rfl
    rw [hStep]
    dsimp only [probeCfaStep]
    have hSpEq : (runProbeCfaSteps st0 stride k).sp - stride = st0.sp - (k + 1) * stride := by
      rw [ih.1, Nat.sub_sub, ← hMulSucc]
    have hOffEq :
        (runProbeCfaSteps st0 stride k).cfaOff + stride =
          st0.cfaOff + (k + 1) * stride := by
      rw [ih.2.1, Nat.add_assoc, ← hMulSucc]
    have hSum :
        (st0.sp - (k + 1) * stride) + (st0.cfaOff + (k + 1) * stride) =
          st0.sp + st0.cfaOff := by
      rw [Nat.add_comm st0.cfaOff ((k + 1) * stride),
          ← Nat.add_assoc (st0.sp - (k + 1) * stride) ((k + 1) * stride) st0.cfaOff,
          Nat.sub_add_cancel hLe]
    refine ⟨hSpEq, hOffEq, ?_⟩
    rw [hSpEq, hOffEq]
    exact hSum

/-- Unwinds a non-signal caller return address (`ip_before_insn == 0`) by
failing closed on `returnPc = 0` and querying `.eh_frame` at `returnPc - 1`, so
a call instruction ending at a half-open CFI row boundary `hotHi` (typical for
diverging cold panic thunks) matches the call site's own `[hotLo, hotHi)` row
rather than an adjacent row starting at `hotHi`. -/
@[expose] noncomputable def unwindEhFrameReturnAddr (rows : List CfiRow) (returnPc : Nat)
    (st : UnwindMachineState) (spReg raReg : Nat) : Option UnwoundFrame :=
  match Nat.beq returnPc 0 with
  | true => none
  | false => unwindEhFrame rows (returnPc - 1) st spReg raReg

/-- Constant `spShift = 16` for `call`-entered outlined cold panic/cleanup
thunks (call return address + 8-byte stack alignment padding). -/
@[expose] def outlinedThunkSpShift : Nat := 16

/-- **2-Step Outlined Cold-Thunk `spShift = 16` Unwind Soundness
(`outlined_thunk_two_step_unwind_sound`):** Over any sorted `.eh_frame` table
`rows` containing both:
- `thunkRow` covering symbolic `thunkPc ∈ [thunkLo, thunkHi)` with
  `cfa = spReg + 16` (`spShift = 16`) and `ra = mem (cfa - 8) = hotPc`, and
- `hotRow` covering the call instruction `(hotPc - 1) ∈ [hotLo, hotHi)`
  (`0 < hotPc`, including the boundary case `hotPc = hotHi`) with
  `cfa = spReg + cfaOffHot`, `ra = mem (cfa - 8)`, and saved callee-saved
  register `rbxReg` at `mem (cfa - 16)`,
first unwinding `cold_thunk -> hot_frame` via `unwindEhFrame` (restoring
`callerRegs spReg = spHot` per DWARF §6.4 and `callerRa = hotPc`) and then
unwinding `hot_frame -> outer_caller` via `unwindEhFrameReturnAddr` at
`fHot.callerRa` (`hotPc - 1`) recovers exact outer CFA `spHot + cfaOffHot`,
outer return address, and outer `rbxReg`. -/
theorem outlined_thunk_two_step_unwind_sound
    (rows : List CfiRow)
    (thunkLo thunkHi thunkPc hotLo hotHi hotPc : Nat)
    (spReg raReg rbxReg spHot cfaOffHot outerRa savedRbx : Nat)
    (hRbxNeSp : rbxReg ≠ spReg)
    (hSort : cfiTableSorted rows = true)
    (hThunkMem :
      { pcLo := thunkLo, pcHi := thunkHi
      , cfa := .regOffset spReg outlinedThunkSpShift
      , raRule := .cfaMinusOffset 8
      , savedRegs := [] } ∈ rows)
    (hHotMem :
      { pcLo := hotLo, pcHi := hotHi
      , cfa := .regOffset spReg cfaOffHot
      , raRule := .cfaMinusOffset 8
      , savedRegs := [{ reg := rbxReg, rule := .cfaMinusOffset 16 }] } ∈ rows)
    (hThunkLo : thunkLo ≤ thunkPc) (hThunkHi : thunkPc < thunkHi)
    (hHotPos : 0 < hotPc)
    (hHotLo : hotLo ≤ hotPc - 1) (hHotHi : hotPc - 1 < hotHi)
    (hSpGe : outlinedThunkSpShift ≤ spHot)
    (hCfaGe16 : 16 ≤ spHot + cfaOffHot)
    (regs : Nat → Nat) (mem : Nat → Nat)
    (hSpReg : regs spReg = spHot - outlinedThunkSpShift)
    (hThunkRa : mem (spHot - 8) = hotPc)
    (hOuterRa : mem (spHot + cfaOffHot - 8) = outerRa)
    (hOuterRbx : mem (spHot + cfaOffHot - 16) = savedRbx) :
    ∃ fHot fOuter,
      unwindEhFrame rows thunkPc { regs := regs, mem := mem } spReg raReg =
        some fHot ∧
      fHot.callerCfa = spHot ∧
      fHot.callerRa = hotPc ∧
      fHot.callerRegs spReg = spHot ∧
      unwindEhFrameReturnAddr rows fHot.callerRa
        { regs := fHot.callerRegs, mem := mem } spReg raReg =
        some fOuter ∧
      fOuter.callerCfa = spHot + cfaOffHot ∧
      fOuter.callerRa = outerRa ∧
      fOuter.callerRegs spReg = spHot + cfaOffHot ∧
      fOuter.callerRegs rbxReg = savedRbx := by
  let thunkRow : CfiRow :=
    { pcLo := thunkLo, pcHi := thunkHi
    , cfa := .regOffset spReg outlinedThunkSpShift
    , raRule := .cfaMinusOffset 8
    , savedRegs := [] }
  let hotRow : CfiRow :=
    { pcLo := hotLo, pcHi := hotHi
    , cfa := .regOffset spReg cfaOffHot
    , raRule := .cfaMinusOffset 8
    , savedRegs := [{ reg := rbxReg, rule := .cfaMinusOffset 16 }] }
  have hFindThunk : lookupCfiRow rows thunkPc = some thunkRow :=
    lookupCfiRow_unique_of_sorted thunkPc rows 0 thunkRow hSort hThunkMem hThunkLo hThunkHi
  have hFindHot : lookupCfiRow rows (hotPc - 1) = some hotRow :=
    lookupCfiRow_unique_of_sorted (hotPc - 1) rows 0 hotRow hSort hHotMem hHotLo hHotHi
  have hHotNe0 : Nat.beq hotPc 0 = false := by
    cases hotPc with
    | zero => exact False.elim (Nat.lt_irrefl 0 hHotPos)
    | succ _ => rfl
  have hHot8Le : 8 ≤ spHot :=
    Nat.le_trans (by decide : 8 ≤ outlinedThunkSpShift) hSpGe
  have hCfa8Le : 8 ≤ spHot + cfaOffHot :=
    Nat.le_trans (by decide : 8 ≤ 16) hCfaGe16
  have hStep1 :
      unwindEhFrame rows thunkPc { regs := regs, mem := mem } spReg raReg =
        some
          { callerCfa := spHot
          , callerRa := hotPc
          , callerRegs := updateReg regs spReg spHot } := by
    dsimp only [unwindEhFrame]
    rw [hSort]
    dsimp only
    rw [hFindThunk]
    dsimp only [thunkRow, evalCfaRule, evalRegRule, applySavedRegRules, List.foldr]
    rw [hSpReg, Nat.sub_add_cancel hSpGe, (nat_ble_iff 8 spHot).2 hHot8Le, hThunkRa]
  have hStep2 :
      unwindEhFrameReturnAddr rows hotPc
        { regs := updateReg regs spReg spHot, mem := mem } spReg raReg =
        some
          { callerCfa := spHot + cfaOffHot
          , callerRa := outerRa
          , callerRegs :=
              updateReg (updateReg (updateReg regs spReg spHot) spReg (spHot + cfaOffHot))
                rbxReg savedRbx } := by
    dsimp only [unwindEhFrameReturnAddr]
    rw [hHotNe0]
    dsimp only [unwindEhFrame]
    rw [hSort]
    dsimp only
    rw [hFindHot]
    dsimp only [hotRow, evalCfaRule, evalRegRule, applySavedRegRules, List.foldr]
    rw [updateReg_same, (nat_ble_iff 8 (spHot + cfaOffHot)).2 hCfa8Le,
        (nat_ble_iff 16 (spHot + cfaOffHot)).2 hCfaGe16,
        hOuterRa, hOuterRbx]
  refine ⟨_, _, hStep1, rfl, rfl, updateReg_same regs spReg spHot, hStep2,
    rfl, rfl, ?_, ?_⟩
  · dsimp only
    have hSpNeRbx : spReg ≠ rbxReg := fun h => hRbxNeSp (Eq.symm h)
    rw [updateReg_other _ hSpNeRbx, updateReg_same]
  · dsimp only
    exact updateReg_same _ rbxReg savedRbx

/-! ## 3. GCC `.gcc_except_table` LSDA Call-Site Resolution -/

/-- Unwind action encoded for a call-site range in `.gcc_except_table` LSDA. -/
inductive LsdaAction where
  | cleanup (landingPadBb : Nat)
  | continue_
  | terminate
  | unreachable

/-- Single call-site table record inside `.gcc_except_table` LSDA covering
`[csStart, csStart + csLen)`. -/
structure LsdaCallSite where
  csStart : Nat
  csLen : Nat
  action : LsdaAction

/-- Resolved LSDA unwind dispatch result for a faulting/unwinding call PC. -/
inductive LsdaDispatch where
  | jumpLandingPad (bb : Nat)
  | propagateUnwind
  | abortTerminate
  | failClosed

/-- Verifies LSDA call-site records have positive length (`0 < csLen`) and are
sorted in non-overlapping ascending order (`0` `._unsafe_rec`). -/
@[expose] noncomputable def lsdaTableSortedAux (prevEnd : Nat)
    (sites : List LsdaCallSite) : Bool :=
  List.foldr
    (fun cs ih curEnd =>
      Nat.ble curEnd cs.csStart &&
      Nat.blt 0 cs.csLen &&
      ih (cs.csStart + cs.csLen))
    (fun _ => true)
    sites prevEnd

@[expose] noncomputable def lsdaTableSorted (sites : List LsdaCallSite) : Bool :=
  lsdaTableSortedAux 0 sites

/-- Looks up the first matching call-site entry covering `relPc` (`0`
`._unsafe_rec`). -/
@[expose] noncomputable def lookupLsdaCallSite (sites : List LsdaCallSite) (relPc : Nat) :
    Option LsdaCallSite :=
  List.foldr
    (fun cs ih =>
      match Nat.ble cs.csStart relPc && Nat.blt relPc (cs.csStart + cs.csLen) with
      | true => some cs
      | false => ih)
    none sites

private theorem lookupLsdaCallSite_none_of_lt_prevEnd (relPc : Nat) :
    ∀ (sites : List LsdaCallSite) (prevEnd : Nat),
      lsdaTableSortedAux prevEnd sites = true →
      relPc < prevEnd →
      lookupLsdaCallSite sites relPc = none
  | [], _, _, _ => rfl
  | cs :: rest, prevEnd, hSort, hLt => by
    have hTail := bool_and_right hSort
    have hHead := bool_and_left hSort
    have hLeStart : prevEnd ≤ cs.csStart :=
      (nat_ble_iff prevEnd cs.csStart).1 (bool_and_left hHead)
    have hLenPos : 0 < cs.csLen :=
      (nat_blt_iff 0 cs.csLen).1 (bool_and_right hHead)
    have hPcLtStart : relPc < cs.csStart := Nat.lt_of_lt_of_le hLt hLeStart
    have hBleFalse : Nat.ble cs.csStart relPc = false :=
      (nat_ble_false_iff cs.csStart relPc).2 hPcLtStart
    have hStartLtEnd : cs.csStart < cs.csStart + cs.csLen := by
      have hAdd := Nat.add_lt_add_left hLenPos cs.csStart
      rw [Nat.add_zero] at hAdd
      exact hAdd
    have hPcLtEnd : relPc < cs.csStart + cs.csLen := Nat.lt_trans hPcLtStart hStartLtEnd
    dsimp only [lookupLsdaCallSite, List.foldr]
    rw [hBleFalse]
    exact lookupLsdaCallSite_none_of_lt_prevEnd relPc rest (cs.csStart + cs.csLen) hTail hPcLtEnd

/-- Uniqueness of sorted LSDA lookup: in any sorted call-site table, no earlier
entry can shadow a later `.terminate`/`.unreachable`/`.cleanup` entry. -/
theorem lookupLsdaCallSite_unique_of_sorted (relPc : Nat) :
    ∀ (sites : List LsdaCallSite) (prevEnd : Nat) (cs : LsdaCallSite),
      lsdaTableSortedAux prevEnd sites = true →
      cs ∈ sites →
      cs.csStart ≤ relPc →
      relPc < cs.csStart + cs.csLen →
      lookupLsdaCallSite sites relPc = some cs
  | [], _, _, _, hMem, _, _ => nomatch hMem
  | cs0 :: rest, prevEnd, cs, hSort, hMem, hGe, hLt => by
    have hTail := bool_and_right hSort
    cases hMem with
    | head =>
      dsimp only [lookupLsdaCallSite, List.foldr]
      rw [(nat_ble_iff cs0.csStart relPc).2 hGe,
          (nat_blt_iff relPc (cs0.csStart + cs0.csLen)).2 hLt]
      rfl
    | tail _ hInRest =>
      have hPcGeEnd : cs0.csStart + cs0.csLen ≤ relPc := by
        cases Nat.lt_or_ge relPc (cs0.csStart + cs0.csLen) with
        | inr hGe' => exact hGe'
        | inl hLt' =>
          have hNone := lookupLsdaCallSite_none_of_lt_prevEnd relPc rest
            (cs0.csStart + cs0.csLen) hTail hLt'
          have hSome := lookupLsdaCallSite_unique_of_sorted relPc rest
            (cs0.csStart + cs0.csLen) cs hTail hInRest hGe hLt
          rw [hNone] at hSome
          nomatch hSome
      have hBltFalse : Nat.blt relPc (cs0.csStart + cs0.csLen) = false :=
        (nat_blt_false_iff relPc (cs0.csStart + cs0.csLen)).2 hPcGeEnd
      dsimp only [lookupLsdaCallSite, List.foldr]
      rw [hBltFalse]
      have hAndF : (Nat.ble cs0.csStart relPc && false) = false := by
        cases Nat.ble cs0.csStart relPc <;> rfl
      rw [hAndF]
      exact lookupLsdaCallSite_unique_of_sorted relPc rest
        (cs0.csStart + cs0.csLen) cs hTail hInRest hGe hLt

/-- Resolves a pre-adjusted unwinding call-site instruction offset `relPc`
(already inside `[csStart, csStart + csLen)`, e.g. `relReturnPc - 1` for a
non-signal return address; callers starting from a raw return address should use
`resolveLsdaOutcomeReturnAddr`) against sorted LSDA `sites` and landing-pad
validity oracle `isValidCleanupBb`. Fails closed (`failClosed`) on unsorted
tables, missing entries, `.unreachable`, or invalid landing-pad targets. -/
@[expose] noncomputable def resolveLsdaOutcome (sites : List LsdaCallSite)
    (isValidCleanupBb : Nat → Bool) (relPc : Nat) : LsdaDispatch :=
  match lsdaTableSorted sites with
  | false => .failClosed
  | true =>
    match lookupLsdaCallSite sites relPc with
    | none => .failClosed
    | some cs =>
      match cs.action with
      | .cleanup bb =>
        match isValidCleanupBb bb with
        | true => .jumpLandingPad bb
        | false => .failClosed
      | .continue_ => .propagateUnwind
      | .terminate => .abortTerminate
      | .unreachable => .failClosed

/-- Resolves a non-signal caller return-address offset (`ip_before_insn == 0`,
matching Rust's `find_eh_action` `ip - 1` contract) against sorted LSDA `sites`:
fails closed (`failClosed`) when `relReturnPc = 0`, and otherwise queries
`resolveLsdaOutcome sites isValidCleanupBb (relReturnPc - 1)` so a call
instruction ending at an abutting call-site boundary `csStart + csLen` matches
the call site's own `[csStart, csStart + csLen)` entry rather than the next
entry. -/
@[expose] noncomputable def resolveLsdaOutcomeReturnAddr (sites : List LsdaCallSite)
    (isValidCleanupBb : Nat → Bool) (relReturnPc : Nat) : LsdaDispatch :=
  match Nat.beq relReturnPc 0 with
  | true => .failClosed
  | false => resolveLsdaOutcome sites isValidCleanupBb (relReturnPc - 1)

/-- Any `.cleanup bb` LSDA entry in a sorted table whose target fails
`isValidCleanupBb` fails closed to `.failClosed`. -/
theorem resolveLsdaOutcome_rejects_invalid_landingPad
    (sites : List LsdaCallSite) (isValidCleanupBb : Nat → Bool)
    (relPc bb : Nat) (cs : LsdaCallSite)
    (hSort : lsdaTableSorted sites = true)
    (hFind : lookupLsdaCallSite sites relPc = some cs)
    (hAct : cs.action = .cleanup bb)
    (hBad : isValidCleanupBb bb = false) :
    resolveLsdaOutcome sites isValidCleanupBb relPc = .failClosed := by
  dsimp only [resolveLsdaOutcome]
  rw [hSort]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hAct]
  dsimp only
  rw [hBad]

/-! ## 4. Cross-Boundary `FnAbi` `PassMode` Verifier -/

/-- Calling convention selector (`5` constructors, `0` `_sparseCasesOn`). -/
inductive CallingConv where
  | rust
  | c
  | sysv64
  | win64
  | aapcs

@[expose] def CallingConv.toTag : CallingConv → Nat
  | .rust => 0
  | .c => 1
  | .sysv64 => 2
  | .win64 => 3
  | .aapcs => 4

@[expose] def CallingConv.beq (a b : CallingConv) : Bool :=
  Nat.beq a.toTag b.toTag

theorem callingConv_eq_of_beq {a b : CallingConv}
    (h : CallingConv.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | nomatch h

/-- Sub-word integer sign/zero extension attribute (`3` constructors). -/
inductive IntExt where
  | none_
  | zeroExt
  | signExt

@[expose] def IntExt.toTag : IntExt → Nat
  | .none_ => 0
  | .zeroExt => 1
  | .signExt => 2

@[expose] def IntExt.beq (a b : IntExt) : Bool :=
  Nat.beq a.toTag b.toTag

theorem intExt_eq_of_beq {a b : IntExt} (h : IntExt.beq a b = true) :
    a = b := by
  cases a <;> cases b <;> first | rfl | nomatch h

/-- Calling-convention value passing mode (`FnAbi::PassMode` model carrying
extension attributes on `direct`/`pair` and register-unit classes on `cast`).
 -/
inductive PassMode where
  | ignore
  | direct (regClass : Nat) (ext : IntExt)
  | pair (regClassLo regClassHi : Nat) (extLo extHi : IntExt)
  | cast (castSizeBytes : Nat) (regUnits : List Nat)
  | indirect (alignBytes : Nat) (onStack : Bool)

@[expose] noncomputable def PassMode.beq : PassMode → PassMode → Bool
  | .ignore, .ignore => true
  | .ignore, .direct _ _ => false
  | .ignore, .pair _ _ _ _ => false
  | .ignore, .cast _ _ => false
  | .ignore, .indirect _ _ => false
  | .direct _ _, .ignore => false
  | .direct c1 e1, .direct c2 e2 => Nat.beq c1 c2 && IntExt.beq e1 e2
  | .direct _ _, .pair _ _ _ _ => false
  | .direct _ _, .cast _ _ => false
  | .direct _ _, .indirect _ _ => false
  | .pair _ _ _ _, .ignore => false
  | .pair _ _ _ _, .direct _ _ => false
  | .pair a1 b1 ea1 eb1, .pair a2 b2 ea2 eb2 =>
    Nat.beq a1 a2 && Nat.beq b1 b2 && IntExt.beq ea1 ea2 && IntExt.beq eb1 eb2
  | .pair _ _ _ _, .cast _ _ => false
  | .pair _ _ _ _, .indirect _ _ => false
  | .cast _ _, .ignore => false
  | .cast _ _, .direct _ _ => false
  | .cast _ _, .pair _ _ _ _ => false
  | .cast s1 u1, .cast s2 u2 => Nat.beq s1 s2 && natListBeq u1 u2
  | .cast _ _, .indirect _ _ => false
  | .indirect _ _, .ignore => false
  | .indirect _ _, .direct _ _ => false
  | .indirect _ _, .pair _ _ _ _ => false
  | .indirect _ _, .cast _ _ => false
  | .indirect al1 os1, .indirect al2 os2 => Nat.beq al1 al2 && Bool.beq os1 os2

private theorem bool_eq_of_beq {a b : Bool} (h : Bool.beq a b = true) : a = b := by
  cases a with
  | false =>
    cases b with
    | false => rfl
    | true => nomatch h
  | true =>
    cases b with
    | false => nomatch h
    | true => rfl

theorem passMode_eq_of_beq : ∀ {a b : PassMode}, PassMode.beq a b = true → a = b
  | .ignore, .ignore, _ => rfl
  | .ignore, .direct _ _, h => nomatch h
  | .ignore, .pair _ _ _ _, h => nomatch h
  | .ignore, .cast _ _, h => nomatch h
  | .ignore, .indirect _ _, h => nomatch h
  | .direct _ _, .ignore, h => nomatch h
  | .direct c1 e1, .direct c2 e2, h => by
    rw [nat_eq_of_beq (bool_and_left h), intExt_eq_of_beq (bool_and_right h)]
  | .direct _ _, .pair _ _ _ _, h => nomatch h
  | .direct _ _, .cast _ _, h => nomatch h
  | .direct _ _, .indirect _ _, h => nomatch h
  | .pair _ _ _ _, .ignore, h => nomatch h
  | .pair _ _ _ _, .direct _ _, h => nomatch h
  | .pair a1 b1 ea1 eb1, .pair a2 b2 ea2 eb2, h => by
    have hEb := intExt_eq_of_beq (bool_and_right h)
    have hP2 := bool_and_left h
    have hEa := intExt_eq_of_beq (bool_and_right hP2)
    have hP1 := bool_and_left hP2
    rw [nat_eq_of_beq (bool_and_left hP1), nat_eq_of_beq (bool_and_right hP1),
        hEa, hEb]
  | .pair _ _ _ _, .cast _ _, h => nomatch h
  | .pair _ _ _ _, .indirect _ _, h => nomatch h
  | .cast _ _, .ignore, h => nomatch h
  | .cast _ _, .direct _ _, h => nomatch h
  | .cast _ _, .pair _ _ _ _, h => nomatch h
  | .cast s1 u1, .cast s2 u2, h => by
    rw [nat_eq_of_beq (bool_and_left h), eq_of_natListBeq (bool_and_right h)]
  | .cast _ _, .indirect _ _, h => nomatch h
  | .indirect _ _, .ignore, h => nomatch h
  | .indirect _ _, .direct _ _, h => nomatch h
  | .indirect _ _, .pair _ _ _ _, h => nomatch h
  | .indirect _ _, .cast _ _, h => nomatch h
  | .indirect al1 os1, .indirect al2 os2, h => by
    rw [nat_eq_of_beq (bool_and_left h), bool_eq_of_beq (bool_and_right h)]

/-- ABI parameter or return slot descriptor. -/
structure AbiParamSpec where
  sizeBytes : Nat
  alignBytes : Nat
  mode : PassMode

@[expose] noncomputable def AbiParamSpec.beq (a b : AbiParamSpec) : Bool :=
  Nat.beq a.sizeBytes b.sizeBytes &&
  Nat.beq a.alignBytes b.alignBytes &&
  PassMode.beq a.mode b.mode

theorem abiParamSpec_eq_of_beq {a b : AbiParamSpec}
    (h : AbiParamSpec.beq a b = true) : a = b := by
  cases a with
  | mk s1 al1 m1 =>
    cases b with
    | mk s2 al2 m2 =>
      dsimp only [AbiParamSpec.beq] at h
      have hM := passMode_eq_of_beq (bool_and_right h)
      have hP := bool_and_left h
      have hS := nat_eq_of_beq (bool_and_left hP)
      have hAl := nat_eq_of_beq (bool_and_right hP)
      rw [hS, hAl, hM]

/-- Complete function ABI signature (`conv`, `cVariadic`, `args`, `ret`,
`canUnwind`). -/
structure FnAbiSpec where
  conv : CallingConv
  cVariadic : Bool
  args : List AbiParamSpec
  ret : AbiParamSpec
  canUnwind : Bool

@[expose] noncomputable def checkParamListCompat (xs ys : List AbiParamSpec) : Bool :=
  List.foldr
    (fun a ih ys' =>
      match ys' with
      | [] => false
      | b :: bs => AbiParamSpec.beq a b && ih bs)
    (fun ys' =>
      match ys' with
      | [] => true
      | _ :: _ => false)
    xs ys

theorem checkParamListCompat_eq :
    ∀ {xs ys : List AbiParamSpec},
      checkParamListCompat xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: as_, b :: bs, h => by
    dsimp only [checkParamListCompat, List.foldr] at h
    have hTail : checkParamListCompat as_ bs = true := bool_and_right h
    rw [abiParamSpec_eq_of_beq (bool_and_left h),
        checkParamListCompat_eq hTail]

/-- Verifies exact caller/callee `FnAbiSpec` agreement (calling convention,
variadic flag, parameter count/modes/extensions/register units, sizes,
alignments, return mode, and unwind contract) across mixed-backend calls. -/
@[expose] noncomputable def checkFnAbiCompat (caller callee : FnAbiSpec) : Bool :=
  CallingConv.beq caller.conv callee.conv &&
  Bool.beq caller.cVariadic callee.cVariadic &&
  checkParamListCompat caller.args callee.args &&
  AbiParamSpec.beq caller.ret callee.ret &&
  Bool.beq caller.canUnwind callee.canUnwind

theorem checkFnAbiCompat_sound {caller callee : FnAbiSpec}
    (h : checkFnAbiCompat caller callee = true) :
    caller = callee := by
  cases caller with
  | mk cv1 v1 a1 r1 u1 =>
    cases callee with
    | mk cv2 v2 a2 r2 u2 =>
      dsimp only [checkFnAbiCompat] at h
      have hU := bool_eq_of_beq (bool_and_right h)
      have hP3 := bool_and_left h
      have hR := abiParamSpec_eq_of_beq (bool_and_right hP3)
      have hP2 := bool_and_left hP3
      have hA := checkParamListCompat_eq (bool_and_right hP2)
      have hP1 := bool_and_left hP2
      have hV := bool_eq_of_beq (bool_and_right hP1)
      have hCv := callingConv_eq_of_beq (bool_and_left hP1)
      rw [hCv, hV, hA, hR, hU]

private theorem callingConv_beq_refl (cv : CallingConv) :
    CallingConv.beq cv cv = true := by
  cases cv <;> rfl

private theorem bool_beq_refl (b : Bool) : Bool.beq b b = true := by
  cases b <;> rfl

private theorem intExt_beq_refl (e : IntExt) : IntExt.beq e e = true := by
  cases e <;> rfl

private theorem passMode_beq_refl (m : PassMode) : PassMode.beq m m = true := by
  cases m with
  | ignore => rfl
  | direct cl e =>
    dsimp only [PassMode.beq]
    rw [nat_beq_refl cl, intExt_beq_refl e]
    rfl
  | pair a b ea eb =>
    dsimp only [PassMode.beq]
    rw [nat_beq_refl a, nat_beq_refl b, intExt_beq_refl ea, intExt_beq_refl eb]
    rfl
  | cast s u =>
    dsimp only [PassMode.beq]
    rw [nat_beq_refl s, natListBeq_refl u]
    rfl
  | indirect al os =>
    dsimp only [PassMode.beq]
    rw [nat_beq_refl al, bool_beq_refl os]
    rfl

private theorem abiParamSpec_beq_refl (p : AbiParamSpec) :
    AbiParamSpec.beq p p = true := by
  cases p with
  | mk s al m =>
    dsimp only [AbiParamSpec.beq]
    rw [nat_beq_refl s, nat_beq_refl al, passMode_beq_refl m]
    rfl

private theorem checkParamListCompat_refl :
    ∀ (xs : List AbiParamSpec), checkParamListCompat xs xs = true
  | [] => rfl
  | x :: xs => by
    have hIh : checkParamListCompat xs xs = true := checkParamListCompat_refl xs
    dsimp only [checkParamListCompat, List.foldr]
    dsimp only [checkParamListCompat] at hIh
    rw [abiParamSpec_beq_refl x, hIh]
    rfl

theorem checkFnAbiCompat_refl (abi : FnAbiSpec) :
    checkFnAbiCompat abi abi = true := by
  cases abi with
  | mk cv v a r u =>
    dsimp only [checkFnAbiCompat]
    rw [callingConv_beq_refl cv, bool_beq_refl v,
        checkParamListCompat_refl a, abiParamSpec_beq_refl r,
        bool_beq_refl u]
    rfl

theorem checkFnAbiCompat_true_iff (caller callee : FnAbiSpec) :
    checkFnAbiCompat caller callee = true ↔ caller = callee := by
  constructor
  · exact checkFnAbiCompat_sound
  · intro hEq
    rw [hEq]
    exact checkFnAbiCompat_refl callee

end Anneal.CallStackUnwind.EhFrameLsda

end
