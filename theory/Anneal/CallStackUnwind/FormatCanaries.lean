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
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.RefFrame.Frame
public import Anneal.CallStackUnwind.SpecCut
public import Anneal.CallStackUnwind.EhFrameLsda
public import Anneal.CallStackUnwind.ArmExidx
public import Anneal.CallStackUnwind.CompactUnwind
public import Anneal.CallStackUnwind.WinSeh

public section

/-!
# Multi-Format Unwind & `SpecCut` Bridge Canaries
# (`Anneal.CallStackUnwind.FormatCanaries`)

Pass-1-pure (`prelude`, zero `sorryAx`, zero `._unsafe_rec`, zero
`_sparseCasesOn`, axioms `⊆ {propext}`) positive/negative controls and
`SpecCut` semantic bridge covering all four unwind table formats plus `FnAbi`
`PassMode`:

1. **`SpecCut.evalCallExitStep` ↔ LSDA Soundness Projection Bridge
   (`lsda_dispatch_matches_specCut_evalCallExitStep`):** Proves that for any
   MIR `Body`, `CallCont4`, `MemoryState`, and sorted LSDA table mapping call
   PC `relPc` to `lsdaActionOfUnwindAction cont.onUnwind`, `resolveLsdaOutcome`
   matches the `dispatchOfCallContStep` projection of
   `Anneal.CallStackUnwind.evalCallExitStep body cont (.unwind mem')` across
   all four `UnwindAction` regimes (`.cleanup`, `.continue_`, `.terminate`,
   `.unreachable`).
2. **DWARF `.eh_frame` + `probestack` CFA + 2-Step Outlined `spShift = 16` +
   LSDA + `PassMode` Controls:** Positive controls for multi-step `probestack`
   CFA invariance, 2-step `cold_thunk -> hot -> outer` unwind restoring `spReg`,
   `ra`, and saved `rbx`, all LSDA actions (`.cleanup`, `.continue_`,
   `.terminate`), and compatible `FnAbiSpec`; negative controls rejecting
   unsorted tables, out-of-range PCs, invalid cleanup landing pads, missing
   LSDA entries, and mismatched `conv`/`cVariadic`/`IntExt`/`cast` ABIs.
3. **ARM `.ARM.exidx` Controls:** Positive controls for inline prologue unwind,
   valid `extabRef`, `vspSub`, and valid `setVspFromReg`; negative controls
   rejecting `EXIDX_CANTUNWIND`, missing extab indices, `.refuse`, reserved
   `setVspFromReg` (`13`, `15`, `16`), and `popRegs [13]`.
4. **Darwin Mach-O Compact Unwind Controls:** Exact 32-bit word encode/decode
   round-trip with `UNWIND_IS_NOT_FUNCTION_START` polarity, `rbpFrame`,
   `framelessImmed`, `framelessIndirect`, and `dwarfFallback`; negative
   controls rejecting `w ≥ 2^32`, unknown mode codes (`≥ 5`), `none_`,
   `framelessImmed` with `words = 0`, and `framelessIndirect` with
   `totalBytes < 8`.
5. **Win64 SEH (`.pdata`/`.xdata`) & Win32 SafeSEH Controls:** Positive
   post-prologue unwind (with `hasHandler = true`), partial-prologue unwind at
   `relPc = 2` (suppressing `handlerRva` to `none`), `setFpreg` + `saveNonvol`
   frame-base recovery, and registered SafeSEH handler acceptance; negative
   controls rejecting missing `.pdata`, unsorted `.xdata` codes, `.invalid`
   `.xdata` ops past `relPc`, and unregistered SafeSEH handlers.
-/

namespace Anneal.CallStackUnwind.FormatCanaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.RefFrame
open Anneal.CallStackUnwind
open Anneal.CallStackUnwind.EhFrameLsda
open Anneal.CallStackUnwind.ArmExidx
open Anneal.CallStackUnwind.CompactUnwind
open Anneal.CallStackUnwind.WinSeh

/-! ## 1. Soundness Projection Bridge to `Anneal.CallStackUnwind.SpecCut` -/

/-- Translates a MIR `UnwindAction` (`CallCont4.onUnwind`) directly into its
`.gcc_except_table` `LsdaAction`. -/
@[expose] def lsdaActionOfUnwindAction : UnwindAction → LsdaAction
  | .continue_ => .continue_
  | .unreachable => .unreachable
  | .terminate => .terminate
  | .cleanup bb => .cleanup bb

/-- Projects a `CallContStep` (from `SpecCut.evalCallExitStep` on `.unwind`)
into its `LsdaDispatch` classification. -/
@[expose] def dispatchOfCallContStep : CallContStep → LsdaDispatch
  | .stepCleanup bb _ => .jumpLandingPad bb
  | .exitUnwind _ => .propagateUnwind
  | .exitTerminate _ => .abortTerminate
  | .fault _ => .failClosed
  | .stepNormal _ _ _ => .failClosed

/-- **End-to-End `SpecCut` ↔ LSDA Soundness Projection Bridge:** Whenever a
sorted LSDA call-site table maps a pre-adjusted call-site instruction offset
`relPc` (e.g. `relReturnPc - 1` via `resolveLsdaOutcomeReturnAddr`) to
`lsdaActionOfUnwindAction` of `cont.onUnwind`, binary LSDA resolution
`resolveLsdaOutcome sites (checkCleanupBlock body) relPc` equals
`dispatchOfCallContStep (evalCallExitStep body cont (.unwind mem'))` across all
four `UnwindAction` regimes. -/
theorem lsda_dispatch_matches_specCut_evalCallExitStep
    (body : Body) (cont : CallCont4) (mem' : MemoryState)
    (sites : List LsdaCallSite) (relPc : Nat) (cs : LsdaCallSite)
    (hSort : lsdaTableSorted sites = true)
    (hMem : cs ∈ sites)
    (hGe : cs.csStart ≤ relPc) (hLt : relPc < cs.csStart + cs.csLen)
    (hAct : cs.action = lsdaActionOfUnwindAction cont.onUnwind) :
    resolveLsdaOutcome sites (checkCleanupBlock body) relPc =
      dispatchOfCallContStep (evalCallExitStep body cont (.unwind mem')) := by
  have hFind := lookupLsdaCallSite_unique_of_sorted relPc sites 0 cs hSort hMem hGe hLt
  dsimp only [resolveLsdaOutcome, evalCallExitStep]
  rw [hSort]
  dsimp only
  rw [hFind]
  dsimp only
  rw [hAct]
  cases hU : cont.onUnwind with
  | continue_ => rfl
  | unreachable => rfl
  | terminate => rfl
  | cleanup bb =>
    dsimp only [lsdaActionOfUnwindAction]
    cases hChk : checkCleanupBlock body bb with
    | true => rfl
    | false => rfl

/-! ## 2. DWARF `.eh_frame`, `probestack` CFA, 2-Step Thunk, LSDA, & `FnAbi` -/

@[expose] def sampleCallerAbi : FnAbiSpec where
  conv := .sysv64
  cVariadic := false
  args :=
    [ { sizeBytes := 1, alignBytes := 1, mode := .direct 0 .zeroExt }
    , { sizeBytes := 16, alignBytes := 8, mode := .pair 0 0 .none_ .none_ }
    , { sizeBytes := 8, alignBytes := 4, mode := .cast 8 [1, 1] }
    , { sizeBytes := 32, alignBytes := 16, mode := .indirect 16 true } ]
  ret := { sizeBytes := 8, alignBytes := 8, mode := .direct 0 .none_ }
  canUnwind := true

@[expose] def sampleWin64ConvAbi : FnAbiSpec :=
  { sampleCallerAbi with conv := .win64 }

@[expose] def sampleVariadicAbi : FnAbiSpec :=
  { sampleCallerAbi with cVariadic := true }

@[expose] def sampleSignExtAbi : FnAbiSpec where
  conv := .sysv64
  cVariadic := false
  args :=
    [ { sizeBytes := 1, alignBytes := 1, mode := .direct 0 .signExt }
    , { sizeBytes := 16, alignBytes := 8, mode := .pair 0 0 .none_ .none_ }
    , { sizeBytes := 8, alignBytes := 4, mode := .cast 8 [1, 1] }
    , { sizeBytes := 32, alignBytes := 16, mode := .indirect 16 true } ]
  ret := { sizeBytes := 8, alignBytes := 8, mode := .direct 0 .none_ }
  canUnwind := true

@[expose] def sampleCastRegUnitAbi : FnAbiSpec where
  conv := .sysv64
  cVariadic := false
  args :=
    [ { sizeBytes := 1, alignBytes := 1, mode := .direct 0 .zeroExt }
    , { sizeBytes := 16, alignBytes := 8, mode := .pair 0 0 .none_ .none_ }
    , { sizeBytes := 8, alignBytes := 4, mode := .cast 8 [0, 0] }
    , { sizeBytes := 32, alignBytes := 16, mode := .indirect 16 true } ]
  ret := { sizeBytes := 8, alignBytes := 8, mode := .direct 0 .none_ }
  canUnwind := true

@[expose] def sampleNoUnwindAbi : FnAbiSpec :=
  { sampleCallerAbi with canUnwind := false }

@[expose] def sampleLsdaSites : List LsdaCallSite :=
  [ { csStart := 0x100, csLen := 0x10, action := .cleanup 3 }
  , { csStart := 0x110, csLen := 0x10, action := .continue_ }
  , { csStart := 0x120, csLen := 0x10, action := .terminate }
  , { csStart := 0x130, csLen := 0x10, action := .unreachable } ]

@[expose] def sampleUnsortedLsda : List LsdaCallSite :=
  [ { csStart := 0x100, csLen := 0x20, action := .continue_ }
  , { csStart := 0x110, csLen := 0x10, action := .terminate } ]

@[expose] def sampleTwoStepCfi : List CfiRow :=
  [ { pcLo := 0x2000, pcHi := 0x2080
    , cfa := .regOffset 7 48
    , raRule := .cfaMinusOffset 8
    , savedRegs := [{ reg := 3, rule := .cfaMinusOffset 16 }] }
  , { pcLo := 0x2080, pcHi := 0x2100
    , cfa := .regOffset 7 96
    , raRule := .cfaMinusOffset 8
    , savedRegs := [] }
  , { pcLo := 0x4000, pcHi := 0x4020
    , cfa := .regOffset 7 outlinedThunkSpShift
    , raRule := .cfaMinusOffset 8
    , savedRegs := [] } ]

/-- Positive & negative controls for DWARF `.eh_frame` 2-step unwinding (with
return-address `pc - 1` adjustment across an abutting CFI row boundary at
`0x2080`), `probestack` CFA invariance, LSDA call-site dispatch & sortedness,
and `FnAbi` `PassMode` verification (covering `conv`, `cVariadic`, `IntExt`,
`cast` register units, and `canUnwind`). -/
theorem canary_ehFrame_probestack_thunk_lsda_passMode :
    let probe0 : ProbeCfaState := { sp := 32768, cfaOff := 16 }
    let probe3 := runProbeCfaSteps probe0 4096 3
    let regs : Nat → Nat := fun r => if Nat.beq r 7 then 4096 - 16 else 0
    let mem : Nat → Nat := fun a =>
      if Nat.beq a (4096 - 8) then 0x2080
      else if Nat.beq a (4096 + 48 - 8) then 0xCAFE
      else if Nat.beq a (4096 + 48 - 16) then 0xBEEF
      else 0
    probe3.sp + probe3.cfaOff = 32784 ∧
    cfiTableSorted sampleTwoStepCfi = true ∧
    (∃ fHot fOuter,
      unwindEhFrame sampleTwoStepCfi 0x4004 { regs := regs, mem := mem } 7 16 =
        some fHot ∧
      fHot.callerCfa = 4096 ∧
      fHot.callerRa = 0x2080 ∧
      fHot.callerRegs 7 = 4096 ∧
      unwindEhFrameReturnAddr sampleTwoStepCfi fHot.callerRa
        { regs := fHot.callerRegs, mem := mem } 7 16 = some fOuter ∧
      fOuter.callerCfa = 4144 ∧
      fOuter.callerRa = 0xCAFE ∧
      fOuter.callerRegs 7 = 4144 ∧
      fOuter.callerRegs 3 = 0xBEEF) ∧
    unwindEhFrameReturnAddr sampleTwoStepCfi 0 { regs := regs, mem := mem } 7 16 =
      none ∧
    unwindEhFrame sampleTwoStepCfi 0x5000 { regs := regs, mem := mem } 7 16 = none ∧
    lsdaTableSorted sampleLsdaSites = true ∧
    resolveLsdaOutcome sampleLsdaSites (fun bb => Nat.beq bb 3) 0x104 =
      .jumpLandingPad 3 ∧
    resolveLsdaOutcome sampleLsdaSites (fun _ => true) 0x114 = .propagateUnwind ∧
    resolveLsdaOutcome sampleLsdaSites (fun _ => true) 0x124 = .abortTerminate ∧
    resolveLsdaOutcome sampleLsdaSites (fun _ => false) 0x104 = .failClosed ∧
    resolveLsdaOutcome sampleLsdaSites (fun _ => true) 0x134 = .failClosed ∧
    resolveLsdaOutcome sampleLsdaSites (fun _ => true) 0x900 = .failClosed ∧
    resolveLsdaOutcome sampleUnsortedLsda (fun _ => true) 0x114 = .failClosed ∧
    resolveLsdaOutcomeReturnAddr sampleLsdaSites (fun bb => Nat.beq bb 3) 0x110 =
      .jumpLandingPad 3 ∧
    resolveLsdaOutcomeReturnAddr sampleLsdaSites (fun _ => true) 0 =
      .failClosed ∧
    checkFnAbiCompat sampleCallerAbi sampleCallerAbi = true ∧
    checkFnAbiCompat sampleCallerAbi sampleWin64ConvAbi = false ∧
    checkFnAbiCompat sampleCallerAbi sampleVariadicAbi = false ∧
    checkFnAbiCompat sampleCallerAbi sampleSignExtAbi = false ∧
    checkFnAbiCompat sampleCallerAbi sampleCastRegUnitAbi = false ∧
    checkFnAbiCompat sampleCallerAbi sampleNoUnwindAbi = false := by
  have hProbe := probestack_cfa_invariant { sp := 32768, cfaOff := 16 } 4096 3
    ((nat_ble_iff (3 * 4096) 32768).1 rfl)
  have hTwoStep := outlined_thunk_two_step_unwind_sound
    sampleTwoStepCfi 0x4000 0x4020 0x4004 0x2000 0x2080 0x2080
    7 16 3 4096 48 0xCAFE 0xBEEF
    (by decide) rfl
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    (List.Mem.head _)
    ((nat_ble_iff 0x4000 0x4004).1 rfl)
    ((nat_blt_iff 0x4004 0x4020).1 rfl)
    (by decide)
    ((nat_ble_iff 0x2000 (0x2080 - 1)).1 rfl)
    ((nat_blt_iff (0x2080 - 1) 0x2080).1 rfl)
    ((nat_ble_iff outlinedThunkSpShift 4096).1 rfl)
    ((nat_ble_iff 16 (4096 + 48)).1 rfl)
    (fun r => if Nat.beq r 7 then 4096 - 16 else 0)
    (fun a =>
      if Nat.beq a (4096 - 8) then 0x2080
      else if Nat.beq a (4096 + 48 - 8) then 0xCAFE
      else if Nat.beq a (4096 + 48 - 16) then 0xBEEF
      else 0)
    rfl rfl rfl rfl
  exact ⟨hProbe.2.2, rfl, hTwoStep, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. ARM `.ARM.exidx` Positive and Negative Controls -/

@[expose] def sampleExidxEntries : List ExidxEntry :=
  [ { fnStart := 0x2000, fnEnd := 0x2080
    , kind := .inlineCompact [.vspAdd 32, .popRegs [4, 14], .finish] }
  , { fnStart := 0x2080, fnEnd := 0x2100
    , kind := .cantUnwind }
  , { fnStart := 0x2100, fnEnd := 0x2140
    , kind := .extabRef 0 }
  , { fnStart := 0x2140, fnEnd := 0x2180
    , kind := .extabRef 99 } ]

@[expose] def sampleExtab : List (List ArmUnwindOp) :=
  [ [.setVspFromReg 11, .vspSub 4, .popRegs [14], .finish] ]

theorem canary_armExidx_controls :
    let mem : Nat → Nat := fun a =>
      if Nat.beq a (1000 - 8) then 0x4444
      else if Nat.beq a (1000 - 4) then 0xEEEE
      else 0
    let regsFp : Nat → Nat := fun r => if Nat.beq r 11 then 1000 else 0
    let st0 : ArmState := { vsp := 1000 - 8 - 32, regs := fun _ => 0, mem := mem }
    let stFp : ArmState := { vsp := 500, regs := regsFp, mem := mem }
    let stPopPc : ArmState :=
      { vsp := 1000 - 8
      , regs := fun r => if Nat.beq r 14 then 0x1111 else 0
      , mem := mem }
    exidxTableSorted sampleExidxEntries = true ∧
    (∃ st',
      unwindArmExidx sampleExidxEntries sampleExtab 0x2010 st0 = .unwound st' ∧
      st'.vsp = 1000 ∧ st'.regs 4 = 0x4444 ∧ st'.regs 14 = 0xEEEE ∧
      st'.regs 15 = 0xEEEE) ∧
    (match unwindArmExidx sampleExidxEntries sampleExtab 0x2110 stFp with
      | .unwound st' =>
        Nat.beq st'.vsp 1000 && Nat.beq (st'.regs 14) 0xEEEE &&
        Nat.beq (st'.regs 15) 0xEEEE
      | .cantUnwind => false
      | .refused => false) = true ∧
    -- Direct r15 pop is preserved and not overwritten by r14
    (match execArmUnwindOps [.popRegs [4, 15], .finish] stPopPc with
      | .unwound st' =>
        Nat.beq st'.vsp 1000 && Nat.beq (st'.regs 4) 0x4444 &&
        Nat.beq (st'.regs 14) 0x1111 && Nat.beq (st'.regs 15) 0xEEEE
      | .cantUnwind => false
      | .refused => false) = true ∧
    unwindArmExidx sampleExidxEntries sampleExtab 0x2090 st0 = .cantUnwind ∧
    unwindArmExidx sampleExidxEntries sampleExtab 0x2150 st0 = .refused ∧
    execArmUnwindOps [.refuse] st0 = .refused ∧
    execArmUnwindOps [.setVspFromReg 13] st0 = .refused ∧
    execArmUnwindOps [.setVspFromReg 15] st0 = .refused ∧
    execArmUnwindOps [.setVspFromReg 16] st0 = .refused ∧
    execArmUnwindOps [.popRegs []] st0 = .refused ∧
    execArmUnwindOps [.popRegs [14, 4]] st0 = .refused ∧
    execArmUnwindOps [.popRegs [13]] st0 = .refused := by
  have hPos := armUnwind_vsp_pop_restores_caller 1000 32 4 0x4444 0xEEEE
    ((nat_blt_iff 4 13).1 rfl) ((nat_ble_iff (32 + 8) 1000).1 rfl)
    (fun _ => 0)
    (fun a => if Nat.beq a (1000 - 8) then 0x4444
      else if Nat.beq a (1000 - 4) then 0xEEEE else 0)
    rfl rfl
  exact ⟨rfl, hPos, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Darwin Mach-O Compact Unwind Positive and Negative Controls -/

@[expose] def sampleCompactRoundtrip : CompactEncoding where
  isNotFunctionStart := false
  hasLsda := true
  personalityIdx := 2
  mode := .rbpFrame
  payload := 0x012345

@[expose] def sampleCompactRbp : CompactEncoding where
  isNotFunctionStart := false
  hasLsda := true
  personalityIdx := 2
  mode := .rbpFrame
  payload := 0

@[expose] def sampleCompactImmed : CompactEncoding where
  isNotFunctionStart := false
  hasLsda := false
  personalityIdx := 0
  mode := .framelessImmed
  payload := 4 * 65536

@[expose] def sampleCompactImmedZero : CompactEncoding where
  isNotFunctionStart := false
  hasLsda := false
  personalityIdx := 0
  mode := .framelessImmed
  payload := 0

@[expose] def sampleCompactInd : CompactEncoding where
  isNotFunctionStart := false
  hasLsda := false
  personalityIdx := 0
  mode := .framelessIndirect
  -- subOffset = 4 (bits [23:16]), stackAdjust = 2 words = 16 B (bits [15:13])
  payload := 4 * 65536 + 2 * 8192

@[expose] def sampleCompactDwarf : CompactEncoding where
  isNotFunctionStart := false
  hasLsda := false
  personalityIdx := 0
  mode := .dwarfFallback
  payload := 0x004000

@[expose] def sampleCompactNone : CompactEncoding where
  isNotFunctionStart := true
  hasLsda := false
  personalityIdx := 0
  mode := .none_
  payload := 0

theorem canary_compactUnwind_controls :
    let mem : Nat → Nat := fun a =>
      if Nat.beq a (2000 - 16) then 0xBBBB
      else if Nat.beq a (2000 - 8) then 0xAAAA
      else 0
    let codeMem : Nat → Nat := fun a =>
      if Nat.beq a (0x3000 + 4) then 48 else 0
    let stRbp : CompactMachineState :=
      { rsp := 2000 - 48, rbp := 2000 - 16, funcStart := 0x3000
      , mem := mem, codeMem := codeMem }
    let stImm : CompactMachineState :=
      { rsp := 2000 - 32, rbp := 0x5555, funcStart := 0x3000
      , mem := mem, codeMem := codeMem }
    let stInd : CompactMachineState :=
      { rsp := 2000 - 64, rbp := 0x6666, funcStart := 0x3000
      , mem := mem, codeMem := codeMem }
    let stIndTooSmall : CompactMachineState :=
      { rsp := 2000 - 4, rbp := 0x6666, funcStart := 0x9000
      , mem := mem, codeMem := fun _ => 0 }
    decodeCompactWord (encodeCompactWord sampleCompactRoundtrip) =
      some sampleCompactRoundtrip ∧
    unwindCompactFrame sampleCompactRbp stRbp = .unwound 2000 0xBBBB 0xAAAA ∧
    unwindCompactFrame sampleCompactImmed stImm = .unwound 2000 0x5555 0xAAAA ∧
    unwindCompactFrame sampleCompactInd stInd = .unwound 2000 0x6666 0xAAAA ∧
    unwindCompactFrame sampleCompactDwarf stRbp = .delegateDwarf 0x004000 ∧
    -- Negative controls (saved-reg bits, reserved [15:13], payload >= 2^24)
    unwindCompactFrame sampleCompactNone stRbp = .cantUnwind ∧
    unwindCompactFrame sampleCompactImmedZero stImm = .cantUnwind ∧
    unwindCompactFrame { sampleCompactInd with payload := 4 * 65536 } stIndTooSmall =
      .cantUnwind ∧
    unwindCompactFrame { sampleCompactRbp with payload := 0x000006 } stRbp =
      .cantUnwind ∧
    unwindCompactFrame
        { sampleCompactImmed with payload := 4 * 65536 + 7 * 1024 } stImm =
      .cantUnwind ∧
    unwindCompactFrame
        { sampleCompactImmed with payload := 4 * 65536 + 2 * 8192 } stImm =
      .cantUnwind ∧
    unwindCompactFrame
        { sampleCompactImmed with payload := payloadMod + 4 * 65536 } stImm =
      .cantUnwind ∧
    unwindCompactFrame
        { sampleCompactInd with payload := 4 * 65536 + 2 * 8192 + 1024 } stInd =
      .cantUnwind ∧
    unwindCompactFrame
        { sampleCompactInd with payload := payloadMod + 4 * 65536 } stInd =
      .cantUnwind ∧
    unwindCompactFrame
        { sampleCompactDwarf with payload := payloadMod } stRbp =
      .cantUnwind ∧
    decodeCompactWord (7 * modeShift) = none ∧
    decodeCompactWord word32Mod = none := by
  have hRt := decode_encode_compactWord_roundtrip sampleCompactRoundtrip
    ((nat_blt_iff sampleCompactRoundtrip.payload payloadMod).1 rfl)
    ((nat_blt_iff sampleCompactRoundtrip.personalityIdx 4).1 rfl)
  have hRbp := compact_rbpFrame_restores_caller 2000 0xBBBB 0xAAAA
    ((nat_ble_iff 16 2000).1 rfl)
    { rsp := 2000 - 48, rbp := 2000 - 16, funcStart := 0x3000
    , mem := fun a =>
        if Nat.beq a (2000 - 16) then 0xBBBB
        else if Nat.beq a (2000 - 8) then 0xAAAA
        else 0
    , codeMem := fun a => if Nat.beq a (0x3000 + 4) then 48 else 0 }
    sampleCompactRbp rfl rfl rfl rfl rfl
  have hImm := compact_framelessImmed_restores_caller 2000 0xAAAA 4
    (by decide) ((nat_ble_iff (4 * 8) 2000).1 rfl)
    { rsp := 2000 - 32, rbp := 0x5555, funcStart := 0x3000
    , mem := fun a =>
        if Nat.beq a (2000 - 16) then 0xBBBB
        else if Nat.beq a (2000 - 8) then 0xAAAA
        else 0
    , codeMem := fun a => if Nat.beq a (0x3000 + 4) then 48 else 0 }
    sampleCompactImmed rfl rfl rfl rfl rfl rfl rfl
  have hInd := compact_framelessIndirect_restores_caller 2000 0xAAAA 64
    (by decide) ((nat_ble_iff 64 2000).1 rfl)
    { rsp := 2000 - 64, rbp := 0x6666, funcStart := 0x3000
    , mem := fun a =>
        if Nat.beq a (2000 - 16) then 0xBBBB
        else if Nat.beq a (2000 - 8) then 0xAAAA
        else 0
    , codeMem := fun a => if Nat.beq a (0x3000 + 4) then 48 else 0 }
    sampleCompactInd rfl rfl rfl rfl rfl rfl
  exact ⟨hRt, hRbp, hImm, hInd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-! ## 5. Win64 SEH & Win32 SafeSEH Positive and Negative Controls -/

@[expose] def sampleWinRf : RuntimeFunction where
  beginRva := 0x1000
  endRva := 0x1040
  unwindInfo :=
    { prologSize := 8
    , codes :=
        [ { codeOffset := 6, op := .allocSmall 32 }
        , { codeOffset := 2, op := .pushNonvol 3 } ]
    , hasHandler := true
    , handlerRva := 0x9999 }

/-- Canonical MSVC-style non-FP prologue that allocates the fixed stack frame
(`sub rsp, 32` at offset 2) and then spills a nonvolatile register relative to
the fixed establisher frame `st0.rsp` (`mov [rsp+8], rbx` at offset 6). -/
@[expose] def sampleWinHomeSaveRf : RuntimeFunction where
  beginRva := 0x1400
  endRva := 0x1440
  unwindInfo :=
    { prologSize := 8
    , codes :=
        [ { codeOffset := 6, op := .saveNonvol 3 8 }
        , { codeOffset := 2, op := .allocSmall 32 } ]
    , hasHandler := false
    , handlerRva := 0 }

@[expose] def sampleWinFpRf : RuntimeFunction where
  beginRva := 0x1800
  endRva := 0x1840
  unwindInfo :=
    { prologSize := 8
    , codes :=
        [ { codeOffset := 7, op := .saveNonvol 6 8 }
        , { codeOffset := 5, op := .setFpreg 5 16 }
        , { codeOffset := 2, op := .allocSmall 32 } ]
    , hasHandler := false
    , handlerRva := 0 }

@[expose] def sampleWinInvalidRf : RuntimeFunction where
  beginRva := 0x2000
  endRva := 0x2020
  unwindInfo :=
    { prologSize := 6
    , codes :=
        [ { codeOffset := 5, op := .invalid }
        , { codeOffset := 2, op := .allocSmall 16 } ]
    , hasHandler := false
    , handlerRva := 0 }

@[expose] def sampleWinUnsortedCodesRf : RuntimeFunction where
  beginRva := 0x2100
  endRva := 0x2120
  unwindInfo :=
    { prologSize := 8
    , codes :=
        [ { codeOffset := 2, op := .pushNonvol 3 }
        , { codeOffset := 6, op := .allocSmall 32 } ]
    , hasHandler := false
    , handlerRva := 0 }

@[expose] def sampleSafeSeh : SafeSehTable where
  handlerRvas := [0x10100, 0x10200, 0x10300]

theorem canary_winSeh_and_safeSeh_controls :
    let mem : Nat → Nat := fun a =>
      if Nat.beq a (4096 - 16) then 0x7777
      else if Nat.beq a (4096 - 8) then 0x8888
      else if Nat.beq a 4096 then 0x5555
      else if Nat.beq a (4096 - 40 + 8) then 0x6666
      else 0
    let stPost : Win64State := { rsp := 4096 - 16 - 32, regs := fun _ => 0, mem := mem }
    let stMid : Win64State := { rsp := 4096 - 16, regs := fun _ => 0, mem := mem }
    let stHomeMid : Win64State :=
      { rsp := 4096 - 8 - 32, regs := fun _ => 0, mem := mem }
    let stHomePost : Win64State :=
      { rsp := 4096 - 8 - 32, regs := fun _ => 0, mem := mem }
    let stFp : Win64State :=
      { rsp := 3000
      , regs := fun r => if Nat.beq r 5 then 4096 - 40 + 16 else 0
      , mem := mem }
    pdataTableSorted
      [sampleWinRf, sampleWinHomeSaveRf, sampleWinFpRf, sampleWinInvalidRf,
       sampleWinUnsortedCodesRf] = true ∧
    -- Post-prologue unwind recovers caller and exposes handlerRva = some 0x9999
    (∃ u,
      unwindWin64Seh [sampleWinRf, sampleWinFpRf] 0x1010 stPost = some u ∧
      u.callerRsp = 4096 ∧ u.callerRa = 0x8888 ∧ u.callerRegs 3 = 0x7777 ∧
      u.handlerRva = some 0x9999) ∧
    -- Mid-prologue unwind at relPc = 2 recovers caller and suppresses handler
    (∃ u,
      unwindWin64Seh [sampleWinRf, sampleWinFpRf] 0x1002 stMid = some u ∧
      u.callerRsp = 4096 ∧ u.callerRa = 0x8888 ∧ u.callerRegs 3 = 0x7777 ∧
      u.handlerRva = none) ∧
    -- Canonical non-FP frame saveNonvol resolves against fixed st0.rsp (0x6666)
    (match unwindWin64Seh [sampleWinHomeSaveRf] 0x1402 stHomeMid with
      | none => false
      | some uMid =>
        match unwindWin64Seh [sampleWinHomeSaveRf] 0x1410 stHomePost with
        | none => false
        | some uPost =>
          Nat.beq uMid.callerRsp 4096 && Nat.beq uMid.callerRa 0x8888 &&
          Nat.beq (uMid.callerRegs 3) 0 &&
          Nat.beq uPost.callerRsp 4096 && Nat.beq uPost.callerRa 0x8888 &&
          Nat.beq (uPost.callerRegs 3) 0x6666) = true ∧
    -- setFpreg establishes frameBase = 4096 - 40 so saveNonvol 6 8 reads 0x6666
    (match unwindWin64Seh [sampleWinRf, sampleWinFpRf] 0x1810 stFp with
      | none => false
      | some u =>
        Nat.beq u.callerRsp 4096 &&
        Nat.beq u.callerRa 0x8888 &&
        Nat.beq (u.callerRegs 6) 0x6666) = true ∧
    -- Negative controls: uncovered RVA, .invalid past relPc, unsorted codes,
    -- RSP aliasing (r = 4), frameReg = 0, r >= 16, and duplicate setFpreg
    unwindWin64Seh [sampleWinRf] 0x9000 stPost = none ∧
    unwindWin64Seh [sampleWinInvalidRf] 0x2003 stPost = none ∧
    unwindWin64Seh [sampleWinUnsortedCodesRf] 0x2110 stPost = none ∧
    winUnwindCodesValid 8 [{ codeOffset := 2, op := .pushNonvol 4 }] = false ∧
    winUnwindCodesValid 8 [{ codeOffset := 2, op := .saveNonvol 4 8 }] = false ∧
    winUnwindCodesValid 8 [{ codeOffset := 5, op := .setFpreg 4 16 }] = false ∧
    winUnwindCodesValid 8 [{ codeOffset := 5, op := .setFpreg 0 16 }] = false ∧
    winUnwindCodesValid 8 [{ codeOffset := 2, op := .pushNonvol 16 }] = false ∧
    winUnwindCodesValid 8
      [ { codeOffset := 6, op := .setFpreg 5 16 }
      , { codeOffset := 4, op := .setFpreg 5 16 } ] = false ∧
    winUnwindCodesValid 8
      [ { codeOffset := 7, op := .allocSmall 32 }
      , { codeOffset := 5, op := .setFpreg 5 16 } ] = false ∧
    winUnwindCodesValid 8
      [ { codeOffset := 7, op := .pushNonvol 3 }
      , { codeOffset := 5, op := .setFpreg 5 16 } ] = false ∧
    winUnwindCodesValid 8
      [ { codeOffset := 5, op := .setFpreg 5 16 }
      , { codeOffset := 2, op := .saveNonvol 3 8 } ] = false ∧
    winUnwindCodesValid 8
      [ { codeOffset := 6, op := .allocSmall 32 }
      , { codeOffset := 2, op := .saveNonvol 3 8 } ] = false ∧
    winUnwindCodesValid 8
      [ { codeOffset := 7, op := .saveNonvol 5 8 }
      , { codeOffset := 5, op := .setFpreg 5 16 } ] = false ∧
    checkSafeSehHandler sampleSafeSeh 0x10200 = true ∧
    checkSafeSehHandler sampleSafeSeh 0xDEAD = false := by
  have hPost := win64_prologue_unwind_restores_caller
    [sampleWinRf, sampleWinFpRf] 0x1000 0x1040 0x1010 4096 32 3 0x7777 0x8888
    true 0x9999 rfl rfl (List.Mem.head _)
    ((nat_ble_iff (0x1000 + 8) 0x1010).1 rfl)
    ((nat_blt_iff 0x1010 0x1040).1 rfl)
    ((nat_ble_iff (32 + 16) 4096).1 rfl)
    (fun _ => 0)
    (fun a =>
      if Nat.beq a (4096 - 16) then 0x7777
      else if Nat.beq a (4096 - 8) then 0x8888
      else if Nat.beq a 4096 then 0x5555
      else if Nat.beq a (4096 - 40 + 8) then 0x6666
      else 0)
    rfl rfl
  have hMid := win64_partial_prologue_unwind_restores_caller
    [sampleWinRf, sampleWinFpRf] 0x1000 0x1040 4096 32 3 0x7777 0x8888 0x9999
    rfl rfl (List.Mem.head _)
    ((nat_blt_iff (0x1000 + 2) 0x1040).1 rfl)
    ((nat_ble_iff 16 4096).1 rfl)
    (fun _ => 0)
    (fun a =>
      if Nat.beq a (4096 - 16) then 0x7777
      else if Nat.beq a (4096 - 8) then 0x8888
      else if Nat.beq a 4096 then 0x5555
      else if Nat.beq a (4096 - 40 + 8) then 0x6666
      else 0)
    rfl rfl
  exact ⟨rfl, hPost, hMid, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.CallStackUnwind.FormatCanaries

end
