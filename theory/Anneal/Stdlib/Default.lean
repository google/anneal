-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Stdlib.Common

public section

namespace Anneal.Stdlib.Default

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::default::Default` Contracts (`Anneal.Stdlib.Default`)

Pure value-level specifications and algebraic laws for standard-library
`core::default::Default` implementations (`tier1_candidate` `defaultVal`):
- `bool` (`specDefaultBool`), primitive signed/unsigned integers
  (`specDefaultInt`), `Option<T>` (`specDefaultOption`), and fixed-size arrays
  `[T; N]` (`specDefaultArray`)

Trusted `CoreContracts` characterizations connect `CoreCallOp.defaultVal` on
all 12 primitive integer types and `bool` directly to `specDefaultInt` and
`specDefaultBool`.

Zero-`CoreCallOp` Profile v2 MIR models (`stdlibProg` / `PureStdlibResultV2`):
- `defaultBoolBody`, `defaultIntBody w s` (all widths, signed and unsigned),
  `defaultOptionBody inner` (`Option<T>::default() == None`), and
  `defaultPairBoolU32Body` (`(bool, u32)`)

Gap: `specDefaultArray` is pure-spec-only with no Profile v2 MIR model, tuple
coverage is currently limited to `defaultPairBoolU32Body`, `()` is omitted,
and operational MIR models use `anneal::stdlib_model::default::*` identities;
automated bridging from captured sysroot `Default::default` MIR and generic
trait dispatch remain follow-up work.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `<bool as Default>::default` (`false`). -/
@[expose] def specDefaultBool : Bool :=
  false

/-- Pure specification of `<T as Default>::default` (`0`) for any integer
type `(w, s)`. -/
@[expose] noncomputable def specDefaultInt (w : IntWidth) (s : Bool) :
    ScalarVal :=
  ⟨w, s, BitVec.ofNat 128 0⟩

/-- Pure specification of `<Option<α> as Default>::default` (`none`). -/
@[expose] def specDefaultOption (α : Type) : Option α :=
  none

/-- Pure specification of `<[α; n] as Default>::default`. -/
@[expose] def specDefaultArray {α : Type} (n : Nat) (d : α) : List α :=
  List.replicate n d

/-- `specDefaultOption` is always `none`. -/
theorem specDefaultOption_isNone (α : Type) :
    (specDefaultOption α).isNone = true :=
  rfl

/-- `specDefaultArray n d` has length `n`. -/
theorem specDefaultArray_length {α : Type} (n : Nat) (d : α) :
    (specDefaultArray n d).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (specDefaultArray k d).length + 1 = k + 1
    rw [ih]

/-- Indexing into `specDefaultArray n d` below `n` always yields `some d`. -/
theorem specDefaultArray_getElem?_lt {α : Type} {n i : Nat} (d : α)
    (hLt : i < n) :
    Trusted.MirSemantics.getElem? (specDefaultArray n d) i = some d := by
  induction n generalizing i with
  | zero => cases hLt
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ hLt)

/-- Truncating zero bits at any integer width is idempotent. -/
theorem truncateBits_zero (w : IntWidth) :
    truncateBits w (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 :=
  stdlib_truncateBits_ofNat_of_lt (uintMod_pos w)

/-- `decodeScalar (specDefaultInt w s) = 0` for all widths and signedness. -/
theorem specDefaultInt_decode_zero (w : IntWidth) (s : Bool) :
    decodeScalar (specDefaultInt w s) = 0 := by
  unfold decodeScalar specDefaultInt
  rw [truncateBits_zero w]
  cases s with
  | false => rfl
  | true =>
    unfold signExtendBits bvSignExtend bvToInt
    dsimp only
    rw [ite_true_of (c := (true = true)) rfl]
    have hZero : (bvExtractLsb (w.bitWidth - 1) 0
        (BitVec.ofNat 128 0)).toNat = 0 := by
      cases w <;> rfl
    rw [hZero, Nat.mul_zero]
    have hPowPos : 0 < Nat.pow 2 (w.bitWidth - 1 - 0 + 1) :=
      Nat.pow_pos (by decide)
    rw [ite_true_of hPowPos]
    unfold bvOfInt intEmod
    change Int.ofNat (Nat.mod 0 (Nat.pow 2 128)) = 0
    rfl

/-- `checkVal (.scalar (specDefaultInt w s)) (.int w s) = true` for all widths
and signedness modes. -/
theorem checkVal_specDefaultInt (w : IntWidth) (s : Bool) :
    checkVal (.scalar (specDefaultInt w s)) (.int w s) = true :=
  checkVal_int_iff.mpr ⟨BitVec.ofNat 128 0, rfl, truncateBits_zero w⟩

/-! ## Trusted `CoreContracts` Bridges -/

/-- Characterization of trusted `CoreCallOp.defaultVal (.int w s)`: preserves
memory `m` and returns `.scalar (specDefaultInt w s)`. -/
theorem coreCall_defaultVal_int_eq_spec {m : MemoryState}
    (w : IntWidth) (s : Bool) :
    execCoreContractOpInfallible m (.defaultVal (.int w s)) [] (.int w s) =
      .ok (.scalar (specDefaultInt w s), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [mirTy_int_beq_refl w s]
  rfl

/-- Characterization of trusted `CoreCallOp.defaultVal .bool`: preserves
memory `m` and returns `.bool specDefaultBool`. -/
theorem coreCall_defaultVal_bool_eq_spec {m : MemoryState} :
    execCoreContractOpInfallible m (.defaultVal .bool) [] .bool =
      .ok (.bool specDefaultBool, m) :=
  rfl

/-! ## Zero-`CoreCallOp` Profile v2 Operational MIR Models -/

/-- Profile v2 operational MIR model for `<bool as Default>::default`. -/
@[expose] noncomputable def defaultBoolBody : Body := {
  identity := "anneal::stdlib_model::default::bool"
  argumentCount := 0
  locals := [.bool]
  basicBlocks := [{
    statements := [
      .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 0⟩))
    ]
    terminator := .return_
  }]
}

/-- `defaultBoolBody` executes cleanly in Profile v2, returning
`.bool specDefaultBool`. -/
theorem defaultBool_exec (cm : CallerMemory) (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 defaultBoolBody { args := [], callerMem := cm }
      (.bool specDefaultBool) := by
  have hInit : initStateV2 (stdlibProg defaultBoolBody)
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step
      (s' := stdlibState cm 0 1 [.immediate (some (.bool false))])
  · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Profile v2 operational MIR model for `<int as Default>::default` across all
12 integer widths and signedness modes. -/
@[expose] noncomputable def defaultIntBody (w : IntWidth) (s : Bool) : Body := {
  identity := "anneal::stdlib_model::default::int"
  argumentCount := 0
  locals := [.int w s]
  basicBlocks := [{
    statements := [
      .assign ⟨0, []⟩ (.use (.constant ⟨.int w s, .scalar (BitVec.ofNat 128 0)⟩))
    ]
    terminator := .return_
  }]
}

/-- `defaultIntBody w s` executes cleanly in Profile v2, returning
`.scalar (specDefaultInt w s)`. -/
theorem defaultInt_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (defaultIntBody w s) { args := [], callerMem := cm }
      (.scalar (specDefaultInt w s)) := by
  have hInit : initStateV2 (stdlibProg (defaultIntBody w s))
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hChk : checkValV2 (.scalar (specDefaultInt w s)) (.int w s) = true :=
    checkVal_specDefaultInt w s
  have hOp : evalOperandToSlotV2 [.int w s] [.immediate none]
      (entryMemoryWithCaller cm)
      (.constant ⟨.int w s, .scalar (BitVec.ofNat 128 0)⟩) =
      .ok (.int w s, some (.scalar (specDefaultInt w s)), [.immediate none],
        entryMemoryWithCaller cm) := by
    unfold evalOperandToSlotV2 evalConstLit specDefaultInt
    dsimp only
    rw [truncateBits_zero w]
    change (if (BitVec.ofNat 128 0 != BitVec.ofNat 128 0) = true then
        Except.error FaultKind.unsupported
      else Except.ok (MirTy.int w s,
        some (Val.scalar ⟨w, s, BitVec.ofNat 128 0⟩),
        [LocalSlot.immediate none], entryMemoryWithCaller cm)) = _
    rw [show (BitVec.ofNat 128 0 != BitVec.ofNat 128 0) = false from by
      unfold bne; rw [beq_self_eq_true]; rfl]
    rfl
  have hRv : evalRvalueV2 [.int w s] [.immediate none]
      (entryMemoryWithCaller cm) (.int w s)
      (.use (.constant ⟨.int w s, .scalar (BitVec.ofNat 128 0)⟩)) =
      .ok (.scalar (specDefaultInt w s), [.immediate none],
        entryMemoryWithCaller cm) :=
    stdlib_evalRvalueV2_use_ok hOp (mirTy_int_beq_refl w s)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step
      (s' := stdlibState cm 0 1 [.immediate (some (.scalar (specDefaultInt w s)))])
  · exact stdlib_assign_local_ok rfl rfl rfl hRv
      (stdlib_writePlaceDestV2_local_imm hChk rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨.scalar (specDefaultInt w s), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Profile v2 operational MIR model for `<Option<inner> as Default>::default`
returning `Option::None`. -/
@[expose] noncomputable def defaultOptionBody (inner : MirTy) : Body := {
  identity := "anneal::stdlib_model::default::option"
  argumentCount := 0
  locals := [.option inner]
  basicBlocks := [{
    statements := [
      .assign ⟨0, []⟩ (.aggregateOption 0 inner none)
    ]
    terminator := .return_
  }]
}

/-- `defaultOptionBody inner` executes cleanly in Profile v2 for any supported
`Option<inner>` local type (preserving caller memory and returning
`Option::None`). -/
theorem defaultOption_exec (cm : CallerMemory) (inner : MirTy)
    (hCM : validCallerMemory cm = true)
    (hSupp : isSupportedV2LocalTy (.option inner) = true)
    (hNoRaw : tyHasRawPtrV2 inner = false) :
    PureStdlibResultV2 (defaultOptionBody inner)
      { args := [], callerMem := cm } (.optionVal none) := by
  have hLocs : (defaultOptionBody inner).locals.all isSupportedV2LocalTy = true := by
    unfold defaultOptionBody
    dsimp only [List.all]
    rw [hSupp]
    rfl
  have hInit : initStateV2 (stdlibProg (defaultOptionBody inner))
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs rfl rfl rfl rfl rfl rfl
  have hDst : MirTy.beq (.option inner) (.option inner) = true := by
    unfold MirTy.beq
    exact mirTy_beq_refl inner
  have hRv : evalRvalueV2 [.option inner] [.immediate none]
      (entryMemoryWithCaller cm) (.option inner)
      (.aggregateOption 0 inner none) =
      .ok (.optionVal none, [.immediate none], entryMemoryWithCaller cm) :=
    stdlib_evalRvalueV2_aggregateOption_none_ok hDst
  have hNoRawOpt : tyHasRawPtrV2 (.option inner) = false := by
    unfold tyHasRawPtrV2
    exact hNoRaw
  have hNestedNil : nestedOwnedAccessSpans (entryMemoryWithCaller cm)
      (.option inner) (.optionVal none) = [] := by
    unfold nestedOwnedAccessSpans
    cases hN : tyHasNestedHeapHandleV2 (.option inner) with
    | false =>
      rw [ite_true_of (c := ((!false) = true)) rfl]
    | true =>
      rw [ite_false_of (c := ((!true) = true)) (fun h => Bool.noConfusion h)]
      dsimp only [nestedOwnedSpansAtV2, nestedOwnedWalkSpansV2]
  have hSpans : spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm)
      (.option inner) (.optionVal none)) = true := by
    unfold valueAccessSpans
    cases hN : tyHasNestedHeapHandleV2 (.option inner) with
    | false =>
      rw [ite_true_of (c := ((!false) = true)) rfl]
      rfl
    | true =>
      rw [ite_false_of (c := ((!true) = true)) (fun h => Bool.noConfusion h)]
      rw [hNestedNil]
      rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step
      (s' := stdlibState cm 0 1 [.immediate (some (.optionVal none))])
  · exact stdlib_assign_local_ok rfl rfl rfl hRv
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
  · cases hDyn : tyHasDynV2 (.option inner) with
    | false =>
      exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl hSpans
        hNoRawOpt hDyn
    | true =>
      have hTermStep :
          evalStepV2 (stdlibProg (defaultOptionBody inner))
              (stdlibState cm 0 1 [.immediate (some (.optionVal none))]) =
            evalTerminatorV2 (defaultOptionBody inner)
              { statements := [.assign ⟨0, []⟩ (.aggregateOption 0 inner none)],
                terminator := .return_ }
              (frameV2 0 0 1 [.immediate (some (.optionVal none))])
              (entryMemoryWithCaller cm) cm .unwind true false :=
        evalStepV2_term (p := stdlibProg (defaultOptionBody inner))
          (body := defaultOptionBody inner) rfl rfl rfl rfl rfl
      have hNoRo :
          hasEscapingRodataPtr cm (entryMemoryWithCaller cm)
            (.option inner) (.optionVal none) = false :=
        hasEscapingRodataPtr_false_of_allocations_eq rfl _ _
      have hSpansVT :
          valueAccessSpansWithVTables (defaultOptionBody inner).vtables
            (entryMemoryWithCaller cm) (.option inner) (.optionVal none) = [] := by
        unfold valueAccessSpansWithVTables
        rw [hDyn, ite_false_of (c := ((!true) = true)) (fun h => Bool.noConfusion h),
          hNestedNil]
        rfl
      have hRetCheck :
          (!refsStayInCallerMem cm (.option inner) (.optionVal none) ||
            !(if !tyHasDynV2 (.option inner) then
                refsValidInMem (entryMemoryWithCaller cm) (.option inner)
                  (.optionVal none)
              else
                refsValidInMemWithVTables (defaultOptionBody inner).vtables
                  (entryMemoryWithCaller cm) (.option inner)
                  (.optionVal none)) ||
            !spansPairwiseDisjoint
              (if !tyHasDynV2 (.option inner) then
                 valueAccessSpans (entryMemoryWithCaller cm) (.option inner)
                   (.optionVal none)
               else
                 valueAccessSpansWithVTables (defaultOptionBody inner).vtables
                   (entryMemoryWithCaller cm) (.option inner)
                   (.optionVal none))) = false := by
        rw [hDyn, ite_bool_false (rfl : (!true) = false),
          ite_bool_false (rfl : (!true) = false), hSpansVT]
        rfl
      rw [hTermStep]
      unfold evalTerminatorV2
      dsimp only [frameV2]
      change (if hasEscapingRodataPtr cm (entryMemoryWithCaller cm)
            (.option inner) (.optionVal none) = true then
          StepResult.fault .unsupported
        else if (!refsStayInCallerMem cm (.option inner) (.optionVal none) ||
            !(if !tyHasDynV2 (.option inner) then
                refsValidInMem (entryMemoryWithCaller cm) (.option inner)
                  (.optionVal none)
              else
                refsValidInMemWithVTables (defaultOptionBody inner).vtables
                  (entryMemoryWithCaller cm) (.option inner)
                  (.optionVal none)) ||
            !spansPairwiseDisjoint
              (if !tyHasDynV2 (.option inner) then
                 valueAccessSpans (entryMemoryWithCaller cm) (.option inner)
                   (.optionVal none)
               else
                 valueAccessSpansWithVTables (defaultOptionBody inner).vtables
                   (entryMemoryWithCaller cm) (.option inner)
                   (.optionVal none))) = true then
          StepResult.fault .undefined
        else
          StepResult.done (TerminalOut.returned ⟨.optionVal none,
            extractReturnMemoryV2 cm (entryMemoryWithCaller cm)
              [.immediate (some (.optionVal none))]⟩)) =
        .done (TerminalOut.returned ⟨.optionVal none, cm⟩)
      rw [ite_bool_false hNoRo, ite_bool_false hRetCheck,
        extractReturnMemoryV2_entryMemory, extractCallerMemory_entry cm hCM]
  · rfl

/-- Profile v2 operational MIR model for `<(bool, u32) as Default>::default`
using `Rvalue.aggregateTuple`. -/
@[expose] noncomputable def defaultPairBoolU32Body : Body := {
  identity := "anneal::stdlib_model::default::pair_bool_u32"
  argumentCount := 0
  locals := [.tuple [.bool, .int .i32 false]]
  basicBlocks := [{
    statements := [
      .assign ⟨0, []⟩ (.aggregateTuple [
        .constant ⟨.bool, .scalar 0⟩,
        .constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0)⟩
      ])
    ]
    terminator := .return_
  }]
}

/-- `defaultPairBoolU32Body` executes cleanly in Profile v2, returning
`(false, 0u32)`. -/
theorem defaultPairBoolU32_exec (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 defaultPairBoolU32Body { args := [], callerMem := cm }
      (.tuple [.bool false, .scalar (specDefaultInt .i32 false)]) := by
  have hInit : initStateV2 (stdlibProg defaultPairBoolU32Body)
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hChk0 : checkValV2 (.scalar (specDefaultInt .i32 false))
      (.int .i32 false) = true := checkVal_specDefaultInt .i32 false
  have hChkTup : checkValV2
      (.tuple [.bool false, .scalar (specDefaultInt .i32 false)])
      (.tuple [.bool, .int .i32 false]) = true :=
    checkValV2_tuple2 rfl hChk0
  have hOp0 : evalArgOperandsV2 [.tuple [.bool, .int .i32 false]]
      [.immediate none] (entryMemoryWithCaller cm)
      [.constant ⟨.bool, .scalar 0⟩,
       .constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0)⟩] =
      .ok ([(.bool, .bool false),
          (.int .i32 false, .scalar (specDefaultInt .i32 false))],
        [.immediate none], entryMemoryWithCaller cm) := rfl
  have hRv : evalRvalueV2 [.tuple [.bool, .int .i32 false]] [.immediate none]
      (entryMemoryWithCaller cm) (.tuple [.bool, .int .i32 false])
      (.aggregateTuple [
        .constant ⟨.bool, .scalar 0⟩,
        .constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0)⟩
      ]) =
      .ok (.tuple [.bool false, .scalar (specDefaultInt .i32 false)],
        [.immediate none], entryMemoryWithCaller cm) := by
    unfold evalRvalueV2
    dsimp only
    rw [hOp0]
    dsimp only
    have hChkFalse : (!checkValV2List
        (argValues [(.bool, .bool false),
          (.int .i32 false, .scalar (specDefaultInt .i32 false))])
        [.bool, .int .i32 false]) = false := rfl
    rw [ite_false_of (fun hc => by rw [hChkFalse] at hc; cases hc)]
    rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step
      (s' := stdlibState cm 0 1 [.immediate (some (.tuple
        [.bool false, .scalar (specDefaultInt .i32 false)]))])
  · exact stdlib_assign_local_ok rfl rfl rfl hRv
      (stdlib_writePlaceDestV2_local_imm hChkTup rfl rfl) rfl
  apply runsV2_done
      (out := .returned ⟨.tuple
        [.bool false, .scalar (specDefaultInt .i32 false)], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

end Anneal.Stdlib.Default

end
