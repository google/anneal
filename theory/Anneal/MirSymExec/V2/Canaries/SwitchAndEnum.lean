-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2
public import Anneal.MirSymExec.V2.Canaries.Common

/-!
# Integer `SwitchInt`, Enum Discriminant & Slice-Length Canaries (`Anneal.MirSymExec.V2.Canaries.SwitchAndEnum`)

Exercises multi-branch integer `SwitchInt` (`.splitInt`), `.sysrootCall`
wrapping arithmetic, `.coreCall .sliceLen`, and `.discriminant` on `.enum`
(Canary 12).
-/

public section

namespace Anneal.MirSymExec.V2.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2

/-! ## Canary 12: Integer `SwitchInt`, `.discriminant`, `.sliceLen`, `.sysrootCall` -/

@[expose] def intSwitchBody : Body :=
  mkCanaryBody "canary::int_switch_sysroot"
    [u16Ty, u8Ty, u16Ty, u16Ty] 2
    [ { statements := []
        terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, 1), (1, 2)], 3⟩ }
    , { statements := [.assign ⟨0, []⟩ (.use (.constant ⟨u16Ty, .scalar (BitVec.ofNat 128 10)⟩))]
        terminator := .return_ }
    , { statements := [.assign ⟨3, []⟩ (.use (.constant ⟨u16Ty, .scalar (BitVec.ofNat 128 20)⟩))]
        terminator := .sysrootCall ⟨.wrappingAdd, .i16, false⟩
          [.copy ⟨2, []⟩, .move ⟨3, []⟩] ⟨0, []⟩ (some 4) .continue_ }
    , { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ }
    , { statements := []
        terminator := .return_ } ]

@[expose] def intSwitchProg : Program := mkCanaryProg intSwitchBody

private theorem canary_int_switch_tree :
    symExecTreeV2 intSwitchBody SymCutConfigV2.empty 16
        (initSymFrameV2 0 intSwitchBody) [] =
      .ok (.splitInt .i8 false (.arg 0)
        []
        (.cons (BitVec.ofNat 128 0)
          (.ret u16Ty (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 10⟩))
            [.checkVal (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 10⟩)) u16Ty] .entry)
          (.cons (BitVec.ofNat 128 1)
            (.ret u16Ty (.binOp .add (.arg 1)
                (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 20⟩)))
              [ .checkVal (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 20⟩)) u16Ty
              , .checkVal (.binOp .add (.arg 1)
                  (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 20⟩))) u16Ty ] .entry)
            (.nil (.ret u16Ty (.arg 1) [.checkVal (.arg 1) u16Ty] .entry))))) := rfl

/-- End-to-end Stage-B verification of `intSwitchBody` (`.splitInt` +
`.sysrootCall` `wrappingAdd` on `u16`). -/
theorem canary_int_switch_verified (q : Query)
    (hValid : ValidEntryArgsV2 intSwitchBody q) :
    ∃ (tagSv valSv : ScalarVal),
      q.args = [.scalar tagSv, .scalar valSv] ∧
      let expected : Val :=
        if truncateBits .i8 tagSv.bits == truncateBits .i8 (BitVec.ofNat 128 0) then
          .scalar ⟨.i16, false, BitVec.ofNat 128 10⟩
        else if truncateBits .i8 tagSv.bits == truncateBits .i8 (BitVec.ofNat 128 1) then
          .scalar ⟨.i16, false, truncateBits .i16
            (bvOfInt 128 (Int.ofNat valSv.bits.toNat + 20))⟩
        else
          .scalar valSv
      WellFormedV2 (entryProgForBody intSwitchProg 0) q ∧
        BehaviorV2 (entryProgForBody intSwitchProg 0) q
          (.returned ⟨expected, q.callerMem⟩) ∧
        SatisfiesPostV2 (entryProgForBody intSwitchProg 0) q
          (fun o => o = .returned ⟨expected, q.callerMem⟩) := by
  cases hArgs : q.args with
  | nil => have h := hValid.2.1; rw [hArgs] at h; cases h
  | cons a rest1 =>
    cases rest1 with
    | nil =>
      have h := hValid.2.1; rw [hArgs] at h
      have hR := ((Bool.and_eq_true _ _).mp h).2; cases hR
    | cons b rest2 =>
      cases rest2 with
      | cons _ _ =>
        have h := hValid.2.1; rw [hArgs] at h
        have hR := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).2).2
        cases hR
      | nil =>
        have hMatch : checkArgsMatchV2 [a, b] [u8Ty, u16Ty] = true := by
          have h := hValid.2.1; rw [hArgs] at h; exact h
        have hCa : checkValV2 a u8Ty = true :=
          ((Bool.and_eq_true _ _).mp hMatch).1
        have hCb : checkValV2 b u16Ty = true :=
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).1
        let ⟨tagSv, hEqA, hWA, hSA, hWfA⟩ := checkValV2_int_inv hCa
        let ⟨valSv, hEqB, hWB, hSB, hWfB⟩ := checkValV2_int_inv hCb
        subst hEqA; subst hEqB
        have hArgLen : ∀ k, k < intSwitchBody.argumentCount →
            ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
          intro k hk
          cases k with
          | zero => rw [hArgs]; exact ⟨.scalar tagSv, rfl⟩
          | succ k1 =>
            cases k1 with
            | zero => rw [hArgs]; exact ⟨.scalar valSv, rfl⟩
            | succ k2 =>
              exact False.elim (Nat.not_lt_zero k2
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
        have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
            some (.scalar tagSv) := by
          rw [SymValV2.evalInMem_arg, hArgs]; rfl
        have hEv1 : (SymValV2.arg 1).evalInMem q.args q.callerMem =
            some (.scalar valSv) := by
          rw [SymValV2.evalInMem_arg, hArgs]; rfl
        have hTruncB : truncateBits .i16 valSv.bits = valSv.bits := by
          unfold ScalarVal.wf at hWfB; rw [hWB] at hWfB; exact eq_of_beq hWfB
        let addVal : Val := .scalar ⟨.i16, false, truncateBits .i16
          (bvOfInt 128 (Int.ofNat valSv.bits.toNat + 20))⟩
        have hEvAdd :
            (SymValV2.binOp .add (.arg 1)
              (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 20⟩))).evalInMem
              q.args q.callerMem = some addVal := by
          rw [SymValV2.evalInMem_binOp, hEv1, SymValV2.evalInMem_conc]
          dsimp only [valBinOp?, evalBinOp]
          rw [show decodeScalar ⟨.i16, false, BitVec.ofNat 128 20⟩ = Int.ofNat 20 from rfl]
          dsimp only [decodeScalar]
          rw [hWB, hSB, ite_bool_false rfl, hTruncB]
          have hSumLt128 : valSv.bits.toNat + 20 < Nat.pow 2 128 := by
            have h1 : valSv.bits.toNat < intWidthModulus .i16 := by
              rw [← hTruncB, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 20) (by decide)
          have hGe0 : ¬ (Int.ofNat (valSv.bits.toNat + 20) < 0) :=
            fun h => by cases h
          have hLt128I : ¬ (Int.ofNat (valSv.bits.toNat + 20) ≥
              HPow.hPow (2 : Int) 128) := by
            intro hGe
            exact Nat.not_le_of_gt hSumLt128
              ((int_ofNat_le_iff (Nat.pow 2 128) (valSv.bits.toNat + 20)).mp hGe)
          have hShift : BinOp.add.isShift = false := rfl
          have hTyBad : (!(IntWidth.beq .i16 .i16 && (false == false))) = false := rfl
          rw [ite_bool_false hShift, ite_bool_false hTyBad]
          dsimp only [evalArithOp, truncateScalar]
          have hDiv : (false && (Int.ofNat 20 == 0)) = false := rfl
          have hMin : (false && false &&
              (Int.ofNat valSv.bits.toNat == signedMinInt .i16 &&
               Int.ofNat 20 == Neg.neg 1)) = false := rfl
          rw [ite_bool_false hDiv, ite_bool_false hMin, ite_bool_false rfl]
          dsimp only
          have hAddInt : Int.ofNat valSv.bits.toNat + Int.ofNat 20 =
              Int.ofNat (valSv.bits.toNat + 20) := rfl
          rw [hAddInt, decide_eq_false hGe0, decide_eq_false hLt128I]
          have hUnchk : BinOp.add.isUnchecked = false := rfl
          have hOv : BinOp.add.isOverflowing = false := rfl
          rw [hUnchk, Bool.and_false, ite_bool_false rfl, ite_bool_false hOv]
          rfl
        have hChkAdd : checkValV2 addVal u16Ty = true := by
          dsimp only [addVal, u16Ty, checkValV2, checkVal, Val.ty?]
          rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
        let expected : Val :=
          if truncateBits .i8 tagSv.bits == truncateBits .i8 (BitVec.ofNat 128 0) then
            .scalar ⟨.i16, false, BitVec.ofNat 128 10⟩
          else if truncateBits .i8 tagSv.bits == truncateBits .i8 (BitVec.ofNat 128 1) then
            addVal
          else
            .scalar valSv
        refine ⟨tagSv, valSv, rfl, ?_⟩
        refine symExecV2_exact_of_tree
          (p := intSwitchProg) (defId := 0) (body := intSwitchBody) (q := q)
          (out := .returned ⟨expected, q.callerMem⟩)
          (onCutBlock := fun _ _ _ => False)
          (onCutCall := fun _ _ _ _ _ _ => False)
          rfl (by decide) hValid rfl hArgLen canary_int_switch_tree
          (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
        refine ⟨trivial, tagSv, hEv0, hWA, hSA, hWfA, ?_⟩
        dsimp only [symSwitchBranchesHoldV2, symSwitchBranchesHoldV2From, expected]
        cases (truncateBits .i8 tagSv.bits ==
            truncateBits .i8 (BitVec.ofNat 128 0)) with
        | true =>
          rw [ite_bool_true rfl, ite_bool_true rfl]
          refine ⟨⟨⟨_, rfl, rfl⟩, trivial⟩, entryMemoryWithCaller q.callerMem,
            .scalar ⟨.i16, false, BitVec.ofNat 128 10⟩, rfl, rfl, rfl, rfl, ?_⟩
          rw [extractCallerMemory_entry q.callerMem hValid.1]
        | false =>
          rw [ite_bool_false rfl, ite_bool_false rfl]
          cases (truncateBits .i8 tagSv.bits ==
              truncateBits .i8 (BitVec.ofNat 128 1)) with
          | true =>
            rw [ite_bool_true rfl, ite_bool_true rfl]
            refine ⟨⟨⟨_, rfl, rfl⟩, ⟨addVal, hEvAdd, hChkAdd⟩, trivial⟩,
              entryMemoryWithCaller q.callerMem, addVal, rfl, hEvAdd, rfl, rfl, ?_⟩
            rw [extractCallerMemory_entry q.callerMem hValid.1]
          | false =>
            rw [ite_bool_false rfl, ite_bool_false rfl]
            refine ⟨⟨⟨_, hEv1, hCb⟩, trivial⟩, entryMemoryWithCaller q.callerMem,
              .scalar valSv, rfl, hEv1, rfl, rfl, ?_⟩
            rw [extractCallerMemory_entry q.callerMem hValid.1]

@[expose] def sliceLenCallBody : Body :=
  mkCanaryBody "canary::slice_len_call"
    [.int .isize false, .ref .shared (.slice u8Ty)] 1
    [ { statements := []
        terminator := .coreCall .sliceLen [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ }
    , { statements := []
        terminator := .return_ } ]

@[expose] def sliceLenCallProg : Program := mkCanaryProg sliceLenCallBody

private theorem canary_slice_len_tree :
    symExecTreeV2 sliceLenCallBody SymCutConfigV2.empty 8
        (initSymFrameV2 0 sliceLenCallBody) [] =
      .ok (.ret (.int .isize false) (.sliceLen (.arg 0))
        [ .reborrowValid .entry .shared (.slice u8Ty) (.arg 0)
        , .checkVal (.sliceLen (.arg 0)) (.int .isize false) ] .entry) := rfl

theorem canary_slice_len_verified (q : Query)
    (hValid : ValidEntryArgsV2 sliceLenCallBody q) :
    ∃ p len, q.args = [.slicePtr p len] ∧
      let lenV : Val := .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩
      WellFormedV2 (entryProgForBody sliceLenCallProg 0) q ∧
      BehaviorV2 (entryProgForBody sliceLenCallProg 0) q
        (.returned ⟨lenV, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody sliceLenCallProg 0) q
        (fun o => o = .returned ⟨lenV, q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  have hRV : refsValidInMem (entryMemoryWithCaller q.callerMem)
      (.ref .shared (.slice u8Ty)) v = true := by
    have h := hValid.2.2.1; rw [hArgs] at h; exact ((Bool.and_eq_true _ _).mp h).1
  have hRefOk : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared (.slice u8Ty) v = .ok () := by
    unfold refsValidInMem at hRV
    cases hR : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared (.slice u8Ty) v with
    | ok u => cases u; rfl
    | error _ => rw [hR] at hRV; cases hRV
  cases v with
  | slicePtr p len =>
    have hArgLen : ∀ k, k < sliceLenCallBody.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      cases k with
      | zero => rw [hArgs]; exact ⟨.slicePtr p len, rfl⟩
      | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
    have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
        some (.slicePtr p len) := by
      rw [SymValV2.evalInMem_arg, hArgs]; rfl
    let lenV : Val := .scalar ⟨.isize, false,
      truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩
    have hEvLen : (SymValV2.sliceLen (.arg 0)).evalInMem q.args q.callerMem =
        some lenV := by
      rw [SymValV2.evalInMem_sliceLen, hEv0]; rfl
    have hChkLen : checkValV2 lenV (.int .isize false) = true := by
      dsimp only [lenV, checkValV2, checkVal, Val.ty?]
      rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
    have hRes := symExecV2_exact_of_tree
      (p := sliceLenCallProg) (defId := 0) (body := sliceLenCallBody) (q := q)
      (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
      rfl (by decide) hValid rfl hArgLen canary_slice_len_tree
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      (SymTreeHoldsV2.ret_entry
        ⟨⟨entryMemoryWithCaller q.callerMem, .slicePtr p len, rfl, hEv0, hRefOk⟩,
          ⟨lenV, hEvLen, hChkLen⟩, trivial⟩
        hValid.1 hEvLen rfl rfl rfl)
    exact ⟨p, len, hArgs, hRes⟩
  | optionVal o => cases o <;> cases hCheck
  | boxPtr _ o => cases o <;> cases hCheck
  | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | tuple _ | array _ | rangeTo _ | rangeFrom _ | range _ _
  | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hCheck

@[expose] def twoVariantEnumTy : EnumTy :=
  ⟨1, .i8, false, .scalar .i8 false, [0, 1]⟩

@[expose] def discrEnumBody : Body :=
  mkCanaryBody "canary::discr_enum" [u8Ty, .enum twoVariantEnumTy] 1
    [ { statements := [.assign ⟨0, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .return_ } ]

private theorem canary_discr_enum_tree :
    symExecTreeV2 discrEnumBody SymCutConfigV2.empty 6
        (initSymFrameV2 0 discrEnumBody) [] =
      .ok (.ret u8Ty (.discriminant (.enum twoVariantEnumTy) u8Ty (.arg 0))
        [.checkVal (.discriminant (.enum twoVariantEnumTy) u8Ty (.arg 0)) u8Ty] .entry) :=
  rfl

end Anneal.MirSymExec.V2.Canaries

end
