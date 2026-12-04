-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.ProofErgonomics

public section

/-!
# Unbundled Canaries for `Anneal.MirWp.ProofErgonomics`

Unbundled theory-only canaries (compiled and audited by `anneal-audit`, not
listed in `theory/bundle-manifest.json`) exercising all three ergonomics
families on:

1. A `zerocopy`-style optional-prefix selection body combining boolean
   `SwitchInt`, post-move `liveUninitSlot` normalization across non-ZST and
   ZST `()` locals, and `Option`-dependent output specifications.
2. A clean-room two-stage discriminant + zero-check body combining
   `runsV2_switchInt_discr2`, `runsV2_switchInt_nat_zero`, multi-frame
   `StorageLive`/`StorageDead`/`Goto` shields, and `Except`-dependent
   postconditions.
3. A non-vacuity contrast check verifying `liveUninitSlot` distinguishes ZST
   types from `.immediate none` and switch branch evaluation fails closed on
   malformed case constants.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

abbrev u8TyErg : MirTy := .int .i8 false
abbrev u32TyErg : MirTy := .int .i32 false
abbrev usizeTyErg : MirTy := .int .isize false
abbrev optU32TyErg : MirTy := .option u32TyErg

/-! ## Canary 1: `zerocopy`-Style Boolean Switch + Post-Move + `Option` -/

/-- Lift an optional `u32` bit pattern into an `Option Val` scalar payload. -/
noncomputable def ergOptScalar : Option (BitVec 128) → Option Val
  | none => none
  | some b => some (.scalar ⟨.i32, false, b⟩)

private theorem refsStay_ergOptScalar (cm : CallerMemory)
    (o : Option (BitVec 128)) :
    refsStayInCallerMem cm optU32TyErg (.optionVal (ergOptScalar o)) = true := by
  cases o <;> rfl

private theorem refsValid_ergOptScalar (m : MemoryState)
    (o : Option (BitVec 128)) :
    refsValidInMem m optU32TyErg (.optionVal (ergOptScalar o)) = true := by
  cases o <;> rfl

private theorem valueAccessSpans_ergOptScalar (m : MemoryState)
    (o : Option (BitVec 128)) :
    valueAccessSpans m optU32TyErg (.optionVal (ergOptScalar o)) = [] := by
  cases o <;> rfl

/-- Synthetic `zerocopy`-style optional-prefix selector:
`_0 : Option<u32>`, `_1 : bool`, `_2 : Option<u32>`, `_3 : Option<u32>`,
`_4 : Option<u32>` (scratch), `_5 : ()` (ZST marker).
Branches on `move _1`: if `true`, moves `_2` through `_4` into `_0`; if
`false`, moves `_3` through `_4` into `_0`, exercising `StorageLive` on both
non-ZST and ZST locals plus post-move `.immediate none` normalization. -/
noncomputable def bodyErgOptSelect : Body := {
  argumentCount := 3
  locals := [optU32TyErg, .bool, optU32TyErg, optU32TyErg, optU32TyErg, .unit]
  basicBlocks := [
    { statements := [.storageLive 4, .storageLive 5]
      terminator := .switchInt (.move ⟨1, []⟩)
        ⟨[(BitVec.ofNat 128 0, 2)], 1⟩ },
    { statements := [.assign ⟨4, []⟩ (.use (.move ⟨2, []⟩))]
      terminator := .goto 3 },
    { statements := [.assign ⟨4, []⟩ (.use (.move ⟨3, []⟩))]
      terminator := .goto 3 },
    { statements :=
        [ .assign ⟨0, []⟩ (.use (.move ⟨4, []⟩))
        , .storageDead 4
        , .storageDead 5 ]
      terminator := .return_ }
  ]
  identity := "canary_erg_opt_select"
}

noncomputable def progErgOptSelect : Program := {
  bodies := [bodyErgOptSelect]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit
}

/-- Expected optional output for `progErgOptSelect`. -/
noncomputable def ergSelectExpected (flag : Bool)
    (lhs rhs : Option (BitVec 128)) : Option Val :=
  ergOptScalar (if flag then lhs else rhs)

/-- End-to-end `WellFormedV2 ∧ BehaviorV2` proof for `progErgOptSelect` using
`runsV2_switchInt_bool`, `evalPrimitiveOperandV2_move_local_immediate_none`,
`evalRvalueV2_use_move_immediate_none`, `evalStepV2_storageLive_immediate_none`,
`evalStepV2_storageLive_uninit`, `option_cases_eq`, and
`checkValV2_optionVal_of_option` (zero `(generalizing := false)`, zero manual
`liveUninitSlot` rewrites, zero `evalStepV2` unfolding). -/
theorem canary_zerocopy_prefix_select (flag : Bool)
    (lhs rhs : Option (BitVec 128))
    (hLhs : ∀ b, lhs = some b → truncateBits .i32 b = b)
    (hRhs : ∀ b, rhs = some b → truncateBits .i32 b = b) :
    let vLhs : Val := .optionVal (ergOptScalar lhs)
    let vRhs : Val := .optionVal (ergOptScalar rhs)
    let q : Query := { args := [.bool flag, vLhs, vRhs] }
    let out : TerminalOut :=
      .returned ⟨.optionVal (ergSelectExpected flag lhs rhs), ⟨[]⟩⟩
    WellFormedV2 progErgOptSelect q ∧ BehaviorV2 progErgOptSelect q out := by
  intro vLhs vRhs q out
  have hChkLhs : checkValV2 vLhs optU32TyErg = true := by
    apply checkValV2_optionVal_of_option
    intro v hv
    exact option_cases_eq lhs
      (fun hN => by rw [hN] at hv; cases hv)
      (fun b hS => by
        rw [hS] at hv; cases hv
        exact checkValV2_int_iff.mpr ⟨b, rfl, hLhs b hS⟩)
  have hChkRhs : checkValV2 vRhs optU32TyErg = true := by
    apply checkValV2_optionVal_of_option
    intro v hv
    exact option_cases_eq rhs
      (fun hN => by rw [hN] at hv; cases hv)
      (fun b hS => by
        rw [hS] at hv; cases hv
        exact checkValV2_int_iff.mpr ⟨b, rfl, hRhs b hS⟩)
  let m0 := entryMemoryWithCaller ⟨[]⟩
  have hInit : initStateV2 progErgOptSelect q =
      .ok (stateV2 (frameV2 0 0 0
        [ .immediate none, .immediate (some (.bool flag))
        , .immediate (some vLhs), .immediate (some vRhs)
        , .dead, .dead ]) ⟨[]⟩ m0) := by
    refine initStateV2_ok_of (p := progErgOptSelect) (q := q)
      (body := bodyErgOptSelect)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
    · change (checkValV2 (.bool flag) .bool &&
        (checkValV2 vLhs optU32TyErg && (checkValV2 vRhs optU32TyErg && true))) =
        true
      rw [show checkValV2 (.bool flag) .bool = true from rfl, hChkLhs, hChkRhs]
      rfl
    · change (refsValidInMem m0 .bool (.bool flag) &&
        (refsValidInMem m0 optU32TyErg vLhs &&
          (refsValidInMem m0 optU32TyErg vRhs && true))) = true
      rw [show refsValidInMem m0 .bool (.bool flag) = true from rfl,
        refsValid_ergOptScalar m0 lhs, refsValid_ergOptScalar m0 rhs]
      rfl
    · have hSpans : valueAccessSpansList m0
          ((bodyErgOptSelect.locals.drop 1).take bodyErgOptSelect.argumentCount)
          q.args = [] := by
        change valueAccessSpans m0 .bool (.bool flag) ++
          (valueAccessSpans m0 optU32TyErg vLhs ++
            (valueAccessSpans m0 optU32TyErg vRhs ++ [])) = []
        rw [show valueAccessSpans m0 .bool (.bool flag) = [] from rfl,
          valueAccessSpans_ergOptScalar m0 lhs,
          valueAccessSpans_ergOptScalar m0 rhs]
        rfl
      rw [hSpans]
      rfl
  let l01 : List LocalSlot :=
    [ .immediate none, .immediate (some (.bool flag))
    , .immediate (some vLhs), .immediate (some vRhs)
    , .immediate none, .dead ]
  let l02 : List LocalSlot :=
    [ .immediate none, .immediate (some (.bool flag))
    , .immediate (some vLhs), .immediate (some vRhs)
    , .immediate none, .immediate (some .unit) ]
  let lSw : List LocalSlot :=
    [ .immediate none, .immediate none
    , .immediate (some vLhs), .immediate (some vRhs)
    , .immediate none, .immediate (some .unit) ]
  have hFinish : ∀ (oOut : Option (BitVec 128)) (lv lr : LocalSlot),
      let vOut : Val := .optionVal (ergOptScalar oOut)
      checkValV2 vOut optU32TyErg = true →
      ergOptScalar oOut = ergSelectExpected flag lhs rhs →
      RunsV2 progErgOptSelect (fun o => o = out)
        (stateV2 (frameV2 0 3 0
          [ .immediate none, .immediate none, lv, lr
          , .immediate (some vOut), .immediate (some .unit) ]) ⟨[]⟩ m0) := by
    intro oOut lv lr vOut hChkOut hOutEq
    have hS0 : evalStepV2 progErgOptSelect
        (stateV2 (frameV2 0 3 0
          [ .immediate none, .immediate none, lv, lr
          , .immediate (some vOut), .immediate (some .unit) ]) ⟨[]⟩ m0) =
        .step (stateV2 (frameV2 0 3 1
          [ .immediate (some vOut), .immediate none, lv, lr
          , .immediate none, .immediate (some .unit) ]) ⟨[]⟩ m0) :=
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_move_immediate_none rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hChkOut rfl rfl)
    have hS1 := evalStepV2_storageDead (p := progErgOptSelect)
      (l := [ .immediate (some vOut), .immediate none, lv, lr
            , .immediate none, .immediate (some .unit) ])
      (l1 := [ .immediate (some vOut), .immediate none, lv, lr
             , .dead, .immediate (some .unit) ])
      (cm := ⟨[]⟩) (m := m0) (m1 := m0)
      (defId := 0) (b := 3) (i := 1) (lid := 4)
      rfl rfl rfl rfl rfl rfl rfl
    have hS2 := evalStepV2_storageDead (p := progErgOptSelect)
      (l := [ .immediate (some vOut), .immediate none, lv, lr
            , .dead, .immediate (some .unit) ])
      (l1 := [ .immediate (some vOut), .immediate none, lv, lr
             , .dead, .dead ])
      (cm := ⟨[]⟩) (m := m0) (m1 := m0)
      (defId := 0) (b := 3) (i := 2) (lid := 5)
      rfl rfl rfl rfl rfl rfl rfl
    have hRet : evalStepV2 progErgOptSelect
        (stateV2 (frameV2 0 3 3
          [ .immediate (some vOut), .immediate none, lv, lr
          , .dead, .dead ]) ⟨[]⟩ m0) = .done out := by
      have hR := evalStepV2_return_entry_ok (p := progErgOptSelect)
        (cm := ⟨[]⟩) (defId := 0) (b := 3) (i := 3)
        (l := [ .immediate (some vOut), .immediate none, lv, lr
              , .dead, .dead ])
        (retTy := optU32TyErg) (retVal := vOut)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (refsStay_ergOptScalar ⟨[]⟩ oOut)
        (refsValid_ergOptScalar m0 oOut)
        (by rw [valueAccessSpans_ergOptScalar m0 oOut]; rfl)
      exact hR.trans (by dsimp only [vOut, out]; rw [hOutEq])
    exact runsV2_step hS0 (runsV2_step hS1 (runsV2_step hS2 (runsV2_done hRet rfl)))
  refine wellFormed_and_behaviorV2_of_runsV2 hInit ?_
  have h00 : evalStepV2 progErgOptSelect
      (stateV2 (frameV2 0 0 0
        [ .immediate none, .immediate (some (.bool flag))
        , .immediate (some vLhs), .immediate (some vRhs)
        , .dead, .dead ]) ⟨[]⟩ m0) =
      .step (stateV2 (frameV2 0 0 1 l01) ⟨[]⟩ m0) :=
    evalStepV2_storageLive_immediate_none rfl rfl rfl rfl rfl rfl rfl
  have h01 : evalStepV2 progErgOptSelect
      (stateV2 (frameV2 0 0 1 l01) ⟨[]⟩ m0) =
      .step (stateV2 (frameV2 0 0 2 l02) ⟨[]⟩ m0) :=
    evalStepV2_storageLive_uninit (uninit := .immediate (some .unit))
      rfl rfl rfl rfl rfl rfl rfl
  refine runsV2_step h00 (runsV2_step h01 ?_)
  refine runsV2_switchInt_bool (callers := [])
    (body := bodyErgOptSelect) (locals1 := lSw) (m1 := m0)
    rfl rfl rfl rfl rfl
    (evalPrimitiveOperandV2_move_local_immediate_none rfl rfl rfl) ?_ ?_
  · intro hT
    have h10 : evalStepV2 progErgOptSelect
        (stateV2 (frameV2 0 1 0 lSw) ⟨[]⟩ m0) =
        .step (stateV2 (frameV2 0 1 1
          [ .immediate none, .immediate none
          , .immediate none, .immediate (some vRhs)
          , .immediate (some vLhs), .immediate (some .unit) ]) ⟨[]⟩ m0) :=
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_move_immediate_none rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hChkLhs rfl rfl)
    have h11 := evalStepV2_goto (p := progErgOptSelect) (defId := 0)
      (b := 1) (i := 1)
      (l := [ .immediate none, .immediate none
            , .immediate none, .immediate (some vRhs)
            , .immediate (some vLhs), .immediate (some .unit) ])
      (cm := ⟨[]⟩) (m := m0) rfl rfl rfl rfl rfl
    exact runsV2_step h10 (runsV2_step h11
      (hFinish lhs (.immediate none) (.immediate (some vRhs)) hChkLhs
        (by unfold ergSelectExpected; rw [hT]; rfl)))
  · intro hF
    have h20 : evalStepV2 progErgOptSelect
        (stateV2 (frameV2 0 2 0 lSw) ⟨[]⟩ m0) =
        .step (stateV2 (frameV2 0 2 1
          [ .immediate none, .immediate none
          , .immediate (some vLhs), .immediate none
          , .immediate (some vRhs), .immediate (some .unit) ]) ⟨[]⟩ m0) :=
      evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_move_immediate_none rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hChkRhs rfl rfl)
    have h21 := evalStepV2_goto (p := progErgOptSelect) (defId := 0)
      (b := 2) (i := 1)
      (l := [ .immediate none, .immediate none
            , .immediate (some vLhs), .immediate none
            , .immediate (some vRhs), .immediate (some .unit) ])
      (cm := ⟨[]⟩) (m := m0) rfl rfl rfl rfl rfl
    exact runsV2_step h20 (runsV2_step h21
      (hFinish rhs (.immediate (some vLhs)) (.immediate none) hChkRhs
        (by unfold ergSelectExpected; rw [hF]; rfl)))

/-! ## Canary 2: Clean-Room Discriminant + Zero-Check + `Except` -/

/-- Discriminant tag (`0` for `.ok`, `1` for `.error`). -/
noncomputable def ergExceptDiscr : Except Unit Nat → Nat
  | .ok _ => 0
  | .error _ => 1

/-- Count extracted from `.ok n`, defaulting to `0` on `.error`. -/
noncomputable def ergExceptCount : Except Unit Nat → Nat
  | .ok n => n
  | .error _ => 0

/-- Clean-room two-stage decoder body:
`_0 : u32`, `_1 : u8` (discriminant `0` = ok, `1` = error), `_2 : usize`
(count), `_3 : u32` (payload), `_4 : u32` (scratch).
Switches on `move _1` (`0` -> zero-check on `move _2`, `1` -> return `0`),
and in the `0` branch switches on `move _2` (`0` -> return `0`, nonzero ->
return `move _3`). -/
noncomputable def bodyErgDecode : Body := {
  argumentCount := 3
  locals := [u32TyErg, u8TyErg, usizeTyErg, u32TyErg, u32TyErg]
  basicBlocks := [
    { statements := [.storageLive 4]
      terminator := .switchInt (.move ⟨1, []⟩)
        ⟨[(BitVec.ofNat 128 0, 1), (BitVec.ofNat 128 1, 2)], 2⟩ },
    { statements := []
      terminator := .switchInt (.move ⟨2, []⟩)
        ⟨[(BitVec.ofNat 128 0, 2)], 3⟩ },
    { statements :=
        [ .assign ⟨4, []⟩ (.use (.constant ⟨u32TyErg, .scalar (BitVec.ofNat 128 0)⟩)) ]
      terminator := .goto 4 },
    { statements := [.assign ⟨4, []⟩ (.use (.move ⟨3, []⟩))]
      terminator := .goto 4 },
    { statements := [.assign ⟨0, []⟩ (.use (.move ⟨4, []⟩)), .storageDead 4]
      terminator := .return_ }
  ]
  identity := "canary_erg_decode"
}

noncomputable def progErgDecode : Program := {
  bodies := [bodyErgDecode]
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit
}

/-- Expected result of `progErgDecode` for an `Except Unit Nat` outcome and
payload `p`. -/
noncomputable def ergDecodeExpected (r : Except Unit Nat)
    (payload : BitVec 128) : BitVec 128 :=
  match r with
  | .error _ => BitVec.ofNat 128 0
  | .ok count => if Nat.beq count 0 then BitVec.ofNat 128 0 else payload

/-- End-to-end `WellFormedV2 ∧ BehaviorV2` proof exercising
`except_cases_eq`, `runsV2_switchInt_discr2`, `runsV2_switchInt_nat_zero`,
`evalStepV2_storageLive_callers_immediate_none`,
`evalStepV2_storageDead_callers`, and `evalStepV2_goto_callers`. -/
theorem canary_cleanroom_discr_and_zero (r : Except Unit Nat)
    (payload : BitVec 128)
    (hPay : truncateBits .i32 payload = payload)
    (hCount : ∀ n, r = .ok n → n < intWidthModulus .isize) :
    let q : Query := {
      args :=
        [ .scalar ⟨.i8, false, BitVec.ofNat 128 (ergExceptDiscr r)⟩
        , .scalar ⟨.isize, false, BitVec.ofNat 128 (ergExceptCount r)⟩
        , .scalar ⟨.i32, false, payload⟩ ]
    }
    let out : TerminalOut :=
      .returned ⟨.scalar ⟨.i32, false, ergDecodeExpected r payload⟩, ⟨[]⟩⟩
    WellFormedV2 progErgDecode q ∧ BehaviorV2 progErgDecode q out := by
  intro q out
  have hDLt : ergExceptDiscr r < 2 :=
    except_cases_eq r
      (fun _ hE => by rw [hE]; dsimp only [ergExceptDiscr]; decide)
      (fun _ hO => by rw [hO]; dsimp only [ergExceptDiscr]; decide)
  have hCntLt : ergExceptCount r < intWidthModulus .isize :=
    except_cases_eq r
      (fun _ hE => by rw [hE]; dsimp only [ergExceptCount]; decide)
      (fun n hO => by rw [hO]; exact hCount n hO)
  have hChkD : checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 (ergExceptDiscr r)⟩)
      u8TyErg = true := by
    apply checkValV2_int_iff.mpr
    refine ⟨BitVec.ofNat 128 (ergExceptDiscr r), rfl, ?_⟩
    exact except_cases_eq r
      (fun _ hE => by rw [hE]; rfl)
      (fun _ hO => by rw [hO]; rfl)
  have hChkCnt : checkValV2
      (.scalar ⟨.isize, false, BitVec.ofNat 128 (ergExceptCount r)⟩)
      usizeTyErg = true :=
    checkValV2_int_iff.mpr
      ⟨BitVec.ofNat 128 (ergExceptCount r), rfl,
        truncateBits_ofNat_lt_width hCntLt⟩
  have hChkPay : checkValV2 (.scalar ⟨.i32, false, payload⟩) u32TyErg = true :=
    checkValV2_int_iff.mpr ⟨payload, rfl, hPay⟩
  let m0 := entryMemoryWithCaller ⟨[]⟩
  let vD : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 (ergExceptDiscr r)⟩
  let vCnt : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 (ergExceptCount r)⟩
  let vPay : Val := .scalar ⟨.i32, false, payload⟩
  have hInit : initStateV2 progErgDecode q =
      .ok (stateV2 (frameV2 0 0 0
        [ .immediate none, .immediate (some vD)
        , .immediate (some vCnt), .immediate (some vPay), .dead ])
        ⟨[]⟩ m0) := by
    refine initStateV2_ok_of (p := progErgDecode) (q := q)
      (body := bodyErgDecode)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl
    · change (checkValV2 vD u8TyErg &&
        (checkValV2 vCnt usizeTyErg && (checkValV2 vPay u32TyErg && true))) =
        true
      rw [hChkD, hChkCnt, hChkPay]
      rfl
  have hRetBlock : ∀ (bRes : BitVec 128) (lc lp : LocalSlot),
      truncateBits .i32 bRes = bRes →
      bRes = ergDecodeExpected r payload →
      RunsV2 progErgDecode (fun o => o = out)
        (stateV2 (frameV2 0 4 0
          [ .immediate none, .immediate none, lc, lp
          , .immediate (some (.scalar ⟨.i32, false, bRes⟩)) ]) ⟨[]⟩ m0) := by
    intro bRes lc lp hTRes hEqRes
    have hChkRes : checkValV2 (.scalar ⟨.i32, false, bRes⟩) u32TyErg = true :=
      checkValV2_int_iff.mpr ⟨bRes, rfl, hTRes⟩
    have h40 := evalStepV2_assign_local_callers (p := progErgDecode)
      (callers := []) (f := frameV2 0 4 0
        [ .immediate none, .immediate none, lc, lp
        , .immediate (some (.scalar ⟨.i32, false, bRes⟩)) ])
      (cm := ⟨[]⟩) (m := m0)
      rfl rfl rfl rfl
      (evalRvalueV2_use_move_immediate_none rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok hChkRes rfl rfl)
    have h41 := evalStepV2_storageDead_callers (p := progErgDecode)
      (callers := []) (f := frameV2 0 4 1
        [ .immediate (some (.scalar ⟨.i32, false, bRes⟩))
        , .immediate none, lc, lp, .immediate none ])
      (l1 := [ .immediate (some (.scalar ⟨.i32, false, bRes⟩))
             , .immediate none, lc, lp, .dead ])
      (cm := ⟨[]⟩) (m := m0) (m1 := m0) (lid := 4)
      rfl rfl rfl rfl rfl rfl rfl
    have h42 := evalStepV2_return_entry_ok (p := progErgDecode)
      (cm := ⟨[]⟩) (defId := 0) (b := 4) (i := 2)
      (l := [ .immediate (some (.scalar ⟨.i32, false, bRes⟩))
            , .immediate none, lc, lp, .dead ])
      (retTy := u32TyErg) (retVal := .scalar ⟨.i32, false, bRes⟩)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have h42' : evalStepV2 progErgDecode
        (stateV2 (frameV2 0 4 2
          [ .immediate (some (.scalar ⟨.i32, false, bRes⟩))
          , .immediate none, lc, lp, .dead ]) ⟨[]⟩ m0) = .done out :=
      h42.trans (by dsimp only [out]; rw [hEqRes])
    exact runsV2_step h40 (runsV2_step h41 (runsV2_done h42' rfl))
  have hZeroBlock : ∀ (lc : LocalSlot),
      BitVec.ofNat 128 0 = ergDecodeExpected r payload →
      RunsV2 progErgDecode (fun o => o = out)
        (stateV2 (frameV2 0 2 0
          [ .immediate none, .immediate none, lc
          , .immediate (some vPay), .immediate none ]) ⟨[]⟩ m0) := by
    intro lc hEq0
    have h20 := evalStepV2_assign_local (p := progErgDecode)
      (defId := 0) (b := 2) (i := 0)
      (l := [ .immediate none, .immediate none, lc
            , .immediate (some vPay), .immediate none ])
      (l1 := [ .immediate none, .immediate none, lc
             , .immediate (some vPay), .immediate none ])
      (l2 := [ .immediate none, .immediate none, lc
             , .immediate (some vPay)
             , .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)) ])
      (cm := ⟨[]⟩) (m := m0) (m1 := m0) (m2 := m0)
      rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok rfl rfl rfl)
    have h21 := evalStepV2_goto_callers (p := progErgDecode) (callers := [])
      (f := frameV2 0 2 1
        [ .immediate none, .immediate none, lc
        , .immediate (some vPay)
        , .immediate (some (.scalar ⟨.i32, false, BitVec.ofNat 128 0⟩)) ])
      (cm := ⟨[]⟩) (m := m0) rfl rfl rfl rfl rfl
    exact runsV2_step h20 (runsV2_step h21
      (hRetBlock (BitVec.ofNat 128 0) lc (.immediate (some vPay)) rfl hEq0))
  refine wellFormed_and_behaviorV2_of_runsV2 hInit ?_
  have h00 := evalStepV2_storageLive_callers_immediate_none
    (p := progErgDecode) (callers := [])
    (f := frameV2 0 0 0
      [ .immediate none, .immediate (some vD)
      , .immediate (some vCnt), .immediate (some vPay), .dead ])
    (l1 := [ .immediate none, .immediate (some vD)
           , .immediate (some vCnt), .immediate (some vPay), .immediate none ])
    (cm := ⟨[]⟩) (m := m0) (m1 := m0) (lid := 4)
    rfl rfl rfl rfl rfl rfl rfl
  refine runsV2_step h00 ?_
  refine runsV2_switchInt_discr2 (callers := []) (body := bodyErgDecode)
    (locals1 := [ .immediate none, .immediate none
                , .immediate (some vCnt), .immediate (some vPay)
                , .immediate none ])
    (m1 := m0) rfl rfl rfl rfl rfl
    (evalPrimitiveOperandV2_move_local_immediate_none rfl rfl rfl) hDLt ?_ ?_
  · intro hd0
    refine runsV2_switchInt_nat_zero (callers := []) (body := bodyErgDecode)
      (locals1 := [ .immediate none, .immediate none
                  , .immediate none, .immediate (some vPay)
                  , .immediate none ])
      (m1 := m0) rfl rfl rfl rfl rfl
      (evalPrimitiveOperandV2_move_local_immediate_none rfl rfl rfl) hCntLt ?_ ?_
    · intro hCnt0
      apply hZeroBlock (.immediate none)
      exact except_cases_eq r
        (fun _ hE => by rw [hE] at hd0; cases hd0)
        (fun n hO => by
          rw [hO] at hCnt0
          have hn0 : n = 0 := hCnt0
          subst hn0
          unfold ergDecodeExpected; rw [hO]; rfl)
    · intro hCntNe
      have h30 := evalStepV2_assign_local (p := progErgDecode)
        (defId := 0) (b := 3) (i := 0)
        (l := [ .immediate none, .immediate none
              , .immediate none, .immediate (some vPay), .immediate none ])
        (l1 := [ .immediate none, .immediate none
               , .immediate none, .immediate none, .immediate none ])
        (l2 := [ .immediate none, .immediate none
               , .immediate none, .immediate none, .immediate (some vPay) ])
        (cm := ⟨[]⟩) (m := m0) (m1 := m0) (m2 := m0)
        rfl rfl rfl rfl
        (evalRvalueV2_use_move_immediate_none rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hChkPay rfl rfl)
      have h31 := evalStepV2_goto_callers (p := progErgDecode) (callers := [])
        (f := frameV2 0 3 1
          [ .immediate none, .immediate none
          , .immediate none, .immediate none, .immediate (some vPay) ])
        (cm := ⟨[]⟩) (m := m0) rfl rfl rfl rfl rfl
      refine runsV2_step h30 (runsV2_step h31
        (hRetBlock payload (.immediate none) (.immediate none) hPay ?_))
      exact except_cases_eq r
        (fun _ hE => by rw [hE] at hd0; cases hd0)
        (fun n hO => by
          rw [hO] at hCntNe
          unfold ergDecodeExpected; rw [hO]; dsimp only
          cases hZ : Nat.beq n 0 with
          | true => exact False.elim (hCntNe (Nat.eq_of_beq_eq_true hZ))
          | false => rfl)
  · intro hd1
    apply hZeroBlock (.immediate (some vCnt))
    exact except_cases_eq r
      (fun _ hE => by unfold ergDecodeExpected; rw [hE])
      (fun _ hO => by rw [hO] at hd1; cases hd1)

/-! ## Canary 3: `liveUninitSlot` ZST Contrast & Switch Negative Non-Vacuity -/

noncomputable def zstEnumErg : EnumTy :=
  { id := 1, discrWidth := .i8, discrSigned := false,
    tagRepr := .zeroSized, discriminants := [0] }

noncomputable def nonZstEnumErg : EnumTy :=
  { id := 2, discrWidth := .i8, discrSigned := false,
    tagRepr := .scalar .i8 false, discriminants := [0, 1] }

/-- Verify `liveUninitSlot` separates ZST types (`.unit` and 1-variant
`.zeroSized` enums) from `.immediate none` and that switch evaluation fails
closed on malformed branch constants. -/
theorem canary_liveUninitSlot_zst_contrast_and_switch_neg :
    liveUninitSlot .unit = .immediate (some .unit) ∧
    liveUninitSlot (.enum zstEnumErg) = .immediate (some (.enumVal zstEnumErg 0)) ∧
    liveUninitSlot (.enum nonZstEnumErg) = .immediate none ∧
    liveUninitSlot (.ref .shared (.slice u8TyErg)) = .immediate none ∧
    liveUninitSlot optU32TyErg = .immediate none ∧
    evalSwitchBranches .i8 (BitVec.ofNat 128 0) 9
      [(BitVec.ofNat 128 256, 1)] = .error .unsupported ∧
    evalBoolSwitchBranches true 9 [(BitVec.ofNat 128 2, 1)] =
      .error .undefined := by
  refine ⟨liveUninitSlot_unit,
    liveUninitSlot_enum_of_zst rfl,
    liveUninitSlot_enum_of_not_zst rfl,
    liveUninitSlot_ref .shared (.slice u8TyErg),
    liveUninitSlot_option u32TyErg, rfl, rfl⟩

end Anneal.MirWp

end
