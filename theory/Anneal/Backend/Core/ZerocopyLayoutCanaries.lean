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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.PTree
public import Anneal.MirWp
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.Core
public import Anneal.Backend.Core.RefinementCanaries
public import Anneal.Backend.Core.ZerocopyCaptureCanaries
public import Anneal.PureLift.Lens
public import Anneal.PureLift.Plan

public section

/-!
# First-Customer `zerocopy` Layout & Pointer-Slice MIR Canaries
# (`Anneal.Backend.Core.ZerocopyLayoutCanaries`)

Zero-TCB Pass-1 end-to-end theorems (`0` `trusted/` edits, `0` `PureLift`
edits, `0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `sorry`) lowering
synthetic straight-line `Trusted.MirAst.Body` arithmetic models anchored on
`google/zerocopy` layout and slice calculations through `MirCaptureBridge`,
`PureLiftBridge`, and `coreFreezeRuleSpecs`:

1. **`zerocopy::util::round_down_to_next_multiple_of_alignment` (`.eqExact`):**
   Synthetic straight-line model `n & !(align.unchecked_sub(1))` (standing in
   for `NonZeroUsize`-guarded `align - 1` subtraction), promoting `.subNuw`
   via a `CertifiedPureLiftFact` precondition witness (`1 ≤ align`).
2. **`zerocopy::layout::TrailingSliceLayout::size_offset` (`.eqExact`):**
   Synthetic model `(size_base & !(size_align.unchecked_sub(1))) | size_phase`
   exercising `CoreOp.lor` and `subNuw` promotion under `1 ≤ size_align`.
3. **`TrailingSliceLayout::max_trailing_bytes[size_phase=0]` (`.eqExact`):**
   Synthetic model of `available.unchecked_sub(size_base)` masked with
   `!(align.unchecked_sub(1))`, matching the non-overflowing `size_phase == 0`
   case (`size_base ≤ available`, `1 ≤ align`) of `max_trailing_bytes` via two
   `CertifiedPureLiftFact`s.
4. **`PtrInner::slice_unchecked` remaining length (`.eqExact`):**
   Synthetic model `(end +_w 0).unchecked_sub(start)` (`start ≤ end`) proving
   end-to-end `Anneal.MirWp.Returns` equality to `end -_w start`.

Scope note: models use synthetic `Trusted.MirAst.Body` definitions adapted to
`lowerMirBodyToCore` (representing checked/`NonZeroUsize`-guarded subtraction
via `.subUnchecked` and identity `+ 0` rewrites where required) rather than
raw `rustc`-captured `zerocopy` MIR.
-/

namespace Anneal.Backend.Core.ZerocopyLayoutCanaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.PTree
open Anneal.MirWp Anneal.Backend Anneal.Backend.Core Anneal.PureLift
open Anneal.Backend.Core.ZerocopyCaptureCanaries

private theorem nat_lt_cases_8 {n : Nat} (h : n < 8) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n1 =>
    cases n1 with
    | zero => exact Or.inr (Or.inl rfl)
    | succ n2 =>
      cases n2 with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ n3 =>
        cases n3 with
        | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | succ n4 =>
          cases n4 with
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          | succ n5 =>
            cases n5 with
            | zero =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            | succ n6 =>
              cases n6 with
              | zero =>
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl rfl))))))
              | succ n7 =>
                cases n7 with
                | zero =>
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr rfl))))))
                | succ k =>
                  have hGe : 8 ≤ k + 8 :=
                    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                        (Nat.succ_le_succ (Nat.succ_le_succ
                          (Nat.zero_le k))))))))
                  exact False.elim (Nat.not_lt_of_ge hGe h)

/-! ## 1. `zerocopy::util::round_down_to_next_multiple_of_alignment` -/

/-- Synthetic `Trusted.MirAst.Body` modeling the arithmetic core of
`zerocopy/src/util/mod.rs` `round_down_to_next_multiple_of_alignment` (using
`align.unchecked_sub(1)` for `NonZeroUsize`-guarded `align - 1`):
`let mask = !(align.unchecked_sub(1)); n & mask`. -/
@[expose] def roundDownMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u]
  , identity := "zerocopy::util::round_down_to_next_multiple_of_alignment"
  , basicBlocks :=
      [ { statements :=
            [ .storageLive 3
            , .assign ⟨3, []⟩
                (.binaryOp .subUnchecked (.copy ⟨2, []⟩) (usizeConst 1))
            , .assign ⟨3, []⟩ (.unaryOp .not (.move ⟨3, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.move ⟨3, []⟩))
            , .storageDead 3 ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def roundDownLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize roundDownMirBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem roundDownLowered_eq :
    lowerMirBodyToCore .isize roundDownMirBody = some roundDownLowered := rfl

@[expose] def roundDownOptNodes : List CoreNode :=
  [ { op := CoreOp.subWrap 64, args := [1, 2] },   -- 6: align -_w 1
    { op := CoreOp.bitNot 64, args := [6] },       -- 7: !(align -_w 1)
    { op := CoreOp.land 64, args := [0, 7] } ]     -- 8: n & !(align -_w 1)

@[expose] def roundDownFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt roundDownLowered roundDownOptNodes

@[expose] def RoundDownMirPre (env _envFrz : Nat → Nat) : Prop :=
  1 ≤ wordW 64 (env 1)

@[expose] def roundDownPureLiftEval (env : Nat → Nat) :
    EvalOutcome (FuncOut (Sum Nat (LoanId × SubPath))) :=
  evalFnValue (RefinementCanaries.canaryValAlg Nat 0)
    [⟨.byVal, .inl (wordW 64 (env 0))⟩, ⟨.byVal, .inl (wordW 64 (env 1))⟩]
    .skip
    (.use (.localSub 1 []))

theorem roundDownPureLiftEval_eq (env : Nat → Nat) :
    roundDownPureLiftEval env = .ok ⟨.inl (wordW 64 (env 1)), []⟩ := rfl

@[expose] def roundDownPureLiftPost
    (out : FuncOut (Sum Nat (LoanId × SubPath))) : Prop :=
  match out.ret with
  | .inl n => 1 ≤ n
  | .inr _ => False

theorem roundDownPureLift_spec (env envFrz : Nat → Nat)
    (hPre : RoundDownMirPre env envFrz) :
    HoldsFnSpec (roundDownPureLiftEval env) roundDownPureLiftPost := by
  rw [roundDownPureLiftEval_eq]
  exact hPre

@[expose] def roundDownCertifiedFact :
    CertifiedPureLiftFact roundDownFullArena RoundDownMirPre :=
  certifiedSubNoUnderflowOfPureLift roundDownFullArena RoundDownMirPre
    roundDownPureLiftEval roundDownPureLiftPost 1 2
    roundDownPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      have h1 : evalCoreNodeWithOracle env envFrz roundDownFullArena 1 =
          .ok (wordW 64 (env 1)) := rfl
      have h2 : evalCoreNodeWithOracle env envFrz roundDownFullArena 2 =
          .ok 1 := rfl
      rw [h1] at ha; rw [h2] at hb
      injection ha with haEq; injection hb with hbEq
      rw [roundDownPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← haEq, ← hbEq]
      exact hPost)

@[expose] def roundDownMirSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.single (0, .applyRule 13 6 3 { w := 64, fIdx := 0, n0 := 1, n1 := 2 }))
      (.single (1, .symm 0)))
    (.branch
      (.single (2, .congUn 4 7 1))
      (.branch
        (.single (3, .refl 0))
        (.single (4, .congBin 5 8 3 2))))

theorem roundDownMir_eq_check :
    verifyOpenDagGoal coreFreezeRuleSpecs roundDownFullArena
      (buildCoreCtxTrie (certifiedFactList [roundDownCertifiedFact]))
      roundDownMirSteps roundDownLowered.retNode 8 .eqExact = true := rfl

private theorem roundDownMir_allNodesOk (env envFrz : Nat → Nat)
    (hPre : RoundDownMirPre env envFrz) :
    AllNodesOkBelow env envFrz roundDownFullArena roundDownLowered.nextId := by
  intro nid hLt
  have hB : Nat.ble 1 (wordW 64 (env 1)) = true := (nat_ble_iff _ _).2 hPre
  have h3Ok : evalCoreNodeWithOracle env envFrz roundDownFullArena 3 =
      .ok (wordW 64 (env 1) - 1) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz roundDownFullArena 3 1 2
      (CoreOp.subNuw 64) rfl (by decide) (by decide)]
    have h1 : evalCoreNodeWithOracle env envFrz roundDownFullArena 1 =
        .ok (wordW 64 (env 1)) := rfl
    have h2 : evalCoreNodeWithOracle env envFrz roundDownFullArena 2 =
        .ok 1 := rfl
    rw [h1, h2]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subNuw, evalCoreOp,
      withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    rw [wordW_of_lt (by decide : 1 < pow2W 64), wordW_idem, hB]
  have h4Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz roundDownFullArena 4 = .ok v := by
    rw [evalCoreNodeWithOracle_arity1 env envFrz roundDownFullArena 4 3
      (CoreOp.bitNot 64) rfl (by decide), h3Ok]
    exact ⟨_, rfl⟩
  cases nat_lt_cases_8 (Nat.lt_trans hLt (by decide)) with
  | inl h0 => rw [h0]; exact ⟨_, rfl⟩
  | inr r1 =>
    cases r1 with
    | inl h1 => rw [h1]; exact ⟨_, rfl⟩
    | inr r2 =>
      cases r2 with
      | inl h2 => rw [h2]; exact ⟨_, rfl⟩
      | inr r3 =>
        cases r3 with
        | inl h3 => rw [h3]; exact ⟨_, h3Ok⟩
        | inr r4 =>
          cases r4 with
          | inl h4 => rw [h4]; exact h4Ok
          | inr r5 =>
            cases r5 with
            | inl h5 =>
              rw [h5]
              let ⟨_, hv4⟩ := h4Ok
              rw [evalCoreNodeWithOracle_arity2 env envFrz roundDownFullArena 5 0 4
                (CoreOp.land 64) rfl (by decide) (by decide), hv4]
              have h0 : evalCoreNodeWithOracle env envFrz roundDownFullArena 0 =
                  .ok (wordW 64 (env 0)) := rfl
              rw [h0]
              exact ⟨_, rfl⟩
            | inr r6 =>
              cases r6 with
              | inl h6 => rw [h6] at hLt; cases Nat.not_lt_of_ge (by decide) hLt
              | inr h7 => rw [h7] at hLt; cases Nat.not_lt_of_ge (by decide) hLt

/-- **End-to-End `round_down_to_next_multiple_of_alignment` Theorem:** For any
64-bit `(n, align)` with `1 ≤ word64 align`, real `Trusted.MirSemantics`
execution returns `n & !(align -_w 1)`. -/
theorem zc_mir_round_down_e2e (env envFrz : Nat → Nat)
    (hPre : RoundDownMirPre env envFrz) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz roundDownFullArena 8 = .ok v ∧
      Anneal.MirWp.Returns roundDownMirBody
        (mirScalarArgs .isize 2 env) (mirScalarOfNat .isize v) :=
  mir_capture_eq_gate .isize roundDownMirBody roundDownLowered
    roundDownOptNodes RoundDownMirPre [roundDownCertifiedFact] roundDownMirSteps
    8 roundDownLowered_eq (by decide) roundDownMir_eq_check env envFrz hPre
    (roundDownMir_allNodesOk env envFrz hPre)

/-! ## 2. `TrailingSliceLayout::size_offset` (`(size_base & !(align - 1)) | phase`) -/

/-- Synthetic `Trusted.MirAst.Body` modeling `zerocopy/src/layout.rs`
`TrailingSliceLayout::size_offset` (`size_align.unchecked_sub(1)` standing in
for `size_align.get() - 1`):
`(size_base & !(size_align.unchecked_sub(1))) | size_phase`. -/
@[expose] def sizeOffsetMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u, u]
  , identity := "zerocopy::layout::TrailingSliceLayout::size_offset"
  , basicBlocks :=
      [ { statements :=
            [ .storageLive 4
            , .assign ⟨4, []⟩
                (.binaryOp .subUnchecked (.copy ⟨2, []⟩) (usizeConst 1))
            , .assign ⟨4, []⟩ (.unaryOp .not (.move ⟨4, []⟩))
            , .storageLive 5
            , .assign ⟨5, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.move ⟨4, []⟩))
            , .storageDead 4
            , .assign ⟨0, []⟩
                (.binaryOp .bitOr (.move ⟨5, []⟩) (.copy ⟨3, []⟩))
            , .storageDead 5 ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def sizeOffsetLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize sizeOffsetMirBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem sizeOffsetLowered_eq :
    lowerMirBodyToCore .isize sizeOffsetMirBody = some sizeOffsetLowered := rfl

@[expose] def sizeOffsetOptNodes : List CoreNode :=
  [ { op := CoreOp.subWrap 64, args := [1, 3] },   -- 8: size_align -_w 1
    { op := CoreOp.bitNot 64, args := [8] },       -- 9: !(size_align -_w 1)
    { op := CoreOp.land 64, args := [0, 9] },      -- 10: size_base & !(size_align -_w 1)
    { op := CoreOp.lor 64, args := [10, 2] } ]     -- 11: aligned_base | size_phase

@[expose] def sizeOffsetFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt sizeOffsetLowered sizeOffsetOptNodes

@[expose] def SizeOffsetMirPre (env _envFrz : Nat → Nat) : Prop :=
  1 ≤ wordW 64 (env 1)

@[expose] def sizeOffsetPureLiftEval (env : Nat → Nat) :
    EvalOutcome (FuncOut (Sum Nat (LoanId × SubPath))) :=
  evalFnValue (RefinementCanaries.canaryValAlg Nat 0)
    [⟨.byVal, .inl (wordW 64 (env 1))⟩]
    .skip
    (.use (.localSub 0 []))

theorem sizeOffsetPureLiftEval_eq (env : Nat → Nat) :
    sizeOffsetPureLiftEval env = .ok ⟨.inl (wordW 64 (env 1)), []⟩ := rfl

@[expose] def sizeOffsetPureLiftPost
    (out : FuncOut (Sum Nat (LoanId × SubPath))) : Prop :=
  match out.ret with
  | .inl n => 1 ≤ n
  | .inr _ => False

theorem sizeOffsetPureLift_spec (env envFrz : Nat → Nat)
    (hPre : SizeOffsetMirPre env envFrz) :
    HoldsFnSpec (sizeOffsetPureLiftEval env) sizeOffsetPureLiftPost := by
  rw [sizeOffsetPureLiftEval_eq]
  exact hPre

@[expose] def sizeOffsetCertifiedFact :
    CertifiedPureLiftFact sizeOffsetFullArena SizeOffsetMirPre :=
  certifiedSubNoUnderflowOfPureLift sizeOffsetFullArena SizeOffsetMirPre
    sizeOffsetPureLiftEval sizeOffsetPureLiftPost 1 3
    sizeOffsetPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      have h1 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 1 =
          .ok (wordW 64 (env 1)) := rfl
      have h3 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 3 =
          .ok 1 := rfl
      rw [h1] at ha; rw [h3] at hb
      injection ha with haEq; injection hb with hbEq
      rw [sizeOffsetPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← haEq, ← hbEq]
      exact hPost)

@[expose] def sizeOffsetMirSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.single (0, .applyRule 13 8 4 { w := 64, fIdx := 0, n0 := 1, n1 := 3 }))
      (.single (1, .symm 0)))
    (.branch
      (.branch
        (.single (2, .congUn 5 9 1))
        (.single (3, .refl 0)))
      (.branch
        (.single (4, .congBin 6 10 3 2))
        (.branch
          (.single (5, .refl 2))
          (.single (6, .congBin 7 11 4 5)))))

theorem sizeOffsetMir_eq_check :
    verifyOpenDagGoal coreFreezeRuleSpecs sizeOffsetFullArena
      (buildCoreCtxTrie (certifiedFactList [sizeOffsetCertifiedFact]))
      sizeOffsetMirSteps sizeOffsetLowered.retNode 11 .eqExact = true := rfl

private theorem sizeOffsetMir_allNodesOk (env envFrz : Nat → Nat)
    (hPre : SizeOffsetMirPre env envFrz) :
    AllNodesOkBelow env envFrz sizeOffsetFullArena sizeOffsetLowered.nextId := by
  intro nid hLt
  have hB : Nat.ble 1 (wordW 64 (env 1)) = true := (nat_ble_iff _ _).2 hPre
  have h4Ok : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 4 =
      .ok (wordW 64 (env 1) - 1) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz sizeOffsetFullArena 4 1 3
      (CoreOp.subNuw 64) rfl (by decide) (by decide)]
    have h1 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 1 =
        .ok (wordW 64 (env 1)) := rfl
    have h3 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 3 =
        .ok 1 := rfl
    rw [h1, h3]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subNuw, evalCoreOp,
      withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    rw [wordW_of_lt (by decide : 1 < pow2W 64), wordW_idem, hB]
  have h5Ok : ∃ v, evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 5 = .ok v := by
    rw [evalCoreNodeWithOracle_arity1 env envFrz sizeOffsetFullArena 5 4
      (CoreOp.bitNot 64) rfl (by decide), h4Ok]
    exact ⟨_, rfl⟩
  have h6Ok : ∃ v, evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 6 = .ok v := by
    let ⟨_, hv5⟩ := h5Ok
    rw [evalCoreNodeWithOracle_arity2 env envFrz sizeOffsetFullArena 6 0 5
      (CoreOp.land 64) rfl (by decide) (by decide), hv5]
    have h0 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 0 =
        .ok (wordW 64 (env 0)) := rfl
    rw [h0]
    exact ⟨_, rfl⟩
  cases nat_lt_cases_8 hLt with
  | inl h0 => rw [h0]; exact ⟨_, rfl⟩
  | inr r1 =>
    cases r1 with
    | inl h1 => rw [h1]; exact ⟨_, rfl⟩
    | inr r2 =>
      cases r2 with
      | inl h2 => rw [h2]; exact ⟨_, rfl⟩
      | inr r3 =>
        cases r3 with
        | inl h3 => rw [h3]; exact ⟨_, rfl⟩
        | inr r4 =>
          cases r4 with
          | inl h4 => rw [h4]; exact ⟨_, h4Ok⟩
          | inr r5 =>
            cases r5 with
            | inl h5 => rw [h5]; exact h5Ok
            | inr r6 =>
              cases r6 with
              | inl h6 => rw [h6]; exact h6Ok
              | inr h7 =>
                rw [h7]
                let ⟨_, hv6⟩ := h6Ok
                rw [evalCoreNodeWithOracle_arity2 env envFrz sizeOffsetFullArena
                  7 6 2 (CoreOp.lor 64) rfl (by decide) (by decide), hv6]
                have h2 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 2 =
                    .ok (wordW 64 (env 2)) := rfl
                rw [h2]
                exact ⟨_, rfl⟩

/-- **End-to-End `TrailingSliceLayout::size_offset` Theorem:** Real
`Trusted.MirSemantics` execution of `sizeOffsetMirBody` with
`1 ≤ word64 size_align` matches
`(size_base & !(size_align -_w 1)) | size_phase`. -/
theorem zc_mir_size_offset_e2e (env envFrz : Nat → Nat)
    (hPre : SizeOffsetMirPre env envFrz) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 11 = .ok v ∧
      Anneal.MirWp.Returns sizeOffsetMirBody
        (mirScalarArgs .isize 3 env) (mirScalarOfNat .isize v) :=
  mir_capture_eq_gate .isize sizeOffsetMirBody sizeOffsetLowered
    sizeOffsetOptNodes SizeOffsetMirPre [sizeOffsetCertifiedFact]
    sizeOffsetMirSteps 11 sizeOffsetLowered_eq (by decide)
    sizeOffsetMir_eq_check env envFrz hPre
    (sizeOffsetMir_allNodesOk env envFrz hPre)

/-! ## 3. `TrailingSliceLayout::max_trailing_bytes[size_phase=0]` Rounding -/

/-- Synthetic `Trusted.MirAst.Body` modeling the non-overflowing
`size_phase == 0` special case of `zerocopy/src/layout.rs`
`TrailingSliceLayout::max_trailing_bytes` (whereas full `zerocopy` returns
`Option<usize>` via `checked_sub` and subtracts non-zero `size_phase`):
`let cap = available.unchecked_sub(size_base); cap & !(align.unchecked_sub(1))`.
-/
@[expose] def maxTrailingBytesMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u, u]
  , identity :=
      "zerocopy::layout::TrailingSliceLayout::max_trailing_bytes[size_phase=0]"
  , basicBlocks :=
      [ { statements :=
            [ .storageLive 4
            , .assign ⟨4, []⟩
                (.binaryOp .subUnchecked (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
            , .storageLive 5
            , .assign ⟨5, []⟩
                (.binaryOp .subUnchecked (.copy ⟨3, []⟩) (usizeConst 1))
            , .assign ⟨5, []⟩ (.unaryOp .not (.move ⟨5, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨4, []⟩) (.move ⟨5, []⟩))
            , .storageDead 5
            , .storageDead 4 ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def maxTrailingLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize maxTrailingBytesMirBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem maxTrailingLowered_eq :
    lowerMirBodyToCore .isize maxTrailingBytesMirBody =
      some maxTrailingLowered := rfl

@[expose] def maxTrailingOptNodes : List CoreNode :=
  [ { op := CoreOp.subWrap 64, args := [0, 1] },    -- 8: available -_w size_base
    { op := CoreOp.subWrap 64, args := [2, 4] },    -- 9: align -_w 1
    { op := CoreOp.bitNot 64, args := [9] },        -- 10: !(align -_w 1)
    { op := CoreOp.land 64, args := [8, 10] } ]     -- 11: (available -_w size_base) & !(align -_w 1)

@[expose] def maxTrailingFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt maxTrailingLowered maxTrailingOptNodes

@[expose] def MaxTrailingMirPre (env _envFrz : Nat → Nat) : Prop :=
  wordW 64 (env 1) ≤ wordW 64 (env 0) ∧ 1 ≤ wordW 64 (env 2)

@[expose] def maxTrailingPureLiftEval (env : Nat → Nat) :
    EvalOutcome (FuncOut (Sum (Nat × Nat × Nat) (LoanId × SubPath))) :=
  evalFnValue (RefinementCanaries.canaryValAlg (Nat × Nat × Nat) (0, 0, 0))
    [⟨.byVal, .inl (wordW 64 (env 0), wordW 64 (env 1), wordW 64 (env 2))⟩]
    .skip
    (.use (.localSub 0 []))

theorem maxTrailingPureLiftEval_eq (env : Nat → Nat) :
    maxTrailingPureLiftEval env =
      .ok ⟨.inl (wordW 64 (env 0), wordW 64 (env 1), wordW 64 (env 2)), []⟩ := rfl

@[expose] def maxTrailingPureLiftPost
    (out : FuncOut (Sum (Nat × Nat × Nat) (LoanId × SubPath))) : Prop :=
  match out.ret with
  | .inl t => t.2.1 ≤ t.1 ∧ 1 ≤ t.2.2
  | .inr _ => False

theorem maxTrailingPureLift_spec (env envFrz : Nat → Nat)
    (hPre : MaxTrailingMirPre env envFrz) :
    HoldsFnSpec (maxTrailingPureLiftEval env) maxTrailingPureLiftPost := by
  rw [maxTrailingPureLiftEval_eq]
  exact hPre

@[expose] def maxTrailingBudgetFact :
    CertifiedPureLiftFact maxTrailingFullArena MaxTrailingMirPre :=
  certifiedSubNoUnderflowOfPureLift maxTrailingFullArena MaxTrailingMirPre
    maxTrailingPureLiftEval maxTrailingPureLiftPost 0 1
    maxTrailingPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      have h0 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 0 =
          .ok (wordW 64 (env 0)) := rfl
      have h1 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 1 =
          .ok (wordW 64 (env 1)) := rfl
      rw [h0] at ha; rw [h1] at hb
      injection ha with haEq; injection hb with hbEq
      rw [maxTrailingPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← haEq, ← hbEq]
      exact hPost.1)

@[expose] def maxTrailingAlignFact :
    CertifiedPureLiftFact maxTrailingFullArena MaxTrailingMirPre :=
  certifiedSubNoUnderflowOfPureLift maxTrailingFullArena MaxTrailingMirPre
    maxTrailingPureLiftEval maxTrailingPureLiftPost 2 4
    maxTrailingPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      have h2 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 2 =
          .ok (wordW 64 (env 2)) := rfl
      have h4 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 4 =
          .ok 1 := rfl
      rw [h2] at ha; rw [h4] at hb
      injection ha with haEq; injection hb with hbEq
      rw [maxTrailingPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← haEq, ← hbEq]
      exact hPost.2)

@[expose] def maxTrailingSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.single (0, .applyRule 13 8 3 { w := 64, fIdx := 0, n0 := 0, n1 := 1 }))
      (.single (1, .symm 0)))
    (.branch
      (.branch
        (.single (2, .applyRule 13 9 5 { w := 64, fIdx := 1, n0 := 2, n1 := 4 }))
        (.single (3, .symm 2)))
      (.branch
        (.single (4, .congUn 6 10 3))
        (.single (5, .congBin 7 11 1 4))))

theorem maxTrailingMir_eq_check :
    verifyOpenDagGoal coreFreezeRuleSpecs maxTrailingFullArena
      (buildCoreCtxTrie
        (certifiedFactList [maxTrailingBudgetFact, maxTrailingAlignFact]))
      maxTrailingSteps maxTrailingLowered.retNode 11 .eqExact = true := rfl

private theorem maxTrailingMir_allNodesOk (env envFrz : Nat → Nat)
    (hPre : MaxTrailingMirPre env envFrz) :
    AllNodesOkBelow env envFrz maxTrailingFullArena maxTrailingLowered.nextId := by
  intro nid hLt
  have hB1 : Nat.ble (wordW 64 (env 1)) (wordW 64 (env 0)) = true :=
    (nat_ble_iff _ _).2 hPre.1
  have hB2 : Nat.ble 1 (wordW 64 (env 2)) = true :=
    (nat_ble_iff _ _).2 hPre.2
  have h3Ok : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 3 =
      .ok (wordW 64 (env 0) - wordW 64 (env 1)) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 3 0 1
      (CoreOp.subNuw 64) rfl (by decide) (by decide)]
    have h0 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 0 =
        .ok (wordW 64 (env 0)) := rfl
    have h1 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 1 =
        .ok (wordW 64 (env 1)) := rfl
    rw [h0, h1]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subNuw, evalCoreOp,
      withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    rw [wordW_idem, wordW_idem, hB1]
  have h5Ok : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 5 =
      .ok (wordW 64 (env 2) - 1) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 5 2 4
      (CoreOp.subNuw 64) rfl (by decide) (by decide)]
    have h2 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 2 =
        .ok (wordW 64 (env 2)) := rfl
    have h4 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 4 =
        .ok 1 := rfl
    rw [h2, h4]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subNuw, evalCoreOp,
      withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    rw [wordW_of_lt (by decide : 1 < pow2W 64), wordW_idem, hB2]
  have h6Ok : ∃ v, evalCoreNodeWithOracle env envFrz maxTrailingFullArena 6 = .ok v := by
    rw [evalCoreNodeWithOracle_arity1 env envFrz maxTrailingFullArena 6 5
      (CoreOp.bitNot 64) rfl (by decide), h5Ok]
    exact ⟨_, rfl⟩
  cases nat_lt_cases_8 hLt with
  | inl h0 => rw [h0]; exact ⟨_, rfl⟩
  | inr r1 =>
    cases r1 with
    | inl h1 => rw [h1]; exact ⟨_, rfl⟩
    | inr r2 =>
      cases r2 with
      | inl h2 => rw [h2]; exact ⟨_, rfl⟩
      | inr r3 =>
        cases r3 with
        | inl h3 => rw [h3]; exact ⟨_, h3Ok⟩
        | inr r4 =>
          cases r4 with
          | inl h4 => rw [h4]; exact ⟨_, rfl⟩
          | inr r5 =>
            cases r5 with
            | inl h5 => rw [h5]; exact ⟨_, h5Ok⟩
            | inr r6 =>
              cases r6 with
              | inl h6 => rw [h6]; exact h6Ok
              | inr h7 =>
                rw [h7]
                let ⟨_, hv6⟩ := h6Ok
                rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena
                  7 3 6 (CoreOp.land 64) rfl (by decide) (by decide),
                  h3Ok, hv6]
                exact ⟨_, rfl⟩

/-- **End-to-End `TrailingSliceLayout::max_trailing_bytes[size_phase=0]`
Theorem:** Real `Trusted.MirSemantics` execution of the `size_phase == 0`
model with `size_base ≤ available` and `1 ≤ align` returns
`(available -_w size_base) & !(align -_w 1)`. -/
theorem zc_mir_max_trailing_bytes_e2e (env envFrz : Nat → Nat)
    (hPre : MaxTrailingMirPre env envFrz) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz maxTrailingFullArena 11 = .ok v ∧
      Anneal.MirWp.Returns maxTrailingBytesMirBody
        (mirScalarArgs .isize 3 env) (mirScalarOfNat .isize v) :=
  mir_capture_eq_gate .isize maxTrailingBytesMirBody maxTrailingLowered
    maxTrailingOptNodes MaxTrailingMirPre
    [maxTrailingBudgetFact, maxTrailingAlignFact] maxTrailingSteps 11
    maxTrailingLowered_eq (by decide) maxTrailingMir_eq_check env envFrz hPre
    (maxTrailingMir_allNodesOk env envFrz hPre)

/-! ## 4. `PtrInner::slice_unchecked` Remaining Length -/

/-- Synthetic `Trusted.MirAst.Body` modeling the remaining-length arithmetic
core (`end.unchecked_sub(start)`) from `zerocopy/src/pointer/inner.rs`
`PtrInner::slice_unchecked` (`end.wrapping_add(0)` enables rule `specAddZero`
lowering to `end -_w start`). -/
@[expose] def sliceUncheckedRemLenMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u]
  , identity := "zerocopy::pointer::slice_unchecked_rem_len"
  , basicBlocks :=
      [ { statements :=
            [ .storageLive 3
            , .assign ⟨3, []⟩
                (.binaryOp .add (.copy ⟨2, []⟩) (usizeConst 0))
            , .assign ⟨0, []⟩
                (.binaryOp .subUnchecked (.move ⟨3, []⟩) (.copy ⟨1, []⟩))
            , .storageDead 3 ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def sliceLenLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize sliceUncheckedRemLenMirBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem sliceLenLowered_eq :
    lowerMirBodyToCore .isize sliceUncheckedRemLenMirBody =
      some sliceLenLowered := rfl

@[expose] def sliceLenOptNodes : List CoreNode :=
  [ { op := CoreOp.subWrap 64, args := [3, 0] },   -- 5: (end +_w 0) -_w start
    { op := CoreOp.subWrap 64, args := [1, 0] } ]  -- 6: end -_w start

@[expose] def sliceLenFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt sliceLenLowered sliceLenOptNodes

@[expose] def SliceLenMirPre (env _envFrz : Nat → Nat) : Prop :=
  wordW 64 (env 0) ≤ wordW 64 (env 1)

@[expose] def sliceLenPureLiftEval (env : Nat → Nat) :
    EvalOutcome (FuncOut (Sum (Nat × Nat) (LoanId × SubPath))) :=
  evalFnValue (RefinementCanaries.canaryValAlg (Nat × Nat) (0, 0))
    [⟨.byVal, .inl (wordW 64 (env 0), wordW 64 (env 1))⟩]
    .skip
    (.use (.localSub 0 []))

theorem sliceLenPureLiftEval_eq (env : Nat → Nat) :
    sliceLenPureLiftEval env =
      .ok ⟨.inl (wordW 64 (env 0), wordW 64 (env 1)), []⟩ := rfl

@[expose] def sliceLenPureLiftPost
    (out : FuncOut (Sum (Nat × Nat) (LoanId × SubPath))) : Prop :=
  match out.ret with
  | .inl p => p.1 ≤ p.2
  | .inr _ => False

theorem sliceLenPureLift_spec (env envFrz : Nat → Nat)
    (hPre : SliceLenMirPre env envFrz) :
    HoldsFnSpec (sliceLenPureLiftEval env) sliceLenPureLiftPost := by
  rw [sliceLenPureLiftEval_eq]
  exact hPre

private theorem sliceLenNode3_eq (env envFrz : Nat → Nat) :
    evalCoreNodeWithOracle env envFrz sliceLenFullArena 3 =
      .ok (wordW 64 (env 1)) := by
  rw [evalCoreNodeWithOracle_arity2 env envFrz sliceLenFullArena 3 1 2
    (CoreOp.addWrap 64) rfl (by decide) (by decide)]
  have h1 : evalCoreNodeWithOracle env envFrz sliceLenFullArena 1 =
      .ok (wordW 64 (env 1)) := rfl
  have h2 : evalCoreNodeWithOracle env envFrz sliceLenFullArena 2 = .ok 0 := rfl
  rw [h1, h2]
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addWrap, evalCoreOp,
    withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
  rw [wordW_of_lt (by decide : 0 < pow2W 64), wordW_idem, Nat.add_zero,
    wordW_idem]

@[expose] def sliceLenSubFact :
    CertifiedPureLiftFact sliceLenFullArena SliceLenMirPre :=
  certifiedSubNoUnderflowOfPureLift sliceLenFullArena SliceLenMirPre
    sliceLenPureLiftEval sliceLenPureLiftPost 3 0
    sliceLenPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      rw [sliceLenPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      have h0 : evalCoreNodeWithOracle env envFrz sliceLenFullArena 0 =
          .ok (wordW 64 (env 0)) := rfl
      have h3 := sliceLenNode3_eq env envFrz
      rw [h3] at ha; rw [h0] at hb
      injection ha with haEq; injection hb with hbEq
      rw [← haEq, ← hbEq]
      exact hPost)

@[expose] def sliceLenSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.single (0, .applyRule 13 5 4 { w := 64, fIdx := 0, n0 := 3, n1 := 0 }))
      (.single (1, .symm 0)))
    (.branch
      (.single (2, .applyRule 0 3 1 { w := 64, n0 := 1, n1 := 2 }))
      (.branch
        (.single (3, .refl 0))
        (.branch
          (.single (4, .congBin 5 6 2 3))
          (.single (5, .trans 1 4)))))

theorem sliceLenMir_eq_check :
    verifyOpenDagGoal coreFreezeRuleSpecs sliceLenFullArena
      (buildCoreCtxTrie (certifiedFactList [sliceLenSubFact]))
      sliceLenSteps sliceLenLowered.retNode 6 .eqExact = true := rfl

private theorem sliceLenMir_allNodesOk (env envFrz : Nat → Nat)
    (hPre : SliceLenMirPre env envFrz) :
    AllNodesOkBelow env envFrz sliceLenFullArena sliceLenLowered.nextId := by
  intro nid hLt
  have h3 := sliceLenNode3_eq env envFrz
  have hB : Nat.ble (wordW 64 (env 0)) (wordW 64 (env 1)) = true :=
    (nat_ble_iff _ _).2 hPre
  cases nat_lt_cases_8 (Nat.lt_trans hLt (by decide)) with
  | inl h0 => rw [h0]; exact ⟨_, rfl⟩
  | inr r1 =>
    cases r1 with
    | inl h1 => rw [h1]; exact ⟨_, rfl⟩
    | inr r2 =>
      cases r2 with
      | inl h2 => rw [h2]; exact ⟨_, rfl⟩
      | inr r3 =>
        cases r3 with
        | inl h3n => rw [h3n]; exact ⟨_, h3⟩
        | inr r4 =>
          cases r4 with
          | inl h4 =>
            rw [h4]
            rw [evalCoreNodeWithOracle_arity2 env envFrz sliceLenFullArena 4 3 0
              (CoreOp.subNuw 64) rfl (by decide) (by decide), h3]
            have h0 : evalCoreNodeWithOracle env envFrz sliceLenFullArena 0 =
                .ok (wordW 64 (env 0)) := rfl
            rw [h0]
            dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subNuw,
              evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2,
              ValOutcome.bind, evalArithAtomW]
            rw [wordW_idem, wordW_idem, hB]
            exact ⟨_, rfl⟩
          | inr r5 =>
            cases r5 with
            | inl h5 => rw [h5] at hLt; cases Nat.not_lt_of_ge (by decide) hLt
            | inr r6 =>
              cases r6 with
              | inl h6 => rw [h6] at hLt; cases Nat.not_lt_of_ge (by decide) hLt
              | inr h7 => rw [h7] at hLt; cases Nat.not_lt_of_ge (by decide) hLt

/-- **End-to-End `PtrInner::slice_unchecked` Remaining-Length Theorem:**
Real `Trusted.MirSemantics` execution with `word64 start ≤ word64 end`
returns `end -_w start`. -/
theorem zc_mir_slice_unchecked_rem_len_e2e (env envFrz : Nat → Nat)
    (hPre : SliceLenMirPre env envFrz) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz sliceLenFullArena 6 = .ok v ∧
      Anneal.MirWp.Returns sliceUncheckedRemLenMirBody
        (mirScalarArgs .isize 2 env) (mirScalarOfNat .isize v) :=
  mir_capture_eq_gate .isize sliceUncheckedRemLenMirBody sliceLenLowered
    sliceLenOptNodes SliceLenMirPre [sliceLenSubFact] sliceLenSteps 6
    sliceLenLowered_eq (by decide) sliceLenMir_eq_check env envFrz hPre
    (sliceLenMir_allNodesOk env envFrz hPre)

end Anneal.Backend.Core.ZerocopyLayoutCanaries

end
