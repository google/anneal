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
public import Anneal.PureLift.Lens
public import Anneal.PureLift.Plan

public section

/-!
# First-Customer `zerocopy` MIR Capture-to-Gate Canaries
# (`Anneal.Backend.Core.ZerocopyCaptureCanaries`)

Decoupled Pass-1 end-to-end canaries (`0` `trusted/` edits, `0` `PureLift`
edits, `0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `sorry`,
axioms `<= {propext}`) lowering real `Trusted.MirAst.Body` models of
`google/zerocopy` arithmetic routines through `MirCaptureBridge`,
`PureLiftBridge`, and `coreFreezeRuleSpecs`:

1. **`padding_needed_for(len: usize, align: usize) -> usize` (`.eqExact`):**
   Lowers `!(len - 1) & align.unchecked_sub(1)` via `lowerMirBodyToCore .isize`,
   attaches a `CertifiedPureLiftFact` (`1 ≤ align`), and proves end-to-end
   `Anneal.MirWp.Returns` equality to `(0 -_w len) & (align -_w 1)` by `rfl`.
2. **`from_elem_count` / `[u32]` Slice-Rounding (`.refines`):** Lowers
   `!(elems.unchecked_mul(4) - 1) & 3` via `lowerMirBodyToCore .isize` and
   proves end-to-end `Anneal.MirWp.Returns` equality to constant `0` through
   `mir_capture_refines_gate` by `rfl`.
3. **`PtrInner::split_at_unchecked` `[u32]` Offset (`.eqExact`):** Lowers
   `(base + 0).unchecked_add(mid.unchecked_mul(4))` via
   `lowerMirBodyToCore .isize`, attaches two `CertifiedPureLiftFact`s
   (`mid * 4 < 2^64`, `base + mid * 4 < 2^64`), and proves end-to-end
   `Anneal.MirWp.Returns` equality to `base +_w (mid <<< 2)` by `rfl`.
4. **Five Fail-Closed Negative Controls (`rfl`):** Rejects projected places,
   external stubs, non-unsigned types, use-after-move, and use-after-
   `StorageDead`.
-/

namespace Anneal.Backend.Core.ZerocopyCaptureCanaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.PTree
open Anneal.MirWp Anneal.Backend Anneal.Backend.Core Anneal.PureLift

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

private theorem nat_lt_cases_7 {n : Nat} (h : n < 7) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by
  cases nat_lt_cases_8 (Nat.lt_trans h (by decide)) with
  | inl h0 => exact Or.inl h0
  | inr r1 =>
    cases r1 with
    | inl h1 => exact Or.inr (Or.inl h1)
    | inr r2 =>
      cases r2 with
      | inl h2 => exact Or.inr (Or.inr (Or.inl h2))
      | inr r3 =>
        cases r3 with
        | inl h3 => exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
        | inr r4 =>
          cases r4 with
          | inl h4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          | inr r5 =>
            cases r5 with
            | inl h5 =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
            | inr r6 =>
              cases r6 with
              | inl h6 =>
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
              | inr h7 =>
                rw [h7] at h
                exact False.elim (Nat.lt_irrefl 7 h)

@[expose] def usizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. `zerocopy::util::padding_needed_for(len, align)` MIR -> Gate -/

/-- `Trusted.MirAst.Body` modeling `zerocopy::util::padding_needed_for`:
`!(len.wrapping_sub(1)) & align.unchecked_sub(1)` with `StorageLive`/
`StorageDead` markers and `.move` temporaries. -/
@[expose] def paddingNeededForMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u, u]
  , identity := "zerocopy::util::padding_needed_for"
  , basicBlocks :=
      [ { statements :=
            [ .storageLive 3
            , .assign ⟨3, []⟩ (.binaryOp .sub (.copy ⟨1, []⟩) (usizeConst 1))
            , .storageLive 4
            , .assign ⟨4, []⟩ (.unaryOp .not (.move ⟨3, []⟩))
            , .storageDead 3
            , .storageLive 5
            , .assign ⟨5, []⟩
                (.binaryOp .subUnchecked (.copy ⟨2, []⟩) (usizeConst 1))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨4, []⟩) (.move ⟨5, []⟩))
            , .storageDead 5
            , .storageDead 4 ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] noncomputable def padLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize paddingNeededForMirBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem padLowered_eq :
    lowerMirBodyToCore .isize paddingNeededForMirBody = some padLowered :=
  rfl

@[expose] def padOptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 0, args := [] },          -- 8: 0
    { op := CoreOp.subWrap 64, args := [8, 0] },    -- 9: 0 -_w len
    { op := CoreOp.subWrap 64, args := [1, 5] },    -- 10: align -_w 1
    { op := CoreOp.land 64, args := [9, 10] } ]     -- 11: (0 -_w len) & (align -_w 1)

@[expose] noncomputable def padFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt padLowered padOptNodes

@[expose] def PadMirPre (env _envFrz : Nat → Nat) : Prop :=
  1 ≤ wordW 64 (env 1)

@[expose] noncomputable def padMirPureLiftEval (env : Nat → Nat) :
    EvalOutcome (FuncOut (Sum Nat (LoanId × SubPath))) :=
  evalFnValue (RefinementCanaries.canaryValAlg Nat 0)
    [⟨.byVal, .inl (wordW 64 (env 0))⟩, ⟨.byVal, .inl (wordW 64 (env 1))⟩]
    .skip
    (.use (.localSub 1 []))

theorem padMirPureLiftEval_eq (env : Nat → Nat) :
    padMirPureLiftEval env = .ok ⟨.inl (wordW 64 (env 1)), []⟩ :=
  rfl

@[expose] def padMirPureLiftPost
    (out : FuncOut (Sum Nat (LoanId × SubPath))) : Prop :=
  match out.ret with
  | .inl n => 1 ≤ n
  | .inr _ => False

theorem padMirPureLift_spec (env envFrz : Nat → Nat)
    (hPre : PadMirPre env envFrz) :
    HoldsFnSpec (padMirPureLiftEval env) padMirPureLiftPost := by
  rw [padMirPureLiftEval_eq]
  exact hPre

/-- Certified `PureLift` fact `subNoUnderflow 1 5` (`1 ≤ align`) derived from
real `Anneal.PureLift.evalFnValue` strictly via `hEv` + `hPost`. -/
@[expose] noncomputable def padMirCertifiedFact :
    CertifiedPureLiftFact padFullArena PadMirPre :=
  certifiedSubNoUnderflowOfPureLift padFullArena PadMirPre
    padMirPureLiftEval padMirPureLiftPost 1 5
    padMirPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      have h1 : evalCoreNodeWithOracle env envFrz padFullArena 1 =
          .ok (wordW 64 (env 1)) := rfl
      have h5 : evalCoreNodeWithOracle env envFrz padFullArena 5 = .ok 1 := rfl
      rw [h1] at ha; rw [h5] at hb
      injection ha with haEq; injection hb with hbEq
      rw [padMirPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← haEq, ← hbEq]
      exact hPost)

@[expose] def padMirSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.single (0, .applyRule 10 4 9 { w := 64, n0 := 0, n1 := 3, n2 := 2, n3 := 8 }))
      (.single (1, .applyRule 13 10 6 { w := 64, fIdx := 0, n0 := 1, n1 := 5 })))
    (.branch
      (.single (2, .symm 1))
      (.single (3, .congBin 7 11 0 2)))

theorem padMir_eq_check :
    verifyOpenDagGoal coreFreezeRuleSpecs padFullArena
      (buildCoreCtxTrie (certifiedFactList [padMirCertifiedFact]))
      padMirSteps padLowered.retNode 11 .eqExact = true :=
  rfl

private theorem padMir_allNodesOk (env envFrz : Nat → Nat)
    (hPre : PadMirPre env envFrz) :
    AllNodesOkBelow env envFrz padFullArena padLowered.nextId := by
  intro nid hLt
  have hB : Nat.ble 1 (wordW 64 (env 1)) = true := (nat_ble_iff _ _).2 hPre
  have h6Ok : evalCoreNodeWithOracle env envFrz padFullArena 6 =
      .ok (wordW 64 (env 1) - 1) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz padFullArena 6 1 5
      (CoreOp.subNuw 64) rfl (by decide) (by decide)]
    have h1 : evalCoreNodeWithOracle env envFrz padFullArena 1 =
        .ok (wordW 64 (env 1)) := rfl
    have h5 : evalCoreNodeWithOracle env envFrz padFullArena 5 = .ok 1 := rfl
    rw [h1, h5]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subNuw, evalCoreOp,
      withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    rw [wordW_of_lt (by decide : 1 < pow2W 64), wordW_idem, hB]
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
          | inl h4 => rw [h4]; exact ⟨_, rfl⟩
          | inr r5 =>
            cases r5 with
            | inl h5 => rw [h5]; exact ⟨_, rfl⟩
            | inr r6 =>
              cases r6 with
              | inl h6 => rw [h6]; exact ⟨_, h6Ok⟩
              | inr h7 =>
                rw [h7]
                let ⟨v4, hv4⟩ :
                    ∃ v, evalCoreNodeWithOracle env envFrz padFullArena 4 = .ok v :=
                  ⟨_, rfl⟩
                rw [evalCoreNodeWithOracle_arity2 env envFrz padFullArena 7 4 6
                  (CoreOp.land 64) rfl (by decide) (by decide), hv4, h6Ok]
                exact ⟨_, rfl⟩

/-- **End-to-End `zerocopy::util::padding_needed_for` Theorem:** For every
64-bit `len, align` with `1 ≤ word64 align`, real `Trusted.MirSemantics`
execution of `paddingNeededForMirBody` returns the exact value of optimized
Core node `11` (`(0 -_w len) & (align -_w 1)`). -/
theorem zc_mir_padding_needed_for_e2e (env envFrz : Nat → Nat)
    (hPre : PadMirPre env envFrz) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz padFullArena 11 = .ok v ∧
      Anneal.MirWp.Returns paddingNeededForMirBody
        (mirScalarArgs .isize 2 env) (mirScalarOfNat .isize v) :=
  mir_capture_eq_gate .isize paddingNeededForMirBody padLowered padOptNodes
    PadMirPre [padMirCertifiedFact] padMirSteps 11 padLowered_eq (by decide)
    padMir_eq_check env envFrz hPre (padMir_allNodesOk env envFrz hPre)

/-! ## 2. `from_elem_count` / `[u32]` Slice-Rounding MIR -> Two-Polarity Gate -/

/-- `Trusted.MirAst.Body` modeling `[u32]` slice-rounding padding
(`!(elems.unchecked_mul(4).wrapping_sub(1)) & 3`). -/
@[expose] def fromElemCountPadMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 1
  , locals := [u, u, u, u, u]
  , identity := "zerocopy::util::from_elem_count_pad_u32"
  , basicBlocks :=
      [ { statements :=
            [ .storageLive 2
            , .assign ⟨2, []⟩
                (.binaryOp .mulUnchecked (.copy ⟨1, []⟩) (usizeConst 4))
            , .storageLive 3
            , .assign ⟨3, []⟩
                (.binaryOp .sub (.move ⟨2, []⟩) (usizeConst 1))
            , .storageDead 2
            , .storageLive 4
            , .assign ⟨4, []⟩ (.unaryOp .not (.move ⟨3, []⟩))
            , .storageDead 3
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨4, []⟩) (usizeConst 3))
            , .storageDead 4 ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] noncomputable def elemPadLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize fromElemCountPadMirBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem elemPadLowered_eq :
    lowerMirBodyToCore .isize fromElemCountPadMirBody = some elemPadLowered :=
  rfl

@[expose] def elemPadOptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 0, args := [] },          -- 8: 0 (target!)
    { op := CoreOp.lit 64 2, args := [] },          -- 9: 2
    { op := CoreOp.mulWrap 64, args := [0, 1] },    -- 10: elems *_w 4
    { op := CoreOp.shl 64, args := [0, 9] },        -- 11: elems <<< 2
    { op := CoreOp.subWrap 64, args := [11, 3] },   -- 12: (elems <<< 2) -_w 1
    { op := CoreOp.bitNot 64, args := [12] },       -- 13: !((elems <<< 2) -_w 1)
    { op := CoreOp.subWrap 64, args := [8, 11] },   -- 14: 0 -_w (elems <<< 2)
    { op := CoreOp.land 64, args := [14, 6] } ]     -- 15: (0 -_w (elems <<< 2)) & 3

@[expose] noncomputable def elemPadFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt elemPadLowered elemPadOptNodes

@[expose] def ElemPadMirPre (env _envFrz : Nat → Nat) : Prop :=
  wordW 64 (env 0) * 4 < pow2W 64

@[expose] def elemPadMirSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.branch
        (.single (0, .markSafe 0))
        (.single (1, .markSafe 8)))
      (.branch
        (.single (2, .markSafe 9))
        (.single (3, .markSafe 11))))
    (.branch
      (.branch
        (.branch
          (.single (4, .applyRule 19 2 10 { w := 64, n0 := 0, n1 := 1 }))
          (.single (5, .applyRule 8 10 11 { w := 64, n0 := 0, n1 := 1, n2 := 9, imm0 := 2 })))
        (.branch
          (.single (6, .trans 4 5))
          (.single (7, .refl 3))))
      (.branch
        (.branch
          (.single (8, .congBin 4 12 6 7))
          (.single (9, .congUn 5 13 8)))
        (.branch
          (.branch
            (.single (10, .applyRule 10 13 14 { w := 64, n0 := 11, n1 := 12, n2 := 3, n3 := 8 }))
            (.single (11, .trans 9 10)))
          (.branch
            (.single (12, .refl 6))
            (.branch
              (.single (13, .congBin 7 15 11 12))
              (.branch
                (.single (14, .applyRule 20 15 8
                  { w := 64, fIdx := 14, n0 := 0, n1 := 9, n2 := 8, n3 := 6,
                    n4 := 11, imm0 := 2 }))
                (.single (15, .trans 13 14))))))))

theorem elemPadMir_refines_check :
    verifyOpenDagGoal coreFreezeRuleSpecs elemPadFullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact elemPadFullArena ElemPadMirPre))))
      elemPadMirSteps elemPadLowered.retNode 8 .refines = true :=
  rfl

private theorem elemPadMir_allNodesOk (env envFrz : Nat → Nat)
    (hPre : ElemPadMirPre env envFrz) :
    AllNodesOkBelow env envFrz elemPadFullArena elemPadLowered.nextId := by
  intro nid hLt
  have hB : Nat.blt (wordW 64 (env 0) * 4) (pow2W 64) = true :=
    (nat_blt_iff _ _).2 hPre
  have h2Ok : evalCoreNodeWithOracle env envFrz elemPadFullArena 2 =
      .ok (wordW 64 (env 0) * 4) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz elemPadFullArena 2 0 1
      (CoreOp.mulNuw 64) rfl (by decide) (by decide)]
    have h0 : evalCoreNodeWithOracle env envFrz elemPadFullArena 0 =
        .ok (wordW 64 (env 0)) := rfl
    have h1 : evalCoreNodeWithOracle env envFrz elemPadFullArena 1 = .ok 4 := rfl
    rw [h0, h1]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.mulNuw, evalCoreOp,
      withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
    rw [wordW_of_lt (by decide : 4 < pow2W 64), wordW_idem, hB]
  have h4Ok : ∃ v, evalCoreNodeWithOracle env envFrz elemPadFullArena 4 = .ok v := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz elemPadFullArena 4 2 3
      (CoreOp.subWrap 64) rfl (by decide) (by decide), h2Ok]
    exact ⟨_, rfl⟩
  have h5Ok : ∃ v, evalCoreNodeWithOracle env envFrz elemPadFullArena 5 = .ok v := by
    let ⟨v4, hv4⟩ := h4Ok
    rw [evalCoreNodeWithOracle_arity1 env envFrz elemPadFullArena 5 4
      (CoreOp.bitNot 64) rfl (by decide), hv4]
    exact ⟨_, rfl⟩
  cases nat_lt_cases_8 hLt with
  | inl h0 => rw [h0]; exact ⟨_, rfl⟩
  | inr r1 =>
    cases r1 with
    | inl h1 => rw [h1]; exact ⟨_, rfl⟩
    | inr r2 =>
      cases r2 with
      | inl h2 => rw [h2]; exact ⟨_, h2Ok⟩
      | inr r3 =>
        cases r3 with
        | inl h3 => rw [h3]; exact ⟨_, rfl⟩
        | inr r4 =>
          cases r4 with
          | inl h4 => rw [h4]; exact h4Ok
          | inr r5 =>
            cases r5 with
            | inl h5 => rw [h5]; exact h5Ok
            | inr r6 =>
              cases r6 with
              | inl h6 => rw [h6]; exact ⟨_, rfl⟩
              | inr h7 =>
                rw [h7]
                let ⟨v5, hv5⟩ := h5Ok
                rw [evalCoreNodeWithOracle_arity2 env envFrz elemPadFullArena 7 5 6
                  (CoreOp.land 64) rfl (by decide) (by decide), hv5]
                exact ⟨_, rfl⟩

/-- **End-to-End `from_elem_count` `[u32]` Slice-Rounding Theorem:** For every
`elems` with `word64 elems * 4 < 2^64`, real `Trusted.MirSemantics` execution
of `fromElemCountPadMirBody` returns constant `0` (certified via two-polarity
`mir_capture_refines_gate`). -/
theorem zc_mir_from_elem_count_pad_e2e (env envFrz : Nat → Nat)
    (hPre : ElemPadMirPre env envFrz) :
    Anneal.MirWp.Returns fromElemCountPadMirBody
      (mirScalarArgs .isize 1 env) (mirScalarOfNat .isize 0) := by
  let ⟨v, hOpt, hRet⟩ := mir_capture_refines_gate .isize fromElemCountPadMirBody elemPadLowered
    elemPadOptNodes ElemPadMirPre [] elemPadMirSteps 8 elemPadLowered_eq
    (by decide) elemPadMir_refines_check env envFrz hPre
    (elemPadMir_allNodesOk env envFrz hPre)
  have hZero :
      evalCoreNodeWithOracle env envFrz
        (extendArenaWithOpt elemPadLowered elemPadOptNodes) 8 = .ok 0 :=
    rfl
  rw [hZero] at hOpt
  injection hOpt with hv
  rw [← hv] at hRet
  exact hRet

/-! ## 3. `PtrInner::split_at_unchecked` `[u32]` Offset MIR -> Gate -/

/-- `Trusted.MirAst.Body` modeling `[u32]` byte-offset calculation in
`PtrInner::split_at_unchecked`:
`(base.wrapping_add(0)).unchecked_add(mid.unchecked_mul(4))`. -/
@[expose] def splitAtOffsetMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u]
  , identity := "zerocopy::pointer::split_at_unchecked_offset_u32"
  , basicBlocks :=
      [ { statements :=
            [ .storageLive 3
            , .assign ⟨3, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (usizeConst 0))
            , .storageLive 4
            , .assign ⟨4, []⟩
                (.binaryOp .mulUnchecked (.copy ⟨2, []⟩) (usizeConst 4))
            , .assign ⟨0, []⟩
                (.binaryOp .addUnchecked (.move ⟨3, []⟩) (.move ⟨4, []⟩))
            , .storageDead 4
            , .storageDead 3 ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] noncomputable def splitLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize splitAtOffsetMirBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem splitLowered_eq :
    lowerMirBodyToCore .isize splitAtOffsetMirBody = some splitLowered :=
  rfl

@[expose] def splitOptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 2, args := [] },          -- 7: 2
    { op := CoreOp.mulWrap 64, args := [1, 4] },    -- 8: mid *_w 4
    { op := CoreOp.shl 64, args := [1, 7] },        -- 9: mid <<< 2
    { op := CoreOp.addWrap 64, args := [3, 5] },    -- 10: (base +_w 0) +_w (mid *_nuw 4)
    { op := CoreOp.addWrap 64, args := [0, 9] } ]   -- 11: base +_w (mid <<< 2)

@[expose] noncomputable def splitFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt splitLowered splitOptNodes

@[expose] def SplitMirPre (env _envFrz : Nat → Nat) : Prop :=
  wordW 64 (env 1) * 4 < pow2W 64 ∧
  wordW 64 (env 0) + wordW 64 (env 1) * 4 < pow2W 64

@[expose] noncomputable def splitMirPureLiftEval (env : Nat → Nat) :
    EvalOutcome (FuncOut (Sum (Nat × Nat) (LoanId × SubPath))) :=
  evalFnValue (RefinementCanaries.canaryValAlg (Nat × Nat) (0, 0))
    [⟨.byVal, .inl (wordW 64 (env 0), wordW 64 (env 1))⟩]
    .skip
    (.use (.localSub 0 []))

theorem splitMirPureLiftEval_eq (env : Nat → Nat) :
    splitMirPureLiftEval env =
      .ok ⟨.inl (wordW 64 (env 0), wordW 64 (env 1)), []⟩ :=
  rfl

@[expose] def splitMirPureLiftPost
    (out : FuncOut (Sum (Nat × Nat) (LoanId × SubPath))) : Prop :=
  match out.ret with
  | .inl p => p.2 * 4 < pow2W 64 ∧ p.1 + p.2 * 4 < pow2W 64
  | .inr _ => False

theorem splitMirPureLift_spec (env envFrz : Nat → Nat)
    (hPre : SplitMirPre env envFrz) :
    HoldsFnSpec (splitMirPureLiftEval env) splitMirPureLiftPost := by
  rw [splitMirPureLiftEval_eq]
  exact hPre

private theorem splitNode3_eq (env envFrz : Nat → Nat) :
    evalCoreNodeWithOracle env envFrz splitFullArena 3 =
      .ok (wordW 64 (env 0)) := by
  rw [evalCoreNodeWithOracle_arity2 env envFrz splitFullArena 3 0 2
    (CoreOp.addWrap 64) rfl (by decide) (by decide)]
  have h0 : evalCoreNodeWithOracle env envFrz splitFullArena 0 =
      .ok (wordW 64 (env 0)) := rfl
  have h2 : evalCoreNodeWithOracle env envFrz splitFullArena 2 = .ok 0 := rfl
  rw [h0, h2]
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addWrap, evalCoreOp,
    withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
  rw [wordW_of_lt (by decide : 0 < pow2W 64), wordW_idem, Nat.add_zero,
    wordW_idem]

private theorem splitNode5_eq (env envFrz : Nat → Nat)
    (hMul : wordW 64 (env 1) * 4 < pow2W 64) :
    evalCoreNodeWithOracle env envFrz splitFullArena 5 =
      .ok (wordW 64 (env 1) * 4) := by
  rw [evalCoreNodeWithOracle_arity2 env envFrz splitFullArena 5 1 4
    (CoreOp.mulNuw 64) rfl (by decide) (by decide)]
  have h1 : evalCoreNodeWithOracle env envFrz splitFullArena 1 =
      .ok (wordW 64 (env 1)) := rfl
  have h4 : evalCoreNodeWithOracle env envFrz splitFullArena 4 = .ok 4 := rfl
  rw [h1, h4]
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.mulNuw, evalCoreOp,
    withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
  rw [wordW_of_lt (by decide : 4 < pow2W 64), wordW_idem,
    (nat_blt_iff _ _).2 hMul]

@[expose] noncomputable def splitMulNoOvFact :
    CertifiedPureLiftFact splitFullArena SplitMirPre :=
  certifiedMulNoOverflowOfPureLift splitFullArena SplitMirPre
    splitMirPureLiftEval splitMirPureLiftPost 64 1 4
    splitMirPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      have h1 : evalCoreNodeWithOracle env envFrz splitFullArena 1 =
          .ok (wordW 64 (env 1)) := rfl
      have h4 : evalCoreNodeWithOracle env envFrz splitFullArena 4 = .ok 4 := rfl
      rw [h1] at ha; rw [h4] at hb
      injection ha with haEq; injection hb with hbEq
      rw [splitMirPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← haEq, ← hbEq]
      exact hPost.1)

@[expose] noncomputable def splitAddNoOvFact :
    CertifiedPureLiftFact splitFullArena SplitMirPre :=
  certifiedAddNoOverflowOfPureLift splitFullArena SplitMirPre
    splitMirPureLiftEval splitMirPureLiftPost 64 3 5
    splitMirPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      rw [splitMirPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      have h3 := splitNode3_eq env envFrz
      have h5 := splitNode5_eq env envFrz hPost.1
      rw [h3] at ha; rw [h5] at hb
      injection ha with haEq; injection hb with hbEq
      rw [← haEq, ← hbEq]
      exact hPost.2)

@[expose] def splitMirSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.branch
        (.single (0, .applyRule 0 3 0 { w := 64, n0 := 0, n1 := 2 }))
        (.single (1, .applyRule 14 8 5 { w := 64, fIdx := 0, n0 := 1, n1 := 4 })))
      (.branch
        (.single (2, .symm 1))
        (.single (3, .applyRule 8 8 9 { w := 64, n0 := 1, n1 := 4, n2 := 7, imm0 := 2 }))))
    (.branch
      (.branch
        (.single (4, .trans 2 3))
        (.single (5, .applyRule 12 10 6 { w := 64, fIdx := 1, n0 := 3, n1 := 5 })))
      (.branch
        (.single (6, .symm 5))
        (.branch
          (.single (7, .congBin 10 11 0 4))
          (.single (8, .trans 6 7)))))

theorem splitMir_eq_check :
    verifyOpenDagGoal coreFreezeRuleSpecs splitFullArena
      (buildCoreCtxTrie (certifiedFactList [splitMulNoOvFact, splitAddNoOvFact]))
      splitMirSteps splitLowered.retNode 11 .eqExact = true :=
  rfl

private theorem splitMir_allNodesOk (env envFrz : Nat → Nat)
    (hPre : SplitMirPre env envFrz) :
    AllNodesOkBelow env envFrz splitFullArena splitLowered.nextId := by
  intro nid hLt
  have h3 := splitNode3_eq env envFrz
  have h5 := splitNode5_eq env envFrz hPre.1
  have hB2 : Nat.blt (wordW 64 (env 0) + wordW 64 (env 1) * 4) (pow2W 64) = true :=
    (nat_blt_iff _ _).2 hPre.2
  cases nat_lt_cases_7 hLt with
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
          | inl h4 => rw [h4]; exact ⟨_, rfl⟩
          | inr r5 =>
            cases r5 with
            | inl h5n => rw [h5n]; exact ⟨_, h5⟩
            | inr h6 =>
              rw [h6]
              rw [evalCoreNodeWithOracle_arity2 env envFrz splitFullArena 6 3 5
                (CoreOp.addNuw 64) rfl (by decide) (by decide), h3, h5]
              dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addNuw,
                evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2,
                ValOutcome.bind, evalArithAtomW]
              rw [wordW_of_lt hPre.1, wordW_idem, hB2]
              exact ⟨_, rfl⟩

/-- **End-to-End `PtrInner::split_at_unchecked` `[u32]` Offset Theorem:** For
every `base, mid` satisfying `word64 mid * 4 < 2^64` and
`word64 base + word64 mid * 4 < 2^64`, real `Trusted.MirSemantics` execution of
`splitAtOffsetMirBody` returns `base +_w (mid <<< 2)`. -/
theorem zc_mir_split_at_unchecked_offset_e2e (env envFrz : Nat → Nat)
    (hPre : SplitMirPre env envFrz) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz splitFullArena 11 = .ok v ∧
      Anneal.MirWp.Returns splitAtOffsetMirBody
        (mirScalarArgs .isize 2 env) (mirScalarOfNat .isize v) :=
  mir_capture_eq_gate .isize splitAtOffsetMirBody splitLowered splitOptNodes
    SplitMirPre [splitMulNoOvFact, splitAddNoOvFact] splitMirSteps 11
    splitLowered_eq (by decide) splitMir_eq_check env envFrz hPre
    (splitMir_allNodesOk env envFrz hPre)

/-! ## 4. Five Fail-Closed Lowering Negative Controls (`rfl`) -/

/-- Negative control 1: projected destination places fail closed (`none`). -/
theorem neg_projected_place_rejected :
    lowerMirBodyToCore .isize
      { argumentCount := 1
      , locals := [.int .isize false, .int .isize false]
      , basicBlocks :=
          [ { statements :=
                [ .assign ⟨0, [.deref]⟩ (.use (.copy ⟨1, []⟩)) ]
            , terminator := .return_ } ] } = none :=
  rfl

/-- Negative control 2: external stub bodies fail closed (`none`). -/
theorem neg_external_stub_rejected :
    lowerMirBodyToCore .isize
      { argumentCount := 1
      , locals := [.int .isize false, .int .isize false]
      , isExternal := true
      , basicBlocks :=
          [ { statements := [ .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩)) ]
            , terminator := .return_ } ] } = none :=
  rfl

/-- Negative control 3: signed/mismatched local types fail closed (`none`). -/
theorem neg_signed_type_rejected :
    lowerMirBodyToCore .isize
      { argumentCount := 1
      , locals := [.int .isize true, .int .isize true]
      , basicBlocks :=
          [ { statements := [ .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩)) ]
            , terminator := .return_ } ] } = none :=
  rfl

/-- Negative control 4: use-after-move fails closed (`none`). -/
theorem neg_use_after_move_rejected :
    lowerMirBodyToCore .isize
      { argumentCount := 1
      , locals := [.int .isize false, .int .isize false, .int .isize false]
      , basicBlocks :=
          [ { statements :=
                [ .assign ⟨2, []⟩ (.use (.move ⟨1, []⟩))
                , .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩)) ]
            , terminator := .return_ } ] } = none :=
  rfl

/-- Negative control 5: reading a `StorageDead` local fails closed (`none`). -/
theorem neg_use_after_storage_dead_rejected :
    lowerMirBodyToCore .isize
      { argumentCount := 1
      , locals := [.int .isize false, .int .isize false]
      , basicBlocks :=
          [ { statements :=
                [ .storageDead 1
                , .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩)) ]
            , terminator := .return_ } ] } = none :=
  rfl

end Anneal.Backend.Core.ZerocopyCaptureCanaries

end
