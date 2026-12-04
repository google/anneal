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
public import Anneal.PTree
public import Anneal.Backend.Rules
public import Anneal.Backend.CtxFact
public import Anneal.Backend.TreeCert.Data
public import Anneal.Backend.Core
public import Anneal.PureLift.Lens
public import Anneal.PureLift.Plan

public section

/-!
# Decoupled Canaries for `FreezeOracle` and `PureLiftBridge`
# (`Anneal.Backend.Core.RefinementCanaries`)

Zero-TCB Pass-1 positive and negative canaries (`0` `._unsafe_rec`,
`0` `_sparseCasesOn`, `0` `sorry`, axioms `<= {propext}`) exercising:

1. **`PureLiftBridge` via `Anneal.PureLift.evalFnValue`:**
   For `padding_needed_for`, evaluates a real `Anneal.PureLift.evalFnValue`
   plan (`padAlignFnEval`) over a lawful `ValAlgebra` (`canaryValAlg`),
   exporting its `HoldsFnSpec` postcondition (`1 ≤ align`) into
   `CertifiedPureLiftFact` (strictly via `hEv` + `hPost`) and promoting
   `!(len -_w 1) & (align -_nuw 1)` to `(0 -_w len) & (align -_w 1)`.
2. **Oracle-Observable Poison-Capable Freeze Canaries (`poisonFreezeArena`):**
   Exercises `CoreOp.freezeTagged` over a poison-capable `CoreOp.addNuw 64`
   operand, proving that `evalCoreNodeWithOracle` directly observes `envFrz 7`,
   `freshenCoreArenaFreeze 100` observes `envFrz 107`, and `commitFreezeArena`
   with `commitFreezeOracle 7 42` returns `.ok 42`.
3. **Two-Polarity `CoreRefinesProp`, Tag Distinctness & Trap-Hoisted Arena:**
   Verifies slice-rounding + `insertFreeze` / `freezeIdemp` / `freezeDefinedLit`
   / `freezeDefinedVar` by `rfl`, checks `checkFreezeTagsDistinct`, and proves
   `AllNodesTrapFree freezeCanaryArena` -> `NoTrapOrUB` alongside a trapping
   arena witness showing `AllNodesTrapFree` is necessary.
4. **Six Non-Vacuous Negative Controls (`rfl` + Paired Positives / Witnesses):**
   Each negative control pairs its `= false := rfl` rejection with an accepted
   prefix or positive twin and a semantic separation witness.
-/

namespace Anneal.Backend.Core.RefinementCanaries

open Anneal.InitLemmas Anneal.PTree Anneal.Backend Anneal.Backend.Core
  Anneal.PureLift

@[expose] def buildCoreArena (nodes : List CoreNode) : IdxTrie CoreNode :=
  (List.foldl
    (fun (st : Nat × IdxTrie CoreNode) nd =>
      (st.1 + 1, idxTrieSet st.2 st.1 nd))
    (0, .leaf) nodes).2

/-! ## 1. `PureLiftBridge` Canary via `Anneal.PureLift.evalFnValue` -/

/-- Minimal lawful `ValAlgebra` over `Sum α (LoanId × SubPath)` for running
real `Anneal.PureLift.evalFnValue` plans without importing test fixtures. -/
@[expose] def canaryValAlg (α : Type) (d : α) :
    ValAlgebra (Sum α (LoanId × SubPath)) where
  defaultVal := .inl d
  asBool := fun _ => some true
  zipVal := fun _ vt _ => vt
  projectBranchVal := fun _ _ v => v
  projectBranchVal_concrete := fun _ _ _ _ _ => rfl
  projectBranchVal_zip_true := fun _ _ _ h => nomatch h
  projectBranchVal_zip_false := fun _ _ _ h => nomatch h
  getField := fun _ _ => none
  setField := fun _ _ _ => none
  getField_setField := fun _ _ _ h => nomatch h
  setField_getField := fun _ _ _ _ h => nomatch h
  setField_setField := fun _ _ _ _ _ h => nomatch h
  getField_setField_other := fun _ _ _ _ _ _ h => nomatch h
  setField_setField_comm := fun _ _ _ _ _ _ _ _ h => nomatch h
  encodeRef := fun lid path => .inr (lid, path)
  decodeRef := fun v =>
    match v with
    | .inl _ => none
    | .inr r => some r
  decodeRef_encodeRef := fun _ _ => rfl
  decodeRef_encodeSharedRef := fun _ _ => rfl
  decodeRef_getField := fun _ _ _ _ => rfl
  branchSplit := fun _ => none
  decodeRef_branchSplit := fun _ _ _ => rfl
  branchSplit_zipVal := fun _ _ _ h => nomatch h
  sameCond := fun _ _ => false
  sameCond_eq := fun _ _ h => nomatch h
  remapRefInVal := fun oldLid newLid v =>
    match v with
    | .inl a => .inl a
    | .inr r => .inr (if r.1 == oldLid then newLid else r.1, r.2)
  decodeRef_remapRefInVal := fun _ _ v => by cases v <;> rfl
  getField_remapRefInVal := fun _ _ _ v => by cases v <;> rfl
  branchSplit_remapRefInVal := fun _ _ _ => rfl
  remapRefInVal_leaf := fun _ _ v hDec _ _ => by
    cases v with
    | inl _ => rfl
    | inr _ => nomatch hDec
  sizeBound := fun _ => 0
  getField_lt_sizeBound := fun _ _ _ h => nomatch h
  sameAggregateShape := fun _ _ => false
  sameAggregateShape_ext := fun _ _ h => nomatch h
  sameAggregateShape_setField := fun _ _ _ _ _ _ h => nomatch h

/-- Pure 64-bit arena modeling `padding_needed_for(len, align)` after
trap hoisting:
- `0`: `var 0` (`len`)
- `1`: `var 1` (`align`)
- `2`: `lit 0`
- `3`: `lit 1`
- `4`: `len -_w 1`
- `5`: `!(len -_w 1)`
- `6`: `0 -_w len`
- `7`: `align -_nuw 1`
- `8`: `align -_w 1`
- `9`: `!(len -_w 1) & (align -_nuw 1)` (`src`)
- `10`: `(0 -_w len) & (align -_w 1)` (`tgt`) -/
@[expose] def padBridgeArena : IdxTrie CoreNode :=
  buildCoreArena
    [ { op := CoreOp.var 64 0, args := [] },          -- 0: len
      { op := CoreOp.var 64 1, args := [] },          -- 1: align
      { op := CoreOp.lit 64 0, args := [] },          -- 2: 0
      { op := CoreOp.lit 64 1, args := [] },          -- 3: 1
      { op := CoreOp.subWrap 64, args := [0, 3] },    -- 4: len -_w 1
      { op := CoreOp.bitNot 64, args := [4] },        -- 5: !(len -_w 1)
      { op := CoreOp.subWrap 64, args := [2, 0] },    -- 6: 0 -_w len
      { op := CoreOp.subNuw 64, args := [1, 3] },     -- 7: align -_nuw 1
      { op := CoreOp.subWrap 64, args := [1, 3] },    -- 8: align -_w 1
      { op := CoreOp.land 64, args := [5, 7] },       -- 9: src
      { op := CoreOp.land 64, args := [6, 8] } ]      -- 10: tgt

/-- Precondition modeling `NonZeroUsize` alignment (`1 ≤ word64 (env 1)`). -/
@[expose] def PadAlignPre (env _envFrz : Nat → Nat) : Prop :=
  1 ≤ wordW 64 (env 1)

/-- Real `Anneal.PureLift.evalFnValue` plan taking `(len, align)` by value and
returning `align` (`localSub 1 []`). -/
@[expose] noncomputable def padAlignFnEval (env : Nat → Nat) :
    EvalOutcome (FuncOut (Sum Nat (LoanId × SubPath))) :=
  evalFnValue (canaryValAlg Nat 0)
    [⟨.byVal, .inl (wordW 64 (env 0))⟩, ⟨.byVal, .inl (wordW 64 (env 1))⟩]
    .skip
    (.use (.localSub 1 []))

theorem padAlignFnEval_eq (env : Nat → Nat) :
    padAlignFnEval env = .ok ⟨.inl (wordW 64 (env 1)), []⟩ :=
  rfl

@[expose] def padAlignPost
    (out : FuncOut (Sum Nat (LoanId × SubPath))) : Prop :=
  match out.ret with
  | .inl n => 1 ≤ n
  | .inr _ => False

theorem padAlignPureLift_spec (env envFrz : Nat → Nat)
    (hPre : PadAlignPre env envFrz) :
    HoldsFnSpec (padAlignFnEval env) padAlignPost := by
  rw [padAlignFnEval_eq]
  exact hPre

/-- Certified `PureLift` fact exporting `subNoUnderflow 1 3` (`1 ≤ align`)
from `Anneal.PureLift.evalFnValue` strictly via `hEv` and `hPost`. -/
@[expose] noncomputable def padAlignCertifiedFact :
    CertifiedPureLiftFact padBridgeArena PadAlignPre :=
  certifiedSubNoUnderflowOfPureLift padBridgeArena PadAlignPre
    padAlignFnEval padAlignPost 1 3
    padAlignPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      have h1 : evalCoreNodeWithOracle env envFrz padBridgeArena 1 =
          .ok (wordW 64 (env 1)) := rfl
      have h3 : evalCoreNodeWithOracle env envFrz padBridgeArena 3 =
          .ok 1 := rfl
      rw [h1] at ha
      rw [h3] at hb
      injection ha with haEq
      injection hb with hbEq
      rw [padAlignFnEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← haEq, ← hbEq]
      exact hPost)

@[expose] def padBridgeSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.single (0, .applyRule 10 5 6 { w := 64, n0 := 0, n1 := 4, n2 := 3, n3 := 2 }))
      (.single (1, .applyRule 13 8 7 { w := 64, fIdx := 0, n0 := 1, n1 := 3 })))
    (.branch
      (.single (2, .symm 1))
      (.single (3, .congBin 9 10 0 2)))

theorem padBridge_eq_check :
    verifyOpenDagGoal coreFreezeRuleSpecs padBridgeArena
      (buildCoreCtxTrie (certifiedFactList [padAlignCertifiedFact]))
      padBridgeSteps 9 10 .eqExact = true :=
  rfl

/-- End-to-end `PureLiftBridge` contextual equality promotion receipt for
`padding_needed_for`: exact equality (`=`) across all `(env, envFrz)` with
`1 ≤ word64 (env 1)`. -/
theorem padBridge_contextual_eq_sound (env envFrz : Nat → Nat)
    (hPre : PadAlignPre env envFrz) :
    evalCoreNodeWithOracle env envFrz padBridgeArena 9 =
      evalCoreNodeWithOracle env envFrz padBridgeArena 10 :=
  pureLift_contextual_eq_promotion [padAlignCertifiedFact] padBridgeSteps 9 10
    padBridge_eq_check env envFrz hPre

/-! ## 2. Oracle-Observable Poison-Capable Freeze Canaries -/

/-- Arena with a genuinely poison-capable `addNuw 64` operand under
`freezeTagged 64 7`:
- `0`: `var 0`
- `1`: `var 1`
- `2`: `addNuw 64 [0, 1]` (returns `.poison` when `v0 + v1 >= 2^64`)
- `3`: `freezeTagged 64 7 [2]` (reads `envFrz 7` when node 2 is `.poison`) -/
@[expose] def poisonFreezeArena : IdxTrie CoreNode :=
  buildCoreArena
    [ { op := CoreOp.var 64 0, args := [] },             -- 0: x
      { op := CoreOp.var 64 1, args := [] },             -- 1: y
      { op := CoreOp.addNuw 64, args := [0, 1] },        -- 2: x +_nuw y
      { op := CoreOp.freezeTagged 64 7, args := [2] } ]  -- 3: frz#7(x +_nuw y)

/-- Concrete overflowing environment (`env 0 = 2^64 - 1`, `env 1 = 1`). -/
@[expose] def overflowEnv : Nat → Nat
  | 0 => maskW 64
  | 1 => 1
  | _ => 0

theorem poisonFreeze_insert_refines_check :
    verifyOpenDagGoal coreFreezeRuleSpecs poisonFreezeArena .leaf
      (.single (0, .applyRule 21 2 3 { w := 64 })) 2 3 .refines = true :=
  rfl

/-- Oracle-observable node evaluation: on `overflowEnv`, node 2 is `.poison`
and node 3 directly observes `wordW 64 (envFrz 7)`. -/
theorem poisonFreeze_observes_oracle (envFrz : Nat → Nat) :
    evalCoreNodeWithOracle overflowEnv envFrz poisonFreezeArena 2 = .poison ∧
    evalCoreNodeWithOracle overflowEnv envFrz poisonFreezeArena 3 =
      .ok (wordW 64 (envFrz 7)) := by
  have hG0 :
      idxTrieGet (idxTrieMap17 (resolveFreezeNode envFrz) poisonFreezeArena) 0 =
      some ({ op := CoreOp.var 64 0, args := [] } : CoreNode) := by
    rw [idxTrieGet_map17]; rfl
  have hG1 :
      idxTrieGet (idxTrieMap17 (resolveFreezeNode envFrz) poisonFreezeArena) 1 =
      some ({ op := CoreOp.var 64 1, args := [] } : CoreNode) := by
    rw [idxTrieGet_map17]; rfl
  have hG2 :
      idxTrieGet (idxTrieMap17 (resolveFreezeNode envFrz) poisonFreezeArena) 2 =
      some ({ op := CoreOp.addNuw 64, args := [0, 1] } : CoreNode) := by
    rw [idxTrieGet_map17]; rfl
  have hG3 :
      idxTrieGet (idxTrieMap17 (resolveFreezeNode envFrz) poisonFreezeArena) 3 =
      some ({ op := CoreOp.freeze 64 (envFrz 7), args := [2] } : CoreNode) := by
    rw [idxTrieGet_map17]; rfl
  have hE0 : evalCoreOp overflowEnv (CoreOp.var 64 0) [] =
      ValOutcome.ok (wordW 64 (maskW 64)) := rfl
  have hE1 : evalCoreOp overflowEnv (CoreOp.var 64 1) [] =
      ValOutcome.ok (wordW 64 1) := rfl
  have hE2 : ∀ x y, evalCoreOp overflowEnv (CoreOp.addNuw 64) [x, y] =
      evalBinaryW 64 (fun a b =>
        match Nat.blt (a + b) (pow2W 64) with
        | true => .ok (a + b)
        | false => .poison) x y := fun _ _ => rfl
  have hE3 : ∀ x, evalCoreOp overflowEnv (CoreOp.freeze 64 (envFrz 7)) [x] =
      evalFreezeW 64 (envFrz 7) x := fun _ => rfl
  have h2 : evalCoreNodeWithOracle overflowEnv envFrz poisonFreezeArena 2 =
      .poison := by
    dsimp only [evalCoreNodeWithOracle, evalCoreNode, resolveFreezeArena]
    rw [evalCoreNodeFuel_step, hG2]
    dsimp only
    have hBlt : (Nat.blt 0 2 && Nat.blt 1 2) = true := rfl
    rw [hBlt]
    dsimp only
    rw [evalCoreNodeFuel_step, hG0]
    dsimp only
    rw [hE0, evalCoreNodeFuel_step, hG1]
    dsimp only
    rw [hE1, hE2]
    dsimp only [evalBinaryW, ValOutcome.seq2, ValOutcome.bind]
    rw [wordW_idem, wordW_idem, wordW_of_lt (maskW_lt 64),
      wordW_of_lt (nat_two_pow_lt_of_lt (by decide : 0 < 64))]
    dsimp only [maskW]
    rw [nat_sub_add_cancel (pow2W_pos 64),
      (nat_blt_false_iff (pow2W 64) (pow2W 64)).mpr (Nat.le_refl _)]
  refine ⟨h2, ?_⟩
  dsimp only [evalCoreNodeWithOracle, evalCoreNode, resolveFreezeArena]
  rw [evalCoreNodeFuel_step, hG3]
  dsimp only
  have hBlt3 : Nat.blt 2 3 = true := rfl
  rw [hBlt3]
  dsimp only
  have h2' : evalCoreNodeFuel overflowEnv
      (idxTrieMap17 (resolveFreezeNode envFrz) poisonFreezeArena) 3 2 =
      .poison := h2
  rw [h2', hE3]
  rfl

/-- Whole-arena tag shifting (`offset := 100`) observably shifts the oracle
lookup at node 3 from `envFrz 7` to `envFrz 107`. -/
theorem poisonFreeze_freshen_observes_shifted (envFrz : Nat → Nat) :
    evalCoreNodeWithOracle overflowEnv envFrz
      (freshenCoreArenaFreeze 100 poisonFreezeArena) 3 =
      .ok (wordW 64 (envFrz 107)) := by
  rw [evalCoreNodeWithOracle_freshen]
  exact (poisonFreeze_observes_oracle (fun t => envFrz (t + 100))).2

/-- Concrete-arena freeze commitment (`commitFreezeOracle 7 42 envFrz`)
observably commits node 3 under plain `evalCoreNode` to `.ok 42`. -/
theorem poisonFreeze_commit_observes_42 (envFrz : Nat → Nat) :
    evalCoreNode overflowEnv
      (commitFreezeArena (commitFreezeOracle 7 42 envFrz) poisonFreezeArena) 3 =
      .ok 42 := by
  rw [evalCoreNode_commitFreezeArena]
  have hObs :=
    (poisonFreeze_observes_oracle (commitFreezeOracle 7 42 envFrz)).2
  have h42 : 42 < pow2W 64 :=
    Nat.lt_trans (by decide : 42 < pow2W 6)
      (nat_two_pow_lt_of_lt (by decide : 6 < 64))
  change evalCoreNodeWithOracle overflowEnv
      (commitFreezeOracle 7 42 envFrz) poisonFreezeArena 3 =
      .ok (wordW 64 42) at hObs
  rw [wordW_of_lt h42] at hObs
  exact hObs

/-! ## 3. `FreezeId` Rule Pack, Tag Distinctness & Trap-Hoisted Invariant -/

/-- Arena exercising `specNegShlMaskZero` (`from_elem_count` / `[u32]`
alignment rounding), `specInsertFreeze`, `specFreezeIdemp`,
`specFreezeDefinedLit`, and `specFreezeDefinedVar`. -/
@[expose] def freezeCanaryArena : IdxTrie CoreNode :=
  buildCoreArena
    [ { op := CoreOp.var 64 0, args := [] },             -- 0: elems
      { op := CoreOp.lit 64 0, args := [] },             -- 1: 0
      { op := CoreOp.lit 64 2, args := [] },             -- 2: 2
      { op := CoreOp.lit 64 3, args := [] },             -- 3: 3
      { op := CoreOp.lit 64 4, args := [] },             -- 4: 4
      { op := CoreOp.shl 64, args := [0, 2] },           -- 5: elems <<< 2
      { op := CoreOp.subWrap 64, args := [1, 5] },       -- 6: 0 -_w (elems <<< 2)
      { op := CoreOp.land 64, args := [6, 3] },          -- 7: pad4
      { op := CoreOp.addWrap 64, args := [5, 7] },       -- 8: src_round
      { op := CoreOp.addWrap 64, args := [5, 1] },       -- 9: (elems <<< 2) +_w 0
      { op := CoreOp.freezeTagged 64 7, args := [5] },   -- 10: frz#7(elems <<< 2)
      { op := CoreOp.freezeTagged 64 9, args := [10] },  -- 11: frz#9(frz#7(...))
      { op := CoreOp.freezeTagged 64 5, args := [4] },   -- 12: frz#5(lit 4)
      { op := CoreOp.freezeTagged 64 6, args := [0] } ]  -- 13: frz#6(var 0)

theorem freezeCanaryArena_tags_distinct :
    checkFreezeTagsDistinct freezeCanaryArena = true :=
  rfl

@[expose] def sliceRoundFreezeSteps :
    BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.branch
        (.single (0, .markSafe 0))
        (.single (1, .markSafe 1)))
      (.branch
        (.single (2, .markSafe 2))
        (.single (3, .markSafe 5))))
    (.branch
      (.branch
        (.single (4, .refl 5))
        (.single (5, .applyRule 20 7 1
          { w := 64, fIdx := 6, n0 := 0, n1 := 2, n2 := 1, n3 := 3,
            n4 := 5, imm0 := 2 })))
      (.branch
        (.single (6, .congBin 8 9 4 5))
        (.branch
          (.single (7, .applyRule 0 9 5 { w := 64, n0 := 5, n1 := 1 }))
          (.branch
            (.single (8, .trans 6 7))
            (.branch
              (.single (9, .applyRule 21 5 10 { w := 64 }))
              (.single (10, .trans 8 9)))))))

theorem sliceRoundFreeze_check :
    verifyOpenDagGoal coreFreezeRuleSpecs freezeCanaryArena .leaf
      sliceRoundFreezeSteps 8 10 .refines = true :=
  rfl

/-- `CoreRefinesProp`-shielded theorem proving slice-rounding + `insertFreeze`
under every demonic oracle `envFrz`. -/
theorem sliceRoundFreeze_sound (env envFrz : Nat → Nat) :
    CoreRefinesProp
      (evalCoreNodeWithOracle env envFrz freezeCanaryArena 8)
      (evalCoreNodeWithOracle env envFrz freezeCanaryArena 10) :=
  verifyCoreFreezeGoal_sound_refines env envFrz freezeCanaryArena .leaf
    sliceRoundFreezeSteps 8 10
    (coreCtxLeaf_holds env (resolveFreezeArena envFrz freezeCanaryArena))
    sliceRoundFreeze_check

theorem freezeIdemp_check :
    verifyOpenDagGoal coreFreezeRuleSpecs freezeCanaryArena .leaf
      (.single (0, .applyRule 22 11 10 { w := 64, n0 := 5 }))
      11 10 .eqExact = true :=
  rfl

theorem freezeIdemp_canary_sound (env envFrz : Nat → Nat) :
    evalCoreNodeWithOracle env envFrz freezeCanaryArena 11 =
      evalCoreNodeWithOracle env envFrz freezeCanaryArena 10 :=
  verifyCoreFreezeGoal_sound env envFrz freezeCanaryArena .leaf
    (.single (0, .applyRule 22 11 10 { w := 64, n0 := 5 })) 11 10 .eqExact
    (coreCtxLeaf_holds env (resolveFreezeArena envFrz freezeCanaryArena))
    freezeIdemp_check

theorem freezeDefinedLit_check :
    verifyOpenDagGoal coreFreezeRuleSpecs freezeCanaryArena .leaf
      (.single (0, .applyRule 23 12 4 { w := 64, imm0 := 4 }))
      12 4 .eqExact = true :=
  rfl

theorem freezeDefinedVar_check :
    verifyOpenDagGoal coreFreezeRuleSpecs freezeCanaryArena .leaf
      (.single (0, .applyRule 24 13 0 { w := 64, imm0 := 0 }))
      13 0 .eqExact = true :=
  rfl

theorem freezeTagFreshen_refines_canary (env envFrz : Nat → Nat) :
    ValOutcome.Refines
      (evalCoreNodeWithOracle env envFrz
        (freshenCoreArenaFreeze 100 freezeCanaryArena) 8)
      (evalCoreNodeWithOracle env envFrz
        (freshenCoreArenaFreeze 100 freezeCanaryArena) 10) :=
  evalCoreNodeWithOracle_freshen_refines_of_univ 100
    (fun f => (sliceRoundFreeze_sound env f).elim) envFrz

theorem freezeSingleDefCommit_canary (env envFrz : Nat → Nat) :
    ValOutcome.Refines
      (evalCoreNode env
        (commitFreezeArena (commitFreezeOracle 7 42 envFrz) freezeCanaryArena) 8)
      (evalCoreNode env
        (commitFreezeArena (commitFreezeOracle 7 42 envFrz) freezeCanaryArena)
        10) :=
  commitFreezeArena_refines_of_univ
    (fun f => (sliceRoundFreeze_sound env f).elim)
    (commitFreezeOracle 7 42 envFrz)

private theorem buildCoreArena_allTrapFree_aux :
    ∀ (nodes : List CoreNode) (idx : Nat) (acc : IdxTrie CoreNode),
      List.foldr (fun nd p => nd.op.isTrapFree = true ∧ p) True nodes →
      AllNodesTrapFree acc →
      AllNodesTrapFree
        (List.foldl (fun (st : Nat × IdxTrie CoreNode) nd =>
          (st.1 + 1, idxTrieSet st.2 st.1 nd)) (idx, acc) nodes).2
  | [], _, _, _, hAcc => hAcc
  | nd :: rest, idx, acc, hAll, hAcc => by
    dsimp only [List.foldr] at hAll
    dsimp only [List.foldl]
    apply buildCoreArena_allTrapFree_aux rest (idx + 1) (idxTrieSet acc idx nd)
      hAll.2
    intro nid d hGet
    cases rawTreeGetFuel_set_cases 17 acc (idxToPos16 idx) (idxToPos16 nid)
        nd d hGet with
    | inl hEq => rw [hEq]; exact hAll.1
    | inr hOld => exact hAcc nid d hOld

/-- Trap-hoisted arena canary: every node in `freezeCanaryArena` satisfies
`isTrapFree = true`, so `evalCoreNodeWithOracle` never traps or hits UB. -/
theorem freezeCanaryArena_allTrapFree : AllNodesTrapFree freezeCanaryArena := by
  apply buildCoreArena_allTrapFree_aux
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, True.intro⟩
  · intro nid d hGet
    rw [idxTrieGet_leaf] at hGet
    nomatch hGet

theorem freezeCanaryArena_noTrapOrUB (env envFrz : Nat → Nat) (nid : Nat) :
    (evalCoreNodeWithOracle env envFrz freezeCanaryArena nid).NoTrapOrUB :=
  evalCoreNodeWithOracle_noTrapOrUB env envFrz freezeCanaryArena
    freezeCanaryArena_allTrapFree nid

/-! ## 4. Six Non-Vacuous Negative Controls (Paired Prefixes & Witnesses) -/

/-- Arena for negative controls plus positive same-tag freeze twin (`9 = 11`):
- `0`: `var 0`
- `1`: `lit 0`
- `2`: `lit 4`
- `3`: `lit 2`
- `4`: `v0 * 4`
- `5`: `v0 <<< 2`
- `6`: `v0 & 0`
- `7`: `freezeTagged 64 0 (v0 & 0)`
- `8`: `freezeTagged 64 0 (lit 0)`
- `9`: `freezeTagged 64 0 (v0 * 4)`
- `10`: `freezeTagged 64 1 (v0 <<< 2)` (mismatched `FreezeId`: `1` vs `0`)
- `11`: `freezeTagged 64 0 (v0 <<< 2)` (matching `FreezeId`: positive twin!) -/
@[expose] def negFreezeArena : IdxTrie CoreNode :=
  buildCoreArena
    [ { op := CoreOp.var 64 0, args := [] },             -- 0: v0
      { op := CoreOp.lit 64 0, args := [] },             -- 1: 0
      { op := CoreOp.lit 64 4, args := [] },             -- 2: 4
      { op := CoreOp.lit 64 2, args := [] },             -- 3: 2
      { op := CoreOp.mulWrap 64, args := [0, 2] },       -- 4: v0 * 4
      { op := CoreOp.shl 64, args := [0, 3] },           -- 5: v0 <<< 2
      { op := CoreOp.land 64, args := [0, 1] },          -- 6: v0 & 0
      { op := CoreOp.freezeTagged 64 0, args := [6] },   -- 7: frz#0(v0 & 0)
      { op := CoreOp.freezeTagged 64 0, args := [1] },   -- 8: frz#0(0)
      { op := CoreOp.freezeTagged 64 0, args := [4] },   -- 9: frz#0(v0 * 4)
      { op := CoreOp.freezeTagged 64 1, args := [5] },   -- 10: frz#1(v0 <<< 2)
      { op := CoreOp.freezeTagged 64 0, args := [5] } ]  -- 11: frz#0(v0 <<< 2)

/-- Negative control 1: forward `.refines` prefix (`v0 & 0 ⊑ 0`) is accepted,
`.symm` on `.refines` is rejected, and `.ok 0` does not refine `.poison`. -/
theorem neg_symm_on_dirRefine_rejected :
    verifyOpenDagGoal coreFreezeRuleSpecs negFreezeArena .leaf
      (.branch
        (.single (0, .markSafe 0))
        (.single (1, .applyRule 15 6 1 { w := 64, n0 := 0, n1 := 1 })))
      6 1 .refines = true ∧
    verifyOpenDagGoal coreFreezeRuleSpecs negFreezeArena .leaf
      (.branch
        (.single (0, .markSafe 0))
        (.branch
          (.single (1, .applyRule 15 6 1 { w := 64, n0 := 0, n1 := 1 }))
          (.single (2, .symm 1))))
      1 6 .refines = false ∧
    ¬ ValOutcome.Refines (.ok 0) .poison :=
  ⟨rfl, rfl, fun h => h⟩

/-- Negative control 2: forward `.refines` prefix (`v0 & 0 ⊑ 0`) is accepted,
lifting it across `freezeTagged` (`isPoisonMonotone = false`) is rejected, and
`evalFreezeW` is semantically non-monotone on `.poison ⊑ .ok 0` under oracle
`1`. -/
theorem neg_refines_under_freezeTagged_rejected :
    verifyOpenDagGoal coreFreezeRuleSpecs negFreezeArena .leaf
      (.branch
        (.single (0, .markSafe 0))
        (.branch
          (.single (1, .markSafe 1))
          (.single (2, .applyRule 15 6 1 { w := 64, n0 := 0, n1 := 1 }))))
      6 1 .refines = true ∧
    verifyOpenDagGoal coreFreezeRuleSpecs negFreezeArena .leaf
      (.branch
        (.single (0, .markSafe 0))
        (.branch
          (.single (1, .markSafe 1))
          (.branch
            (.single (2, .applyRule 15 6 1 { w := 64, n0 := 0, n1 := 1 }))
            (.single (3, .congUn 7 8 2)))))
      7 8 .refines = false ∧
    ¬ ValOutcome.Refines (evalFreezeW 64 1 .poison) (evalFreezeW 64 1 (.ok 0)) :=
  ⟨rfl, rfl, fun h => by cases h⟩

/-- Negative control 3: same-tag freeze congruence (`9 = 11`) IS accepted,
mismatched-tag freeze congruence (`9 = 10`) is rejected even on `.eqExact`
children, and distinct `FreezeId` tags are semantically separated under
`splitFreezeOracle`. -/
theorem neg_mismatched_freezeTag_cong_rejected (env : Nat → Nat) :
    verifyOpenDagGoal coreFreezeRuleSpecs negFreezeArena .leaf
      (.branch
        (.single (0, .applyRule 8 4 5
          { w := 64, n0 := 0, n1 := 2, n2 := 3, imm0 := 2 }))
        (.single (1, .congUn 9 11 0)))
      9 11 .eqExact = true ∧
    verifyOpenDagGoal coreFreezeRuleSpecs negFreezeArena .leaf
      (.branch
        (.single (0, .applyRule 8 4 5
          { w := 64, n0 := 0, n1 := 2, n2 := 3, imm0 := 2 }))
        (.single (1, .congUn 9 10 0)))
      9 10 .eqExact = false ∧
    evalCoreOpWithOracle env splitFreezeOracle (CoreOp.freezeTagged 64 0) [.poison] ≠
      evalCoreOpWithOracle env splitFreezeOracle (CoreOp.freezeTagged 64 1) [.poison] :=
  ⟨rfl, rfl, distinct_freeze_tags_not_eq env⟩

/-- Negative control 4: on `poisonFreezeArena`, `specInsertFreeze` (`2 -> 3`)
is accepted at `.refines`, rejected at `.eqExact`, and semantically distinct
on `overflowEnv` (`.poison ≠ .ok (wordW 64 (envFrz 7))`). -/
theorem neg_insertFreeze_eqExact_rejected (envFrz : Nat → Nat) :
    verifyOpenDagGoal coreFreezeRuleSpecs poisonFreezeArena .leaf
      (.single (0, .applyRule 21 2 3 { w := 64 }))
      2 3 .refines = true ∧
    verifyOpenDagGoal coreFreezeRuleSpecs poisonFreezeArena .leaf
      (.single (0, .applyRule 21 2 3 { w := 64 }))
      2 3 .eqExact = false ∧
    evalCoreNodeWithOracle overflowEnv envFrz poisonFreezeArena 2 ≠
      evalCoreNodeWithOracle overflowEnv envFrz poisonFreezeArena 3 :=
  ⟨rfl, rfl, fun h => by
    have hObs := poisonFreeze_observes_oracle envFrz
    rw [hObs.1, hObs.2] at h
    nomatch h⟩

/-- Negative control 5: `extractCoreProvenFacts` strictly drops `.fuzz` and
`.sorryStub` candidates while retaining `PureLiftBridge` exports, and
`checkFreezeTagsDistinct` rejects duplicate tags (`negFreezeArena` reuses tag
`0` across nodes `7, 8, 9, 11`). -/
theorem neg_untrusted_candidates_and_dup_tags :
    extractCoreProvenFacts
      (⟨.fuzz, .nonzero 0⟩ ::
       ⟨.sorryStub, .ltPow2 0 32⟩ ::
       exportPureLiftCandidates [padAlignCertifiedFact]) =
      [.subNoUnderflow 1 3] ∧
    checkFreezeTagsDistinct negFreezeArena = false :=
  ⟨rfl, rfl⟩

/-- Arena containing a `CoreOp.guardTrap` node (`1`) guarding condition `lit 0`.
-/
@[expose] def trapCanaryArena : IdxTrie CoreNode :=
  buildCoreArena
    [ { op := CoreOp.lit 64 0, args := [] },
      { op := CoreOp.guardTrap 64 0, args := [0] } ]

/-- Negative control 6: `trapCanaryArena` violates `AllNodesTrapFree` and
evaluates to `.trap`, proving the `AllNodesTrapFree` hypothesis of
`evalCoreNodeWithOracle_noTrapOrUB` is necessary. -/
theorem neg_guardTrap_arena_traps (env envFrz : Nat → Nat) :
    ¬ AllNodesTrapFree trapCanaryArena ∧
    evalCoreNodeWithOracle env envFrz trapCanaryArena 1 =
      .trap (trapCodeOfNat 0) :=
  And.intro
    (fun hTf =>
      have h1 :
          ({ op := CoreOp.guardTrap 64 0, args := [0] } : CoreNode).op.isTrapFree =
            true :=
        hTf 1 { op := CoreOp.guardTrap 64 0, args := [0] } rfl
      nomatch h1)
    rfl

end Anneal.Backend.Core.RefinementCanaries

end
