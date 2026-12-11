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
public import Anneal.PureLift.Lens
public import Anneal.PureLift.Plan

public section

/-!
# Checked-Arithmetic Discharge Rules & `zerocopy` Affine Metadata Fallback
# (`Anneal.Backend.Core.ZerocopyAffineFallback`)

Zero-TCB Pass-1 module (`0` `trusted/` edits, `0` `Anneal.PureLift` edits,
`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `sorry`) verified against
`google/zerocopy` (`491825bcdbd10e1357c10658819c148da26a9cdd`):

1. **Six Width-Parametric Checked-Arithmetic `OpenRuleSpec` Rules
   (`ruleId := 48..53`, `.refines`):**
   - `specCheckedAddToWrap` (`48`), `specCheckedSubToWrap` (`49`),
     `specCheckedMulToWrap` (`50`): discharge `addChecked`/`subChecked`/
     `mulChecked` to `addWrap`/`subWrap`/`mulWrap` under
     `CoreFact.{addNoOverflow,subNoUnderflow,mulNoOverflow}`.
   - `specCheckedAddToNuw` (`51`), `specCheckedSubToNuw` (`52`),
     `specCheckedMulToNuw` (`53`): discharge `addChecked`/`subChecked`/
     `mulChecked` to `addNuw`/`subNuw`/`mulNuw` under the same facts.
   - Soundness needs no `SafeTrieHolds`: `addChecked`/`subChecked`/`mulChecked`
     evaluate operands via `ValOutcome.bindStrict`, turning `.poison` into
     `.immediateUB`, which is refined by every target outcome.
   - Composed into `affineCheckedRuleSpecs` / `affineCheckedRulePack` with
     `AllOraclePreserving` preservation across freeze oracles.
2. **Hand-Transcribed Model of `polyfills::NumExt` & Affine Fallback Harness
   (`zerocopy/src/util/mod.rs:972-1046`, `zerocopy/src/layout.rs:4747-4772`):**
   - `[hand-transcribed model]` of `NumExt::unchecked_{add,sub,mul}` (`match`
     on `checked_{add,sub,mul}` with `unreachable_unchecked()` as
     `.immediateUB`), proving width-parametric refinement of `NumExt` by
     checked ops (`ValOutcome.Refines numExt checked`) and exact agreement for
     `prove_num_ext_affine_fallback_matches_checked_arithmetic`.
   - Certified DAG proofs (`rfl`) discharging `addChecked(base,
     mulChecked(meta, mult))` to both `addNuw(base, mulNuw(meta, mult))` and
     `addWrap(base, mulWrap(meta, mult))` via `affineCheckedRuleSpecs`.
3. **Hand-Transcribed `Trusted.MirAst.Body` Model of
   `zc05_layout_add_scaled_metadata` (`zerocopy/src/layout.rs:1861-1947`):**
   - `[hand-transcribed model]` lowering a 3-argument straight-line MIR model
     (`zerocopy::layout::add_scaled_metadata_model`, using direct
     `.mulUnchecked`/`.addUnchecked` `BinOp`s) via `lowerMirBodyToCore .isize`,
     deriving both `CertifiedPureLiftFact` witnesses from the single contract
     precondition `base + metadata * multiple < 2^64`, and proving real
     `Trusted.MirSemantics` execution (`Anneal.MirWp.Returns`) returns
     `mirScalarOfNat .isize (base + metadata * multiple)` via
     `coreFreezeRuleSpecs` (rules 14 and 12; new rules `48..53` are exercised
     on the synthetic `affineCheckedArena` DAG above).
4. **Mechanized Negative Controls:** Proves reverse `addWrap ⊑ addChecked`
   fails on overflow, reverse `addNuw ⊑ addChecked` fails on `.poison`, and
   `NumExt` overflow produces `.immediateUB`.
-/

namespace Anneal.Backend.Core.ZerocopyAffineFallback

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.PTree
open Anneal.MirWp Anneal.Backend Anneal.Backend.Core Anneal.PureLift

/-! ## 1. Private Helpers (`OraclePreserving` & Bounded Case Split) -/

private theorem zaf_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
    (op : CoreOp) (hNf : OpTag.beq op.tag (.ctrl .freeze) = false) :
    resolveFreezeOp envFrz op = op := by
  cases op with
  | mk tag width srcW imm0 imm1 =>
    cases tag with
    | arith _ => rfl
    | bit _ => rfl
    | cmp _ => rfl
    | cast _ => rfl
    | ctrl c =>
      cases c with
      | var => rfl
      | lit => rfl
      | select => rfl
      | guardTrap => rfl
      | trapAlways => rfl
      | ext => rfl
      | freeze => nomatch hNf

private theorem zaf_checkNodeWidth_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w : Nat) :
    checkNodeWidth (resolveFreezeArena envFrz arena) nid w =
      checkNodeWidth arena nid w := by
  dsimp only [checkNodeWidth, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    rw [resolveFreezeOp_width]

private theorem zaf_checkCoreBin1_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 a1 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreBin1 arena nid op a0 a1 = true) :
    checkCoreBin1 (resolveFreezeArena envFrz arena) nid op a0 a1 = true := by
  dsimp only [checkCoreBin1, getCoreBinOp, resolveFreezeArena] at h
  dsimp only [checkCoreBin1, getCoreBinOp, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only at h
    dsimp only [resolveFreezeNode]
    cases hA : d.args with
    | nil => rw [hA] at h; nomatch h
    | cons x0 r1 =>
      rw [hA] at h
      dsimp only at h
      cases hR1 : r1 with
      | nil => rw [hR1] at h; nomatch h
      | cons x1 r2 =>
        rw [hR1] at h
        dsimp only at h
        cases hR2 : r2 with
        | cons _ _ => rw [hR2] at h; nomatch h
        | nil =>
          rw [hR2] at h
          dsimp only at h
          dsimp only
          cases hB : (Nat.blt x0 nid && Nat.blt x1 nid) with
          | false => rw [hB] at h; nomatch h
          | true =>
            rw [hB] at h
            dsimp only at h
            dsimp only
            have hOpEq : d.op = op :=
              coreOp_eq_of_beq (bool_and_left (bool_and_left h))
            rw [hOpEq, zaf_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf]
            rw [hOpEq] at h
            exact h

private theorem zaf_bool_and_eq_true {a b : Bool} (ha : a = true)
    (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

@[expose] def zafBuildCoreArena (nodes : List CoreNode) : IdxTrie CoreNode :=
  (List.foldl
    (fun (st : Nat × IdxTrie CoreNode) nd =>
      (st.1 + 1, idxTrieSet st.2 st.1 nd))
    (0, .leaf) nodes).2

@[expose] def zafValAlg (α : Type) (d : α) :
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

private theorem zaf_evalCoreNode_arity2 (env : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid a0 a1 : Nat) (op : CoreOp)
    (hGet : idxTrieGet arena nid = some { op := op, args := [a0, a1] })
    (ha0 : a0 < nid) (ha1 : a1 < nid) :
    evalCoreNode env arena nid =
      evalCoreOp env op
        [evalCoreNode env arena a0, evalCoreNode env arena a1] := by
  dsimp only [evalCoreNode]
  rw [evalCoreNodeFuel_step, hGet]
  dsimp only
  have hB0 : Nat.blt a0 nid = true := (nat_blt_iff a0 nid).2 ha0
  have hB1 : Nat.blt a1 nid = true := (nat_blt_iff a1 nid).2 ha1
  rw [hB0, hB1]
  rw [evalCoreNodeFuel_irrel env arena nid (a0 + 1) a0 ha0
        (Nat.lt_succ_self a0),
      evalCoreNodeFuel_irrel env arena nid (a1 + 1) a1 ha1
        (Nat.lt_succ_self a1)]
  rfl

private theorem zaf_nat_lt_cases_5 {n : Nat} (h : n < 5) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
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
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | succ k =>
            have hGe : 5 ≤ k + 5 :=
              Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))))
            exact False.elim (Nat.not_lt_of_ge hGe h)

/-! ## 2. Six Checked-Arithmetic Discharge `OpenRuleSpec`s
(`ruleId := 48..53`) -/

/-- Checked-add to wrapping-add discharge (`ruleId := 48`, `.refines`):
`addChecked w a b ⊑ addWrap w a b` under `CoreFact.addNoOverflow w a b`. -/
@[expose] def specCheckedAddToWrap : OpenRuleSpec CoreRuleWitness where
  ruleId := 48
  polarity := .refines
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .addNoOverflow gw ga gb =>
        Nat.beq gw cw.w && Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
        checkNodeWidth arena cw.n0 cw.w &&
        checkNodeWidth arena cw.n1 cw.w &&
        checkCoreBin1 arena lhs (CoreOp.addChecked cw.w) cw.n0 cw.n1 &&
        checkCoreBin1 arena rhs (CoreOp.addWrap cw.w) cw.n0 cw.n1
      | .ltPow2 _ _ => false
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .subNoUnderflow _ _ => false
      | .mulNoOverflow _ _ _ => false

theorem specCheckedAddToWrap_sound :
    OpenRuleSound CoreRuleWitness specCheckedAddToWrap := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specCheckedAddToWrap] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | subNoUnderflow _ _ => nomatch hChk
    | mulNoOverflow _ _ _ => nomatch hChk
    | addNoOverflow gw ga gb =>
      dsimp only at hChk
      have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
      have c5 := bool_and_left hChk
      have hL := checkCoreBin1_eval env arena (bool_and_right c5)
      have c4 := bool_and_left c5
      have hW1 := checkNodeWidth_sound (bool_and_right c4)
      have c3 := bool_and_left c4
      have hW0 := checkNodeWidth_sound (bool_and_right c3)
      have c2 := bool_and_left c3
      have hGb := nat_eq_of_beq (bool_and_right c2)
      have c1 := bool_and_left c2
      have hGa := nat_eq_of_beq (bool_and_right c1)
      have hGw := nat_eq_of_beq (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGw, hGa, hGb] at hFact
      dsimp only [specCheckedAddToWrap, ValOutcome.evalRel]
      rw [hL, hR]
      have hWt0 := evalCoreNode_wellTyped_of_width env arena hW0
      have hWt1 := evalCoreNode_wellTyped_of_width env arena hW1
      cases hA : evalCoreNode env arena cw.n0 with
      | poison => exact True.intro
      | immediateUB => exact True.intro
      | trap _ => rfl
      | ok a =>
        rw [hA] at hWt0
        cases hB : evalCoreNode env arena cw.n1 with
        | poison => exact True.intro
        | immediateUB => exact True.intro
        | trap _ => rfl
        | ok b =>
          rw [hB] at hWt1
          have hSum := hFact a b hA hB
          dsimp only [evalCoreOp, CoreOp.addChecked, CoreOp.addWrap, withArg2,
            evalBinaryStrictW, evalBinaryW, ValOutcome.bindStrict,
            ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
          rw [wordW_of_lt hWt0, wordW_of_lt hWt1,
              (nat_blt_iff (a + b) (pow2W cw.w)).2 hSum, wordW_of_lt hSum]
          rfl

/-- Checked-sub to wrapping-sub discharge (`ruleId := 49`, `.refines`):
`subChecked w a b ⊑ subWrap w a b` under `CoreFact.subNoUnderflow a b`. -/
@[expose] def specCheckedSubToWrap : OpenRuleSpec CoreRuleWitness where
  ruleId := 49
  polarity := .refines
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .subNoUnderflow ga gb =>
        Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
        checkNodeWidth arena cw.n0 cw.w &&
        checkNodeWidth arena cw.n1 cw.w &&
        checkCoreBin1 arena lhs (CoreOp.subChecked cw.w) cw.n0 cw.n1 &&
        checkCoreBin1 arena rhs (CoreOp.subWrap cw.w) cw.n0 cw.n1
      | .ltPow2 _ _ => false
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .addNoOverflow _ _ _ => false
      | .mulNoOverflow _ _ _ => false

theorem specCheckedSubToWrap_sound :
    OpenRuleSound CoreRuleWitness specCheckedSubToWrap := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specCheckedSubToWrap] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | addNoOverflow _ _ _ => nomatch hChk
    | mulNoOverflow _ _ _ => nomatch hChk
    | subNoUnderflow ga gb =>
      dsimp only at hChk
      have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
      have c4 := bool_and_left hChk
      have hL := checkCoreBin1_eval env arena (bool_and_right c4)
      have c3 := bool_and_left c4
      have hW1 := checkNodeWidth_sound (bool_and_right c3)
      have c2 := bool_and_left c3
      have hW0 := checkNodeWidth_sound (bool_and_right c2)
      have c1 := bool_and_left c2
      have hGb := nat_eq_of_beq (bool_and_right c1)
      have hGa := nat_eq_of_beq (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGa, hGb] at hFact
      dsimp only [specCheckedSubToWrap, ValOutcome.evalRel]
      rw [hL, hR]
      have hWt0 := evalCoreNode_wellTyped_of_width env arena hW0
      have hWt1 := evalCoreNode_wellTyped_of_width env arena hW1
      cases hA : evalCoreNode env arena cw.n0 with
      | poison => exact True.intro
      | immediateUB => exact True.intro
      | trap _ => rfl
      | ok a =>
        rw [hA] at hWt0
        cases hB : evalCoreNode env arena cw.n1 with
        | poison => exact True.intro
        | immediateUB => exact True.intro
        | trap _ => rfl
        | ok b =>
          rw [hB] at hWt1
          have hLe := hFact a b hA hB
          dsimp only [evalCoreOp, CoreOp.subChecked, CoreOp.subWrap, withArg2,
            evalBinaryStrictW, evalBinaryW, ValOutcome.bindStrict,
            ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
          rw [wordW_of_lt hWt0, wordW_of_lt hWt1, (nat_ble_iff b a).2 hLe]
          have hDiffLt : a - b < pow2W cw.w :=
            Nat.lt_of_le_of_lt (Nat.sub_le a b) hWt0
          have hSubEq : pow2W cw.w + a - b = pow2W cw.w + (a - b) :=
            Nat.add_sub_assoc hLe (pow2W cw.w)
          rw [hSubEq]
          dsimp only [wordW]
          have h1 : pow2W cw.w * 1 + (a - b) = pow2W cw.w + (a - b) := by
            rw [Nat.mul_one]
          rw [← h1, nat_mul_add_mod_self_left, nat_mod_eq_of_lt hDiffLt]
          rfl

/-- Checked-mul to wrapping-mul discharge (`ruleId := 50`, `.refines`):
`mulChecked w a b ⊑ mulWrap w a b` under `CoreFact.mulNoOverflow w a b`. -/
@[expose] def specCheckedMulToWrap : OpenRuleSpec CoreRuleWitness where
  ruleId := 50
  polarity := .refines
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .mulNoOverflow gw ga gb =>
        Nat.beq gw cw.w && Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
        checkNodeWidth arena cw.n0 cw.w &&
        checkNodeWidth arena cw.n1 cw.w &&
        checkCoreBin1 arena lhs (CoreOp.mulChecked cw.w) cw.n0 cw.n1 &&
        checkCoreBin1 arena rhs (CoreOp.mulWrap cw.w) cw.n0 cw.n1
      | .ltPow2 _ _ => false
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .addNoOverflow _ _ _ => false
      | .subNoUnderflow _ _ => false

theorem specCheckedMulToWrap_sound :
    OpenRuleSound CoreRuleWitness specCheckedMulToWrap := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specCheckedMulToWrap] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | addNoOverflow _ _ _ => nomatch hChk
    | subNoUnderflow _ _ => nomatch hChk
    | mulNoOverflow gw ga gb =>
      dsimp only at hChk
      have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
      have c5 := bool_and_left hChk
      have hL := checkCoreBin1_eval env arena (bool_and_right c5)
      have c4 := bool_and_left c5
      have hW1 := checkNodeWidth_sound (bool_and_right c4)
      have c3 := bool_and_left c4
      have hW0 := checkNodeWidth_sound (bool_and_right c3)
      have c2 := bool_and_left c3
      have hGb := nat_eq_of_beq (bool_and_right c2)
      have c1 := bool_and_left c2
      have hGa := nat_eq_of_beq (bool_and_right c1)
      have hGw := nat_eq_of_beq (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGw, hGa, hGb] at hFact
      dsimp only [specCheckedMulToWrap, ValOutcome.evalRel]
      rw [hL, hR]
      have hWt0 := evalCoreNode_wellTyped_of_width env arena hW0
      have hWt1 := evalCoreNode_wellTyped_of_width env arena hW1
      cases hA : evalCoreNode env arena cw.n0 with
      | poison => exact True.intro
      | immediateUB => exact True.intro
      | trap _ => rfl
      | ok a =>
        rw [hA] at hWt0
        cases hB : evalCoreNode env arena cw.n1 with
        | poison => exact True.intro
        | immediateUB => exact True.intro
        | trap _ => rfl
        | ok b =>
          rw [hB] at hWt1
          have hProd := hFact a b hA hB
          dsimp only [evalCoreOp, CoreOp.mulChecked, CoreOp.mulWrap, withArg2,
            evalBinaryStrictW, evalBinaryW, ValOutcome.bindStrict,
            ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
          rw [wordW_of_lt hWt0, wordW_of_lt hWt1,
              (nat_blt_iff (a * b) (pow2W cw.w)).2 hProd, wordW_of_lt hProd]
          rfl

/-- Checked-add to `addNuw` discharge (`ruleId := 51`, `.refines`):
`addChecked w a b ⊑ addNuw w a b` under `CoreFact.addNoOverflow w a b`. -/
@[expose] def specCheckedAddToNuw : OpenRuleSpec CoreRuleWitness where
  ruleId := 51
  polarity := .refines
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .addNoOverflow gw ga gb =>
        Nat.beq gw cw.w && Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
        checkNodeWidth arena cw.n0 cw.w &&
        checkNodeWidth arena cw.n1 cw.w &&
        checkCoreBin1 arena lhs (CoreOp.addChecked cw.w) cw.n0 cw.n1 &&
        checkCoreBin1 arena rhs (CoreOp.addNuw cw.w) cw.n0 cw.n1
      | .ltPow2 _ _ => false
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .subNoUnderflow _ _ => false
      | .mulNoOverflow _ _ _ => false

theorem specCheckedAddToNuw_sound :
    OpenRuleSound CoreRuleWitness specCheckedAddToNuw := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specCheckedAddToNuw] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | subNoUnderflow _ _ => nomatch hChk
    | mulNoOverflow _ _ _ => nomatch hChk
    | addNoOverflow gw ga gb =>
      dsimp only at hChk
      have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
      have c5 := bool_and_left hChk
      have hL := checkCoreBin1_eval env arena (bool_and_right c5)
      have c4 := bool_and_left c5
      have hW1 := checkNodeWidth_sound (bool_and_right c4)
      have c3 := bool_and_left c4
      have hW0 := checkNodeWidth_sound (bool_and_right c3)
      have c2 := bool_and_left c3
      have hGb := nat_eq_of_beq (bool_and_right c2)
      have c1 := bool_and_left c2
      have hGa := nat_eq_of_beq (bool_and_right c1)
      have hGw := nat_eq_of_beq (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGw, hGa, hGb] at hFact
      dsimp only [specCheckedAddToNuw, ValOutcome.evalRel]
      rw [hL, hR]
      have hWt0 := evalCoreNode_wellTyped_of_width env arena hW0
      have hWt1 := evalCoreNode_wellTyped_of_width env arena hW1
      cases hA : evalCoreNode env arena cw.n0 with
      | poison => exact True.intro
      | immediateUB => exact True.intro
      | trap _ => rfl
      | ok a =>
        rw [hA] at hWt0
        cases hB : evalCoreNode env arena cw.n1 with
        | poison => exact True.intro
        | immediateUB => exact True.intro
        | trap _ => rfl
        | ok b =>
          rw [hB] at hWt1
          have hSum := hFact a b hA hB
          dsimp only [evalCoreOp, CoreOp.addChecked, CoreOp.addNuw, withArg2,
            evalBinaryStrictW, evalBinaryW, ValOutcome.bindStrict,
            ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
          rw [wordW_of_lt hWt0, wordW_of_lt hWt1,
              (nat_blt_iff (a + b) (pow2W cw.w)).2 hSum]
          rfl

/-- Checked-sub to `subNuw` discharge (`ruleId := 52`, `.refines`):
`subChecked w a b ⊑ subNuw w a b` under `CoreFact.subNoUnderflow a b`. -/
@[expose] def specCheckedSubToNuw : OpenRuleSpec CoreRuleWitness where
  ruleId := 52
  polarity := .refines
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .subNoUnderflow ga gb =>
        Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
        checkNodeWidth arena cw.n0 cw.w &&
        checkNodeWidth arena cw.n1 cw.w &&
        checkCoreBin1 arena lhs (CoreOp.subChecked cw.w) cw.n0 cw.n1 &&
        checkCoreBin1 arena rhs (CoreOp.subNuw cw.w) cw.n0 cw.n1
      | .ltPow2 _ _ => false
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .addNoOverflow _ _ _ => false
      | .mulNoOverflow _ _ _ => false

theorem specCheckedSubToNuw_sound :
    OpenRuleSound CoreRuleWitness specCheckedSubToNuw := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specCheckedSubToNuw] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | addNoOverflow _ _ _ => nomatch hChk
    | mulNoOverflow _ _ _ => nomatch hChk
    | subNoUnderflow ga gb =>
      dsimp only at hChk
      have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
      have c4 := bool_and_left hChk
      have hL := checkCoreBin1_eval env arena (bool_and_right c4)
      have c3 := bool_and_left c4
      have hW1 := checkNodeWidth_sound (bool_and_right c3)
      have c2 := bool_and_left c3
      have hW0 := checkNodeWidth_sound (bool_and_right c2)
      have c1 := bool_and_left c2
      have hGb := nat_eq_of_beq (bool_and_right c1)
      have hGa := nat_eq_of_beq (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGa, hGb] at hFact
      dsimp only [specCheckedSubToNuw, ValOutcome.evalRel]
      rw [hL, hR]
      have hWt0 := evalCoreNode_wellTyped_of_width env arena hW0
      have hWt1 := evalCoreNode_wellTyped_of_width env arena hW1
      cases hA : evalCoreNode env arena cw.n0 with
      | poison => exact True.intro
      | immediateUB => exact True.intro
      | trap _ => rfl
      | ok a =>
        rw [hA] at hWt0
        cases hB : evalCoreNode env arena cw.n1 with
        | poison => exact True.intro
        | immediateUB => exact True.intro
        | trap _ => rfl
        | ok b =>
          rw [hB] at hWt1
          have hLe := hFact a b hA hB
          dsimp only [evalCoreOp, CoreOp.subChecked, CoreOp.subNuw, withArg2,
            evalBinaryStrictW, evalBinaryW, ValOutcome.bindStrict,
            ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
          rw [wordW_of_lt hWt0, wordW_of_lt hWt1, (nat_ble_iff b a).2 hLe]
          rfl

/-- Checked-mul to `mulNuw` discharge (`ruleId := 53`, `.refines`):
`mulChecked w a b ⊑ mulNuw w a b` under `CoreFact.mulNoOverflow w a b`. -/
@[expose] def specCheckedMulToNuw : OpenRuleSpec CoreRuleWitness where
  ruleId := 53
  polarity := .refines
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .mulNoOverflow gw ga gb =>
        Nat.beq gw cw.w && Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
        checkNodeWidth arena cw.n0 cw.w &&
        checkNodeWidth arena cw.n1 cw.w &&
        checkCoreBin1 arena lhs (CoreOp.mulChecked cw.w) cw.n0 cw.n1 &&
        checkCoreBin1 arena rhs (CoreOp.mulNuw cw.w) cw.n0 cw.n1
      | .ltPow2 _ _ => false
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .addNoOverflow _ _ _ => false
      | .subNoUnderflow _ _ => false

theorem specCheckedMulToNuw_sound :
    OpenRuleSound CoreRuleWitness specCheckedMulToNuw := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specCheckedMulToNuw] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | addNoOverflow _ _ _ => nomatch hChk
    | subNoUnderflow _ _ => nomatch hChk
    | mulNoOverflow gw ga gb =>
      dsimp only at hChk
      have hR := checkCoreBin1_eval env arena (bool_and_right hChk)
      have c5 := bool_and_left hChk
      have hL := checkCoreBin1_eval env arena (bool_and_right c5)
      have c4 := bool_and_left c5
      have hW1 := checkNodeWidth_sound (bool_and_right c4)
      have c3 := bool_and_left c4
      have hW0 := checkNodeWidth_sound (bool_and_right c3)
      have c2 := bool_and_left c3
      have hGb := nat_eq_of_beq (bool_and_right c2)
      have c1 := bool_and_left c2
      have hGa := nat_eq_of_beq (bool_and_right c1)
      have hGw := nat_eq_of_beq (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGw, hGa, hGb] at hFact
      dsimp only [specCheckedMulToNuw, ValOutcome.evalRel]
      rw [hL, hR]
      have hWt0 := evalCoreNode_wellTyped_of_width env arena hW0
      have hWt1 := evalCoreNode_wellTyped_of_width env arena hW1
      cases hA : evalCoreNode env arena cw.n0 with
      | poison => exact True.intro
      | immediateUB => exact True.intro
      | trap _ => rfl
      | ok a =>
        rw [hA] at hWt0
        cases hB : evalCoreNode env arena cw.n1 with
        | poison => exact True.intro
        | immediateUB => exact True.intro
        | trap _ => rfl
        | ok b =>
          rw [hB] at hWt1
          have hProd := hFact a b hA hB
          dsimp only [evalCoreOp, CoreOp.mulChecked, CoreOp.mulNuw, withArg2,
            evalBinaryStrictW, evalBinaryW, ValOutcome.bindStrict,
            ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
          rw [wordW_of_lt hWt0, wordW_of_lt hWt1,
              (nat_blt_iff (a * b) (pow2W cw.w)).2 hProd]
          rfl

/-! ### Oracle Preservation & Composed `OpenRulePack` -/

private theorem zaf_checkedBin_oraclePreserving
    (spec : OpenRuleSpec CoreRuleWitness)
    (opL opR : Nat → CoreOp)
    (hNfL : ∀ w, OpTag.beq (opL w).tag (.ctrl .freeze) = false)
    (hNfR : ∀ w, OpTag.beq (opR w).tag (.ctrl .freeze) = false)
    (hForm : ∀ arena ctx safe lhs rhs cw,
      spec.check arena ctx safe lhs rhs cw =
        match idxTrieGet ctx cw.fIdx with
        | none => false
        | some fc =>
          match fc with
          | .addNoOverflow gw ga gb =>
            Nat.beq gw cw.w && Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
            checkNodeWidth arena cw.n0 cw.w &&
            checkNodeWidth arena cw.n1 cw.w &&
            checkCoreBin1 arena lhs (opL cw.w) cw.n0 cw.n1 &&
            checkCoreBin1 arena rhs (opR cw.w) cw.n0 cw.n1
          | .ltPow2 _ _ => false
          | .ltConst _ _ => false
          | .geConst _ _ => false
          | .nonzero _ => false
          | .subNoUnderflow _ _ => false
          | .mulNoOverflow _ _ _ => false) :
    OraclePreservingSpec spec := by
  intro envFrz arena ctx safe lhs rhs cw hChk
  rw [hForm] at hChk
  rw [hForm]
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | subNoUnderflow _ _ => nomatch hChk
    | mulNoOverflow _ _ _ => nomatch hChk
    | addNoOverflow gw ga gb =>
      dsimp only at hChk
      dsimp only
      have hR := zaf_checkCoreBin1_resolve envFrz arena rhs (opR cw.w) cw.n0
        cw.n1 (hNfR cw.w) (bool_and_right hChk)
      have c5 := bool_and_left hChk
      have hL := zaf_checkCoreBin1_resolve envFrz arena lhs (opL cw.w) cw.n0
        cw.n1 (hNfL cw.w) (bool_and_right c5)
      have c4 := bool_and_left c5
      have hW1 := bool_and_right c4
      have c3 := bool_and_left c4
      have hW0 := bool_and_right c3
      have c2 := bool_and_left c3
      rw [zaf_checkNodeWidth_resolve, zaf_checkNodeWidth_resolve]
      exact zaf_bool_and_eq_true
        (zaf_bool_and_eq_true
          (zaf_bool_and_eq_true
            (zaf_bool_and_eq_true c2 hW0) hW1) hL) hR

private theorem zaf_checkedSub_oraclePreserving
    (spec : OpenRuleSpec CoreRuleWitness)
    (opL opR : Nat → CoreOp)
    (hNfL : ∀ w, OpTag.beq (opL w).tag (.ctrl .freeze) = false)
    (hNfR : ∀ w, OpTag.beq (opR w).tag (.ctrl .freeze) = false)
    (hForm : ∀ arena ctx safe lhs rhs cw,
      spec.check arena ctx safe lhs rhs cw =
        match idxTrieGet ctx cw.fIdx with
        | none => false
        | some fc =>
          match fc with
          | .subNoUnderflow ga gb =>
            Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
            checkNodeWidth arena cw.n0 cw.w &&
            checkNodeWidth arena cw.n1 cw.w &&
            checkCoreBin1 arena lhs (opL cw.w) cw.n0 cw.n1 &&
            checkCoreBin1 arena rhs (opR cw.w) cw.n0 cw.n1
          | .ltPow2 _ _ => false
          | .ltConst _ _ => false
          | .geConst _ _ => false
          | .nonzero _ => false
          | .addNoOverflow _ _ _ => false
          | .mulNoOverflow _ _ _ => false) :
    OraclePreservingSpec spec := by
  intro envFrz arena ctx safe lhs rhs cw hChk
  rw [hForm] at hChk
  rw [hForm]
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | addNoOverflow _ _ _ => nomatch hChk
    | mulNoOverflow _ _ _ => nomatch hChk
    | subNoUnderflow ga gb =>
      dsimp only at hChk
      dsimp only
      have hR := zaf_checkCoreBin1_resolve envFrz arena rhs (opR cw.w) cw.n0
        cw.n1 (hNfR cw.w) (bool_and_right hChk)
      have c4 := bool_and_left hChk
      have hL := zaf_checkCoreBin1_resolve envFrz arena lhs (opL cw.w) cw.n0
        cw.n1 (hNfL cw.w) (bool_and_right c4)
      have c3 := bool_and_left c4
      have hW1 := bool_and_right c3
      have c2 := bool_and_left c3
      have hW0 := bool_and_right c2
      have c1 := bool_and_left c2
      rw [zaf_checkNodeWidth_resolve, zaf_checkNodeWidth_resolve]
      exact zaf_bool_and_eq_true
        (zaf_bool_and_eq_true
          (zaf_bool_and_eq_true
            (zaf_bool_and_eq_true c1 hW0) hW1) hL) hR

private theorem zaf_checkedMul_oraclePreserving
    (spec : OpenRuleSpec CoreRuleWitness)
    (opL opR : Nat → CoreOp)
    (hNfL : ∀ w, OpTag.beq (opL w).tag (.ctrl .freeze) = false)
    (hNfR : ∀ w, OpTag.beq (opR w).tag (.ctrl .freeze) = false)
    (hForm : ∀ arena ctx safe lhs rhs cw,
      spec.check arena ctx safe lhs rhs cw =
        match idxTrieGet ctx cw.fIdx with
        | none => false
        | some fc =>
          match fc with
          | .mulNoOverflow gw ga gb =>
            Nat.beq gw cw.w && Nat.beq ga cw.n0 && Nat.beq gb cw.n1 &&
            checkNodeWidth arena cw.n0 cw.w &&
            checkNodeWidth arena cw.n1 cw.w &&
            checkCoreBin1 arena lhs (opL cw.w) cw.n0 cw.n1 &&
            checkCoreBin1 arena rhs (opR cw.w) cw.n0 cw.n1
          | .ltPow2 _ _ => false
          | .ltConst _ _ => false
          | .geConst _ _ => false
          | .nonzero _ => false
          | .addNoOverflow _ _ _ => false
          | .subNoUnderflow _ _ => false) :
    OraclePreservingSpec spec := by
  intro envFrz arena ctx safe lhs rhs cw hChk
  rw [hForm] at hChk
  rw [hForm]
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    cases fc with
    | ltPow2 _ _ => nomatch hChk
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | addNoOverflow _ _ _ => nomatch hChk
    | subNoUnderflow _ _ => nomatch hChk
    | mulNoOverflow gw ga gb =>
      dsimp only at hChk
      dsimp only
      have hR := zaf_checkCoreBin1_resolve envFrz arena rhs (opR cw.w) cw.n0
        cw.n1 (hNfR cw.w) (bool_and_right hChk)
      have c5 := bool_and_left hChk
      have hL := zaf_checkCoreBin1_resolve envFrz arena lhs (opL cw.w) cw.n0
        cw.n1 (hNfL cw.w) (bool_and_right c5)
      have c4 := bool_and_left c5
      have hW1 := bool_and_right c4
      have c3 := bool_and_left c4
      have hW0 := bool_and_right c3
      have c2 := bool_and_left c3
      rw [zaf_checkNodeWidth_resolve, zaf_checkNodeWidth_resolve]
      exact zaf_bool_and_eq_true
        (zaf_bool_and_eq_true
          (zaf_bool_and_eq_true
            (zaf_bool_and_eq_true c2 hW0) hW1) hL) hR

/-- Extended 31-rule pack prepending `ruleId := 48..53` to
`coreFreezeRuleSpecs`. -/
@[expose] def affineCheckedRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specCheckedAddToWrap :: specCheckedSubToWrap :: specCheckedMulToWrap ::
  specCheckedAddToNuw :: specCheckedSubToNuw :: specCheckedMulToNuw ::
  coreFreezeRuleSpecs

theorem affineCheckedRuleSpecs_sound :
    OpenSpecsSound affineCheckedRuleSpecs :=
  ⟨specCheckedAddToWrap_sound,
   specCheckedSubToWrap_sound,
   specCheckedMulToWrap_sound,
   specCheckedAddToNuw_sound,
   specCheckedSubToNuw_sound,
   specCheckedMulToNuw_sound,
   coreFreezeRulePack.sound⟩

@[expose] def affineCheckedRulePack : OpenRulePack CoreRuleWitness where
  specs := affineCheckedRuleSpecs
  sound := affineCheckedRuleSpecs_sound

theorem affineCheckedRuleSpecs_oraclePreserving :
    AllOraclePreserving affineCheckedRuleSpecs :=
  ⟨zaf_checkedBin_oraclePreserving specCheckedAddToWrap CoreOp.addChecked
     CoreOp.addWrap (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ => rfl),
   zaf_checkedSub_oraclePreserving specCheckedSubToWrap CoreOp.subChecked
     CoreOp.subWrap (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ => rfl),
   zaf_checkedMul_oraclePreserving specCheckedMulToWrap CoreOp.mulChecked
     CoreOp.mulWrap (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ => rfl),
   zaf_checkedBin_oraclePreserving specCheckedAddToNuw CoreOp.addChecked
     CoreOp.addNuw (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ => rfl),
   zaf_checkedSub_oraclePreserving specCheckedSubToNuw CoreOp.subChecked
     CoreOp.subNuw (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ => rfl),
   zaf_checkedMul_oraclePreserving specCheckedMulToNuw CoreOp.mulChecked
     CoreOp.mulNuw (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ => rfl),
   coreFreezeRuleSpecs_oraclePreserving⟩

/-! ## 3. `polyfills::NumExt` & Affine Fallback Model
(`zerocopy/src/util/mod.rs:972-1046`, `zerocopy/src/layout.rs:4747-4772`) -/

/-- Checked unsigned addition at bitwidth `w` (`usize::checked_add`). -/
@[expose] def checkedAddW (w a b : Nat) : Option Nat :=
  match Nat.blt (a + b) (pow2W w) with
  | true => some (a + b)
  | false => none

/-- Checked unsigned subtraction (`usize::checked_sub`). -/
@[expose] def checkedSubW (a b : Nat) : Option Nat :=
  match Nat.ble b a with
  | true => some (a - b)
  | false => none

/-- Checked unsigned multiplication at bitwidth `w` (`usize::checked_mul`). -/
@[expose] def checkedMulW (w a b : Nat) : Option Nat :=
  match Nat.blt (a * b) (pow2W w) with
  | true => some (a * b)
  | false => none

/-- `[hand-transcribed model]` of `zerocopy::util::polyfills::NumExt::
unchecked_add` (`zerocopy/src/util/mod.rs:1004-1013`): `match
self.checked_add(rhs) { Some(x) => x, None => unreachable_unchecked() }`. -/
@[expose] def numExtUncheckedAddW (w a b : Nat) : ValOutcome Nat :=
  match checkedAddW w a b with
  | some x => .ok x
  | none => .immediateUB

/-- `[hand-transcribed model]` of `zerocopy::util::polyfills::NumExt::
unchecked_sub` (`zerocopy/src/util/mod.rs:1020-1029`). -/
@[expose] def numExtUncheckedSubW (a b : Nat) : ValOutcome Nat :=
  match checkedSubW a b with
  | some x => .ok x
  | none => .immediateUB

/-- `[hand-transcribed model]` of `zerocopy::util::polyfills::NumExt::
unchecked_mul` (`zerocopy/src/util/mod.rs:1036-1045`). -/
@[expose] def numExtUncheckedMulW (w a b : Nat) : ValOutcome Nat :=
  match checkedMulW w a b with
  | some x => .ok x
  | none => .immediateUB

/-- Unconditionally, `evalArithAtomW .addChecked` refines
`NumExt::unchecked_add` (its `.immediateUB` branch is refined by
`.trap .intOverflow`). -/
theorem numExtUncheckedAddW_refines_checked (w a b : Nat) :
    ValOutcome.Refines (numExtUncheckedAddW w a b)
      (evalArithAtomW w .addChecked a b) := by
  dsimp only [numExtUncheckedAddW, checkedAddW, evalArithAtomW]
  cases Nat.blt (a + b) (pow2W w) with
  | true => rfl
  | false => exact True.intro

/-- Unconditionally, `evalArithAtomW .subChecked` refines
`NumExt::unchecked_sub` (`.immediateUB` is refined by `.trap .intOverflow`). -/
theorem numExtUncheckedSubW_refines_checked (w a b : Nat) :
    ValOutcome.Refines (numExtUncheckedSubW a b)
      (evalArithAtomW w .subChecked a b) := by
  dsimp only [numExtUncheckedSubW, checkedSubW, evalArithAtomW]
  cases Nat.ble b a with
  | true => rfl
  | false => exact True.intro

/-- Unconditionally, `evalArithAtomW .mulChecked` refines
`NumExt::unchecked_mul` (`.immediateUB` is refined by `.trap .intOverflow`). -/
theorem numExtUncheckedMulW_refines_checked (w a b : Nat) :
    ValOutcome.Refines (numExtUncheckedMulW w a b)
      (evalArithAtomW w .mulChecked a b) := by
  dsimp only [numExtUncheckedMulW, checkedMulW, evalArithAtomW]
  cases Nat.blt (a * b) (pow2W w) with
  | true => rfl
  | false => exact True.intro

/-- Width-parametric `[hand-transcribed model]` of
`prove_num_ext_affine_fallback_matches_checked_arithmetic`
(`zerocopy/src/layout.rs:4747-4772`): whenever `checkedMulW` and `checkedAddW`
succeed, `NumExt`'s two-step unchecked affine fallback returns `.ok expected`
and agrees with `evalArithAtomW` for `.mulNuw`/`.mulWrap` and
`.addNuw`/`.addWrap`. -/
theorem prove_num_ext_affine_fallback_matches_checked (w base md mult
    scaled expected : Nat)
    (hMul : checkedMulW w md mult = some scaled)
    (hAdd : checkedAddW w base scaled = some expected) :
    (numExtUncheckedMulW w md mult).bind (fun s =>
      numExtUncheckedAddW w base s) = .ok expected ∧
    expected = base + md * mult ∧
    expected < pow2W w ∧
    evalArithAtomW w .mulNuw md mult = .ok scaled ∧
    evalArithAtomW w .mulWrap md mult = .ok scaled ∧
    evalArithAtomW w .addNuw base scaled = .ok expected ∧
    evalArithAtomW w .addWrap base scaled = .ok expected := by
  dsimp only [checkedMulW] at hMul
  cases hBm : Nat.blt (md * mult) (pow2W w) with
  | false => rw [hBm] at hMul; nomatch hMul
  | true =>
    rw [hBm] at hMul
    injection hMul with hScEq
    dsimp only [checkedAddW] at hAdd
    cases hBa : Nat.blt (base + scaled) (pow2W w) with
    | false => rw [hBa] at hAdd; nomatch hAdd
    | true =>
      rw [hBa] at hAdd
      injection hAdd with hExpEq
      have hMulLt : md * mult < pow2W w := (nat_blt_iff _ _).1 hBm
      have hExpLt : base + scaled < pow2W w := (nat_blt_iff _ _).1 hBa
      have hNumExt :
          (numExtUncheckedMulW w md mult).bind (fun s =>
            numExtUncheckedAddW w base s) = .ok expected := by
        dsimp only [numExtUncheckedMulW, numExtUncheckedAddW, checkedMulW,
          checkedAddW]
        rw [hBm]
        dsimp only [ValOutcome.bind]
        rw [hScEq, hBa, hExpEq]
      have hExpVal : expected = base + md * mult := by
        rw [← hExpEq, ← hScEq]
      have hExpBound : expected < pow2W w := by
        rw [← hExpEq]; exact hExpLt
      have hMulNuw : evalArithAtomW w .mulNuw md mult = .ok scaled := by
        dsimp only [evalArithAtomW]
        rw [hBm, hScEq]
      have hMulWrap : evalArithAtomW w .mulWrap md mult = .ok scaled := by
        dsimp only [evalArithAtomW]
        rw [wordW_of_lt hMulLt, hScEq]
      have hNuw : evalArithAtomW w .addNuw base scaled = .ok expected := by
        dsimp only [evalArithAtomW]
        rw [hBa, hExpEq]
      have hWrap : evalArithAtomW w .addWrap base scaled = .ok expected := by
        dsimp only [evalArithAtomW]
        rw [wordW_of_lt hExpLt, hExpEq]
      exact ⟨hNumExt, hExpVal, hExpBound, hMulNuw, hMulWrap, hNuw, hWrap⟩

/-! ### Certified DAG Proof: Checked Affine Refines Unchecked & Wrapping -/

/-- 64-bit Core DAG comparing checked affine `addChecked(base,
mulChecked(meta, mult))` (node 4) against unchecked `addNuw(base,
mulNuw(meta, mult))` (node 7) and wrapping `addWrap(base,
mulWrap(meta, mult))` (node 10). -/
@[expose] def affineCheckedArena : IdxTrie CoreNode :=
  zafBuildCoreArena
    [ { op := CoreOp.var 64 0, args := [] },          -- 0: base
      { op := CoreOp.var 64 1, args := [] },          -- 1: metadata
      { op := CoreOp.var 64 2, args := [] },          -- 2: multiple
      { op := CoreOp.mulChecked 64, args := [1, 2] }, -- 3: mulChecked(1, 2)
      { op := CoreOp.addChecked 64, args := [0, 3] }, -- 4: addChecked(0, 3)
      { op := CoreOp.addNuw 64, args := [0, 3] },     -- 5: addNuw(0, 3)
      { op := CoreOp.mulNuw 64, args := [1, 2] },     -- 6: mulNuw(1, 2)
      { op := CoreOp.addNuw 64, args := [0, 6] },     -- 7: addNuw(0, 6)
      { op := CoreOp.addWrap 64, args := [0, 3] },    -- 8: addWrap(0, 3)
      { op := CoreOp.mulWrap 64, args := [1, 2] },    -- 9: mulWrap(1, 2)
      { op := CoreOp.addWrap 64, args := [0, 9] } ]   -- 10: addWrap(0, 9)

@[expose] def affineCheckedCtx : IdxTrie CoreFact :=
  buildCoreCtxTrie
    [ .mulNoOverflow 64 1 2,
      .addNoOverflow 64 0 3 ]

@[expose] def affineCheckedToNuwSteps :
    BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.branch
        (.single (0, .refl 1))
        (.single (1, .refl 2)))
      (.branch
        (.single (2, .applyRule 51 4 5
          { w := 64, fIdx := 1, n0 := 0, n1 := 3 }))
        (.single (3, .applyRule 53 3 6
          { w := 64, fIdx := 0, n0 := 1, n1 := 2 }))))
    (.branch
      (.single (4, .refl 0))
      (.branch
        (.single (5, .congBin 5 7 4 3))
        (.single (6, .trans 2 5))))

theorem affineCheckedToNuw_check :
    verifyOpenDagGoal affineCheckedRuleSpecs affineCheckedArena affineCheckedCtx
      affineCheckedToNuwSteps 4 7 .refines = true :=
  rfl

@[expose] def affineCheckedToWrapSteps :
    BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.branch
        (.single (0, .refl 1))
        (.single (1, .refl 2)))
      (.branch
        (.single (2, .applyRule 48 4 8
          { w := 64, fIdx := 1, n0 := 0, n1 := 3 }))
        (.single (3, .applyRule 50 3 9
          { w := 64, fIdx := 0, n0 := 1, n1 := 2 }))))
    (.branch
      (.single (4, .refl 0))
      (.branch
        (.single (5, .congBin 8 10 4 3))
        (.single (6, .trans 2 5))))

theorem affineCheckedToWrap_check :
    verifyOpenDagGoal affineCheckedRuleSpecs affineCheckedArena affineCheckedCtx
      affineCheckedToWrapSteps 4 10 .refines = true :=
  rfl

/-- Semantic soundness corollary: under `base + meta * mult < 2^64`, the
checked affine DAG (node 4) is refined by both `addNuw(base,
mulNuw(meta, mult))` (node 7) and `addWrap(base, mulWrap(meta, mult))`
(node 10). -/
theorem affineCheckedDag_refines_nuw_and_wrap (env : Nat → Nat)
    (hBound : wordW 64 (env 0) + wordW 64 (env 1) * wordW 64 (env 2) <
      pow2W 64) :
    ValOutcome.Refines
      (evalCoreNode env affineCheckedArena 4)
      (evalCoreNode env affineCheckedArena 7) ∧
    ValOutcome.Refines
      (evalCoreNode env affineCheckedArena 4)
      (evalCoreNode env affineCheckedArena 10) := by
  have hMulLt : wordW 64 (env 1) * wordW 64 (env 2) < pow2W 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hBound
  have hCtx : CoreCtxTrieHolds env affineCheckedArena affineCheckedCtx := by
    apply buildCoreCtxTrieAux_holds env affineCheckedArena
      [.mulNoOverflow 64 1 2, .addNoOverflow 64 0 3] 0 .leaf
    · refine ⟨?_, ?_, True.intro⟩
      · intro a b ha hb
        have h1 : evalCoreNode env affineCheckedArena 1 =
            .ok (wordW 64 (env 1)) := rfl
        have h2 : evalCoreNode env affineCheckedArena 2 =
            .ok (wordW 64 (env 2)) := rfl
        rw [h1] at ha; rw [h2] at hb
        injection ha with haEq; injection hb with hbEq
        rw [← haEq, ← hbEq]; exact hMulLt
      · intro a b ha hb
        have h0 : evalCoreNode env affineCheckedArena 0 =
            .ok (wordW 64 (env 0)) := rfl
        have h3 : evalCoreNode env affineCheckedArena 3 =
            .ok (wordW 64 (env 1) * wordW 64 (env 2)) := by
          rw [zaf_evalCoreNode_arity2 env affineCheckedArena 3 1 2
            (CoreOp.mulChecked 64) rfl (by decide) (by decide)]
          have h1 : evalCoreNode env affineCheckedArena 1 =
              .ok (wordW 64 (env 1)) := rfl
          have h2 : evalCoreNode env affineCheckedArena 2 =
              .ok (wordW 64 (env 2)) := rfl
          rw [h1, h2]
          dsimp only [evalCoreOp, CoreOp.mulChecked, withArg2,
            evalBinaryStrictW, ValOutcome.bindStrict, evalArithAtomW]
          rw [wordW_idem, wordW_idem, (nat_blt_iff _ _).2 hMulLt]
        rw [h0] at ha; rw [h3] at hb
        injection ha with haEq; injection hb with hbEq
        rw [← haEq, ← hbEq]; exact hBound
    · intro p _ h
      rw [rawTreeGetFuel_leaf 17 p] at h
      nomatch h
  exact ⟨verifyOpenDagGoal_sound_refines affineCheckedRuleSpecs
      affineCheckedRuleSpecs_sound env affineCheckedArena affineCheckedCtx
      affineCheckedToNuwSteps 4 7 hCtx affineCheckedToNuw_check,
    verifyOpenDagGoal_sound_refines affineCheckedRuleSpecs
      affineCheckedRuleSpecs_sound env affineCheckedArena affineCheckedCtx
      affineCheckedToWrapSteps 4 10 hCtx affineCheckedToWrap_check⟩

/-! ## 4. Hand-Transcribed `Trusted.MirAst.Body` Model of
`zc05_layout_add_scaled_metadata` (`zerocopy/src/layout.rs:1861-1947`) -/

/-- `[hand-transcribed model]` Straight-line `Trusted.MirAst.Body` modeling
`zerocopy::layout::add_scaled_metadata` (`zerocopy/src/layout.rs:1861-1947`,
`#[anneal::spec(claim = "zc05_layout_add_scaled_metadata")]`) using direct
`.mulUnchecked`/`.addUnchecked` `BinOp`s (rather than captured call MIR):
`let scaled = metadata.unchecked_mul(multiple); base.unchecked_add(scaled)`. -/
@[expose] def addScaledMetadataMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u]
  , identity := "zerocopy::layout::add_scaled_metadata_model"
  , basicBlocks :=
      [ { statements :=
            [ .storageLive 4
            , .assign ⟨4, []⟩
                (.binaryOp .mulUnchecked (.copy ⟨2, []⟩) (.copy ⟨3, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .addUnchecked (.copy ⟨1, []⟩) (.move ⟨4, []⟩))
            , .storageDead 4 ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def addScaledLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize addScaledMetadataMirBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem addScaledLowered_eq :
    lowerMirBodyToCore .isize addScaledMetadataMirBody =
      some addScaledLowered :=
  rfl

@[expose] def addScaledOptNodes : List CoreNode :=
  [ { op := CoreOp.mulWrap 64, args := [1, 2] }, -- 5: meta *_w mult
    { op := CoreOp.addWrap 64, args := [0, 3] }, -- 6: base +_w (meta *_nuw)
    { op := CoreOp.addWrap 64, args := [0, 5] } ] -- 7: base +_w (meta *_w mult)

@[expose] def addScaledFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt addScaledLowered addScaledOptNodes

/-- Exact `zc05_layout_add_scaled_metadata` precondition:
`base + metadata * multiple <= usize::MAX` (equivalently `< 2^64`). -/
@[expose] def AddScaledMirPre (env _envFrz : Nat → Nat) : Prop :=
  wordW 64 (env 0) + wordW 64 (env 1) * wordW 64 (env 2) < pow2W 64

@[expose] def addScaledPureLiftEval (env : Nat → Nat) :
    EvalOutcome (FuncOut (Sum (Nat × Nat × Nat) (LoanId × SubPath))) :=
  evalFnValue (zafValAlg (Nat × Nat × Nat) (0, 0, 0))
    [⟨.byVal, .inl (wordW 64 (env 0), wordW 64 (env 1), wordW 64 (env 2))⟩]
    .skip
    (.use (.localSub 0 []))

theorem addScaledPureLiftEval_eq (env : Nat → Nat) :
    addScaledPureLiftEval env =
      .ok ⟨.inl (wordW 64 (env 0), wordW 64 (env 1), wordW 64 (env 2)), []⟩ :=
  rfl

@[expose] def addScaledPureLiftPost
    (out : FuncOut (Sum (Nat × Nat × Nat) (LoanId × SubPath))) : Prop :=
  match out.ret with
  | .inl t => t.1 + t.2.1 * t.2.2 < pow2W 64
  | .inr _ => False

theorem addScaledPureLift_spec (env envFrz : Nat → Nat)
    (hPre : AddScaledMirPre env envFrz) :
    HoldsFnSpec (addScaledPureLiftEval env) addScaledPureLiftPost := by
  rw [addScaledPureLiftEval_eq]
  exact hPre

private theorem addScaledNode3_eq (env envFrz : Nat → Nat)
    (hMul : wordW 64 (env 1) * wordW 64 (env 2) < pow2W 64) :
    evalCoreNodeWithOracle env envFrz addScaledFullArena 3 =
      .ok (wordW 64 (env 1) * wordW 64 (env 2)) := by
  rw [evalCoreNodeWithOracle_arity2 env envFrz addScaledFullArena 3 1 2
    (CoreOp.mulNuw 64) rfl (by decide) (by decide)]
  have h1 : evalCoreNodeWithOracle env envFrz addScaledFullArena 1 =
      .ok (wordW 64 (env 1)) := rfl
  have h2 : evalCoreNodeWithOracle env envFrz addScaledFullArena 2 =
      .ok (wordW 64 (env 2)) := rfl
  rw [h1, h2]
  dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.mulNuw, evalCoreOp,
    withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW]
  rw [wordW_idem, wordW_idem, (nat_blt_iff _ _).2 hMul]

@[expose] def addScaledMulNoOvFact :
    CertifiedPureLiftFact addScaledFullArena AddScaledMirPre :=
  certifiedMulNoOverflowOfPureLift addScaledFullArena AddScaledMirPre
    addScaledPureLiftEval addScaledPureLiftPost 64 1 2
    addScaledPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      have h1 : evalCoreNodeWithOracle env envFrz addScaledFullArena 1 =
          .ok (wordW 64 (env 1)) := rfl
      have h2 : evalCoreNodeWithOracle env envFrz addScaledFullArena 2 =
          .ok (wordW 64 (env 2)) := rfl
      rw [h1] at ha; rw [h2] at hb
      injection ha with haEq; injection hb with hbEq
      rw [addScaledPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← haEq, ← hbEq]
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hPost)

@[expose] def addScaledAddNoOvFact :
    CertifiedPureLiftFact addScaledFullArena AddScaledMirPre :=
  certifiedAddNoOverflowOfPureLift addScaledFullArena AddScaledMirPre
    addScaledPureLiftEval addScaledPureLiftPost 64 0 3
    addScaledPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      rw [addScaledPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      have hMul : wordW 64 (env 1) * wordW 64 (env 2) < pow2W 64 :=
        Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hPost
      have h0 : evalCoreNodeWithOracle env envFrz addScaledFullArena 0 =
          .ok (wordW 64 (env 0)) := rfl
      have h3 := addScaledNode3_eq env envFrz hMul
      rw [h0] at ha; rw [h3] at hb
      injection ha with haEq; injection hb with hbEq
      rw [← haEq, ← hbEq]
      exact hPost)

@[expose] def addScaledMirSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.single (0, .applyRule 14 5 3 { w := 64, fIdx := 0, n0 := 1, n1 := 2 }))
      (.single (1, .symm 0)))
    (.branch
      (.branch
        (.single (2, .applyRule 12 6 4
          { w := 64, fIdx := 1, n0 := 0, n1 := 3 }))
        (.single (3, .symm 2)))
      (.branch
        (.single (4, .refl 0))
        (.branch
          (.single (5, .congBin 6 7 4 1))
          (.single (6, .trans 3 5)))))

theorem addScaledMir_eq_check :
    verifyOpenDagGoal coreFreezeRuleSpecs addScaledFullArena
      (buildCoreCtxTrie (certifiedFactList
        [addScaledMulNoOvFact, addScaledAddNoOvFact]))
      addScaledMirSteps addScaledLowered.retNode 7 .eqExact = true :=
  rfl

private theorem addScaledMir_allNodesOk (env envFrz : Nat → Nat)
    (hPre : AddScaledMirPre env envFrz) :
    AllNodesOkBelow env envFrz addScaledFullArena addScaledLowered.nextId := by
  intro nid hLt
  have hMul : wordW 64 (env 1) * wordW 64 (env 2) < pow2W 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hPre
  have h3 := addScaledNode3_eq env envFrz hMul
  cases zaf_nat_lt_cases_5 hLt with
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
        | inr h4 =>
          rw [h4]
          rw [evalCoreNodeWithOracle_arity2 env envFrz addScaledFullArena 4 0 3
            (CoreOp.addNuw 64) rfl (by decide) (by decide), h3]
          have h0 : evalCoreNodeWithOracle env envFrz addScaledFullArena 0 =
              .ok (wordW 64 (env 0)) := rfl
          rw [h0]
          dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addNuw,
            evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2,
            ValOutcome.bind, evalArithAtomW]
          rw [wordW_idem, wordW_of_lt hMul, (nat_blt_iff _ _).2 hPre]
          exact ⟨_, rfl⟩

/-- **End-to-End `zc05_layout_add_scaled_metadata` Theorem:** For every 64-bit
`(base, metadata, multiple)` satisfying `base + metadata * multiple < 2^64`
(`<= usize::MAX`), real `Trusted.MirSemantics` execution of
`addScaledMetadataMirBody` returns exact `base + metadata * multiple` with zero
overflow or UB. -/
theorem zc05_add_scaled_metadata_e2e (env envFrz : Nat → Nat)
    (hPre : AddScaledMirPre env envFrz) :
    Anneal.MirWp.Returns addScaledMetadataMirBody
      (mirScalarArgs .isize 3 env)
      (mirScalarOfNat .isize
        (wordW 64 (env 0) + wordW 64 (env 1) * wordW 64 (env 2))) := by
  let ⟨v, hOpt, hRet⟩ := mir_capture_eq_gate .isize addScaledMetadataMirBody
    addScaledLowered addScaledOptNodes AddScaledMirPre
    [addScaledMulNoOvFact, addScaledAddNoOvFact] addScaledMirSteps 7
    addScaledLowered_eq (by decide) addScaledMir_eq_check env envFrz hPre
    (addScaledMir_allNodesOk env envFrz hPre)
  have hMul : wordW 64 (env 1) * wordW 64 (env 2) < pow2W 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hPre
  have h5 : evalCoreNodeWithOracle env envFrz addScaledFullArena 5 =
      .ok (wordW 64 (env 1) * wordW 64 (env 2)) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz addScaledFullArena 5 1 2
      (CoreOp.mulWrap 64) rfl (by decide) (by decide)]
    have h1 : evalCoreNodeWithOracle env envFrz addScaledFullArena 1 =
        .ok (wordW 64 (env 1)) := rfl
    have h2 : evalCoreNodeWithOracle env envFrz addScaledFullArena 2 =
        .ok (wordW 64 (env 2)) := rfl
    rw [h1, h2]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.mulWrap,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    rw [wordW_idem, wordW_idem, wordW_of_lt hMul]
  have h7 : evalCoreNodeWithOracle env envFrz addScaledFullArena 7 =
      .ok (wordW 64 (env 0) + wordW 64 (env 1) * wordW 64 (env 2)) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz addScaledFullArena 7 0 5
      (CoreOp.addWrap 64) rfl (by decide) (by decide), h5]
    have h0 : evalCoreNodeWithOracle env envFrz addScaledFullArena 0 =
        .ok (wordW 64 (env 0)) := rfl
    rw [h0]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addWrap,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    rw [wordW_idem, wordW_of_lt hMul, wordW_of_lt hPre]
  change evalCoreNodeWithOracle env envFrz addScaledFullArena 7 = .ok v at hOpt
  rw [h7] at hOpt
  injection hOpt with hv
  rw [← hv] at hRet
  exact hRet

/-! ## 5. Mechanized Negative Controls -/

/-- Negative control 1: reverse direction `addWrap ⊑ addChecked` is unsound on
overflow (`(2^64 - 1) + 1`: `.ok 0` is not refined by `.trap .intOverflow`). -/
theorem neg_addWrap_not_refines_addChecked :
    ¬ ValOutcome.Refines
        (evalArithAtomW 64 .addWrap (pow2W 64 - 1) 1)
        (evalArithAtomW 64 .addChecked (pow2W 64 - 1) 1) := by
  intro h
  exact h

/-- Negative control 2: reverse direction `addNuw ⊑ addChecked` is unsound even
with no overflow when an operand is `.poison` (`addNuw` yields `.poison`,
whereas `addChecked` escalates `.poison` to `.immediateUB`). -/
theorem neg_addNuw_not_refines_addChecked_on_poison :
    ¬ ValOutcome.Refines
        (evalCoreOp (fun _ => 0) (CoreOp.addNuw 64) [.poison, .ok 0])
        (evalCoreOp (fun _ => 0) (CoreOp.addChecked 64) [.poison, .ok 0]) := by
  intro h
  exact h

/-- Negative control 3: `NumExt` polyfills turn every overflow/underflow into
`.immediateUB` (`unreachable_unchecked()`). -/
theorem neg_numExt_overflow_is_immediateUB :
    numExtUncheckedAddW 64 (pow2W 64 - 1) 1 = .immediateUB ∧
    numExtUncheckedSubW 0 1 = .immediateUB ∧
    numExtUncheckedMulW 64 (pow2W 32) (pow2W 32) = .immediateUB :=
  ⟨rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyAffineFallback

end
