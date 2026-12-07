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
public import Anneal.NatBitwise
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
# Extensible Disjoint-Mask OR-to-ADD & `zerocopy` Layout Theorems
# (`Anneal.Backend.Core.ZerocopyLayoutAdvance`)

Zero-TCB (`0` `trusted/` edits) userland `OpenRulePack` extension and
end-to-end MIR proofs using synthetic inlined `Trusted.MirAst.Body`
models of two `google/zerocopy` (`zerocopy-0.8.63`) layout routines that
lower bounded bitwise OR (`|`) to arithmetic addition (`+`):

1. **`specAlignedOrLtToAdd` (`ruleId := 26`, `.eqExact`):**
   Note `ruleId := 25` is used by `ZerocopyLayoutPadding.specShlMaskZero`
   on `coreFreezeRuleSpecs` (`0..24`); `checkOpenRuleById` dispatches by ID.
   Under contextual fact `CoreFact.ltPow2 lo sh` (`lo < 2 ^ sh`), proves
   `(x &_w !(2 ^ sh - 1)) |_w lo` equals `(x &_w !(2 ^ sh - 1)) +_w lo`
   when `sh < w`, preserving all four `ValOutcome`s (`.ok`, `.poison`,
   `.trap`, `.immediateUB`). Proves oracle preservation and bundles
   `advRuleSpecs` + `ext_mir_capture_eq_gate`.
2. **`TrailingSliceLayout::max_trailing_bytes` (`size_phase > 0`, `align = 4`,
   `zerocopy/src/layout.rs:252`):**
   Synthetic inlined MIR model `maxTrailingPosBody` computing
   `aligned_bytes | initial_padding` (`initial_padding = 4 - size_phase` with
   no synthetic `& 3` mask). Under `PureLift`-certified `size_base + 4 ≤
   available_bytes` and `1 ≤ size_phase ≤ 3` (emitting `ltPow2 _ 2`), proves
   exact `.eqExact` equivalence to `aligned_bytes +_w initial_padding` under
   `Anneal.MirWp.Returns`.
3. **`TrailingSliceLayout::size_offset` (`align = 4`,
   `zerocopy/src/layout.rs:221`):**
   Synthetic inlined MIR model `sizeOffsetOrBody` computing
   `(size_base & !3) | size_phase` (`layout.rs:233`) under `PureLift`-certified
   `size_phase < 4` (`ltPow2 _ 2`), proving exact `.eqExact` equivalence to
   `(size_base & !3) +_w size_phase` (`layout.rs:219`) under `MirWp.Returns`.
4. **Fail-Closed Negative Controls:**
   Overlapping values falsify `OR == ADD` (`7 ≠ 9` on `MirWp.Runs`), and
   `specAlignedOrLtToAdd` rejects missing `ltPow2` context facts and isolates
   `sh ≥ w` rejection via `Nat.blt`.
-/

namespace Anneal.Backend.Core.ZerocopyLayoutAdvance

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zlaUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

@[expose] def zlaValAlg (α : Type) (d : α) :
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

/-! ## 1. Disjoint Mask Algebra & Oracle-Preservation Helpers -/

private theorem zla_hiMask_eq_mul {w sh : Nat} (hSh : sh ≤ w) :
    maskW w - (pow2W sh - 1) = (pow2W (w - sh) - 1) * pow2W sh := by
  have hPowW : pow2W w = pow2W (w - sh) * pow2W sh := by
    have hSum : (w - sh) + sh = w := Nat.sub_add_cancel hSh
    have hAdd := nat_pow_add 2 (w - sh) sh
    rw [hSum] at hAdd
    exact hAdd
  have h1Sh : 1 ≤ pow2W sh := pow2W_pos sh
  have h1Ws : 1 ≤ pow2W (w - sh) := pow2W_pos (w - sh)
  have hShLeW : pow2W sh ≤ pow2W w := nat_two_pow_le_of_le hSh
  have hDiffEq :
      (pow2W w - 1) - (pow2W sh - 1) = pow2W w - pow2W sh := by
    have h1 : (pow2W w - 1) + 1 = pow2W w :=
      Nat.sub_add_cancel (Nat.le_trans h1Sh hShLeW)
    have h2 : (pow2W sh - 1) + 1 = pow2W sh := Nat.sub_add_cancel h1Sh
    have h4 : pow2W w - 1 ≥ pow2W sh - 1 := Nat.sub_le_sub_right hShLeW 1
    have hAddR : ((pow2W w - 1) - (pow2W sh - 1)) + (pow2W sh - 1) =
        pow2W w - 1 :=
      Nat.sub_add_cancel h4
    have hAddR' :
        (((pow2W w - 1) - (pow2W sh - 1)) + (pow2W sh - 1)) + 1 =
          (pow2W w - 1) + 1 :=
      congrArg (· + 1) hAddR
    rw [Nat.add_assoc, h2, h1] at hAddR'
    have hSub := congrArg (· - pow2W sh) hAddR'
    rw [Nat.add_sub_cancel] at hSub
    exact hSub
  dsimp only [maskW]
  rw [hDiffEq, hPowW]
  cases hQ : pow2W (w - sh) with
  | zero => rw [hQ] at h1Ws; nomatch h1Ws
  | succ q =>
    change (q + 1) * pow2W sh - pow2W sh = (q + 1 - 1) * pow2W sh
    rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.add_sub_cancel]

private theorem zla_mul_pow2_testBit_lt {q sh i : Nat} (hi : i < sh) :
    (q * pow2W sh).testBit i = false := by
  have hPow : pow2W sh = Nat.pow 2 sh := rfl
  have h1 :
      (q * Nat.pow 2 sh).testBit i =
        (Nat.mod (q * Nat.pow 2 sh) (Nat.pow 2 sh)).testBit i := by
    rw [testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  have hMod : Nat.mod (q * Nat.pow 2 sh) (Nat.pow 2 sh) = 0 :=
    Nat.mul_mod_left q (Nat.pow 2 sh)
  rw [hPow, h1, hMod, zero_testBit]

private theorem zla_hi_lt_land_zero {w sh a b : Nat} (hSh : sh < w)
    (hb : b < pow2W sh) :
    Nat.land (Nat.land a (maskW w - (pow2W sh - 1))) b = 0 := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_land, testBit_land, zero_testBit]
  rw [zla_hiMask_eq_mul (Nat.le_of_lt hSh)]
  cases Nat.lt_or_ge i sh with
  | inl hlt =>
    rw [zla_mul_pow2_testBit_lt hlt, Bool.and_false, Bool.false_and]
  | inr hge =>
    have hbPow : b < Nat.pow 2 i :=
      Nat.lt_of_lt_of_le hb (nat_two_pow_le_of_le hge)
    rw [testBit_eq_false_of_lt hbPow, Bool.and_false]

private theorem zla_hi_lt_lor_eq_add {w sh a b : Nat} (hSh : sh < w)
    (hb : b < pow2W sh) :
    wordW w (Nat.lor (Nat.land a (maskW w - (pow2W sh - 1))) b) =
    wordW w (Nat.land a (maskW w - (pow2W sh - 1)) + b) := by
  let hi := Nat.land a (maskW w - (pow2W sh - 1))
  have hDisj : Nat.land hi b = 0 := zla_hi_lt_land_zero hSh hb
  have hAdd : Nat.lor hi b = hi + b := by
    have h := Anneal.NatBitwise.lor_add_land hi b
    rw [hDisj, Nat.add_zero] at h
    exact h
  exact congrArg (wordW w) hAdd

private theorem zla_lor_word_lt {w a b : Nat}
    (ha : a < pow2W w) (hb : b < pow2W w) :
    Nat.lor a b < pow2W w := by
  have hPow : pow2W w = Nat.pow 2 w := rfl
  rw [hPow] at ha hb
  exact Anneal.NatBitwise.lor_lt_two_pow ha hb

private theorem zla_hi_lt_pow2W (w sh a : Nat) :
    Nat.land a (maskW w - (pow2W sh - 1)) < pow2W w := by
  have hMaskLt : maskW w - (pow2W sh - 1) < pow2W w :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (pow2W_pos w) (by decide))
  exact Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right _ _) hMaskLt

private theorem zla_bool_and_intro {a b : Bool}
    (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem zla_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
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

private theorem zla_checkCoreLit_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w v : Nat)
    (h : checkCoreLit arena nid w v = true) :
    checkCoreLit (resolveFreezeArena envFrz arena) nid w v = true := by
  dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena] at h
  dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases hG : idxTrieGet arena nid with
  | none => rw [hG] at h; nomatch h
  | some d =>
    rw [hG] at h
    dsimp only [resolveFreezeNode] at h
    dsimp only [resolveFreezeNode]
    cases hA : d.args with
    | cons _ _ => rw [hA] at h; nomatch h
    | nil =>
      rw [hA] at h
      dsimp only at h
      dsimp only
      cases hTw : (OpTag.beq d.op.tag (.ctrl .lit) && Nat.beq d.op.width w) with
      | false => rw [hTw] at h; nomatch h
      | true =>
        rw [hTw] at h
        have hTagEq : d.op.tag = .ctrl .lit :=
          opTag_eq_of_beq (bool_and_left hTw)
        have hNf : OpTag.beq d.op.tag (.ctrl .freeze) = false := by
          rw [hTagEq]; rfl
        rw [zla_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zla_getCoreUnOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreUnOp (resolveFreezeArena envFrz arena) nid =
      match getCoreUnOp arena nid with
      | none => none
      | some (op, a0) => some (resolveFreezeOp envFrz op, a0) := by
  dsimp only [getCoreUnOp, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    cases d.args with
    | nil => rfl
    | cons x0 r1 =>
      cases r1 with
      | cons _ _ => rfl
      | nil =>
        dsimp only
        cases Nat.blt x0 nid with
        | false => rfl
        | true => rfl

private theorem zla_checkCoreUn1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreUn1 arena nid op a0 = true) :
    checkCoreUn1 (resolveFreezeArena envFrz arena) nid op a0 = true := by
  dsimp only [checkCoreUn1] at h
  dsimp only [checkCoreUn1]
  rw [zla_getCoreUnOp_resolve]
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some u =>
    cases u with
    | mk op2 x0 =>
      rw [hU] at h
      dsimp only at h
      dsimp only
      have hOp := coreOp_eq_of_beq (bool_and_left h)
      have hX0 := nat_eq_of_beq (bool_and_right h)
      rw [hOp, hX0, zla_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf,
          coreOp_beq_refl, nat_beq_refl]
      rfl

private theorem zla_getCoreBinOp_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) :
    getCoreBinOp (resolveFreezeArena envFrz arena) nid =
      match getCoreBinOp arena nid with
      | none => none
      | some (op, a0, a1) => some (resolveFreezeOp envFrz op, a0, a1) := by
  dsimp only [getCoreBinOp, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    cases d.args with
    | nil => rfl
    | cons x0 r1 =>
      cases r1 with
      | nil => rfl
      | cons x1 r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          cases Nat.blt x0 nid && Nat.blt x1 nid with
          | false => rfl
          | true => rfl

private theorem zla_checkCoreBin1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 a1 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreBin1 arena nid op a0 a1 = true) :
    checkCoreBin1 (resolveFreezeArena envFrz arena) nid op a0 a1 = true := by
  dsimp only [checkCoreBin1] at h
  dsimp only [checkCoreBin1]
  rw [zla_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena nid with
  | none => rw [hB] at h; nomatch h
  | some u =>
    cases u with
    | mk op2 aa =>
      cases aa with
      | mk x0 x1 =>
        rw [hB] at h
        dsimp only at h
        dsimp only
        have hX1 := nat_eq_of_beq (bool_and_right h)
        have c1 := bool_and_left h
        have hX0 := nat_eq_of_beq (bool_and_right c1)
        have hOp := coreOp_eq_of_beq (bool_and_left c1)
        rw [hOp, hX0, hX1, zla_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf,
            coreOp_beq_refl, nat_beq_refl, nat_beq_refl]
        rfl

/-! ## 2. Userland Rule `specAlignedOrLtToAdd` & `.eqExact` Gate -/

/-- Exact disjoint-OR-to-ADD rewrite (`ruleId := 26`, `.eqExact`):
under contextual fact `CoreFact.ltPow2 lo sh` (`lo < 2 ^ sh`),
`(x &_w !(2 ^ sh - 1)) |_w lo` equals `(x &_w !(2 ^ sh - 1)) +_w lo`
when `sh < w`, preserving all traps, UB, and poison.
Witness: `n0 = x`, `n1 = lo`, `n2 = hi`, `n3 = maskLit`, `n4 = invMask`,
`fIdx = ltPow2FactIdx`, `imm0 = sh`. -/
@[expose] def specAlignedOrLtToAdd : OpenRuleSpec CoreRuleWitness where
  ruleId := 26
  polarity := .eqExact
  check := fun arena ctx _ lhs rhs cw =>
    match idxTrieGet ctx cw.fIdx with
    | none => false
    | some fc =>
      match fc with
      | .ltPow2 ga gexp =>
        Nat.blt cw.imm0 cw.w &&
        Nat.beq ga cw.n1 &&
        Nat.beq gexp cw.imm0 &&
        checkCoreLit arena cw.n3 cw.w (pow2W cw.imm0 - 1) &&
        checkCoreUn1 arena cw.n4 (CoreOp.bitNot cw.w) cw.n3 &&
        checkCoreBin1 arena cw.n2 (CoreOp.land cw.w) cw.n0 cw.n4 &&
        checkCoreBin1 arena lhs (CoreOp.lor cw.w) cw.n2 cw.n1 &&
        checkCoreBin1 arena rhs (CoreOp.addWrap cw.w) cw.n2 cw.n1
      | .ltConst _ _ => false
      | .geConst _ _ => false
      | .nonzero _ => false
      | .addNoOverflow _ _ _ => false
      | .subNoUnderflow _ _ => false
      | .mulNoOverflow _ _ _ => false

theorem specAlignedOrLtToAdd_sound :
    OpenRuleSound CoreRuleWitness specAlignedOrLtToAdd := by
  intro env arena ctx _ lhs rhs cw hCtx _ hChk
  dsimp only [specAlignedOrLtToAdd] at hChk
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at hChk; nomatch hChk
  | some fc =>
    rw [hG] at hChk
    have hFact := hCtx (idxToPos16 cw.fIdx) fc hG
    cases fc with
    | ltConst _ _ => nomatch hChk
    | geConst _ _ => nomatch hChk
    | nonzero _ => nomatch hChk
    | addNoOverflow _ _ _ => nomatch hChk
    | subNoUnderflow _ _ => nomatch hChk
    | mulNoOverflow _ _ _ => nomatch hChk
    | ltPow2 ga gexp =>
      dsimp only at hChk
      have hRhs := checkCoreBin1_eval env arena (bool_and_right hChk)
      have c6 := bool_and_left hChk
      have hLhs := checkCoreBin1_eval env arena (bool_and_right c6)
      have c5 := bool_and_left c6
      have hHi := checkCoreBin1_eval env arena (bool_and_right c5)
      have c4 := bool_and_left c5
      have hInv := checkCoreUn1_eval env arena (bool_and_right c4)
      have c3 := bool_and_left c4
      have hMask := checkCoreLit_eval env arena (bool_and_right c3)
      have c2 := bool_and_left c3
      have hExp := nat_eq_of_beq (bool_and_right c2)
      have c1 := bool_and_left c2
      have hGa := nat_eq_of_beq (bool_and_right c1)
      have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c1)
      dsimp only [CoreFactHolds] at hFact
      rw [hGa, hExp] at hFact
      have hMaskLt : pow2W cw.imm0 - 1 < pow2W cw.w :=
        Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos cw.imm0) (by decide))
          (nat_two_pow_le_of_le (Nat.le_of_lt hShLt))
      have hInvEq :
          evalCoreNode env arena cw.n4 =
            .ok (maskW cw.w - (pow2W cw.imm0 - 1)) := by
        rw [hInv, hMask]
        dsimp only [evalCoreOp, CoreOp.bitNot, evalBitOpW, withArg1, evalUnaryW]
        rw [wordW_idem, wordW_of_lt hMaskLt]
      dsimp only [specAlignedOrLtToAdd, ValOutcome.evalRel, CoreOp.lor,
        CoreOp.addWrap]
      rw [hLhs, hRhs, hHi, hInvEq]
      cases evalCoreNode env arena cw.n0 with
      | trap _ => rfl
      | immediateUB => rfl
      | poison => rfl
      | ok a =>
        cases hLo : evalCoreNode env arena cw.n1 with
        | trap _ => rfl
        | immediateUB => rfl
        | poison => rfl
        | ok b =>
          have hbSh : b < pow2W cw.imm0 := hFact b hLo
          have hbW : b < pow2W cw.w :=
            Nat.lt_of_lt_of_le hbSh (nat_two_pow_le_of_le (Nat.le_of_lt hShLt))
          have hInvSelf :
              maskW cw.w - (pow2W cw.imm0 - 1) < pow2W cw.w :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _)
              (Nat.sub_lt (pow2W_pos cw.w) (by decide))
          dsimp only [evalCoreOp, CoreOp.land, CoreOp.lor, CoreOp.addWrap,
            evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
            evalArithAtomW]
          rw [wordW_of_lt hInvSelf, wordW_of_lt hbW]
          have hHiLt := zla_hi_lt_pow2W cw.w cw.imm0 (wordW cw.w a)
          rw [wordW_of_lt hHiLt]
          rw [← wordW_of_lt (zla_lor_word_lt hHiLt hbW)]
          exact congrArg ValOutcome.ok (zla_hi_lt_lor_eq_add hShLt hbSh)

theorem specAlignedOrLtToAdd_oraclePreserving :
    OraclePreservingSpec specAlignedOrLtToAdd := by
  intro envFrz arena ctx _ lhs rhs cw h
  dsimp only [specAlignedOrLtToAdd] at h
  dsimp only [specAlignedOrLtToAdd]
  cases hG : idxTrieGet ctx cw.fIdx with
  | none => rw [hG] at h; nomatch h
  | some fc =>
    rw [hG] at h
    cases fc with
    | ltConst _ _ => nomatch h
    | geConst _ _ => nomatch h
    | nonzero _ => nomatch h
    | addNoOverflow _ _ _ => nomatch h
    | subNoUnderflow _ _ => nomatch h
    | mulNoOverflow _ _ _ => nomatch h
    | ltPow2 ga gexp =>
      dsimp only at h
      dsimp only
      have c6 := bool_and_left h; have c5 := bool_and_left c6
      have c4 := bool_and_left c5; have c3 := bool_and_left c4
      have c2 := bool_and_left c3; have c1 := bool_and_left c2
      refine zla_bool_and_intro
        (zla_bool_and_intro
          (zla_bool_and_intro
            (zla_bool_and_intro
              (zla_bool_and_intro
                (zla_bool_and_intro
                  (zla_bool_and_intro (bool_and_left c1) (bool_and_right c1))
                  (bool_and_right c2))
                (zla_checkCoreLit_resolve envFrz arena _ _ _
                  (bool_and_right c3)))
              (zla_checkCoreUn1_resolve_nonFreeze envFrz arena _ _ _ rfl
                (bool_and_right c4)))
            (zla_checkCoreBin1_resolve_nonFreeze envFrz arena _ _ _ _ rfl
              (bool_and_right c5)))
          (zla_checkCoreBin1_resolve_nonFreeze envFrz arena lhs _ _ _ rfl
            (bool_and_right c6)))
        (zla_checkCoreBin1_resolve_nonFreeze envFrz arena rhs _ _ _ rfl
          (bool_and_right h))

/-- Extended 26-rule pack prepending `specAlignedOrLtToAdd` (`ruleId := 26`) to
`coreFreezeRuleSpecs` without modifying `OpenRulePack` or `FreezeOracle`. -/
@[expose] def advRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specAlignedOrLtToAdd :: coreFreezeRuleSpecs

theorem advRuleSpecs_sound : OpenSpecsSound advRuleSpecs :=
  ⟨specAlignedOrLtToAdd_sound, coreFreezeRulePack.sound⟩

theorem advRuleSpecs_oraclePreserving :
    AllOraclePreserving advRuleSpecs :=
  ⟨specAlignedOrLtToAdd_oraclePreserving,
   coreFreezeRuleSpecs_oraclePreserving⟩

/-- Userland-extensible `.eqExact` MIR-capture gate parameterized over any
sound, oracle-preserving `OpenRuleSpec W` pack. -/
theorem ext_mir_capture_eq_gate {W : Type}
    (specs : List (OpenRuleSpec W))
    (hSpecs : OpenSpecsSound specs)
    (hPres : AllOraclePreserving specs)
    (w : IntWidth) (body : Body)
    (lowered : LoweredMirCore) (optNodes : List CoreNode)
    (Pre : (Nat → Nat) → (Nat → Nat) → Prop)
    (cfs : List (CertifiedPureLiftFact
      (extendArenaWithOpt lowered optNodes) Pre))
    (steps : BinSeq (Nat × OpenStep W)) (optRetNode : Nat)
    (hLower : lowerMirBodyToCore w body = some lowered)
    (hBound : lowered.nextId + optNodes.length ≤ 65535)
    (hGoal : verifyOpenDagGoal specs
               (extendArenaWithOpt lowered optNodes)
               (buildCoreCtxTrie (certifiedFactList cfs))
               steps lowered.retNode optRetNode .eqExact = true)
    (env envFrz : Nat → Nat) (hPre : Pre env envFrz)
    (hAllOk : AllNodesOkBelow env envFrz (extendArenaWithOpt lowered optNodes)
                lowered.nextId) :
    ∃ v,
      evalCoreNodeWithOracle env envFrz
        (extendArenaWithOpt lowered optNodes) optRetNode = .ok v ∧
      Anneal.MirWp.Returns body (mirScalarArgs w body.argumentCount env)
        (mirScalarOfNat w v) := by
  have hExt := extendArenaWithOpt_extends lowered optNodes hBound
  let ⟨v, hSrc, hRet⟩ := lowerMirBodyToCore_returns w body lowered
    (extendArenaWithOpt lowered optNodes) hLower hExt env envFrz hAllOk
  have hEq := verifyOpenDagGoal_oracle_sound specs hSpecs hPres env envFrz
    (extendArenaWithOpt lowered optNodes)
    (buildCoreCtxTrie (certifiedFactList cfs))
    steps lowered.retNode optRetNode .eqExact
    (buildCoreCtxTrie_certified_holds cfs env envFrz hPre) hGoal
  exact ⟨v, hEq.symm.trans hSrc, hRet⟩

/-! ## 3. `max_trailing_bytes` (`size_phase > 0`, `align = 4`) -/

/-- Synthetic inlined `Trusted.MirAst.Body` modeling
`TrailingSliceLayout::max_trailing_bytes` (`zerocopy/src/layout.rs:252`) for
`size_align = 4`, `size_phase ∈ {1, 2, 3}` with exact unmasked
`initial_padding = 4 - size_phase` (`layout.rs:321`):
- `_1 = available_bytes`, `_2 = size_base`, `_3 = size_phase`. -/
@[expose] def maxTrailingPosBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u, u, u, u, u]
  , identity := "zerocopy::layout::TrailingSliceLayout::max_trailing_pos_a4"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨4, []⟩
                (.binaryOp .addUnchecked (.copy ⟨2, []⟩) (zlaUsizeConst 4))
            , .assign ⟨5, []⟩
                (.binaryOp .subUnchecked (.copy ⟨1, []⟩) (.move ⟨4, []⟩))
            , .assign ⟨6, []⟩ (.unaryOp .not (zlaUsizeConst 3))
            , .assign ⟨7, []⟩
                (.binaryOp .bitAnd (.move ⟨5, []⟩) (.move ⟨6, []⟩))
            , .assign ⟨8, []⟩
                (.binaryOp .sub (zlaUsizeConst 4) (.copy ⟨3, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitOr (.move ⟨7, []⟩) (.move ⟨8, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def maxTrailingLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize maxTrailingPosBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem maxTrailingLowered_eq :
    lowerMirBodyToCore .isize maxTrailingPosBody = some maxTrailingLowered :=
  rfl

@[expose] def maxTrailingOptNodes : List CoreNode :=
  [ { op := CoreOp.addWrap 64, args := [1, 3] },   -- 12: size_base +_w 4
    { op := CoreOp.subWrap 64, args := [0, 12] },  -- 13: avail -_w (sb +_w 4)
    { op := CoreOp.land 64, args := [13, 7] },     -- 14: aligned_bytes
    { op := CoreOp.lor 64, args := [14, 10] },     -- 15: aligned | initial_pad
    { op := CoreOp.addWrap 64, args := [14, 10] }, -- 16: aligned + initial_pad
    { op := CoreOp.subWrap 64, args := [0, 4] } ]  -- 17: avail -_w min_size

@[expose] def maxTrailingFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt maxTrailingLowered maxTrailingOptNodes

@[expose] def MaxTrailingPre (env _envFrz : Nat → Nat) : Prop :=
  wordW 64 (env 1) + 4 < pow2W 64 ∧
  wordW 64 (env 1) + 4 ≤ wordW 64 (env 0) ∧
  1 ≤ wordW 64 (env 2) ∧
  wordW 64 (env 2) ≤ 3

@[expose] def maxTrailingPureLiftEval (env : Nat → Nat) :
    EvalOutcome (FuncOut (Sum (Nat × Nat × Nat) (LoanId × SubPath))) :=
  evalFnValue (zlaValAlg (Nat × Nat × Nat) (0, 0, 0))
    [⟨.byVal,
      .inl (wordW 64 (env 0), wordW 64 (env 1), wordW 64 (env 2))⟩]
    .skip
    (.use (.localSub 0 []))

theorem maxTrailingPureLiftEval_eq (env : Nat → Nat) :
    maxTrailingPureLiftEval env =
      .ok ⟨.inl (wordW 64 (env 0), wordW 64 (env 1), wordW 64 (env 2)), []⟩ :=
  rfl

@[expose] def maxTrailingPureLiftPost
    (out : FuncOut (Sum (Nat × Nat × Nat) (LoanId × SubPath))) : Prop :=
  match out.ret with
  | .inl t =>
    t.2.1 + 4 < pow2W 64 ∧ t.2.1 + 4 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ 3
  | .inr _ => False

theorem maxTrailingPureLift_spec (env envFrz : Nat → Nat)
    (hPre : MaxTrailingPre env envFrz) :
    HoldsFnSpec (maxTrailingPureLiftEval env) maxTrailingPureLiftPost := by
  rw [maxTrailingPureLiftEval_eq]
  exact hPre

@[expose] def maxTrailingFactAdd :
    CertifiedPureLiftFact maxTrailingFullArena MaxTrailingPre :=
  certifiedAddNoOverflowOfPureLift maxTrailingFullArena MaxTrailingPre
    maxTrailingPureLiftEval maxTrailingPureLiftPost 64 1 3
    maxTrailingPureLift_spec
    (fun env envFrz res a b _hPre hEv hPost ha hb => by
      have h1 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 1 =
          .ok (wordW 64 (env 1)) := rfl
      have h3 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 3 =
          .ok 4 := rfl
      rw [h1] at ha; rw [h3] at hb
      injection ha with haEq; injection hb with hbEq
      rw [maxTrailingPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← haEq, ← hbEq]
      exact hPost.1)

@[expose] def maxTrailingFactSub :
    CertifiedPureLiftFact maxTrailingFullArena MaxTrailingPre :=
  certifiedSubNoUnderflowOfPureLift maxTrailingFullArena MaxTrailingPre
    maxTrailingPureLiftEval maxTrailingPureLiftPost 0 4
    maxTrailingPureLift_spec
    (fun env envFrz res a b hPre hEv hPost ha hb => by
      have h0 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 0 =
          .ok (wordW 64 (env 0)) := rfl
      have h1 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 1 =
          .ok (wordW 64 (env 1)) := rfl
      have h3 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 3 =
          .ok 4 := rfl
      have hLt : Nat.blt (wordW 64 (env 1) + 4) (pow2W 64) = true :=
        (nat_blt_iff _ _).2 hPre.1
      have h4 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 4 =
          .ok (wordW 64 (env 1) + 4) := by
        rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 4 1 3
          (CoreOp.addNuw 64) rfl (by decide) (by decide), h1, h3]
        dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addNuw,
          evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
          evalArithAtomW]
        rw [wordW_idem, wordW_of_lt (by decide : 4 < pow2W 64), hLt]
      rw [h0] at ha; rw [h4] at hb
      injection ha with haEq; injection hb with hbEq
      rw [maxTrailingPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← haEq, ← hbEq]
      exact hPost.2.1)

private theorem zla_sub_four_lt_four {p : Nat} (hLo : 1 ≤ p) (hHi : p ≤ 3) :
    wordW 64 (pow2W 64 + 4 - p) < pow2W 2 := by
  have hLe4 : p ≤ 4 := Nat.le_trans hHi (by decide)
  have hSubEq : pow2W 64 + 4 - p = pow2W 64 + (4 - p) :=
    Nat.add_sub_assoc hLe4 (pow2W 64)
  have hDiffLt4 : 4 - p < 4 := by
    cases p with
    | zero => nomatch hLo
    | succ p' =>
      exact Nat.sub_lt (by decide : 0 < 4) (Nat.zero_lt_succ p')
  have hDiffLt64 : 4 - p < pow2W 64 :=
    Nat.lt_trans hDiffLt4 (by decide)
  rw [hSubEq]
  dsimp only [wordW]
  have h1 : pow2W 64 * 1 + (4 - p) = pow2W 64 + (4 - p) := by
    rw [Nat.mul_one]
  rw [← h1, nat_mul_add_mod_self_left, nat_mod_eq_of_lt hDiffLt64]
  exact hDiffLt4

@[expose] def maxTrailingFactPadBound :
    CertifiedPureLiftFact maxTrailingFullArena MaxTrailingPre :=
  certifiedLtPow2OfPureLift maxTrailingFullArena MaxTrailingPre
    maxTrailingPureLiftEval maxTrailingPureLiftPost 10 2
    maxTrailingPureLift_spec
    (fun env envFrz res v _hPre hEv hPost hv => by
      have h9 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 9 =
          .ok 4 := rfl
      have h2 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 2 =
          .ok (wordW 64 (env 2)) := rfl
      have h10 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 10 =
          .ok (wordW 64 (pow2W 64 + 4 - wordW 64 (env 2))) := by
        rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 10 9 2
          (CoreOp.subWrap 64) rfl (by decide) (by decide), h9, h2]
        dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subWrap,
          evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
          evalArithAtomW]
        rw [wordW_idem, wordW_of_lt (by decide : 4 < pow2W 64)]
      rw [h10] at hv
      injection hv with hvEq
      rw [maxTrailingPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← hvEq]
      exact zla_sub_four_lt_four hPost.2.2.1 hPost.2.2.2)

@[expose] def maxTrailingSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.branch
        (.single (0, .applyRule 12 12 4
          { w := 64, fIdx := 0, n0 := 1, n1 := 3 }))
        (.single (1, .symm 0)))
      (.branch
        (.single (2, .applyRule 13 17 5
          { w := 64, fIdx := 1, n0 := 0, n1 := 4 }))
        (.single (3, .symm 2))))
    (.branch
      (.branch
        (.branch
          (.single (4, .refl 0))
          (.single (5, .congBin 17 13 4 1)))
        (.branch
          (.single (6, .trans 3 5))
          (.single (7, .refl 7))))
      (.branch
        (.branch
          (.single (8, .congBin 8 14 6 7))
          (.single (9, .refl 10)))
        (.branch
          (.single (10, .congBin 11 15 8 9))
          (.branch
            (.single (11, .applyRule 26 15 16
              { w := 64, fIdx := 2, n0 := 13, n1 := 10, n2 := 14,
                n3 := 6, n4 := 7, imm0 := 2 }))
            (.single (12, .trans 10 11))))))

theorem maxTrailing_eq_check :
    verifyOpenDagGoal advRuleSpecs maxTrailingFullArena
      (buildCoreCtxTrie (certifiedFactList
        [maxTrailingFactAdd, maxTrailingFactSub, maxTrailingFactPadBound]))
      maxTrailingSteps maxTrailingLowered.retNode 16 .eqExact = true :=
  rfl

private theorem zla_lt_cases_8 {n : Nat} (h : n < 8) :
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

private theorem maxTrailing_allNodesOk (env envFrz : Nat → Nat)
    (hPre : MaxTrailingPre env envFrz) :
    AllNodesOkBelow env envFrz maxTrailingFullArena
      maxTrailingLowered.nextId := by
  intro nid hLt
  have h0 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 0 =
      .ok (wordW 64 (env 0)) := rfl
  have h1 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 1 =
      .ok (wordW 64 (env 1)) := rfl
  have h3 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 3 =
      .ok 4 := rfl
  have hLtB : Nat.blt (wordW 64 (env 1) + 4) (pow2W 64) = true :=
    (nat_blt_iff _ _).2 hPre.1
  have hLeB : Nat.ble (wordW 64 (env 1) + 4) (wordW 64 (env 0)) = true :=
    (nat_ble_iff _ _).2 hPre.2.1
  have h4Ok : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 4 =
      .ok (wordW 64 (env 1) + 4) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 4 1 3
      (CoreOp.addNuw 64) rfl (by decide) (by decide), h1, h3]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addNuw,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    rw [wordW_idem, wordW_of_lt (by decide : 4 < pow2W 64), hLtB]
  have h5Ok : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 5 =
      .ok (wordW 64 (env 0) - (wordW 64 (env 1) + 4)) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 5 0 4
      (CoreOp.subNuw 64) rfl (by decide) (by decide), h0, h4Ok]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subNuw,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    rw [wordW_idem, wordW_of_lt hPre.1, hLeB]
  have h7Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz maxTrailingFullArena 7 = .ok v :=
    ⟨_, rfl⟩
  have h8Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz maxTrailingFullArena 8 = .ok v :=
    let ⟨v7, hv7⟩ := h7Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 8 5 7
        (CoreOp.land 64) rfl (by decide) (by decide), h5Ok, hv7]
      exact ⟨_, rfl⟩
  have h10Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz maxTrailingFullArena 10 = .ok v :=
    ⟨_, rfl⟩
  have h11Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz maxTrailingFullArena 11 = .ok v :=
    let ⟨v8, hv8⟩ := h8Ok
    let ⟨v10, hv10⟩ := h10Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 11 8 10
        (CoreOp.lor 64) rfl (by decide) (by decide), hv8, hv10]
      exact ⟨_, rfl⟩
  cases hB1 : Nat.blt nid 8 with
  | true =>
    cases zla_lt_cases_8 ((nat_blt_iff _ _).1 hB1) with
    | inl h => rw [h]; exact ⟨_, rfl⟩
    | inr r1 =>
      cases r1 with
      | inl h => rw [h]; exact ⟨_, rfl⟩
      | inr r2 =>
        cases r2 with
        | inl h => rw [h]; exact ⟨_, rfl⟩
        | inr r3 =>
          cases r3 with
          | inl h => rw [h]; exact ⟨_, rfl⟩
          | inr r4 =>
            cases r4 with
            | inl h => rw [h]; exact ⟨_, h4Ok⟩
            | inr r5 =>
              cases r5 with
              | inl h => rw [h]; exact ⟨_, h5Ok⟩
              | inr r6 =>
                cases r6 with
                | inl h => rw [h]; exact ⟨_, rfl⟩
                | inr h => rw [h]; exact h7Ok
  | false =>
    have hGe8 : 8 ≤ nid := Nat.le_of_not_lt (fun h => by
      have ht := (nat_blt_iff nid 8).2 h
      rw [hB1] at ht; nomatch ht)
    have hSubLt : nid - 8 < 4 := Nat.sub_lt_left_of_lt_add hGe8 hLt
    have hSub := Nat.add_sub_of_le hGe8
    cases zla_lt_cases_8 (Nat.lt_trans hSubLt (by decide)) with
    | inl h => rw [← hSub, h]; exact h8Ok
    | inr r1 =>
      cases r1 with
      | inl h => rw [← hSub, h]; exact ⟨_, rfl⟩
      | inr r2 =>
        cases r2 with
        | inl h => rw [← hSub, h]; exact h10Ok
        | inr r3 =>
          cases r3 with
          | inl h => rw [← hSub, h]; exact h11Ok
          | inr r4 =>
            have hGe4 : 4 ≤ nid - 8 := by
              cases r4 with
              | inl h => rw [h]; decide
              | inr r5 =>
                cases r5 with
                | inl h => rw [h]; decide
                | inr r6 =>
                  cases r6 with
                  | inl h => rw [h]; decide
                  | inr h => rw [h]; decide
            have hGe12 : 12 ≤ nid := by
              have h2 : 8 + 4 ≤ 8 + (nid - 8) :=
                Nat.add_le_add_left hGe4 8
              rw [hSub] at h2
              exact h2
            exact False.elim (Nat.not_lt_of_ge hGe12 hLt)

/-- **End-to-End `max_trailing_bytes` (`phase > 0`, `align = 4`) Theorem:**
Under `size_base + 4 ≤ available_bytes` and `1 ≤ size_phase ≤ 3`,
unmasked `aligned_bytes | initial_padding` (`initial_padding = 4 - size_phase`)
returns the exact arithmetic sum `aligned_bytes +_w initial_padding` under
`Anneal.MirWp.Returns`. -/
theorem zc_mir_max_trailing_phase_pos_or_eq_add (env envFrz : Nat → Nat)
    (hPre : MaxTrailingPre env envFrz) :
    let avail := wordW 64 (env 0)
    let base := wordW 64 (env 1)
    let phase := wordW 64 (env 2)
    let extra := wordW 64 (pow2W 64 + avail - wordW 64 (base + 4))
    let aligned := Nat.land extra (maskW 64 - 3)
    let initPad := wordW 64 (pow2W 64 + 4 - phase)
    Anneal.MirWp.Returns maxTrailingPosBody (mirScalarArgs .isize 3 env)
      (mirScalarOfNat .isize (wordW 64 (aligned + initPad))) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_eq_gate advRuleSpecs
    advRuleSpecs_sound advRuleSpecs_oraclePreserving .isize
    maxTrailingPosBody maxTrailingLowered maxTrailingOptNodes MaxTrailingPre
    [maxTrailingFactAdd, maxTrailingFactSub, maxTrailingFactPadBound]
    maxTrailingSteps 16 maxTrailingLowered_eq (by decide) maxTrailing_eq_check
    env envFrz hPre (maxTrailing_allNodesOk env envFrz hPre)
  have h12 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 12 =
      .ok (wordW 64 (wordW 64 (env 1) + 4)) := by
    have h1 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 1 =
        .ok (wordW 64 (env 1)) := rfl
    have h3 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 3 =
        .ok 4 := rfl
    rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 12 1 3
      (CoreOp.addWrap 64) rfl (by decide) (by decide), h1, h3]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addWrap,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    rw [wordW_idem, wordW_of_lt (by decide : 4 < pow2W 64)]
  have h13 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 13 =
      .ok (wordW 64 (pow2W 64 + wordW 64 (env 0) -
        wordW 64 (wordW 64 (env 1) + 4))) := by
    have h0 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 0 =
        .ok (wordW 64 (env 0)) := rfl
    rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 13 0 12
      (CoreOp.subWrap 64) rfl (by decide) (by decide), h0, h12]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subWrap,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    repeat rw [wordW_idem]
  have h14 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 14 =
      .ok (Nat.land (wordW 64 (pow2W 64 + wordW 64 (env 0) -
        wordW 64 (wordW 64 (env 1) + 4))) (maskW 64 - 3)) := by
    have h7 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 7 =
        .ok (maskW 64 - 3) := rfl
    rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 14 13 7
      (CoreOp.land 64) rfl (by decide) (by decide), h13, h7]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.land, evalCoreOp,
      evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind]
    have hMaskLt : maskW 64 - 3 < pow2W 64 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide : maskW 64 < pow2W 64)
    rw [wordW_idem, wordW_of_lt hMaskLt]
  have h10 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 10 =
      .ok (wordW 64 (pow2W 64 + 4 - wordW 64 (env 2))) := by
    have h9 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 9 =
        .ok 4 := rfl
    have h2 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 2 =
        .ok (wordW 64 (env 2)) := rfl
    rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 10 9 2
      (CoreOp.subWrap 64) rfl (by decide) (by decide), h9, h2]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.subWrap,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    rw [wordW_idem, wordW_of_lt (by decide : 4 < pow2W 64)]
  have h16 : evalCoreNodeWithOracle env envFrz maxTrailingFullArena 16 =
      .ok (wordW 64 (Nat.land (wordW 64 (pow2W 64 + wordW 64 (env 0) -
        wordW 64 (wordW 64 (env 1) + 4))) (maskW 64 - 3) +
        wordW 64 (pow2W 64 + 4 - wordW 64 (env 2)))) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz maxTrailingFullArena 16 14 10
      (CoreOp.addWrap 64) rfl (by decide) (by decide), h14, h10]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addWrap,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    have hAlLt :
        Nat.land (wordW 64 (pow2W 64 + wordW 64 (env 0) -
          wordW 64 (wordW 64 (env 1) + 4))) (maskW 64 - 3) < pow2W 64 :=
      Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right _ _)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide : maskW 64 < pow2W 64))
    rw [wordW_of_lt hAlLt, wordW_idem]
  have hOpt' :
      evalCoreNodeWithOracle env envFrz maxTrailingFullArena 16 = .ok v :=
    hOpt
  rw [h16] at hOpt'
  injection hOpt' with hv
  rw [← hv] at hRet
  exact hRet

/-! ## 4. `TrailingSliceLayout::size_offset` (`align = 4`) -/

/-- Synthetic inlined `Trusted.MirAst.Body` modeling
`TrailingSliceLayout::size_offset` (`zerocopy/src/layout.rs:221-234`) for
`size_align = 4`:
`aligned_base = size_base & !3`, returning `aligned_base | size_phase`.
- `_1 = size_base`, `_2 = size_phase`. -/
@[expose] def sizeOffsetOrBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u]
  , identity := "zerocopy::layout::TrailingSliceLayout::size_offset_a4"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩ (.unaryOp .not (zlaUsizeConst 3))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.move ⟨3, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitOr (.move ⟨4, []⟩) (.copy ⟨2, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def sizeOffsetLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize sizeOffsetOrBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem sizeOffsetLowered_eq :
    lowerMirBodyToCore .isize sizeOffsetOrBody = some sizeOffsetLowered :=
  rfl

@[expose] def sizeOffsetOptNodes : List CoreNode :=
  [ { op := CoreOp.addWrap 64, args := [4, 1] } ] -- 6: aligned_base + phase

@[expose] def sizeOffsetFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt sizeOffsetLowered sizeOffsetOptNodes

@[expose] def SizeOffsetPre (env _envFrz : Nat → Nat) : Prop :=
  wordW 64 (env 1) < pow2W 2

@[expose] def sizeOffsetPureLiftEval (env : Nat → Nat) :
    EvalOutcome (FuncOut (Sum Nat (LoanId × SubPath))) :=
  evalFnValue (zlaValAlg Nat 0)
    [⟨.byVal, .inl (wordW 64 (env 1))⟩]
    .skip
    (.use (.localSub 0 []))

theorem sizeOffsetPureLiftEval_eq (env : Nat → Nat) :
    sizeOffsetPureLiftEval env = .ok ⟨.inl (wordW 64 (env 1)), []⟩ :=
  rfl

@[expose] def sizeOffsetFactPhaseBound :
    CertifiedPureLiftFact sizeOffsetFullArena SizeOffsetPre :=
  certifiedLtPow2OfPureLift sizeOffsetFullArena SizeOffsetPre
    sizeOffsetPureLiftEval
    (fun out => match out.ret with | .inl p => p < pow2W 2 | .inr _ => False)
    1 2
    (fun env envFrz hPre => by rw [sizeOffsetPureLiftEval_eq]; exact hPre)
    (fun env envFrz res v _hPre hEv hPost hv => by
      have h1 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 1 =
          .ok (wordW 64 (env 1)) := rfl
      rw [h1] at hv
      injection hv with hvEq
      rw [sizeOffsetPureLiftEval_eq] at hEv
      injection hEv with hRes
      rw [← hRes] at hPost
      rw [← hvEq]
      exact hPost)

@[expose] def sizeOffsetSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .single (0, .applyRule 26 5 6
    { w := 64, fIdx := 0, n0 := 0, n1 := 1, n2 := 4, n3 := 2, n4 := 3,
      imm0 := 2 })

theorem sizeOffset_eq_check :
    verifyOpenDagGoal advRuleSpecs sizeOffsetFullArena
      (buildCoreCtxTrie (certifiedFactList [sizeOffsetFactPhaseBound]))
      sizeOffsetSteps sizeOffsetLowered.retNode 6 .eqExact = true :=
  rfl

private theorem sizeOffset_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz sizeOffsetFullArena
      sizeOffsetLowered.nextId := by
  intro nid hLt
  have h3Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 3 = .ok v :=
    ⟨_, rfl⟩
  have h4Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 4 = .ok v :=
    ⟨_, rfl⟩
  have h5Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 5 = .ok v :=
    let ⟨v4, hv4⟩ := h4Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz sizeOffsetFullArena 5 4 1
        (CoreOp.lor 64) rfl (by decide) (by decide), hv4]
      exact ⟨_, rfl⟩
  cases zla_lt_cases_8 (Nat.lt_trans hLt (by decide)) with
  | inl h => rw [h]; exact ⟨_, rfl⟩
  | inr r1 =>
    cases r1 with
    | inl h => rw [h]; exact ⟨_, rfl⟩
    | inr r2 =>
      cases r2 with
      | inl h => rw [h]; exact ⟨_, rfl⟩
      | inr r3 =>
        cases r3 with
        | inl h => rw [h]; exact h3Ok
        | inr r4 =>
          cases r4 with
          | inl h => rw [h]; exact h4Ok
          | inr r5 =>
            cases r5 with
            | inl h => rw [h]; exact h5Ok
            | inr r6 =>
              have hGe6 : 6 ≤ nid := by
                cases r6 with
                | inl h => rw [h]; decide
                | inr h => rw [h]; decide
              exact False.elim (Nat.not_lt_of_ge hGe6 hLt)

/-- **End-to-End `TrailingSliceLayout::size_offset` (`align = 4`) Theorem:**
Under `size_phase < 4`, `(size_base & !3) | size_phase` (`layout.rs:233`)
returns the exact sum `(size_base & !3) +_w size_phase` (`layout.rs:219`) under
`Anneal.MirWp.Returns`. -/
theorem zc_mir_size_offset_or_eq_add (env envFrz : Nat → Nat)
    (hPre : SizeOffsetPre env envFrz) :
    let alignedBase := Nat.land (wordW 64 (env 0)) (maskW 64 - 3)
    Anneal.MirWp.Returns sizeOffsetOrBody (mirScalarArgs .isize 2 env)
      (mirScalarOfNat .isize (wordW 64 (alignedBase + wordW 64 (env 1)))) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_eq_gate advRuleSpecs
    advRuleSpecs_sound advRuleSpecs_oraclePreserving .isize
    sizeOffsetOrBody sizeOffsetLowered sizeOffsetOptNodes SizeOffsetPre
    [sizeOffsetFactPhaseBound] sizeOffsetSteps 6 sizeOffsetLowered_eq
    (by decide) sizeOffset_eq_check env envFrz hPre
    (sizeOffset_allNodesOk env envFrz)
  have h3 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 3 =
      .ok (maskW 64 - 3) :=
    rfl
  have h4 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 4 =
      .ok (Nat.land (wordW 64 (env 0)) (maskW 64 - 3)) := by
    have h0 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 0 =
        .ok (wordW 64 (env 0)) := rfl
    rw [evalCoreNodeWithOracle_arity2 env envFrz sizeOffsetFullArena 4 0 3
      (CoreOp.land 64) rfl (by decide) (by decide), h0, h3]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.land, evalCoreOp,
      evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind]
    have hMaskLt : maskW 64 - 3 < pow2W 64 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide : maskW 64 < pow2W 64)
    rw [wordW_idem, wordW_of_lt hMaskLt]
  have h1 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 1 =
      .ok (wordW 64 (env 1)) :=
    rfl
  have h6 : evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 6 =
      .ok (wordW 64 (Nat.land (wordW 64 (env 0)) (maskW 64 - 3) +
        wordW 64 (env 1))) := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz sizeOffsetFullArena 6 4 1
      (CoreOp.addWrap 64) rfl (by decide) (by decide), h4, h1]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, CoreOp.addWrap,
      evalCoreOp, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      evalArithAtomW]
    have hAbLt :
        Nat.land (wordW 64 (env 0)) (maskW 64 - 3) < pow2W 64 :=
      Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right _ _)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide : maskW 64 < pow2W 64))
    rw [wordW_of_lt hAbLt, wordW_idem]
  have hOpt' :
      evalCoreNodeWithOracle env envFrz sizeOffsetFullArena 6 = .ok v :=
    hOpt
  rw [h6] at hOpt'
  injection hOpt' with hv
  rw [← hv] at hRet
  exact hRet

/-! ## 5. Fail-Closed Negative Controls -/

/-- Overlapping-mask MIR pair `(x & 6) | (y & 3)` vs. `(x & 6) + (y & 3)`. -/
@[expose] def overlapOrMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u]
  , identity := "anneal::canary::overlap_or_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (zlaUsizeConst 6))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.copy ⟨2, []⟩) (zlaUsizeConst 3))
            , .assign ⟨0, []⟩
                (.binaryOp .bitOr (.move ⟨3, []⟩) (.move ⟨4, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def overlapAddMirBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u]
  , identity := "anneal::canary::overlap_add_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (zlaUsizeConst 6))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.copy ⟨2, []⟩) (zlaUsizeConst 3))
            , .assign ⟨0, []⟩
                (.binaryOp .add (.move ⟨3, []⟩) (.move ⟨4, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

/-- **Negative Control 1 (Overlapping Masks Break `OR == ADD`):**
With masks `6` (`0b110`) and `3` (`0b011`) on `(7, 3)`, `overlapOrMirBody`
returns `7` whereas `overlapAddMirBody` returns `9`. -/
theorem zc_overlap_mask_or_ne_add_neg :
    ¬ (∃ out,
        Anneal.MirWp.Returns overlapOrMirBody
          [mirScalarOfNat .isize 7, mirScalarOfNat .isize 3] out ∧
        Anneal.MirWp.Returns overlapAddMirBody
          [mirScalarOfNat .isize 7, mirScalarOfNat .isize 3] out) := by
  intro ⟨out, hOr, hAdd⟩
  have hRunOr :
      Anneal.MirWp.Runs overlapOrMirBody 8
        [mirScalarOfNat .isize 7, mirScalarOfNat .isize 3]
        (mirScalarOfNat .isize 7) :=
    rfl
  have hRunAdd :
      Anneal.MirWp.Runs overlapAddMirBody 8
        [mirScalarOfNat .isize 7, mirScalarOfNat .isize 3]
        (mirScalarOfNat .isize 9) :=
    rfl
  have h7 := Anneal.MirWp.run_result_unique hRunOr hOr
  have h9 := Anneal.MirWp.run_result_unique hRunAdd hAdd
  have h79 : mirScalarOfNat .isize 7 = mirScalarOfNat .isize 9 :=
    h7.trans h9.symm
  nomatch h79

/-- **Negative Control 2 (`specAlignedOrLtToAdd` Rejects Missing Fact & Bad
Shift):** Rejects when `ctx` omits `ltPow2`, and on a shift-consistent arena
and context rejects `cw.imm0 ≥ cw.w` solely via `Nat.blt`. -/
theorem specAlignedOrLtToAdd_fail_closed_neg :
    let arenaShift : IdxTrie CoreNode :=
      idxTrieSet
        (idxTrieSet
          (idxTrieSet
            (idxTrieSet
              (idxTrieSet
                (idxTrieSet
                  (idxTrieSet .leaf 0 { op := CoreOp.var 64 0, args := [] })
                  1 { op := CoreOp.var 64 1, args := [] })
                2 { op := CoreOp.lit 64 (pow2W 64 - 1), args := [] })
              3 { op := CoreOp.bitNot 64, args := [2] })
            4 { op := CoreOp.land 64, args := [0, 3] })
          5 { op := CoreOp.lor 64, args := [4, 1] })
        6 { op := CoreOp.addWrap 64, args := [4, 1] }
    let ctxShift : IdxTrie CoreFact :=
      idxTrieSet .leaf 0 (.ltPow2 1 64)
    let cwShift : CoreRuleWitness :=
      { w := 64, fIdx := 0, n0 := 0, n1 := 1, n2 := 4, n3 := 2, n4 := 3,
        imm0 := 64 }
    let arenaOk : IdxTrie CoreNode :=
      idxTrieSet
        (idxTrieSet arenaShift 2 { op := CoreOp.lit 64 3, args := [] })
        3 { op := CoreOp.bitNot 64, args := [2] }
    (Nat.beq 1 cwShift.n1 &&
     Nat.beq 64 cwShift.imm0 &&
     checkCoreLit arenaShift cwShift.n3 cwShift.w (pow2W cwShift.imm0 - 1) &&
     checkCoreUn1 arenaShift cwShift.n4 (CoreOp.bitNot cwShift.w) cwShift.n3 &&
     checkCoreBin1 arenaShift cwShift.n2 (CoreOp.land cwShift.w)
       cwShift.n0 cwShift.n4 &&
     checkCoreBin1 arenaShift 5 (CoreOp.lor cwShift.w)
       cwShift.n2 cwShift.n1 &&
     checkCoreBin1 arenaShift 6 (CoreOp.addWrap cwShift.w)
       cwShift.n2 cwShift.n1) = true ∧
    specAlignedOrLtToAdd.check arenaShift ctxShift .leaf 5 6 cwShift = false ∧
    specAlignedOrLtToAdd.check arenaOk .leaf .leaf 5 6
      { w := 64, fIdx := 0, n0 := 0, n1 := 1, n2 := 4, n3 := 2, n4 := 3,
        imm0 := 2 } = false :=
  ⟨rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyLayoutAdvance

end
