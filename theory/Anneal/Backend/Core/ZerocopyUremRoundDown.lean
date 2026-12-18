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
# Extensible Open-Rule Proof: Unsigned Remainder Alignment Collapse
# (`Anneal.Backend.Core.ZerocopyUremRoundDown`)

Decoupled Pass-1 (`0`-TCB) extensible `OpenRulePack` verification targeting
zerocopy's `SliceDst` remainder-alignment optimization
(`zerocopy/src/layout.rs:1803-1824`):

> "The remainder is `max_slice_bytes - elems * elem_size`.
> Writing it as a remainder exposes its bound to the optimizer: when
> `elem_size <= size_align`, rounding the remainder down to `size_align` always
> gives zero."

1. **Mathematical Remainder Collapse (`urem_round_down_zero`):**
   For any `sh < w` (`size_align = 2 ^ sh`) and `0 < elem <= 2 ^ sh`, every
   bit at index `i >= sh` of `bytes % elem` is `false` while every bit at
   index `i < sh` of `!(2 ^ sh - 1)` is `false`, so
   `((bytes %_w elem) &_w !(2 ^ sh - 1)) = 0` and
   `max_rounded - ((bytes % elem) & !(2 ^ sh - 1)) = max_rounded`.
2. **Open Rewrite Rule (`specUremRoundDownZero`, `ruleId := 34`):**
   Certifies `((x urem_w c) &_w !(2 ^ sh - 1)) ⊑ 0` whenever `sh < w`,
   `0 < c <= 2 ^ sh`, and `x` is known-safe (`isKnownSafe`). Proves
   `OpenRuleSound`, `OraclePreservingSpec`, and Core DAG refinement via
   `verifyOpenDagGoal_oracle_sound_refines` (`zc_core_urem_elem6_align8`).
3. **Synthetic Straight-Line MIR Model
   (`zc_mir_urem_round_down_elem6_align8`):**
   Evaluates a synthetic `uremRoundDownElem6Align8Body`
   (`(max_slice_bytes % 6) & !7`, non-power-of-two `elem_size = 6 <= 8`)
   under `Anneal.MirWp.Returns` returning `0` across all 64-bit inputs.
   Capturing verbatim `validate_cast_and_convert_metadata` MIR remains out of
   scope here (`NonZeroUsize` & slice layout structs).
4. **Fail-Closed Negative Controls:**
   - Setting `elem_size = 9 > 8` fails `Returns ... 0` on `max_slice_bytes = 17`
     (`17 % 9 = 8`, `8 & !7 = 8 != 0`).
   - `specUremRoundDownZero.check` rejects `c = 0` (div-by-zero trap),
     `c = 9 > 8` (`elem_size > size_align`), unsafe `trapAlways` inputs, and
     out-of-range shifts (`sh = 64` at `w = 64`).
-/

namespace Anneal.Backend.Core.ZerocopyUremRoundDown

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zurUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. Remainder Bit-Bound & Round-Down Algebra -/

private theorem zur_pow_add_split {sh w : Nat} (hSh : sh ≤ w) :
    pow2W w = pow2W sh * pow2W (w - sh) := by
  have hSum : sh + (w - sh) = w := Nat.add_sub_of_le hSh
  have hPow := nat_pow_add 2 sh (w - sh)
  rw [hSum] at hPow
  exact hPow

private theorem zur_hiMask_mul {sh w : Nat} (hSh : sh ≤ w) :
    maskW w - (pow2W sh - 1) = (pow2W (w - sh) - 1) * pow2W sh := by
  have hSplit := zur_pow_add_split hSh
  have hPosSh : 0 < pow2W sh := pow2W_pos sh
  have hPosSub : 0 < pow2W (w - sh) := pow2W_pos (w - sh)
  have hDecomp : pow2W (w - sh) = (pow2W (w - sh) - 1) + 1 :=
    Eq.symm (Nat.sub_add_cancel hPosSub)
  have hDist : pow2W w = (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
    rw [hSplit, Nat.mul_comm (pow2W sh) (pow2W (w - sh))]
    have hMul : ((pow2W (w - sh) - 1) + 1) * pow2W sh =
        (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [← hDecomp] at hMul
    exact hMul
  dsimp only [maskW]
  rw [hDist]
  have hAssoc :
      ((pow2W (w - sh) - 1) * pow2W sh + pow2W sh) - 1 =
        (pow2W (w - sh) - 1) * pow2W sh + (pow2W sh - 1) :=
    Nat.add_sub_assoc hPosSh ((pow2W (w - sh) - 1) * pow2W sh)
  rw [hAssoc, Nat.add_sub_cancel]

/-- **Remainder Round-Down Annihilation (`urem_round_down_zero`):**
When `sh < w`, `0 < elem`, and `elem ≤ 2 ^ sh`, rounding `bytes %_w elem` down
to `2 ^ sh` by bitwise AND with `!(2 ^ sh - 1)` produces `0`. -/
theorem urem_round_down_zero {w sh bytes elem : Nat}
    (hSh : sh < w) (hElemPos : 0 < elem) (hElemLe : elem ≤ pow2W sh) :
    Nat.land
      (wordW w (Nat.mod (wordW w bytes) (wordW w elem)))
      (wordW w (maskW w - wordW w (pow2W sh - 1))) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hPowLtW : pow2W sh < pow2W w := nat_two_pow_lt_of_lt hSh
  have hElemLtW : elem < pow2W w := Nat.lt_of_le_of_lt hElemLe hPowLtW
  have hWordElem : wordW w elem = elem := wordW_of_lt hElemLtW
  have hModLtElem : Nat.mod (wordW w bytes) elem < elem :=
    nat_mod_lt (wordW w bytes) hElemPos
  have hModLtPowSh : Nat.mod (wordW w bytes) elem < pow2W sh :=
    Nat.lt_of_lt_of_le hModLtElem hElemLe
  have hModLtW : Nat.mod (wordW w bytes) elem < pow2W w :=
    Nat.lt_trans hModLtPowSh hPowLtW
  have hMaskLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  have hHiMaskLt : maskW w - (pow2W sh - 1) < pow2W w := by
    have hMaskW : maskW w < pow2W w := Nat.sub_lt (pow2W_pos w) (by decide)
    exact Nat.lt_of_le_of_lt (Nat.sub_le (maskW w) (pow2W sh - 1)) hMaskW
  rw [hWordElem, wordW_of_lt hModLtW, wordW_of_lt hMaskLt,
      wordW_of_lt hHiMaskLt, zur_hiMask_mul hShLe]
  apply eq_of_testBit_eq
  intro i
  rw [zero_testBit, testBit_land]
  cases Nat.lt_or_ge i sh with
  | inl hiLt =>
    have hHiBit :
        Nat.testBit ((pow2W (w - sh) - 1) * pow2W sh) i = false := by
      change Nat.testBit
        ((pow2W (w - sh) - 1) * HPow.hPow (2 : Nat) sh) i = false
      rw [← Nat.shiftLeft_eq]
      change Nat.testBit (Nat.shiftLeft (pow2W (w - sh) - 1) sh) i = false
      rw [testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hiLt),
          Bool.false_and]
    rw [hHiBit, Bool.and_false]
  | inr hiGe =>
    have hPowILt : pow2W sh ≤ Nat.pow 2 i := nat_two_pow_le_of_le hiGe
    have hRemBit : Nat.testBit (Nat.mod (wordW w bytes) elem) i = false :=
      testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hModLtPowSh hPowILt)
    rw [hRemBit, Bool.false_and]

/-- **Unused-Bytes Collapse (`remainder_round_down_matches_zerocopy`):**
Matches `zerocopy/src/layout.rs:1821-1833`: when `0 < elemSize ≤ 2 ^ sh` and
`sh < w`, `unused_bytes = maxSlice % elemSize < 2 ^ sh`, so rounding
`unused_bytes` down to `2 ^ sh` gives `0` and leaves `maxRounded - 0` intact.
-/
theorem remainder_round_down_matches_zerocopy
    {w sh maxSlice maxRounded elemSize : Nat}
    (hSh : sh < w) (hElemPos : 0 < elemSize) (hElemLe : elemSize ≤ pow2W sh)
    (hMaxLt : maxSlice < pow2W w) :
    let unusedBytes := Nat.mod maxSlice elemSize
    let unusedAligned :=
      Nat.land (wordW w unusedBytes)
        (wordW w (maskW w - wordW w (pow2W sh - 1)))
    unusedBytes < pow2W sh ∧
    unusedAligned = 0 ∧
    maxRounded - unusedAligned = maxRounded := by
  intro unusedBytes unusedAligned
  have hUnusedLt : unusedBytes < pow2W sh :=
    Nat.lt_of_lt_of_le (nat_mod_lt maxSlice hElemPos) hElemLe
  have hElemLtW : elemSize < pow2W w :=
    Nat.lt_of_le_of_lt hElemLe (nat_two_pow_lt_of_lt hSh)
  have hAligned : unusedAligned = 0 := by
    have h0 := urem_round_down_zero (w := w) (sh := sh)
      (bytes := maxSlice) (elem := elemSize) hSh hElemPos hElemLe
    rw [wordW_of_lt hMaxLt, wordW_of_lt hElemLtW] at h0
    exact h0
  have hSub : maxRounded - unusedAligned = maxRounded := by
    rw [hAligned, Nat.sub_zero]
  exact ⟨hUnusedLt, hAligned, hSub⟩

/-! ## 2. `OpenRuleSpec`: `specUremRoundDownZero` (`ruleId := 34`) -/

private theorem zur_bool_and_intro {a b : Bool}
    (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem zur_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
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

private theorem zur_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid =
      isKnownSafe arena safe nid := by
  dsimp only [isKnownSafe, checkNodeSafeOneStep, resolveFreezeArena]
  cases idxTrieGet safe nid with
  | none =>
    rw [idxTrieGet_map17]
    cases idxTrieGet arena nid with
    | none => rfl
    | some d => dsimp only [resolveFreezeNode]; rw [resolveFreezeOp_tag]
  | some st =>
    dsimp only
    cases Nat.beq st nid with
    | true => rfl
    | false =>
      rw [idxTrieGet_map17]
      cases idxTrieGet arena nid with
      | none => rfl
      | some d => dsimp only [resolveFreezeNode]; rw [resolveFreezeOp_tag]

private theorem zur_checkCoreLit_resolve (envFrz : Nat → Nat)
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
        rw [zur_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zur_getCoreUnOp_resolve (envFrz : Nat → Nat)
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
        cases Nat.blt x0 nid <;> rfl

private theorem zur_getCoreBinOp_resolve (envFrz : Nat → Nat)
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
          cases Nat.blt x0 nid && Nat.blt x1 nid <;> rfl

@[expose] def zurCheckNotPow2Sub1 (arena : IdxTrie CoreNode)
    (w sh nid : Nat) : Bool :=
  match getCoreUnOp arena nid with
  | none => false
  | some (op, argId) =>
    CoreOp.beq op (CoreOp.bitNot w) &&
    checkCoreLit arena argId w (pow2W sh - 1)

private theorem zur_checkNotPow2Sub1_eval (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {w sh nid : Nat}
    (h : zurCheckNotPow2Sub1 arena w sh nid = true) :
    evalCoreNode env arena nid =
      evalCoreOp env (CoreOp.bitNot w)
        [.ok (wordW w (pow2W sh - 1))] := by
  dsimp only [zurCheckNotPow2Sub1] at h
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some p =>
    cases p with
    | mk op argId =>
      rw [hU] at h
      dsimp only at h
      have hOp := coreOp_eq_of_beq (bool_and_left h)
      have hLit := checkCoreLit_eval env arena (bool_and_right h)
      rw [getCoreUnOp_eval env arena hU, hOp, hLit]

private theorem zur_checkNotPow2Sub1_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w sh nid : Nat)
    (h : zurCheckNotPow2Sub1 arena w sh nid = true) :
    zurCheckNotPow2Sub1 (resolveFreezeArena envFrz arena) w sh nid = true := by
  dsimp only [zurCheckNotPow2Sub1] at h
  dsimp only [zurCheckNotPow2Sub1]
  rw [zur_getCoreUnOp_resolve]
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some p =>
    cases p with
    | mk op argId =>
      rw [hU] at h
      dsimp only at h
      have hOp := coreOp_eq_of_beq (bool_and_left h)
      have hLit := zur_checkCoreLit_resolve envFrz arena argId w (pow2W sh - 1)
        (bool_and_right h)
      have hRes : resolveFreezeOp envFrz op = CoreOp.bitNot w := by
        rw [hOp]; rfl
      dsimp only
      rw [hRes, coreOp_beq_refl, hLit]
      rfl

/-- Structural matcher for `((x urem_w c) &_w !(2^sh - 1))`. -/
@[expose] def matchUremRoundDownLhs (arena : IdxTrie CoreNode)
    (w sh lhs xId cId : Nat) : Bool :=
  match getCoreBinOp arena lhs with
  | none => false
  | some (opOut, remId, notId) =>
    CoreOp.beq opOut (CoreOp.land w) &&
    zurCheckNotPow2Sub1 arena w sh notId &&
    (match getCoreBinOp arena remId with
     | none => false
     | some (opRem, rxId, rcId) =>
       CoreOp.beq opRem (CoreOp.urem w) &&
       Nat.beq rxId xId &&
       Nat.beq rcId cId)

private theorem matchUremRoundDownLhs_eval (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {w sh lhs xId cId : Nat}
    (h : matchUremRoundDownLhs arena w sh lhs xId cId = true) :
    evalCoreNode env arena lhs =
      evalCoreOp env (CoreOp.land w)
        [evalCoreOp env (CoreOp.urem w)
           [evalCoreNode env arena xId, evalCoreNode env arena cId],
         evalCoreOp env (CoreOp.bitNot w)
           [.ok (wordW w (pow2W sh - 1))]] := by
  dsimp only [matchUremRoundDownLhs] at h
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOut aaOut =>
      cases aaOut with
      | mk remId notId =>
        rw [hOut] at h
        dsimp only at h
        have hOpOut := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hNot := zur_checkNotPow2Sub1_eval env arena
          (bool_and_right (bool_and_left h))
        have r1 := bool_and_right h
        cases hRem : getCoreBinOp arena remId with
        | none => rw [hRem] at r1; nomatch r1
        | some pRem =>
          cases pRem with
          | mk opRem aaRem =>
            cases aaRem with
            | mk rxId rcId =>
              rw [hRem] at r1
              dsimp only at r1
              have hOpRem := coreOp_eq_of_beq
                (bool_and_left (bool_and_left r1))
              have hX := nat_eq_of_beq (bool_and_right (bool_and_left r1))
              have hC := nat_eq_of_beq (bool_and_right r1)
              rw [getCoreBinOp_eval env arena hOut, hOpOut, hNot,
                  getCoreBinOp_eval env arena hRem, hOpRem, hX, hC]

private theorem matchUremRoundDownLhs_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w sh lhs xId cId : Nat)
    (h : matchUremRoundDownLhs arena w sh lhs xId cId = true) :
    matchUremRoundDownLhs (resolveFreezeArena envFrz arena)
      w sh lhs xId cId = true := by
  dsimp only [matchUremRoundDownLhs] at h
  dsimp only [matchUremRoundDownLhs]
  rw [zur_getCoreBinOp_resolve]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOut aaOut =>
      cases aaOut with
      | mk remId notId =>
        rw [hOut] at h
        dsimp only at h
        have hOpOut := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hNot := zur_checkNotPow2Sub1_resolve envFrz arena w sh notId
          (bool_and_right (bool_and_left h))
        have r1 := bool_and_right h
        have hResOut : resolveFreezeOp envFrz opOut = CoreOp.land w := by
          rw [hOpOut]; rfl
        dsimp only
        rw [hResOut, coreOp_beq_refl, hNot, zur_getCoreBinOp_resolve]
        cases hRem : getCoreBinOp arena remId with
        | none => rw [hRem] at r1; nomatch r1
        | some pRem =>
          cases pRem with
          | mk opRem aaRem =>
            cases aaRem with
            | mk rxId rcId =>
              rw [hRem] at r1
              dsimp only at r1
              have hOpRem := coreOp_eq_of_beq
                (bool_and_left (bool_and_left r1))
              have hX := nat_eq_of_beq (bool_and_right (bool_and_left r1))
              have hC := nat_eq_of_beq (bool_and_right r1)
              have hResRem :
                  resolveFreezeOp envFrz opRem = CoreOp.urem w := by
                rw [hOpRem]; rfl
              dsimp only
              rw [hResRem, coreOp_beq_refl, hX, hC, nat_beq_refl,
                  nat_beq_refl]
              rfl

/-- Userland rule (`ruleId := 34`):
`((x urem_w c) &_w !(2^sh - 1)) ⊑ 0` for `sh < w`, `0 < c ≤ 2^sh`, safe
`x`, and literal `c` (`cw.imm0 = sh`, `cw.imm1 = c`).
Matches `zerocopy/src/layout.rs:1803-1824`. -/
@[expose] def specUremRoundDownZero : OpenRuleSpec CoreRuleWitness :=
  { ruleId := 34
  , polarity := .refines
  , check := fun arena _ safe lhs rhs cw =>
      Nat.blt cw.imm0 cw.w &&
      Nat.blt 0 cw.imm1 &&
      Nat.ble cw.imm1 (pow2W cw.imm0) &&
      isKnownSafe arena safe cw.n0 &&
      checkCoreLit arena cw.n1 cw.w cw.imm1 &&
      matchUremRoundDownLhs arena cw.w cw.imm0 lhs cw.n0 cw.n1 &&
      Nat.beq rhs cw.n2 &&
      checkCoreLit arena cw.n2 cw.w 0 }

theorem specUremRoundDownZero_sound :
    OpenRuleSound CoreRuleWitness specUremRoundDownZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hLit0 := checkCoreLit_eval env arena (bool_and_right hChk)
  have c7 := bool_and_left hChk
  have hRhs := nat_eq_of_beq (bool_and_right c7)
  have c6 := bool_and_left c7
  have hLhs := matchUremRoundDownLhs_eval env arena (bool_and_right c6)
  have c5 := bool_and_left c6
  have hLitC := checkCoreLit_eval env arena (bool_and_right c5)
  have c4 := bool_and_left c5
  have hSafeX := isKnownSafe_sound env arena hSafe (bool_and_right c4)
  have c3 := bool_and_left c4
  have hCLe := (nat_ble_iff cw.imm1 (pow2W cw.imm0)).1 (bool_and_right c3)
  have c2 := bool_and_left c3
  have hCPos := (nat_blt_iff 0 cw.imm1).1 (bool_and_right c2)
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c2)
  dsimp only [specUremRoundDownZero, ValOutcome.evalRel]
  rw [hRhs, hLit0, hLhs, hLitC]
  have hCLtW : cw.imm1 < pow2W cw.w :=
    Nat.lt_of_le_of_lt hCLe (nat_two_pow_lt_of_lt hShLt)
  have hWordC : wordW cw.w cw.imm1 = cw.imm1 := wordW_of_lt hCLtW
  have hWordCNe0 : Nat.beq (wordW cw.w cw.imm1) 0 = false := by
    rw [hWordC]
    cases hEq0 : Nat.beq cw.imm1 0 with
    | false => rfl
    | true =>
      rw [nat_eq_of_beq hEq0] at hCPos
      exact False.elim (Nat.lt_irrefl 0 hCPos)
  cases hX : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hX] at hSafeX; exact False.elim hSafeX
  | immediateUB => rw [hX] at hSafeX; exact False.elim hSafeX
  | poison => exact True.intro
  | ok vx =>
    dsimp only [evalCoreOp, CoreOp.land, CoreOp.urem, CoreOp.bitNot,
      evalBitOpW, evalArithAtomW, withArg1, withArg2,
      evalUnaryW, evalBinaryW, evalBinaryStrictW, ValOutcome.bindStrict,
      ValOutcome.seq2, ValOutcome.bind]
    rw [wordW_idem, hWordCNe0]
    dsimp only [ValOutcome.seq2, ValOutcome.bind, ValOutcome.Refines]
    repeat rw [wordW_idem]
    rw [wordW_of_lt (pow2W_pos cw.w)]
    exact urem_round_down_zero hShLt hCPos hCLe

theorem specUremRoundDownZero_oraclePreserving :
    OraclePreservingSpec specUremRoundDownZero := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specUremRoundDownZero] at h
  dsimp only [specUremRoundDownZero]
  have c7 := bool_and_left h
  have c6 := bool_and_left c7
  have c5 := bool_and_left c6
  have c4 := bool_and_left c5
  have c3 := bool_and_left c4
  have c2 := bool_and_left c3
  refine zur_bool_and_intro
    (zur_bool_and_intro
      (zur_bool_and_intro
        (zur_bool_and_intro
          (zur_bool_and_intro
            (zur_bool_and_intro
              (zur_bool_and_intro (bool_and_left c2) (bool_and_right c2))
              (bool_and_right c3))
            (by rw [zur_isKnownSafe_resolve]; exact bool_and_right c4))
          (zur_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c5)))
        (matchUremRoundDownLhs_resolve envFrz arena _ _ _ _ _
          (bool_and_right c6)))
      (bool_and_right c7))
    (zur_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right h))

@[expose] def uremRoundDownRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specUremRoundDownZero :: coreFreezeRuleSpecs

theorem uremRoundDownRuleSpecs_sound :
    OpenSpecsSound uremRoundDownRuleSpecs :=
  ⟨specUremRoundDownZero_sound, coreFreezeRulePack.sound⟩

theorem uremRoundDownRuleSpecs_oraclePreserving :
    AllOraclePreserving uremRoundDownRuleSpecs :=
  ⟨specUremRoundDownZero_oraclePreserving,
   coreFreezeRuleSpecs_oraclePreserving⟩

/-! ## 3. Core DAG Certificate & Synthetic MIR Model (`MirAst.Body`) -/

/-- Core SSA DAG modeling `(max_slice_bytes % 6) & !7` (`elem_size = 6 <= 8`)
plus target constant node `6 : lit 64 0`. -/
@[expose] def uremRoundDownArena : IdxTrie CoreNode :=
  idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
    (idxTrieSet .leaf
      0 { op := CoreOp.var 64 0, args := [] })
      1 { op := CoreOp.lit 64 6, args := [] })
      2 { op := CoreOp.urem 64, args := [0, 1] })
      3 { op := CoreOp.lit 64 7, args := [] })
      4 { op := CoreOp.bitNot 64, args := [3] })
      5 { op := CoreOp.land 64, args := [2, 4] })
      6 { op := CoreOp.lit 64 0, args := [] }

@[expose] def uremRoundDownSteps :
    BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.single (0, .markSafe 0))
    (.single (1, .applyRule 34 5 6
      { w := 64, n0 := 0, n1 := 1, n2 := 6, n3 := 0, n4 := 0
      , imm0 := 3, imm1 := 6 }))

theorem uremRoundDown_refines_check :
    verifyOpenDagGoal uremRoundDownRuleSpecs uremRoundDownArena .leaf
      uremRoundDownSteps 5 6 .refines = true :=
  rfl

/-- End-to-end Core DAG certificate via `verifyOpenDagGoal_oracle_sound_refines`
for `(max_slice_bytes % 6) & !7 == 0`. -/
theorem zc_core_urem_elem6_align8 (env envFrz : Nat → Nat) :
    evalCoreNodeWithOracle env envFrz uremRoundDownArena 5 = .ok 0 := by
  have hRef := (verifyOpenDagGoal_oracle_sound_refines uremRoundDownRuleSpecs
    uremRoundDownRuleSpecs_sound uremRoundDownRuleSpecs_oraclePreserving
    env envFrz uremRoundDownArena .leaf uremRoundDownSteps 5 6
    (fun _ _ h => by cases h) uremRoundDown_refines_check).elim
  have hSrc :
      evalCoreNodeWithOracle env envFrz uremRoundDownArena 5 =
        .ok (Nat.land
          (wordW 64 (Nat.mod (wordW 64 (env 0)) 6))
          (wordW 64 (maskW 64 - 7))) := by
    have h0 : evalCoreNodeWithOracle env envFrz uremRoundDownArena 0 =
        .ok (wordW 64 (env 0)) := rfl
    have h1 : evalCoreNodeWithOracle env envFrz uremRoundDownArena 1 =
        .ok 6 := rfl
    have h3 : evalCoreNodeWithOracle env envFrz uremRoundDownArena 3 =
        .ok 7 := rfl
    have h4 : evalCoreNodeWithOracle env envFrz uremRoundDownArena 4 =
        .ok (wordW 64 (maskW 64 - 7)) := by
      rw [evalCoreNodeWithOracle_arity1 env envFrz uremRoundDownArena 4 3
        (CoreOp.bitNot 64) rfl (by decide), h3]
      rfl
    have h2 : evalCoreNodeWithOracle env envFrz uremRoundDownArena 2 =
        .ok (wordW 64 (Nat.mod (wordW 64 (env 0)) 6)) := by
      rw [evalCoreNodeWithOracle_arity2 env envFrz uremRoundDownArena 2 0 1
        (CoreOp.urem 64) rfl (by decide) (by decide), h0, h1]
      dsimp only [evalCoreOpWithOracle, resolveFreezeOp, evalCoreOp,
        CoreOp.urem, evalBinaryStrictW, ValOutcome.bindStrict, evalArithAtomW,
        withArg2]
      have hW6 : wordW 64 6 = 6 := by decide
      rw [wordW_idem, hW6]
    rw [evalCoreNodeWithOracle_arity2 env envFrz uremRoundDownArena 5 2 4
      (CoreOp.land 64) rfl (by decide) (by decide), h2, h4]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, evalCoreOp,
      CoreOp.land, evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2,
      ValOutcome.bind]
    rw [wordW_idem, wordW_idem]
  have hTgt :
      evalCoreNodeWithOracle env envFrz uremRoundDownArena 6 = .ok 0 := rfl
  rw [hSrc, hTgt] at hRef
  dsimp only [ValOutcome.Refines] at hRef
  rw [hSrc, hRef]

/-- Synthetic straight-line `Trusted.MirAst.Body` modeling
`(max_slice_bytes % 6) & !7` (`zerocopy/src/layout.rs:1821-1823`, non-pow2
`elem_size = 6 <= 8 = size_align`). Fixed at `(6, 8)`; not a captured
`rustc` MIR body for `validate_cast_and_convert_metadata`. -/
@[expose] def uremRoundDownElem6Align8Body : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 1
  , locals := [u, u, u, u]
  , identity := "anneal::synthetic::urem_round_down_elem6_align8"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨2, []⟩
                (.binaryOp .rem (.copy ⟨1, []⟩) (zurUsizeConst 6))
            , .assign ⟨3, []⟩ (.unaryOp .not (zurUsizeConst 7))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨2, []⟩) (.move ⟨3, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

private theorem zur_same_scalar_isize_false :
    (!(IntWidth.beq .isize .isize && (false == false))) = false :=
  rfl

private theorem zur_evalBinOp_rem_6 (a : Nat) :
    evalBinOp .rem (mirScalarOfNat .isize a) (mirScalarOfNat .isize 6) =
      .ok (mirScalarOfNat .isize (Nat.mod (wordW 64 a) 6)) := by
  have ha := mirScalarOfNat_bits_lt .isize a
  have h6Lt := mirScalarOfNat_bits_lt .isize 6
  dsimp only [evalBinOp, mirScalarOfNat]
  rw [ite_bool_false (b := BinOp.rem.isShift) rfl,
      ite_bool_false zur_same_scalar_isize_false,
      decodeScalar_unsigned_of_lt ha,
      decodeScalar_unsigned_of_lt h6Lt,
      mirScalarOfNat_bits_toNat, mirScalarOfNat_bits_toNat]
  dsimp only [evalArithOp]
  have hW64 : widthBits .isize = 64 := rfl
  have hW6 : wordW 64 6 = 6 := rfl
  rw [hW64, hW6, ite_bool_false (b := (true && Int.ofNat 6 == 0)) rfl,
      ite_bool_false (b := (false && true && _)) rfl]
  have hTmod :
      intTmod (Int.ofNat (wordW 64 a)) (Int.ofNat 6) =
        Int.ofNat (Nat.mod (wordW 64 a) 6) :=
    rfl
  rw [hTmod, truncateScalar_unsigned_eq]
  unfold BinOp.isUnchecked BinOp.isOverflowing
  dsimp only
  rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
      ite_false_of (fun hc => by cases hc)]
  have hModLt6 : Nat.mod (wordW 64 a) 6 < 6 :=
    nat_mod_lt (wordW 64 a) (by decide)
  have hModLt64 : Nat.mod (wordW 64 a) 6 < intWidthModulus .isize :=
    Nat.lt_trans hModLt6 (by decide)
  have hModLt128 : Nat.mod (wordW 64 a) 6 < Nat.pow 2 128 :=
    Nat.lt_trans hModLt6 (by decide)
  have hBvEq :
      truncateBits .isize (bvOfInt 128 (Int.ofNat (Nat.mod (wordW 64 a) 6))) =
        BitVec.ofNat 128 (wordW 64 (Nat.mod (wordW 64 a) 6)) := by
    apply bitVec_eq_of_toNat_eq
    have hEmod :
        (intEmod (Int.ofNat (Nat.mod (wordW 64 a) 6))
          (Int.ofNat (Nat.pow 2 128))).toNat = Nat.mod (wordW 64 a) 6 := by
      rw [intEmod_ofNat]
      exact nat_mod_eq_of_lt hModLt128
    have hBvRaw :
        (bvOfInt 128 (Int.ofNat (Nat.mod (wordW 64 a) 6))).toNat =
          Nat.mod (wordW 64 a) 6 := by
      dsimp only [bvOfInt]
      change Nat.mod _ (Nat.pow 2 128) = _
      rw [hEmod]
      exact nat_mod_eq_of_lt hModLt128
    rw [truncateBits_of_toNat_lt (by rw [hBvRaw]; exact hModLt64), hBvRaw]
    have hWMod : wordW 64 (Nat.mod (wordW 64 a) 6) = Nat.mod (wordW 64 a) 6 :=
      wordW_of_lt hModLt64
    rw [hWMod]
    change Nat.mod (wordW 64 a) 6 =
      Nat.mod (Nat.mod (wordW 64 a) 6) (Nat.pow 2 128)
    exact (nat_mod_eq_of_lt hModLt128).symm
  rw [hBvEq]

private theorem zur_evalUnOp_not_7 :
    evalUnOp .not (mirScalarOfNat .isize 7) =
      .ok (mirScalarOfNat .isize (maskW 64 - 7)) := by
  have h := evalUnOp_not_eq_core .isize 7
  exact h

/-- **Synthetic MIR Remainder-Collapse Theorem
(`zc_mir_urem_round_down_elem6_align8`):**
For every 64-bit `max_slice_bytes` (`env 0`), `uremRoundDownElem6Align8Body`
executes cleanly to scalar `0` under `Anneal.MirWp.Returns`. -/
theorem zc_mir_urem_round_down_elem6_align8 (env : Nat → Nat) :
    Anneal.MirWp.Returns uremRoundDownElem6Align8Body
      (mirScalarArgs .isize 1 env) (mirScalarOfNat .isize 0) := by
  let u := MirTy.int .isize false
  let sA := mirScalarOfNat .isize (env 0)
  let sRem := mirScalarOfNat .isize (Nat.mod (wordW 64 (env 0)) 6)
  let sNot := mirScalarOfNat .isize (maskW 64 - 7)
  let sZero := mirScalarOfNat .isize 0
  have hArgEq :
      mirScalarArgs .isize 1 env = [sA] := rfl
  have hInitLoc :
      initLocalsLoop uremRoundDownElem6Align8Body [sA] 0
        uremRoundDownElem6Align8Body.locals =
        [.immediate none, .immediate (some sA),
         .immediate none, .immediate none] :=
    rfl
  have hChkRem : (!checkVal sRem (.int .isize false)) = false := by
    rw [mirScalarOfNat_checkVal]; rfl
  have hChkNot : (!checkVal sNot (.int .isize false)) = false := by
    rw [mirScalarOfNat_checkVal]; rfl
  have hChkZero : (!checkVal sZero (.int .isize false)) = false := by
    rw [mirScalarOfNat_checkVal]; rfl
  have hStep0 :
      evalStep (bodyProg uremRoundDownElem6Align8Body) 0
        (mkState 0 0
          [.immediate none, .immediate (some sA),
           .immediate none, .immediate none]) =
        .step (mkState 0 1
          [.immediate none, .immediate (some sA),
           .immediate (some sRem), .immediate none]) := by
    dsimp only [evalStep, activeFrameBody, bodyProg, mkState, attachCallers,
      uremRoundDownElem6Align8Body, evalStatement, List.isEmpty,
      Trusted.MirSemantics.getElem?, evalRvalue, evalPrimitiveOperand,
      evalOperandToSlot, evalConstLit, zurUsizeConst]
    repeat rw [ite_bool_false (b := !true) rfl]
    dsimp only
    repeat rw [ite_bool_false (b := !isPrimitiveReadableTy (.int .isize false))
      rfl]
    dsimp only
    have hTr6 : truncateBits .isize (BitVec.ofNat 128 6) =
        BitVec.ofNat 128 6 := by decide
    have h6Ne : (truncateBits .isize (BitVec.ofNat 128 6) !=
        BitVec.ofNat 128 6) = false := by decide
    have h6Eq : Val.scalar ⟨.isize, false, BitVec.ofNat 128 6⟩ =
        mirScalarOfNat .isize 6 :=
      rfl
    rw [ite_bool_false h6Ne, hTr6]
    dsimp only
    rw [ite_bool_false (b := !isPrimitiveReadableTy (.int .isize false)) rfl]
    dsimp only
    rw [h6Eq, zur_evalBinOp_rem_6 (env 0)]
    dsimp only [writePlace, setElem?]
    rw [ite_bool_false hChkRem]
    rfl
  have hStep1 :
      evalStep (bodyProg uremRoundDownElem6Align8Body) 0
        (mkState 0 1
          [.immediate none, .immediate (some sA),
           .immediate (some sRem), .immediate none]) =
        .step (mkState 0 2
          [.immediate none, .immediate (some sA),
           .immediate (some sRem), .immediate (some sNot)]) := by
    dsimp only [evalStep, activeFrameBody, bodyProg, mkState, attachCallers,
      uremRoundDownElem6Align8Body, evalStatement, List.isEmpty,
      Trusted.MirSemantics.getElem?, evalRvalue, evalPrimitiveOperand,
      evalOperandToSlot, evalConstLit, zurUsizeConst]
    repeat rw [ite_bool_false (b := !true) rfl]
    have hTr7 : truncateBits .isize (BitVec.ofNat 128 7) =
        BitVec.ofNat 128 7 := by decide
    have h7Ne : (truncateBits .isize (BitVec.ofNat 128 7) !=
        BitVec.ofNat 128 7) = false := by decide
    have h7Eq : Val.scalar ⟨.isize, false, BitVec.ofNat 128 7⟩ =
        mirScalarOfNat .isize 7 :=
      rfl
    rw [ite_bool_false h7Ne, hTr7]
    dsimp only
    rw [ite_bool_false (b := !isPrimitiveReadableTy (.int .isize false)) rfl]
    dsimp only
    rw [h7Eq, zur_evalUnOp_not_7]
    dsimp only [writePlace, setElem?]
    rw [ite_bool_false hChkNot]
    rfl
  have hZeroEq :
      mirScalarOfNat .isize
          (Nat.land (wordW 64 (Nat.mod (wordW 64 (env 0)) 6))
            (wordW 64 (maskW 64 - 7))) = sZero := by
    have hZero :
        Nat.land (wordW 64 (Nat.mod (wordW 64 (env 0)) 6))
          (wordW 64 (maskW 64 - 7)) = 0 := by
      have h0 := urem_round_down_zero (w := 64) (sh := 3)
        (bytes := env 0) (elem := 6) (by decide) (by decide) (by decide)
      have hW6 : wordW 64 6 = 6 := by decide
      have hW7' : wordW 64 (pow2W 3 - 1) = 7 := by decide
      rw [hW6, hW7'] at h0
      exact h0
    dsimp only [sZero]
    rw [hZero]
  have hStep2 :
      evalStep (bodyProg uremRoundDownElem6Align8Body) 0
        (mkState 0 2
          [.immediate none, .immediate (some sA),
           .immediate (some sRem), .immediate (some sNot)]) =
        .step (mkState 0 3
          [.immediate (some sZero), .immediate (some sA),
           .immediate none, .immediate none]) := by
    dsimp only [evalStep, activeFrameBody, bodyProg, mkState, attachCallers,
      uremRoundDownElem6Align8Body, evalStatement, List.isEmpty,
      Trusted.MirSemantics.getElem?, evalRvalue, evalPrimitiveOperand,
      evalOperandToSlot, setElem?, liveUninitSlot]
    repeat rw [ite_bool_false (b := !true) rfl]
    dsimp only
    repeat rw [ite_bool_false (b := !isPrimitiveReadableTy (.int .isize false))
      rfl]
    dsimp only
    dsimp only [Trusted.MirSemantics.getElem?, setElem?]
    rw [ite_bool_false (b := !true) rfl]
    dsimp only
    rw [ite_bool_false (b := !isPrimitiveReadableTy (.int .isize false)) rfl]
    dsimp only
    rw [evalBinOp_bitAnd_eq_core .isize _ _]
    dsimp only [widthBits]
    rw [hZeroEq]
    dsimp only [writePlace, setElem?]
    rw [ite_bool_false hChkZero]
    rfl
  have hRet :
      evalStep (bodyProg uremRoundDownElem6Align8Body) 0
        (mkState 0 3
          [.immediate (some sZero), .immediate (some sA),
           .immediate none, .immediate none]) =
        .done (.returned ⟨sZero, ⟨[]⟩⟩) := by
    dsimp only [evalStep, activeFrameBody, bodyProg, mkState,
      uremRoundDownElem6Align8Body, evalTerminator,
      Trusted.MirSemantics.getElem?]
    rfl
  have hExec :
      Executes uremRoundDownElem6Align8Body
        (mkState 0 0
          (initLocalsLoop uremRoundDownElem6Align8Body
            (mirScalarArgs .isize 1 env) 0
            uremRoundDownElem6Align8Body.locals))
        sZero := by
    rw [hArgEq, hInitLoc]
    exact .next hStep0 (.next hStep1 (.next hStep2 (.ret hRet)))
  exact executes_returns hExec

/-! ## 4. Fail-Closed Negative Controls -/

/-- Counterexample MIR body violating `elem_size <= size_align` (`elem_size = 9`
vs `size_align = 8`), returning `17 % 9 & !7 = 8 != 0` on input `17`. -/
@[expose] def uremRoundDownElem9NegBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 1
  , locals := [u, u, u, u]
  , identity := "anneal::canary::urem_round_down_elem9_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨2, []⟩
                (.binaryOp .rem (.copy ⟨1, []⟩) (zurUsizeConst 9))
            , .assign ⟨3, []⟩ (.unaryOp .not (zurUsizeConst 7))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨2, []⟩) (.move ⟨3, []⟩)) ]
        , terminator := .return_
        , cleanup := false } ] }

theorem zc_mir_urem_elem9_align8_counterexample :
    ¬ Anneal.MirWp.Returns uremRoundDownElem9NegBody
        (mirScalarArgs .isize 1 (fun _ => 17))
        (mirScalarOfNat .isize 0) := by
  intro h0
  have hRun :
      Anneal.MirWp.Runs uremRoundDownElem9NegBody 6
        [mirScalarOfNat .isize 17]
        (mirScalarOfNat .isize 8) :=
    rfl
  have hArgs :
      mirScalarArgs .isize 1 (fun _ => 17) = [mirScalarOfNat .isize 17] :=
    rfl
  rw [hArgs] at h0
  have h80 := Anneal.MirWp.run_result_unique hRun h0
  nomatch h80

/-- `specUremRoundDownZero` fails closed on:
(1) `c = 0` (division-by-zero trap risk),
(2) `c = 9 > 8` (`elem_size > size_align` unsound remainder),
(3) unsafe `trapAlways` input `x` when omitted from `safe`, and
(4) out-of-range shift `sh = 64` at `w = 64`. -/
theorem specUremRoundDownZero_fail_closed_neg :
    let zeroDivArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet .leaf
          0 { op := CoreOp.var 64 0, args := [] })
          1 { op := CoreOp.lit 64 0, args := [] })
          2 { op := CoreOp.urem 64, args := [0, 1] })
          3 { op := CoreOp.lit 64 7, args := [] })
          4 { op := CoreOp.bitNot 64, args := [3] })
          5 { op := CoreOp.land 64, args := [2, 4] })
          6 { op := CoreOp.lit 64 0, args := [] }
    let elem9Arena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet .leaf
          0 { op := CoreOp.var 64 0, args := [] })
          1 { op := CoreOp.lit 64 9, args := [] })
          2 { op := CoreOp.urem 64, args := [0, 1] })
          3 { op := CoreOp.lit 64 7, args := [] })
          4 { op := CoreOp.bitNot 64, args := [3] })
          5 { op := CoreOp.land 64, args := [2, 4] })
          6 { op := CoreOp.lit 64 0, args := [] }
    let trapArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet .leaf
          0 { op := CoreOp.trapAlways 64 0, args := [] })
          1 { op := CoreOp.lit 64 6, args := [] })
          2 { op := CoreOp.urem 64, args := [0, 1] })
          3 { op := CoreOp.lit 64 7, args := [] })
          4 { op := CoreOp.bitNot 64, args := [3] })
          5 { op := CoreOp.land 64, args := [2, 4] })
          6 { op := CoreOp.lit 64 0, args := [] }
    let outOfRangeArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet .leaf
          0 { op := CoreOp.var 64 0, args := [] })
          1 { op := CoreOp.lit 64 6, args := [] })
          2 { op := CoreOp.urem 64, args := [0, 1] })
          3 { op := CoreOp.lit 64 (pow2W 64 - 1), args := [] })
          4 { op := CoreOp.bitNot 64, args := [3] })
          5 { op := CoreOp.land 64, args := [2, 4] })
          6 { op := CoreOp.lit 64 0, args := [] }
    let safe0 := idxTrieSet .leaf 0 0
    specUremRoundDownZero.check zeroDivArena .leaf safe0 5 6
      { w := 64, n0 := 0, n1 := 1, n2 := 6, n3 := 0, n4 := 0
      , imm0 := 3, imm1 := 0 } = false ∧
    specUremRoundDownZero.check elem9Arena .leaf safe0 5 6
      { w := 64, n0 := 0, n1 := 1, n2 := 6, n3 := 0, n4 := 0
      , imm0 := 3, imm1 := 9 } = false ∧
    specUremRoundDownZero.check trapArena .leaf .leaf 5 6
      { w := 64, n0 := 0, n1 := 1, n2 := 6, n3 := 0, n4 := 0
      , imm0 := 3, imm1 := 6 } = false ∧
    specUremRoundDownZero.check outOfRangeArena .leaf safe0 5 6
      { w := 64, n0 := 0, n1 := 1, n2 := 6, n3 := 0, n4 := 0
      , imm0 := 64, imm1 := 6 } = false :=
  ⟨rfl, rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyUremRoundDown

end
