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
# Extensible Open-Rule Proof: `TrailingSliceLayout` Size Sequence Invariance
# (`Anneal.Backend.Core.ZerocopySizeSequence`)

Decoupled Pass-1 (`0`-TCB) extensible `OpenRulePack` verification targeting
zerocopy's `TrailingSliceLayout` modular padding and constant-stride size
sequence invariants (`zerocopy/src/layout.rs:360-415` `padding_for_elems`,
`layout.rs:565-642` `has_same_size_sequence`, and `layout.rs:1532-1557`
`requires_dynamic_padding`):

1. **Element-Remainder Modular Reduction (`padding_for_elems_mod_invariant`):**
   Matches `padding_for_elems` (`layout.rs:375-396`): removing multiples of
   `2 ^ sh` from `elem_size` (`elemRem = elem & (2 ^ sh - 1)`) preserves
   `((phase + ((elems * elemRem) & (2 ^ sh - 1))) & (2 ^ sh - 1)) =
   (phase + elems * elem) % 2 ^ sh`.
2. **`has_same_size_sequence` Equivalence (`has_same_size_sequence_case1`,
   `has_same_size_sequence_case2`):**
   Matches `layout.rs:603-642`: if two layouts agree on `elem_size` and initial
   size `size_for_elems(0)`, and either `align | elem_size` for both (so
   `roundUpNat (phase + elems * elem) align = roundUpNat phase align +
   elems * elem`) or `(align, phase)` match, then both produce identical sizes
   for every `elems : Nat`.
3. **Stride-Aligned Padding Normalization (`specAlignedElemPaddingConst`,
   `ruleId := 33`):**
   Extends `coreFreezeRuleSpecs` in userland with
   `((phase +_w (elems *_w (elem &_w !(2 ^ sh - 1)))) &_w (2 ^ sh - 1)) ⊑
   (phase &_w (2 ^ sh - 1))` for `sh < w` and safe `phase, elems, elem`,
   proving `OpenRuleSound`, `AllOraclePreserving`, and
   `ext_mir_capture_refines_gate`.
4. **Synthetic Straight-Line MIR Model
   (`zc_mir_aligned_elem_size_sequence_8`):**
   Lowers synthetic `alignedElemSizeSeqBody` (`(phase + elems * (elem & !7))
   & 7`) via `lowerMirBodyToCore .isize` and proves `Anneal.MirWp.Returns ...
   (mirScalarOfNat .isize (Nat.land (wordW 64 (env 0)) 7))` across all 64-bit
   inputs. Verbatim capture of `TrailingSliceLayout` MIR remains out of scope
   here (`NonZeroUsize` & slice layout struct fields).
5. **Fail-Closed Negative Controls:**
   - Unaligned element size (`elem = 3`, `phase = 1`, `elems = 1`) returns
     `4 ≠ 1`, falsifying constant-phase invariance.
   - `specAlignedElemPaddingConst.check` rejects unsafe `trapAlways` operands,
     out-of-range shifts (`sh = 64` at `w = 64`), and mismatched rules.
-/

namespace Anneal.Backend.Core.ZerocopySizeSequence

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zssUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

@[expose] def roundUpNat (n m : Nat) : Nat :=
  let r := Nat.mod n m
  if Nat.beq r 0 then n else n + (m - r)

/-! ## 1. `padding_for_elems` & `has_same_size_sequence` Mathematics -/

private theorem zss_mod_mul_mod_eq (elems elem m : Nat) :
    Nat.mod (elems * Nat.mod elem m) m = Nat.mod (elems * elem) m :=
  nat_mul_hmod_mod elems elem m

/-- **Element-Remainder Modular Invariance (`padding_for_elems`,
`zerocopy/src/layout.rs:375-396`):**
Masking `elem` with `2 ^ sh - 1` before multiplying by `elems` preserves
`(phase + elems * elem) % 2 ^ sh` cleanly modulo `2 ^ sh`. -/
theorem padding_for_elems_mod_invariant (phase elems elem sh : Nat) :
    Nat.land
      (phase + Nat.land (elems * Nat.land elem (pow2W sh - 1))
        (pow2W sh - 1))
      (pow2W sh - 1) =
    Nat.mod (phase + elems * elem) (pow2W sh) := by
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  have h1 :
      Nat.mod (elems * Nat.mod elem (Nat.pow 2 sh)) (Nat.pow 2 sh) =
        Nat.mod (elems * elem) (Nat.pow 2 sh) :=
    nat_mul_hmod_mod elems elem (Nat.pow 2 sh)
  rw [hPowEq, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh,
    Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh,
    Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh,
    nat_add_mod_mod, ← nat_add_mod_mod phase
      (elems * Nat.mod elem (Nat.pow 2 sh)) (Nat.pow 2 sh),
    h1, nat_add_mod_mod]

/-- **Alignment Commutation Lemma (`has_same_size_sequence` Case 1,
`zerocopy/src/layout.rs:611-621`):**
Whenever `m ∣ step`, adding `step` commutes with rounding up to `m`:
`roundUpNat (x + step) m = roundUpNat x m + step`. -/
theorem roundUpNat_add_dvd {x step m : Nat}
    (hDvd : Dvd.dvd m step) :
    roundUpNat (x + step) m = roundUpNat x m + step := by
  cases hDvd with
  | intro q hq =>
    subst hq
    dsimp only [roundUpNat]
    rw [nat_add_mul_mod_self_left x m q]
    cases hB : Nat.beq (Nat.mod x m) 0 with
    | true =>
      rfl
    | false =>
      rw [ite_false_of (fun hc => by cases hc),
        ite_false_of (fun hc => by cases hc),
        Nat.add_assoc x (m * q) (m - Nat.mod x m),
        Nat.add_comm (m * q) (m - Nat.mod x m),
        ← Nat.add_assoc x (m - Nat.mod x m) (m * q)]

/-- **`TrailingSliceLayout::has_same_size_sequence` Case 1
(`layout.rs:603-625`):**
If `l1, l2` have equal element size `elemSize` and initial size `initSize`, and
both alignments divide `elemSize`, then their dynamic object size sequences
are identical for every element count `elems`. -/
theorem has_same_size_sequence_case1 {base1 phase1 align1 base2 phase2 align2
    elemSize initSize : Nat}
    (hd1 : Dvd.dvd align1 elemSize) (hd2 : Dvd.dvd align2 elemSize)
    (hInit1 : base1 + roundUpNat phase1 align1 = initSize)
    (hInit2 : base2 + roundUpNat phase2 align2 = initSize)
    (elems : Nat) :
    base1 + roundUpNat (phase1 + elems * elemSize) align1 =
      base2 + roundUpNat (phase2 + elems * elemSize) align2 := by
  have hdE1 : Dvd.dvd align1 (elems * elemSize) :=
    nat_dvd_mul_left_of_dvd hd1 elems
  have hdE2 : Dvd.dvd align2 (elems * elemSize) :=
    nat_dvd_mul_left_of_dvd hd2 elems
  rw [roundUpNat_add_dvd hdE1, roundUpNat_add_dvd hdE2,
    ← Nat.add_assoc, ← Nat.add_assoc, hInit1, hInit2]

/-- **`TrailingSliceLayout::has_same_size_sequence` Case 2
(`layout.rs:627-642`):**
If `l1, l2` share `(elemSize, align, phase)` and initial size at `elems = 0`,
then `base1 = base2` and both size sequences agree for every `elems`. -/
theorem has_same_size_sequence_case2 {base1 base2 align phase elemSize
    initSize : Nat}
    (hInit1 : base1 + roundUpNat phase align = initSize)
    (hInit2 : base2 + roundUpNat phase align = initSize)
    (elems : Nat) :
    base1 + roundUpNat (phase + elems * elemSize) align =
      base2 + roundUpNat (phase + elems * elemSize) align := by
  have hBase : base1 = base2 := by
    have hEq : base1 + roundUpNat phase align =
        base2 + roundUpNat phase align :=
      hInit1.trans hInit2.symm
    exact Nat.add_right_cancel hEq
  rw [hBase]

/-! ## 2. Aligned Stride Word-Level Arithmetic Proof -/

private theorem zss_pow_add_split (sh w : Nat) (h : sh ≤ w) :
    pow2W w = pow2W sh * pow2W (w - sh) := by
  have hSum : sh + (w - sh) = w := Nat.add_sub_of_le h
  have hPow := nat_pow_add 2 sh (w - sh)
  rw [hSum] at hPow
  exact hPow

private theorem zss_aligned_elem_sum_mask_eq {w sh vp ve vt : Nat}
    (hSh : sh < w) :
    Nat.land
      (wordW w
        (wordW w vp +
          wordW w
            (wordW w ve *
              Nat.land (wordW w vt)
                (maskW w - wordW w (pow2W sh - 1)))))
      (pow2W sh - 1) =
      Nat.land (wordW w vp) (pow2W sh - 1) := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  have hMaskLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  rw [wordW_of_lt hMaskLt]
  have hSplit := zss_pow_add_split sh w hShLe
  have hWordMod (z : Nat) :
      Nat.mod (wordW w z) (pow2W sh) = Nat.mod z (pow2W sh) := by
    dsimp only [wordW]
    rw [hSplit]
    exact nat_mod_mod_mul_left z (pow2W sh) (pow2W (w - sh))
  rw [hPowEq, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh,
    Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh, ← hPowEq,
    hWordMod (wordW w vp + wordW w (wordW w ve * Nat.land (wordW w vt)
      (maskW w - (pow2W sh - 1)))),
    ← nat_add_mod_mod (wordW w vp) _ (pow2W sh),
    hWordMod (wordW w ve * Nat.land (wordW w vt) (maskW w - (pow2W sh - 1)))]
  let alignedT := Nat.land (wordW w vt) (maskW w - (pow2W sh - 1))
  have hAlTZero : Nat.mod alignedT (pow2W sh) = 0 := by
    have hHiMul : maskW w - (pow2W sh - 1) =
        (pow2W (w - sh) - 1) * pow2W sh := by
      have hPosSh := pow2W_pos sh
      have hPosSub := pow2W_pos (w - sh)
      have hDecomp : pow2W (w - sh) = (pow2W (w - sh) - 1) + 1 :=
        Eq.symm (Nat.sub_add_cancel hPosSub)
      have hDist :
          pow2W w = (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
        rw [hSplit, Nat.mul_comm (pow2W sh) (pow2W (w - sh))]
        have hMul : ((pow2W (w - sh) - 1) + 1) * pow2W sh =
            (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [← hDecomp] at hMul
        exact hMul
      dsimp only [maskW]
      rw [hDist, Nat.add_sub_assoc hPosSh _, Nat.add_sub_cancel]
    have hDisj : Nat.land alignedT (pow2W sh - 1) = 0 := by
      dsimp only [alignedT]
      apply eq_of_testBit_eq
      intro k
      rw [testBit_land, zero_testBit]
      cases Nat.lt_or_ge k sh with
      | inl hLt =>
        rw [testBit_land, hHiMul]
        have hZeroBit :
            Nat.testBit ((pow2W (w - sh) - 1) * pow2W sh) k = false := by
          change
            Nat.testBit ((pow2W (w - sh) - 1) * HPow.hPow (2 : Nat) sh) k =
              false
          rw [← Nat.shiftLeft_eq]
          change
            Nat.testBit (Nat.shiftLeft (pow2W (w - sh) - 1) sh) k = false
          rw [testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hLt),
            Bool.false_and]
        rw [hZeroBit, Bool.and_false, Bool.false_and]
      | inr hGe =>
        have hPow : pow2W sh - 1 < Nat.pow 2 k :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
            (nat_two_pow_le_of_le hGe)
        rw [testBit_eq_false_of_lt hPow, Bool.and_false]
    rw [← hDisj, hPowEq]
    exact Eq.symm (Anneal.NatBitwise.land_two_pow_sub_one_eq_mod alignedT sh)
  have hProdZero : Nat.mod (wordW w ve * alignedT) (pow2W sh) = 0 := by
    change Nat.mod (wordW w ve * alignedT) (pow2W sh) = 0
    have hM := nat_mul_hmod_mod (wordW w ve) alignedT (pow2W sh)
    change Nat.mod (wordW w ve * Nat.mod alignedT (pow2W sh)) (pow2W sh) =
      Nat.mod (wordW w ve * alignedT) (pow2W sh) at hM
    rw [← hM, hAlTZero, Nat.mul_zero, nat_zero_mod]
  rw [hProdZero, Nat.add_zero]

/-! ## 3. Userland Rule `specAlignedElemPaddingConst` & Extensible Gate -/

private theorem zss_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
    (op : CoreOp) (h : OpTag.beq op.tag (.ctrl .freeze) = false) :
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
      | freeze => nomatch h

private theorem zss_checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    checkNodeSafeOneStep (resolveFreezeArena envFrz arena) safe nid =
      checkNodeSafeOneStep arena safe nid := by
  dsimp only [checkNodeSafeOneStep, resolveFreezeArena]
  rw [idxTrieGet_map17]
  cases idxTrieGet arena nid with
  | none => rfl
  | some d =>
    dsimp only [resolveFreezeNode]
    rw [resolveFreezeOp_tag]

private theorem zss_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid =
      isKnownSafe arena safe nid := by
  dsimp only [isKnownSafe]
  cases idxTrieGet safe nid with
  | none => exact zss_checkNodeSafeOneStep_resolve envFrz arena safe nid
  | some st =>
    dsimp only
    cases Nat.beq st nid with
    | true => rfl
    | false => exact zss_checkNodeSafeOneStep_resolve envFrz arena safe nid

private theorem zss_checkCoreLit_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid w c : Nat)
    (h : checkCoreLit arena nid w c = true) :
    checkCoreLit (resolveFreezeArena envFrz arena) nid w c = true := by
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
        rw [zss_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zss_getCoreUnOp_resolve (envFrz : Nat → Nat)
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

private theorem zss_getCoreBinOp_resolve (envFrz : Nat → Nat)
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

/-- Structural matcher for aligned-stride padding DAG:
`((phase +_w (elems *_w (elem &_w !mask))) &_w mask)`. -/
@[expose] def matchAlignedElemLhs (arena : IdxTrie CoreNode)
    (w sh lhs phaseId elemsId elemId : Nat) : Bool :=
  let mask := pow2W sh - 1
  match getCoreBinOp arena lhs with
  | none => false
  | some (opOuter, sumId, maskOutId) =>
    CoreOp.beq opOuter (CoreOp.land w) &&
    checkCoreLit arena maskOutId w mask &&
    (match getCoreBinOp arena sumId with
    | none => false
    | some (opAdd, pId, prodId) =>
      CoreOp.beq opAdd (CoreOp.addWrap w) &&
      Nat.beq pId phaseId &&
      (match getCoreBinOp arena prodId with
      | none => false
      | some (opMul, eId, alElemId) =>
        CoreOp.beq opMul (CoreOp.mulWrap w) &&
        Nat.beq eId elemsId &&
        (match getCoreBinOp arena alElemId with
        | none => false
        | some (opAl, elemArgId, notMaskId) =>
          CoreOp.beq opAl (CoreOp.land w) &&
          Nat.beq elemArgId elemId &&
          (match getCoreUnOp arena notMaskId with
          | none => false
          | some (opNot, maskInId) =>
            CoreOp.beq opNot (CoreOp.bitNot w) &&
            checkCoreLit arena maskInId w mask))))

private theorem matchAlignedElemLhs_eval (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {w sh lhs phaseId elemsId elemId : Nat}
    (h : matchAlignedElemLhs arena w sh lhs phaseId elemsId elemId = true) :
    evalCoreNode env arena lhs =
      evalCoreOp env (CoreOp.land w)
        [evalCoreOp env (CoreOp.addWrap w)
           [evalCoreNode env arena phaseId,
            evalCoreOp env (CoreOp.mulWrap w)
              [evalCoreNode env arena elemsId,
               evalCoreOp env (CoreOp.land w)
                 [evalCoreNode env arena elemId,
                  evalCoreOp env (CoreOp.bitNot w)
                    [.ok (wordW w (pow2W sh - 1))]]]],
         .ok (wordW w (pow2W sh - 1))] := by
  dsimp only [matchAlignedElemLhs] at h
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOuter aaOut =>
      cases aaOut with
      | mk sumId maskOutId =>
        rw [hOut] at h; dsimp only at h
        have hOpOuter := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hMaskOut := checkCoreLit_eval env arena
          (bool_and_right (bool_and_left h))
        have hRem1 := bool_and_right h
        cases hSum : getCoreBinOp arena sumId with
        | none => rw [hSum] at hRem1; nomatch hRem1
        | some pSum =>
          cases pSum with
          | mk opAdd aaSum =>
            cases aaSum with
            | mk pId prodId =>
              rw [hSum] at hRem1; dsimp only at hRem1
              have hOpAdd := coreOp_eq_of_beq
                (bool_and_left (bool_and_left hRem1))
              have hPId := nat_eq_of_beq (bool_and_right (bool_and_left hRem1))
              have hRem2 := bool_and_right hRem1
              cases hProd : getCoreBinOp arena prodId with
              | none => rw [hProd] at hRem2; nomatch hRem2
              | some pProd =>
                cases pProd with
                | mk opMul aaProd =>
                  cases aaProd with
                  | mk eId alElemId =>
                    rw [hProd] at hRem2; dsimp only at hRem2
                    have hOpMul := coreOp_eq_of_beq
                      (bool_and_left (bool_and_left hRem2))
                    have hEId := nat_eq_of_beq
                      (bool_and_right (bool_and_left hRem2))
                    have hRem3 := bool_and_right hRem2
                    cases hAl : getCoreBinOp arena alElemId with
                    | none => rw [hAl] at hRem3; nomatch hRem3
                    | some pAl =>
                      cases pAl with
                      | mk opAl aaAl =>
                        cases aaAl with
                        | mk elemArgId notMaskId =>
                          rw [hAl] at hRem3; dsimp only at hRem3
                          have hOpAl := coreOp_eq_of_beq
                            (bool_and_left (bool_and_left hRem3))
                          have hElemId := nat_eq_of_beq
                            (bool_and_right (bool_and_left hRem3))
                          have hRem4 := bool_and_right hRem3
                          cases hNot : getCoreUnOp arena notMaskId with
                          | none => rw [hNot] at hRem4; nomatch hRem4
                          | some pNot =>
                            cases pNot with
                            | mk opNot maskInId =>
                              rw [hNot] at hRem4; dsimp only at hRem4
                              have hOpNot := coreOp_eq_of_beq
                                (bool_and_left hRem4)
                              have hMaskIn := checkCoreLit_eval env arena
                                (bool_and_right hRem4)
                              rw [getCoreBinOp_eval env arena hOut, hOpOuter,
                                getCoreBinOp_eval env arena hSum, hOpAdd, hPId,
                                getCoreBinOp_eval env arena hProd, hOpMul, hEId,
                                getCoreBinOp_eval env arena hAl, hOpAl, hElemId,
                                getCoreUnOp_eval env arena hNot, hOpNot,
                                hMaskIn, hMaskOut]

private theorem matchAlignedElemLhs_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w sh lhs phaseId elemsId elemId : Nat)
    (h : matchAlignedElemLhs arena w sh lhs phaseId elemsId elemId = true) :
    matchAlignedElemLhs (resolveFreezeArena envFrz arena) w sh lhs phaseId
      elemsId elemId = true := by
  dsimp only [matchAlignedElemLhs] at h
  dsimp only [matchAlignedElemLhs]
  rw [zss_getCoreBinOp_resolve]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOuter aaOut =>
      cases aaOut with
      | mk sumId maskOutId =>
        rw [hOut] at h; dsimp only at h
        have hOpOuter := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hMaskOut := zss_checkCoreLit_resolve envFrz arena _ _ _
          (bool_and_right (bool_and_left h))
        have hRem1 := bool_and_right h
        have hROuter : resolveFreezeOp envFrz opOuter = CoreOp.land w := by
          rw [hOpOuter]
          exact zss_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl
        dsimp only
        rw [hROuter, coreOp_beq_refl, hMaskOut, zss_getCoreBinOp_resolve]
        cases hSum : getCoreBinOp arena sumId with
        | none => rw [hSum] at hRem1; nomatch hRem1
        | some pSum =>
          cases pSum with
          | mk opAdd aaSum =>
            cases aaSum with
            | mk pId prodId =>
              rw [hSum] at hRem1; dsimp only at hRem1
              have hOpAdd := coreOp_eq_of_beq
                (bool_and_left (bool_and_left hRem1))
              have hPId := bool_and_right (bool_and_left hRem1)
              have hRem2 := bool_and_right hRem1
              have hRAdd : resolveFreezeOp envFrz opAdd = CoreOp.addWrap w := by
                rw [hOpAdd]
                exact zss_resolveFreezeOp_eq_of_nonFreeze envFrz
                  (CoreOp.addWrap w) rfl
              dsimp only
              rw [hRAdd, coreOp_beq_refl, hPId]
              rw [zss_getCoreBinOp_resolve]
              cases hProd : getCoreBinOp arena prodId with
              | none => rw [hProd] at hRem2; nomatch hRem2
              | some pProd =>
                cases pProd with
                | mk opMul aaProd =>
                  cases aaProd with
                  | mk eId alElemId =>
                    rw [hProd] at hRem2; dsimp only at hRem2
                    have hOpMul := coreOp_eq_of_beq
                      (bool_and_left (bool_and_left hRem2))
                    have hEId := bool_and_right (bool_and_left hRem2)
                    have hRem3 := bool_and_right hRem2
                    have hRMul : resolveFreezeOp envFrz opMul =
                        CoreOp.mulWrap w := by
                      rw [hOpMul]
                      exact zss_resolveFreezeOp_eq_of_nonFreeze envFrz
                        (CoreOp.mulWrap w) rfl
                    dsimp only
                    rw [hRMul, coreOp_beq_refl, hEId]
                    rw [zss_getCoreBinOp_resolve]
                    cases hAl : getCoreBinOp arena alElemId with
                    | none => rw [hAl] at hRem3; nomatch hRem3
                    | some pAl =>
                      cases pAl with
                      | mk opAl aaAl =>
                        cases aaAl with
                        | mk elemArgId notMaskId =>
                          rw [hAl] at hRem3; dsimp only at hRem3
                          have hOpAl := coreOp_eq_of_beq
                            (bool_and_left (bool_and_left hRem3))
                          have hElemId := bool_and_right (bool_and_left hRem3)
                          have hRem4 := bool_and_right hRem3
                          have hRAl : resolveFreezeOp envFrz opAl =
                              CoreOp.land w := by
                            rw [hOpAl]
                            exact zss_resolveFreezeOp_eq_of_nonFreeze envFrz
                              (CoreOp.land w) rfl
                          dsimp only
                          rw [hRAl, coreOp_beq_refl, hElemId]
                          rw [zss_getCoreUnOp_resolve]
                          cases hNot : getCoreUnOp arena notMaskId with
                          | none => rw [hNot] at hRem4; nomatch hRem4
                          | some pNot =>
                            cases pNot with
                            | mk opNot maskInId =>
                              rw [hNot] at hRem4; dsimp only at hRem4
                              have hOpNot := coreOp_eq_of_beq
                                (bool_and_left hRem4)
                              have hMaskIn := zss_checkCoreLit_resolve envFrz
                                arena _ _ _ (bool_and_right hRem4)
                              have hRNot : resolveFreezeOp envFrz opNot =
                                  CoreOp.bitNot w := by
                                rw [hOpNot]
                                exact zss_resolveFreezeOp_eq_of_nonFreeze envFrz
                                  (CoreOp.bitNot w) rfl
                              dsimp only
                              rw [hRNot, coreOp_beq_refl, hMaskIn]
                              rfl

/-- Width-parametric aligned-stride padding elimination rule (`ruleId := 33`,
`.refines`):
`((phase +_w (elems *_w (elem &_w !(2 ^ sh - 1)))) &_w (2 ^ sh - 1)) ⊑
(phase &_w (2 ^ sh - 1))` for `sh < w` and safe `phase, elems, elem`.
Witness fields: `n0 = phaseId`, `n1 = elemsId`, `n2 = elemId`,
`n3 = rhsMaskLitId`, `imm0 = sh`. -/
@[expose] def specAlignedElemPaddingConst : OpenRuleSpec CoreRuleWitness where
  ruleId := 33
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    Nat.blt cw.imm0 cw.w &&
    isKnownSafe arena safe cw.n0 &&
    isKnownSafe arena safe cw.n1 &&
    isKnownSafe arena safe cw.n2 &&
    matchAlignedElemLhs arena cw.w cw.imm0 lhs cw.n0 cw.n1 cw.n2 &&
    checkCoreBin1 arena rhs (CoreOp.land cw.w) cw.n0 cw.n3 &&
    checkCoreLit arena cw.n3 cw.w (pow2W cw.imm0 - 1)

theorem specAlignedElemPaddingConst_sound :
    OpenRuleSound CoreRuleWitness specAlignedElemPaddingConst := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hMaskR := checkCoreLit_eval env arena (bool_and_right hChk)
  have c4 := bool_and_left hChk
  have hRhs := checkCoreBin1_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hLhs := matchAlignedElemLhs_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hSe := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have c1 := bool_and_left c2
  have hSl := isKnownSafe_sound env arena hSafe (bool_and_right c1)
  have c0 := bool_and_left c1
  have hSp := isKnownSafe_sound env arena hSafe (bool_and_right c0)
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c0)
  dsimp only [specAlignedElemPaddingConst, ValOutcome.evalRel]
  rw [hRhs, hMaskR, hLhs]
  cases hL : evalCoreNode env arena cw.n1 with
  | trap _ => rw [hL] at hSl; exact False.elim hSl
  | immediateUB => rw [hL] at hSl; exact False.elim hSl
  | poison =>
    cases hE : evalCoreNode env arena cw.n2 with
    | trap _ => rw [hE] at hSe; exact False.elim hSe
    | immediateUB => rw [hE] at hSe; exact False.elim hSe
    | poison =>
      cases hP : evalCoreNode env arena cw.n0 with
      | trap _ => rw [hP] at hSp; exact False.elim hSp
      | immediateUB => rw [hP] at hSp; exact False.elim hSp
      | poison => exact True.intro
      | ok _ => exact True.intro
    | ok _ =>
      cases hP : evalCoreNode env arena cw.n0 with
      | trap _ => rw [hP] at hSp; exact False.elim hSp
      | immediateUB => rw [hP] at hSp; exact False.elim hSp
      | poison => exact True.intro
      | ok _ => exact True.intro
  | ok ve =>
    cases hE : evalCoreNode env arena cw.n2 with
    | trap _ => rw [hE] at hSe; exact False.elim hSe
    | immediateUB => rw [hE] at hSe; exact False.elim hSe
    | poison =>
      cases hP : evalCoreNode env arena cw.n0 with
      | trap _ => rw [hP] at hSp; exact False.elim hSp
      | immediateUB => rw [hP] at hSp; exact False.elim hSp
      | poison => exact True.intro
      | ok _ => exact True.intro
    | ok vt =>
      cases hP : evalCoreNode env arena cw.n0 with
      | trap _ => rw [hP] at hSp; exact False.elim hSp
      | immediateUB => rw [hP] at hSp; exact False.elim hSp
      | poison => exact True.intro
      | ok vp =>
        dsimp only [evalCoreOp, CoreOp.land, CoreOp.addWrap, CoreOp.mulWrap,
          CoreOp.bitNot, evalBitOpW, withArg1, withArg2, evalUnaryW,
          evalBinaryW, ValOutcome.seq2, ValOutcome.bind, evalArithAtomW,
          ValOutcome.Refines]
        have hMaskSelf :
            wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.imm0 - 1)) =
              maskW cw.w - wordW cw.w (pow2W cw.imm0 - 1) :=
          wordW_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            (Nat.sub_lt (pow2W_pos cw.w) (by decide)))
        have hAlLt :
            Nat.land (wordW cw.w vt)
              (maskW cw.w - wordW cw.w (pow2W cw.imm0 - 1)) < pow2W cw.w :=
          Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left _ _)
            (wordW_lt cw.w _)
        have hMaskW : wordW cw.w (pow2W cw.imm0 - 1) = pow2W cw.imm0 - 1 :=
          wordW_of_lt (Nat.lt_of_lt_of_le
            (Nat.sub_lt (pow2W_pos cw.imm0) (by decide))
            (nat_two_pow_le_of_le (Nat.le_of_lt hShLt)))
        repeat rw [wordW_idem]
        rw [hMaskW] at hMaskSelf hAlLt
        rw [hMaskW, hMaskSelf, wordW_of_lt hAlLt]
        have hEq :=
          zss_aligned_elem_sum_mask_eq (vp := vp) (ve := ve) (vt := vt) hShLt
        rw [hMaskW] at hEq
        exact hEq

theorem specAlignedElemPaddingConst_oraclePreserving :
    OraclePreservingSpec specAlignedElemPaddingConst := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specAlignedElemPaddingConst] at h
  dsimp only [specAlignedElemPaddingConst]
  have c4 := bool_and_left h
  have c3 := bool_and_left c4
  have c2 := bool_and_left c3
  have c1 := bool_and_left c2
  have c0 := bool_and_left c1
  have hAnd : ∀ {a b : Bool}, a = true → b = true → (a && b) = true := by
    intro a b ha hb; rw [ha, hb]; rfl
  refine hAnd (hAnd (hAnd (hAnd (hAnd (hAnd (bool_and_left c0)
    (by rw [zss_isKnownSafe_resolve]; exact bool_and_right c0))
    (by rw [zss_isKnownSafe_resolve]; exact bool_and_right c1))
    (by rw [zss_isKnownSafe_resolve]; exact bool_and_right c2))
    (matchAlignedElemLhs_resolve envFrz arena _ _ _ _ _ _
      (bool_and_right c3)))
    (by
      dsimp only [checkCoreBin1] at c4
      dsimp only [checkCoreBin1]
      rw [zss_getCoreBinOp_resolve]
      cases hB : getCoreBinOp arena rhs with
      | none => rw [hB] at c4; exact False.elim (by cases (bool_and_right c4))
      | some p =>
        cases p with
        | mk opR aa =>
          cases aa with
          | mk x0 x1 =>
            have hR' := bool_and_right c4
            rw [hB] at hR'; dsimp only at hR'; dsimp only
            have hOp := coreOp_eq_of_beq (bool_and_left (bool_and_left hR'))
            have hX0 := bool_and_right (bool_and_left hR')
            have hX1 := bool_and_right hR'
            have hRes : resolveFreezeOp envFrz opR = CoreOp.land cw.w := by
              rw [hOp]
              exact zss_resolveFreezeOp_eq_of_nonFreeze envFrz
                (CoreOp.land cw.w) rfl
            rw [hRes, coreOp_beq_refl, hX0, hX1]; rfl))
    (zss_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right h))

/-- Extended rule pack prepending `specAlignedElemPaddingConst`. -/
@[expose] def sizeSeqRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specAlignedElemPaddingConst :: coreFreezeRuleSpecs

theorem sizeSeqRuleSpecs_sound : OpenSpecsSound sizeSeqRuleSpecs :=
  ⟨specAlignedElemPaddingConst_sound, coreFreezeRulePack.sound⟩

theorem sizeSeqRuleSpecs_oraclePreserving :
    AllOraclePreserving sizeSeqRuleSpecs :=
  ⟨specAlignedElemPaddingConst_oraclePreserving,
   coreFreezeRuleSpecs_oraclePreserving⟩

theorem ext_mir_capture_refines_gate {W : Type}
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
               steps lowered.retNode optRetNode .refines = true)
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
  have hRef := (verifyOpenDagGoal_oracle_sound_refines specs hSpecs hPres
    env envFrz (extendArenaWithOpt lowered optNodes)
    (buildCoreCtxTrie (certifiedFactList cfs)) steps lowered.retNode
    optRetNode (buildCoreCtxTrie_certified_holds cfs env envFrz hPre)
    hGoal).elim
  rw [hSrc] at hRef
  cases hTgt : evalCoreNodeWithOracle env envFrz
      (extendArenaWithOpt lowered optNodes) optRetNode with
  | ok v' =>
    rw [hTgt] at hRef
    dsimp only [ValOutcome.Refines] at hRef
    rw [← hRef]
    exact ⟨v, rfl, hRet⟩
  | trap _ => rw [hTgt] at hRef; exact False.elim hRef
  | poison => rw [hTgt] at hRef; exact False.elim hRef
  | immediateUB => rw [hTgt] at hRef; exact False.elim hRef

/-! ## 4. Synthetic MIR Model & Fail-Closed Negative Controls -/

/-- Synthetic straight-line `Trusted.MirAst.Body` modeling aligned-element
dynamic padding remainder `(phase + elems * (elem & !7)) & 7`. Fixed at
alignment `8`; not a captured `rustc` MIR body for `TrailingSliceLayout`. -/
@[expose] def alignedElemSizeSeqBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u, u, u, u]
  , identity := "anneal::synthetic::trailing_slice_aligned_elem_seq_8"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨4, []⟩ (.unaryOp .not (zssUsizeConst 7))
            , .assign ⟨5, []⟩
                (.binaryOp .bitAnd (.copy ⟨3, []⟩) (.move ⟨4, []⟩))
            , .assign ⟨6, []⟩
                (.binaryOp .mul (.copy ⟨2, []⟩) (.move ⟨5, []⟩))
            , .assign ⟨7, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (.move ⟨6, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨7, []⟩) (zssUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def sizeSeqLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize alignedElemSizeSeqBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem sizeSeqLowered_eq :
    lowerMirBodyToCore .isize alignedElemSizeSeqBody = some sizeSeqLowered :=
  rfl

@[expose] def sizeSeqOptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 7, args := [] }
  , { op := CoreOp.land 64, args := [0, 10] } ]

@[expose] def sizeSeqFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt sizeSeqLowered sizeSeqOptNodes

@[expose] def sizeSeqSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch
      (.single (0, .markSafe 0))
      (.branch (.single (1, .markSafe 1)) (.single (2, .markSafe 2))))
    (.single (3, .applyRule 33 9 11
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 10, imm0 := 3 }))

theorem sizeSeq_refines_check :
    verifyOpenDagGoal sizeSeqRuleSpecs sizeSeqFullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact sizeSeqFullArena
          (fun _ _ => True)))))
      sizeSeqSteps sizeSeqLowered.retNode 11 .refines = true :=
  rfl

private theorem zss_lt_cases_10 {n : Nat} (h : n < 10) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
    n = 7 ∨ n = 8 ∨ n = 9 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n1 => cases n1 with
  | zero => exact Or.inr (Or.inl rfl)
  | succ n2 => cases n2 with
  | zero => exact Or.inr (Or.inr (Or.inl rfl))
  | succ n3 => cases n3 with
  | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | succ n4 => cases n4 with
  | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | succ n5 => cases n5 with
  | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | succ n6 => cases n6 with
  | zero =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | succ n7 => cases n7 with
  | zero =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl)))))))
  | succ n8 => cases n8 with
  | zero =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl))))))))
  | succ n9 => cases n9 with
  | zero =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr rfl))))))))
  | succ k =>
    have hGe : 10 ≤ k + 10 :=
      Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))))))))
    exact False.elim (Nat.not_lt_of_ge hGe h)

private theorem sizeSeq_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz sizeSeqFullArena sizeSeqLowered.nextId := by
  intro nid hLt
  have h0 : evalCoreNodeWithOracle env envFrz sizeSeqFullArena 0 =
      .ok (wordW 64 (env 0)) := rfl
  have h1 : evalCoreNodeWithOracle env envFrz sizeSeqFullArena 1 =
      .ok (wordW 64 (env 1)) := rfl
  have h2 : evalCoreNodeWithOracle env envFrz sizeSeqFullArena 2 =
      .ok (wordW 64 (env 2)) := rfl
  have h3 : evalCoreNodeWithOracle env envFrz sizeSeqFullArena 3 = .ok 7 := rfl
  have h4Ok : ∃ v, evalCoreNodeWithOracle env envFrz sizeSeqFullArena 4 =
      .ok v := by
    have h4 : evalCoreNodeWithOracle env envFrz sizeSeqFullArena 4 =
        evalCoreOpWithOracle env envFrz (CoreOp.bitNot 64)
          [evalCoreNodeWithOracle env envFrz sizeSeqFullArena 3] := rfl
    rw [h4, h3]; exact ⟨_, rfl⟩
  have h5Ok : ∃ v, evalCoreNodeWithOracle env envFrz sizeSeqFullArena 5 =
      .ok v := by
    let ⟨v4, hv4⟩ := h4Ok
    have h5 : evalCoreNodeWithOracle env envFrz sizeSeqFullArena 5 =
        evalCoreOpWithOracle env envFrz (CoreOp.land 64)
          [evalCoreNodeWithOracle env envFrz sizeSeqFullArena 2,
           evalCoreNodeWithOracle env envFrz sizeSeqFullArena 4] := rfl
    rw [h5, h2, hv4]; exact ⟨_, rfl⟩
  have h6Ok : ∃ v, evalCoreNodeWithOracle env envFrz sizeSeqFullArena 6 =
      .ok v := by
    let ⟨v5, hv5⟩ := h5Ok
    have h6 : evalCoreNodeWithOracle env envFrz sizeSeqFullArena 6 =
        evalCoreOpWithOracle env envFrz (CoreOp.mulWrap 64)
          [evalCoreNodeWithOracle env envFrz sizeSeqFullArena 1,
           evalCoreNodeWithOracle env envFrz sizeSeqFullArena 5] := rfl
    rw [h6, h1, hv5]; exact ⟨_, rfl⟩
  have h7Ok : ∃ v, evalCoreNodeWithOracle env envFrz sizeSeqFullArena 7 =
      .ok v := by
    let ⟨v6, hv6⟩ := h6Ok
    have h7 : evalCoreNodeWithOracle env envFrz sizeSeqFullArena 7 =
        evalCoreOpWithOracle env envFrz (CoreOp.addWrap 64)
          [evalCoreNodeWithOracle env envFrz sizeSeqFullArena 0,
           evalCoreNodeWithOracle env envFrz sizeSeqFullArena 6] := rfl
    rw [h7, h0, hv6]; exact ⟨_, rfl⟩
  have h8 : evalCoreNodeWithOracle env envFrz sizeSeqFullArena 8 = .ok 7 := rfl
  have h9Ok : ∃ v, evalCoreNodeWithOracle env envFrz sizeSeqFullArena 9 =
      .ok v := by
    let ⟨v7, hv7⟩ := h7Ok
    have h9 : evalCoreNodeWithOracle env envFrz sizeSeqFullArena 9 =
        evalCoreOpWithOracle env envFrz (CoreOp.land 64)
          [evalCoreNodeWithOracle env envFrz sizeSeqFullArena 7,
           evalCoreNodeWithOracle env envFrz sizeSeqFullArena 8] := rfl
    rw [h9, hv7, h8]; exact ⟨_, rfl⟩
  have hNextEq : sizeSeqLowered.nextId = 10 := rfl
  rw [hNextEq] at hLt
  cases zss_lt_cases_10 hLt with
  | inl h => rw [h, h0]; exact ⟨_, rfl⟩
  | inr r1 => cases r1 with
  | inl h => rw [h, h1]; exact ⟨_, rfl⟩
  | inr r2 => cases r2 with
  | inl h => rw [h, h2]; exact ⟨_, rfl⟩
  | inr r3 => cases r3 with
  | inl h => rw [h, h3]; exact ⟨_, rfl⟩
  | inr r4 => cases r4 with
  | inl h => rw [h]; exact h4Ok
  | inr r5 => cases r5 with
  | inl h => rw [h]; exact h5Ok
  | inr r6 => cases r6 with
  | inl h => rw [h]; exact h6Ok
  | inr r7 => cases r7 with
  | inl h => rw [h]; exact h7Ok
  | inr r8 => cases r8 with
  | inl h => rw [h, h8]; exact ⟨_, rfl⟩
  | inr h => rw [h]; exact h9Ok

/-- **Synthetic MIR Constant-Phase Theorem:**
For arbitrary 64-bit `phase`, `elems`, and `elem`,
`(phase + elems * (elem & !7)) & 7 == phase & 7` under `Anneal.MirWp.Returns`.
-/
theorem zc_mir_aligned_elem_size_sequence_8 (env : Nat → Nat) :
    Anneal.MirWp.Returns alignedElemSizeSeqBody
      (mirScalarArgs .isize 3 env)
      (mirScalarOfNat .isize (Nat.land (wordW 64 (env 0)) 7)) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_refines_gate sizeSeqRuleSpecs
    sizeSeqRuleSpecs_sound sizeSeqRuleSpecs_oraclePreserving .isize
    alignedElemSizeSeqBody sizeSeqLowered sizeSeqOptNodes
    (fun _ _ => True) [] sizeSeqSteps 11 sizeSeqLowered_eq (by decide)
    sizeSeq_refines_check env env True.intro
    (sizeSeq_allNodesOk env env)
  have hTgt : evalCoreNodeWithOracle env env sizeSeqFullArena 11 =
      .ok (Nat.land (wordW 64 (env 0)) 7) := by
    have h11 : evalCoreNodeWithOracle env env sizeSeqFullArena 11 =
        evalCoreOpWithOracle env env (CoreOp.land 64)
          [evalCoreNodeWithOracle env env sizeSeqFullArena 0,
           evalCoreNodeWithOracle env env sizeSeqFullArena 10] := rfl
    have h0 : evalCoreNodeWithOracle env env sizeSeqFullArena 0 =
        .ok (wordW 64 (env 0)) := rfl
    have h10 : evalCoreNodeWithOracle env env sizeSeqFullArena 10 =
        .ok 7 := rfl
    rw [h11, h0, h10]
    dsimp only [evalCoreOpWithOracle, resolveFreezeOp, evalCoreOp, CoreOp.land,
      evalBitOpW, withArg2, evalBinaryW, ValOutcome.seq2, ValOutcome.bind]
    have hW7 : wordW 64 7 = 7 := by decide
    rw [hW7, wordW_idem]
  change evalCoreNodeWithOracle env env
      (extendArenaWithOpt sizeSeqLowered sizeSeqOptNodes) 11 =
      .ok (Nat.land (wordW 64 (env 0)) 7) at hTgt
  rw [hTgt] at hOpt
  injection hOpt with hV
  rw [← hV] at hRet
  exact hRet

/-- Negative MIR control: omitting `!7` alignment on `elem = 3` yields
`(1 + 1 * 3) & 7 = 4 ≠ 1`. -/
@[expose] def unalignedElemSizeSeqBugBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 3
  , locals := [u, u, u, u, u, u]
  , identity := "anneal::canary::size_seq_unaligned_elem_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨4, []⟩
                (.binaryOp .mul (.copy ⟨2, []⟩) (.copy ⟨3, []⟩))
            , .assign ⟨5, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (.move ⟨4, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨5, []⟩) (zssUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

theorem zc_mir_unaligned_elem_counterexample :
    ¬ Anneal.MirWp.Returns unalignedElemSizeSeqBugBody
        [mirScalarOfNat .isize 1, mirScalarOfNat .isize 1,
         mirScalarOfNat .isize 3]
        (mirScalarOfNat .isize 1) := by
  intro h1
  have hRun :
      Anneal.MirWp.Runs unalignedElemSizeSeqBugBody 8
        [mirScalarOfNat .isize 1, mirScalarOfNat .isize 1,
         mirScalarOfNat .isize 3]
        (mirScalarOfNat .isize 4) :=
    rfl
  have h41 := Anneal.MirWp.run_result_unique hRun h1
  nomatch h41

/-- `specAlignedElemPaddingConst` fails closed on unsafe `trapAlways` operands,
out-of-range shifts (`sh = 64` at `w = 64`), and does not collide with
`coreFreezeRuleSpecs`. -/
theorem specAlignedElemPaddingConst_fail_closed_neg :
    let mkArena := fun op0 op1 op2 maskLit =>
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet .leaf
          0 op0)
          1 op1)
          2 op2)
          3 { op := CoreOp.lit 64 maskLit, args := [] })
          4 { op := CoreOp.bitNot 64, args := [3] })
          5 { op := CoreOp.land 64, args := [2, 4] })
          6 { op := CoreOp.mulWrap 64, args := [1, 5] })
          7 { op := CoreOp.addWrap 64, args := [0, 6] })
          8 { op := CoreOp.land 64, args := [7, 3] })
          9 { op := CoreOp.lit 64 maskLit, args := [] })
          10 { op := CoreOp.land 64, args := [0, 9] }
    let trapArena := mkArena
      { op := CoreOp.trapAlways 64 0, args := [] }
      { op := CoreOp.var 64 1, args := [] }
      { op := CoreOp.var 64 2, args := [] } 7
    let outOfRangeArena := mkArena
      { op := CoreOp.var 64 0, args := [] }
      { op := CoreOp.var 64 1, args := [] }
      { op := CoreOp.var 64 2, args := [] } (pow2W 64 - 1)
    let safeAll := idxTrieSet (idxTrieSet (idxTrieSet .leaf 0 0) 1 0) 2 0
    coreFreezeRuleSpecs.any (fun s => Nat.beq s.ruleId 33) = false ∧
    matchAlignedElemLhs trapArena 64 3 8 0 1 2 = true ∧
    specAlignedElemPaddingConst.check trapArena .leaf .leaf 8 10
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 9, imm0 := 3 } = false ∧
    specAlignedElemPaddingConst.check trapArena .leaf safeAll 8 10
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 9, imm0 := 3 } = true ∧
    matchAlignedElemLhs outOfRangeArena 64 64 8 0 1 2 = true ∧
    specAlignedElemPaddingConst.check outOfRangeArena .leaf safeAll 8 10
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 9, imm0 := 64 } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopySizeSequence

end
