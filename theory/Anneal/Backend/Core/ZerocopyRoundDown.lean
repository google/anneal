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
# Extensible Open-Rule Proof: `round_down_to_next_multiple_of_alignment`
# (`Anneal.Backend.Core.ZerocopyRoundDown`)

Decoupled Pass-1 (`0`-TCB) extensible `OpenRulePack` verification targeting
zerocopy's power-of-two round-down primitive (`zerocopy/src/util/mod.rs:237`):

1. **Kani Contract Equivalence (`round_down_kani_contract_exact`):**
   Across all widths `sh < w` and inputs `n < 2 ^ w`, proves for
   `m = n &_w !(2 ^ sh - 1)`:
   `(1) m ≤ n`, `(2) m % 2 ^ sh = 0`, `(3) m + (n &&& (2 ^ sh - 1)) = n`
   (exact disjoint low/high bit partition), and
   `(4) n < m + 2 ^ sh` (yielding `.unwrap_or(true)` / `next_mul > n` at
   `util/mod.rs:229-235`).
2. **Low-Mask Annihilation (`specRoundDownLowMaskZero`, `ruleId := 28`):**
   Extends `coreFreezeRuleSpecs` in userland (`((x &_w !(2 ^ sh - 1)) &_w
   (2 ^ sh - 1)) ⊑ 0` for `sh < w` and safe `x`), proved sound and
   oracle-preserving (`roundDownRuleSpecs`, `ext_mir_capture_refines_gate`).
3. **End-to-End `Trusted.MirAst.Body` Theorem (`roundDownCheckBody`):**
   Models `round_down_to_next_multiple_of_alignment(n, 8) % 8` via
   `lowerMirBodyToCore .isize` and certifies unconditional
   `Anneal.MirWp.Returns ... 0`.
4. **Fail-Closed Negative Controls:**
   - Missing bitwise NOT (`n & 7` instead of `n & !7`) fails alignment on
     `n = 11` (`¬ Returns ... 0`, `3 ≠ 0`).
   - `specRoundDownLowMaskZero.check` rejects unsafe `trapAlways` inputs and
     out-of-range shifts (`sh = 64` at `w = 64`).
-/

namespace Anneal.Backend.Core.ZerocopyRoundDown

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zrdUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. Bit-Partition Algebra & Full Kani Postcondition Proof -/

private theorem zrd_pow_add_split (sh w : Nat) (h : sh ≤ w) :
    pow2W w = pow2W sh * pow2W (w - sh) := by
  have hSum : sh + (w - sh) = w := Nat.add_sub_of_le h
  have hPow := nat_pow_add 2 sh (w - sh)
  rw [hSum] at hPow
  exact hPow

private theorem zrd_hiMask_mul (sh w : Nat) (h : sh ≤ w) :
    maskW w - (pow2W sh - 1) = (pow2W (w - sh) - 1) * pow2W sh := by
  have hSplit := zrd_pow_add_split sh w h
  have hPosSh : 0 < pow2W sh := pow2W_pos sh
  have hPosWSub : 0 < pow2W (w - sh) := pow2W_pos (w - sh)
  have hDecomp : pow2W (w - sh) = (pow2W (w - sh) - 1) + 1 :=
    Eq.symm (Nat.sub_add_cancel hPosWSub)
  have hDist :
      pow2W w = (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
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

private theorem zrd_mul_pow2_testBit_lt {k sh i : Nat} (hi : i < sh) :
    Nat.testBit (k * pow2W sh) i = false := by
  change Nat.testBit (k * HPow.hPow (2 : Nat) sh) i = false
  rw [← Nat.shiftLeft_eq]
  change Nat.testBit (Nat.shiftLeft k sh) i = false
  rw [testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hi),
      Bool.false_and]

private theorem zrd_testBit_hiMask {w sh i : Nat} (hSh : sh ≤ w) (hi : i < w) :
    Nat.testBit (maskW w - (pow2W sh - 1)) i =
      if Nat.blt i sh then false else true := by
  cases Nat.lt_or_ge i sh with
  | inl hLt =>
    have hB : Nat.blt i sh = true := nat_blt_true hLt
    rw [hB, zrd_hiMask_mul sh w hSh]
    exact zrd_mul_pow2_testBit_lt hLt
  | inr hGe =>
    have hB : Nat.blt i sh = false := nat_blt_false hGe
    rw [hB]
    have hMaskBit : Nat.testBit (maskW w) i = true := by
      dsimp only [maskW]
      change Nat.testBit (Nat.pow 2 w - 1) i = true
      rw [testBit_two_pow_sub_one, decide_eq_true hi]
    have hLowBit : Nat.testBit (pow2W sh - 1) i = false := by
      have hNotLt : ¬ i < sh := Nat.not_lt_of_ge hGe
      have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
      have hLe : pow2W sh ≤ Nat.pow 2 i := nat_two_pow_le_of_le hGe
      have hLtPow : pow2W sh - 1 < Nat.pow 2 i :=
        Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide)) hLe
      exact testBit_eq_false_of_lt hLtPow
    have hDisj : Nat.land (maskW w - (pow2W sh - 1)) (pow2W sh - 1) = 0 := by
      apply eq_of_testBit_eq
      intro j
      rw [testBit_land, zero_testBit]
      cases Nat.lt_or_ge j sh with
      | inl hjLt =>
        rw [zrd_hiMask_mul sh w hSh, zrd_mul_pow2_testBit_lt hjLt,
            Bool.false_and]
      | inr hjGe =>
        have hjPow : pow2W sh - 1 < Nat.pow 2 j :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
            (nat_two_pow_le_of_le hjGe)
        rw [testBit_eq_false_of_lt hjPow, Bool.and_false]
    have hSub : maskW w - (pow2W sh - 1) ≤ maskW w := Nat.sub_le _ _
    have hSum : (maskW w - (pow2W sh - 1)) + (pow2W sh - 1) = maskW w :=
      Nat.sub_add_cancel (Nat.sub_le_sub_right (nat_two_pow_le_of_le hSh) 1)
    have hLor := Anneal.NatBitwise.lor_add_land
      (maskW w - (pow2W sh - 1)) (pow2W sh - 1)
    rw [hDisj, Nat.add_zero, hSum] at hLor
    have hBitEq := congrArg (fun z => Nat.testBit z i) hLor
    rw [testBit_lor, hMaskBit, hLowBit, Bool.or_false] at hBitEq
    exact hBitEq

private theorem zrd_round_down_land_mask_zero {w sh v : Nat} (hSh : sh < w) :
    Nat.land
      (Nat.land (wordW w v) (wordW w (maskW w - wordW w (pow2W sh - 1))))
      (wordW w (pow2W sh - 1)) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hLowLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  have hHiLt : maskW w - (pow2W sh - 1) < pow2W w :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (pow2W_pos w) (by decide))
  rw [wordW_of_lt hLowLt, wordW_of_lt hHiLt]
  apply eq_of_testBit_eq
  intro i
  rw [testBit_land, testBit_land, zero_testBit]
  cases Nat.lt_or_ge i sh with
  | inl hLt =>
    have hW : i < w := Nat.lt_trans hLt hSh
    rw [zrd_testBit_hiMask hShLe hW, nat_blt_true hLt, ite_true_of rfl,
        Bool.and_false, Bool.false_and]
  | inr hGe =>
    have hPow : pow2W sh - 1 < Nat.pow 2 i :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
        (nat_two_pow_le_of_le hGe)
    rw [testBit_eq_false_of_lt hPow, Bool.and_false]

/-- **Kani Contract Equivalence (`round_down_to_next_multiple_of_alignment`,
`zerocopy/src/util/mod.rs:226-235`):**
For every `sh < w` and `n < pow2W w`, `m = n &&& !(2 ^ sh - 1)` satisfies:
`(1) m ≤ n`, `(2) m % 2 ^ sh = 0`, `(3) m + (n &&& (2 ^ sh - 1)) = n`, and
`(4) n < m + 2 ^ sh` (hence either `checked_add` wraps around to `None` or
`next_mul > n`). -/
theorem round_down_kani_contract_exact {w sh n : Nat} (hSh : sh < w)
    (hn : n < pow2W w) :
    let m := Nat.land n (maskW w - (pow2W sh - 1))
    let lo := Nat.land n (pow2W sh - 1)
    m ≤ n ∧
    Nat.mod m (pow2W sh) = 0 ∧
    m + lo = n ∧
    n < m + pow2W sh := by
  intro m lo
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hLe : m ≤ n := Anneal.NatBitwise.land_le_left n _
  have hZeroLand := zrd_round_down_land_mask_zero (w := w) (sh := sh) (v := n)
    hSh
  have hWordN : wordW w n = n := wordW_of_lt hn
  have hWordLow : wordW w (pow2W sh - 1) = pow2W sh - 1 :=
    wordW_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe))
  have hWordHi : wordW w (maskW w - (pow2W sh - 1)) =
      maskW w - (pow2W sh - 1) :=
    wordW_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (pow2W_pos w) (by decide)))
  rw [hWordN, hWordLow, hWordHi] at hZeroLand
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  have hMod0 : Nat.mod m (pow2W sh) = 0 := by
    rw [← hZeroLand]
    change Nat.mod m (Nat.pow 2 sh) = Nat.land m (Nat.pow 2 sh - 1)
    exact (Anneal.NatBitwise.land_two_pow_sub_one_eq_mod m sh).symm
  have hDisj : Nat.land m lo = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, zero_testBit]
    dsimp only [m, lo]
    rw [testBit_land, testBit_land]
    cases Nat.lt_or_ge i sh with
    | inl hLt =>
      rw [zrd_testBit_hiMask hShLe (Nat.lt_trans hLt hSh), nat_blt_true hLt,
          ite_true_of rfl, Bool.and_false, Bool.false_and]
    | inr hGe =>
      have hPow : pow2W sh - 1 < Nat.pow 2 i :=
        Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
          (nat_two_pow_le_of_le hGe)
      rw [testBit_eq_false_of_lt hPow, Bool.and_false, Bool.and_false]
  have hLorEq : Nat.lor m lo = n := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_lor]
    dsimp only [m, lo]
    rw [testBit_land, testBit_land]
    cases Nat.lt_or_ge i w with
    | inr hiGe =>
      have hNPow : n < Nat.pow 2 i :=
        Nat.lt_of_lt_of_le hn (nat_two_pow_le_of_le hiGe)
      rw [testBit_eq_false_of_lt hNPow, Bool.false_and, Bool.false_and,
          Bool.false_or]
    | inl hiLt =>
      cases Nat.lt_or_ge i sh with
      | inl hiSh =>
        have hLoBit : Nat.testBit (pow2W sh - 1) i = true := by
          have hPow : pow2W sh = Nat.pow 2 sh := rfl
          rw [hPow, testBit_two_pow_sub_one, decide_eq_true hiSh]
        rw [zrd_testBit_hiMask hShLe hiLt, nat_blt_true hiSh, ite_true_of rfl,
            hLoBit, Bool.and_false, Bool.and_true, Bool.false_or]
      | inr hiGeSh =>
        rw [zrd_testBit_hiMask hShLe hiLt, nat_blt_false hiGeSh,
            ite_false_of (fun hc => by cases hc), Bool.and_true]
        have hLoFalse : Nat.testBit (pow2W sh - 1) i = false :=
          testBit_eq_false_of_lt (Nat.lt_of_lt_of_le
            (Nat.sub_lt (pow2W_pos sh) (by decide))
            (nat_two_pow_le_of_le hiGeSh))
        rw [hLoFalse, Bool.and_false, Bool.or_false]
  have hDecomp : m + lo = n := by
    have h := Anneal.NatBitwise.lor_add_land m lo
    rw [hDisj, hLorEq, Nat.add_zero] at h
    exact h.symm
  have hLoLt : lo < pow2W sh := by
    have hModLo : lo = Nat.mod n (pow2W sh) := by
      dsimp only [lo]
      rw [hPowEq]
      exact Anneal.NatBitwise.land_two_pow_sub_one_eq_mod n sh
    rw [hModLo]
    exact nat_mod_lt n (pow2W_pos sh)
  have hLtNext : n < m + pow2W sh := by
    rw [← hDecomp]
    exact Nat.add_lt_add_left hLoLt m
  exact ⟨hLe, hMod0, hDecomp, hLtNext⟩

private theorem zrd_bool_and_intro {a b : Bool}
    (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem zrd_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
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

private theorem zrd_checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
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

private theorem zrd_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid =
      isKnownSafe arena safe nid := by
  dsimp only [isKnownSafe]
  cases idxTrieGet safe nid with
  | none => exact zrd_checkNodeSafeOneStep_resolve envFrz arena safe nid
  | some st =>
    dsimp only
    cases Nat.beq st nid with
    | true => rfl
    | false => exact zrd_checkNodeSafeOneStep_resolve envFrz arena safe nid

private theorem zrd_checkCoreLit_resolve (envFrz : Nat → Nat)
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
        rw [zrd_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zrd_getCoreUnOp_resolve (envFrz : Nat → Nat)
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

private theorem zrd_getCoreBinOp_resolve (envFrz : Nat → Nat)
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

private theorem zrd_checkCoreUn1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreUn1 arena nid op a0 = true) :
    checkCoreUn1 (resolveFreezeArena envFrz arena) nid op a0 = true := by
  dsimp only [checkCoreUn1] at h
  dsimp only [checkCoreUn1]
  rw [zrd_getCoreUnOp_resolve]
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some u =>
    cases u with
    | mk op2 x0 =>
      rw [hU] at h
      dsimp only at h
      dsimp only
      have hX0 := nat_eq_of_beq (bool_and_right h)
      have hOp := coreOp_eq_of_beq (bool_and_left h)
      rw [hOp, hX0, zrd_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf,
          coreOp_beq_refl, nat_beq_refl]
      rfl

private theorem zrd_checkCoreBin1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 a1 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreBin1 arena nid op a0 a1 = true) :
    checkCoreBin1 (resolveFreezeArena envFrz arena) nid op a0 a1 = true := by
  dsimp only [checkCoreBin1] at h
  dsimp only [checkCoreBin1]
  rw [zrd_getCoreBinOp_resolve]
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
        rw [hOp, hX0, hX1, zrd_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf,
            coreOp_beq_refl, nat_beq_refl, nat_beq_refl]
        rfl

/-! ## 2. Userland Rule `specRoundDownLowMaskZero` & Extensible Gate -/

/-- Width-parametric round-down alignment annihilation (`ruleId := 28`,
`.refines`): `((x &_w !(2 ^ sh - 1)) &_w (2 ^ sh - 1)) ⊑ 0` for `sh < w` and
safe `x`. Supports distinct low/hi mask constant nodes `n1` and `n3`.
Witness fields: `n0 = x`, `n1 = maskHiLitId`, `n2 = notMaskId`,
`n3 = maskLowLitId`, `n4 = zeroId`, `imm0 = sh`. -/
@[expose] def specRoundDownLowMaskZero : OpenRuleSpec CoreRuleWitness where
  ruleId := 28
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    Nat.blt cw.imm0 cw.w &&
    isKnownSafe arena safe cw.n0 &&
    checkCoreLit arena cw.n1 cw.w (pow2W cw.imm0 - 1) &&
    checkCoreLit arena cw.n3 cw.w (pow2W cw.imm0 - 1) &&
    checkCoreLit arena cw.n4 cw.w 0 &&
    checkCoreUn1 arena cw.n2 (CoreOp.bitNot cw.w) cw.n1 &&
    (match getCoreBinOp arena lhs with
     | none => false
     | some (opL, rdId, lowId) =>
       CoreOp.beq opL (CoreOp.land cw.w) &&
       Nat.beq lowId cw.n3 &&
       checkCoreBin1 arena rdId (CoreOp.land cw.w) cw.n0 cw.n2) &&
    Nat.beq rhs cw.n4

private theorem zrd_lhs_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {w lhs n0 n2 n3 : Nat}
    (h :
      (match getCoreBinOp arena lhs with
       | none => false
       | some (opL, rdId, lowId) =>
         CoreOp.beq opL (CoreOp.land w) &&
         Nat.beq lowId n3 &&
         checkCoreBin1 arena rdId (CoreOp.land w) n0 n2) = true) :
    evalCoreNode env arena lhs =
      evalCoreOp env (CoreOp.land w)
        [evalCoreOp env (CoreOp.land w)
           [evalCoreNode env arena n0, evalCoreNode env arena n2],
         evalCoreNode env arena n3] := by
  cases hB : getCoreBinOp arena lhs with
  | none => rw [hB] at h; nomatch h
  | some p =>
    cases p with
    | mk opL aa =>
      cases aa with
      | mk rdId lowId =>
        rw [hB] at h
        dsimp only at h
        have hOp := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hLow := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have hRd := checkCoreBin1_eval env arena (bool_and_right h)
        rw [getCoreBinOp_eval env arena hB, hOp, hLow, hRd]

private theorem zrd_lhs_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w lhs n0 n2 n3 : Nat)
    (h :
      (match getCoreBinOp arena lhs with
       | none => false
       | some (opL, rdId, lowId) =>
         CoreOp.beq opL (CoreOp.land w) &&
         Nat.beq lowId n3 &&
         checkCoreBin1 arena rdId (CoreOp.land w) n0 n2) = true) :
    (match getCoreBinOp (resolveFreezeArena envFrz arena) lhs with
     | none => false
     | some (opL, rdId, lowId) =>
       CoreOp.beq opL (CoreOp.land w) &&
       Nat.beq lowId n3 &&
       checkCoreBin1 (resolveFreezeArena envFrz arena) rdId (CoreOp.land w)
         n0 n2) = true := by
  rw [zrd_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena lhs with
  | none => rw [hB] at h; nomatch h
  | some p =>
    cases p with
    | mk opL aa =>
      cases aa with
      | mk rdId lowId =>
        rw [hB] at h
        dsimp only at h
        have hOp := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hLow := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have hRd := zrd_checkCoreBin1_resolve_nonFreeze envFrz arena rdId
          (CoreOp.land w) n0 n2 rfl (bool_and_right h)
        have hRes : resolveFreezeOp envFrz opL = CoreOp.land w := by
          rw [hOp]
          exact zrd_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl
        dsimp only
        rw [hRes, hLow, coreOp_beq_refl, nat_beq_refl, hRd]
        rfl

theorem specRoundDownLowMaskZero_sound :
    OpenRuleSound CoreRuleWitness specRoundDownLowMaskZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c6 := bool_and_left hChk
  have hLhs := zrd_lhs_eval env arena (bool_and_right c6)
  have c5 := bool_and_left c6
  have hNot := checkCoreUn1_eval env arena (bool_and_right c5)
  have c4 := bool_and_left c5
  have hLit0 := checkCoreLit_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hLitLow := checkCoreLit_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hLitHi := checkCoreLit_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hSx := isKnownSafe_sound env arena hSafe (bool_and_right c1)
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c1)
  dsimp only [specRoundDownLowMaskZero, ValOutcome.evalRel]
  rw [hRhs, hLhs, hNot, hLit0, hLitLow, hLitHi]
  cases hX : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hX] at hSx; exact False.elim hSx
  | immediateUB => rw [hX] at hSx; exact False.elim hSx
  | poison => exact True.intro
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.land, CoreOp.bitNot, evalBitOpW, withArg1,
      withArg2, evalUnaryW, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      ValOutcome.Refines]
    have hRdLt :
        Nat.land (wordW cw.w v)
          (wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.imm0 - 1))) <
          pow2W cw.w :=
      Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right _ _)
        (wordW_lt cw.w _)
    repeat rw [wordW_idem]
    rw [wordW_of_lt hRdLt, wordW_of_lt (pow2W_pos cw.w)]
    exact zrd_round_down_land_mask_zero hShLt

theorem specRoundDownLowMaskZero_oraclePreserving :
    OraclePreservingSpec specRoundDownLowMaskZero := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specRoundDownLowMaskZero] at h
  dsimp only [specRoundDownLowMaskZero]
  have c6 := bool_and_left h
  have c5 := bool_and_left c6
  have c4 := bool_and_left c5
  have c3 := bool_and_left c4
  have c2 := bool_and_left c3
  have c1 := bool_and_left c2
  refine zrd_bool_and_intro
    (zrd_bool_and_intro
      (zrd_bool_and_intro
        (zrd_bool_and_intro
          (zrd_bool_and_intro
            (zrd_bool_and_intro
              (zrd_bool_and_intro (bool_and_left c1)
                (by rw [zrd_isKnownSafe_resolve]; exact bool_and_right c1))
              (zrd_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c2)))
            (zrd_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c3)))
          (zrd_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c4)))
        (zrd_checkCoreUn1_resolve_nonFreeze envFrz arena _ _ _ rfl
          (bool_and_right c5)))
      (zrd_lhs_resolve envFrz arena _ _ _ _ _ (bool_and_right c6)))
    (bool_and_right h)

@[expose] def roundDownRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specRoundDownLowMaskZero :: coreFreezeRuleSpecs

theorem roundDownRuleSpecs_sound : OpenSpecsSound roundDownRuleSpecs :=
  ⟨specRoundDownLowMaskZero_sound, coreFreezeRulePack.sound⟩

theorem roundDownRuleSpecs_oraclePreserving :
    AllOraclePreserving roundDownRuleSpecs :=
  ⟨specRoundDownLowMaskZero_oraclePreserving,
   coreFreezeRuleSpecs_oraclePreserving⟩

/-- Extensible `.refines` MIR-capture gate over any sound, oracle-preserving
`OpenRuleSpec W` list. -/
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

/-! ## 3. End-to-End `round_down_to_next_multiple_of_alignment` Theorem -/

/-- Synthetic straight-line `Trusted.MirAst.Body` checking that
`round_down_to_next_multiple_of_alignment(n, 8) & 7 == 0`
(`zerocopy/src/util/mod.rs:237`). -/
@[expose] def roundDownCheckBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 1
  , locals := [u, u, u, u]
  , identity := "zerocopy::util::round_down_to_next_multiple_of_alignment_8"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨2, []⟩ (.unaryOp .not (zrdUsizeConst 7))
            , .assign ⟨3, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.move ⟨2, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨3, []⟩) (zrdUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def roundDownLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize roundDownCheckBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem roundDownLowered_eq :
    lowerMirBodyToCore .isize roundDownCheckBody = some roundDownLowered :=
  rfl

@[expose] def roundDownOptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 0, args := [] } ]

@[expose] def roundDownFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt roundDownLowered roundDownOptNodes

@[expose] def roundDownSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.single (0, .markSafe 0))
    (.single (1, .applyRule 28 5 6
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 4, n4 := 6, imm0 := 3 }))

theorem roundDown_refines_check :
    verifyOpenDagGoal roundDownRuleSpecs roundDownFullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact roundDownFullArena
          (fun _ _ => True)))))
      roundDownSteps roundDownLowered.retNode 6 .refines = true :=
  rfl

private theorem zrd_lt_cases_8 {n : Nat} (h : n < 8) :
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

private theorem roundDown_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz roundDownFullArena roundDownLowered.nextId := by
  intro nid hLt
  have h2Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz roundDownFullArena 2 = .ok v :=
    ⟨_, rfl⟩
  have h3Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz roundDownFullArena 3 = .ok v :=
    ⟨_, rfl⟩
  have h5Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz roundDownFullArena 5 = .ok v :=
    let ⟨v3, hv3⟩ := h3Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz roundDownFullArena 5 3 4
        (CoreOp.land 64) rfl (by decide) (by decide), hv3]
      exact ⟨_, rfl⟩
  cases zrd_lt_cases_8 (Nat.lt_trans hLt (by decide)) with
  | inl h => rw [h]; exact ⟨_, rfl⟩
  | inr r1 =>
    cases r1 with
    | inl h => rw [h]; exact ⟨_, rfl⟩
    | inr r2 =>
      cases r2 with
      | inl h => rw [h]; exact h2Ok
      | inr r3 =>
        cases r3 with
        | inl h => rw [h]; exact h3Ok
        | inr r4 =>
          cases r4 with
          | inl h => rw [h]; exact ⟨_, rfl⟩
          | inr r5 =>
            cases r5 with
            | inl h => rw [h]; exact h5Ok
            | inr r6 =>
              have hGe6 : 6 ≤ nid := by
                cases r6 with
                | inl h => rw [h]; decide
                | inr h => rw [h]; decide
              exact False.elim (Nat.not_lt_of_ge hGe6 hLt)

/-- **End-to-End `util::round_down_to_next_multiple_of_alignment(n, 8)`
Theorem:**
For every 64-bit input `n` (`env 0`), `roundDownCheckBody` returns exact scalar
`0` (`(n & !7) & 7 == 0`) under `Anneal.MirWp.Returns`. -/
theorem zc_mir_round_down_aligned_8 (env envFrz : Nat → Nat) :
    Anneal.MirWp.Returns roundDownCheckBody (mirScalarArgs .isize 1 env)
      (mirScalarOfNat .isize 0) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_refines_gate roundDownRuleSpecs
    roundDownRuleSpecs_sound roundDownRuleSpecs_oraclePreserving .isize
    roundDownCheckBody roundDownLowered roundDownOptNodes
    (fun _ _ => True) [] roundDownSteps 6 roundDownLowered_eq
    (by decide) roundDown_refines_check env envFrz True.intro
    (roundDown_allNodesOk env envFrz)
  have hOpt' :
      evalCoreNodeWithOracle env envFrz roundDownFullArena 6 = .ok v :=
    hOpt
  have hTgt : evalCoreNodeWithOracle env envFrz roundDownFullArena 6 = .ok 0 :=
    rfl
  rw [hTgt] at hOpt'
  injection hOpt' with hV
  rw [← hV] at hRet
  exact hRet

/-! ## 4. Fail-Closed Negative Controls -/

/-- Counterexample MIR body omitting `!` on `7` (`n & 7` instead of `n & !7`),
returning `3` instead of `0` on `n = 11`. -/
@[expose] def roundDownMissingNotBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 1
  , locals := [u, u, u]
  , identity := "anneal::canary::round_down_no_not_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨2, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (zrdUsizeConst 7))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨2, []⟩) (zrdUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

theorem zc_mir_round_down_missing_not_counterexample :
    ¬ Anneal.MirWp.Returns roundDownMissingNotBody
        (mirScalarArgs .isize 1 (fun _ => 11))
        (mirScalarOfNat .isize 0) := by
  intro h0
  have hRun :
      Anneal.MirWp.Runs roundDownMissingNotBody 6
        [mirScalarOfNat .isize 11]
        (mirScalarOfNat .isize 3) :=
    rfl
  have hArgs :
      mirScalarArgs .isize 1 (fun _ => 11) = [mirScalarOfNat .isize 11] := rfl
  rw [hArgs] at h0
  have h30 := Anneal.MirWp.run_result_unique hRun h0
  nomatch h30

/-- `specRoundDownLowMaskZero` isolates and rejects potentially trapping
(`trapAlways`) `x` when not marked safe (`safe = .leaf`), and isolates and
rejects out-of-range shifts (`sh = 64` at `w = 64`) on an otherwise matching
DAG with mask literals `2 ^ 64 - 1`. -/
theorem specRoundDownLowMaskZero_fail_closed_neg :
    let trapArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet .leaf
          0 { op := CoreOp.trapAlways 64 0, args := [] })
          1 { op := CoreOp.lit 64 7, args := [] })
          2 { op := CoreOp.bitNot 64, args := [1] })
          3 { op := CoreOp.land 64, args := [0, 2] })
          4 { op := CoreOp.lit 64 7, args := [] })
          5 { op := CoreOp.land 64, args := [3, 4] })
          6 { op := CoreOp.lit 64 0, args := [] }
    let outOfRangeArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet .leaf
          0 { op := CoreOp.var 64 0, args := [] })
          1 { op := CoreOp.lit 64 (pow2W 64 - 1), args := [] })
          2 { op := CoreOp.bitNot 64, args := [1] })
          3 { op := CoreOp.land 64, args := [0, 2] })
          4 { op := CoreOp.lit 64 (pow2W 64 - 1), args := [] })
          5 { op := CoreOp.land 64, args := [3, 4] })
          6 { op := CoreOp.lit 64 0, args := [] }
    specRoundDownLowMaskZero.check trapArena .leaf .leaf 5 6
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 4, n4 := 6, imm0 := 3 } =
      false ∧
    checkCoreLit outOfRangeArena 1 64 (pow2W 64 - 1) = true ∧
    checkCoreUn1 outOfRangeArena 2 (CoreOp.bitNot 64) 1 = true ∧
    checkCoreLit outOfRangeArena 4 64 (pow2W 64 - 1) = true ∧
    specRoundDownLowMaskZero.check outOfRangeArena .leaf
      (idxTrieSet .leaf 0 0) 5 6
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 4, n4 := 6, imm0 := 64 } =
      false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyRoundDown

end
