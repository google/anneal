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
# Extensible Open-Rule Proof: `padding_needed_for` & `DstLayout::pad_to_align`
# (`Anneal.Backend.Core.ZerocopyPadToAlign`)

Decoupled Pass-1 (`0`-TCB) extensible `OpenRulePack` verification targeting
zerocopy's power-of-two round-up padding kernel:

1. **Bitwise Round-Up Congruence (`specRoundUpMaskZero`, `ruleId := 27`):**
   Extends `coreFreezeRuleSpecs` in userland without touching `OpenRulePack`
   or `FreezeOracle`: proves `specRoundUpMaskZero_sound`
   (`((x +_w ((!(x -_w 1)) &_w (2 ^ sh - 1))) &_w (2 ^ sh - 1)) ⊑ 0` for safe
   `x` and `sh < w`), `specRoundUpMaskZero_oraclePreserving`, and exact
   equivalence to branching ceiling remainder `padding_needed_for_exact`
   (including `p < 2 ^ sh` and `(x +_w p) % 2 ^ sh = 0`).
2. **End-to-End Synthetic `Trusted.MirAst.Body` Alignment Theorems:**
   Lowers straight-line unsigned MIR models via `lowerMirBodyToCore .isize` and
   certifies both `util::padding_needed_for(..., 8)` (`zerocopy/src/util/mod.rs`
   line 150) and `DstLayout::pad_to_align` `SizeInfo::SliceDst` `rounded_base`
   for `size_align = 4` (`zerocopy/src/layout.rs` lines 1453–1454) into
   `Anneal.MirWp.Returns ... 0` using `specRoundUpMaskZero` (`rfl`).
3. **Fail-Closed Negative Controls:**
   - Dropping `.wrapping_sub(1)` (`(!len) & 7`) fails alignment (`len = 8`
     returns `7 ≠ 0` on `Trusted.MirSemantics`).
   - `specRoundUpMaskZero` rejects unsafe `trapAlways` inputs and out-of-range
     shifts `sh ≥ w`.
-/

namespace Anneal.Backend.Core.ZerocopyPadToAlign

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zpaUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. Modular Round-Up Arithmetic & Freeze-Oracle Helpers -/

private theorem zpa_two_pow_gt_self : ∀ n : Nat, n < Nat.pow 2 n
  | 0 => by decide
  | n + 1 => by
    have ih := zpa_two_pow_gt_self n
    have hPos := nat_two_pow_pos n
    rw [nat_pow_succ, Nat.mul_two]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ih _)
      (Nat.add_le_add_left hPos _)

private theorem zpa_pow_add_split (sh w : Nat) (h : sh ≤ w) :
    pow2W w = pow2W sh * pow2W (w - sh) := by
  have hSum : sh + (w - sh) = w := Nat.add_sub_of_le h
  have hPow := nat_pow_add 2 sh (w - sh)
  rw [hSum] at hPow
  exact hPow

private theorem zpa_mask_sub_succ (m u : Nat) (hU : u + 1 ≤ m) :
    (m - 1) - u = m - (u + 1) := by
  have hPos : 0 < m := Nat.lt_of_lt_of_le (Nat.zero_lt_succ u) hU
  have hULe : u ≤ m - 1 := by
    have h1 : u + 1 - 1 ≤ m - 1 := Nat.sub_le_sub_right hU 1
    rw [Nat.add_sub_cancel] at h1
    exact h1
  have hAdd : (m - 1 - u) + (u + 1) = m := by
    rw [← Nat.add_assoc, Nat.sub_add_cancel hULe, Nat.sub_add_cancel hPos]
  exact (nat_sub_eq_of_eq_add hAdd.symm).symm

theorem zpa_round_up_mask_zero {w sh v : Nat} (hSh : sh < w) :
    let mask := wordW w (pow2W sh - 1)
    let sub1 := wordW w (pow2W w + wordW w v - wordW w 1)
    let pad := Nat.land (maskW w - sub1) mask
    Nat.land (wordW w (wordW w v + pad)) mask = 0 := by
  intro mask sub1 pad
  have hWPos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le sh) hSh
  have hPowGe2 : 2 ≤ pow2W w := by
    have h1 : Nat.pow 2 1 ≤ Nat.pow 2 w := nat_two_pow_le_of_le hWPos
    exact h1
  have hOneLt : 1 < pow2W w := Nat.lt_of_lt_of_le (by decide) hPowGe2
  have hWord1 : wordW w 1 = 1 := wordW_of_lt hOneLt
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hMaskLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  have hMaskEq : mask = pow2W sh - 1 := wordW_of_lt hMaskLt
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  have hModSplit : ∀ z : Nat,
      Nat.mod (wordW w z) (pow2W sh) = Nat.mod z (pow2W sh) := by
    intro z
    dsimp only [wordW]
    rw [zpa_pow_add_split sh w hShLe]
    exact nat_mod_mod_mul_left z (pow2W sh) (pow2W (w - sh))
  have hPadEq : pad = Nat.mod (maskW w - sub1) (pow2W sh) := by
    dsimp only [pad]
    rw [hMaskEq, hPowEq, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh]
  rw [hMaskEq, hPowEq, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh,
      ← hPowEq, hModSplit, hPadEq]
  have hU : wordW w v < pow2W w := wordW_lt w v
  have hSubWord1 : sub1 = wordW w (pow2W w + wordW w v - 1) := by
    dsimp only [sub1]
    rw [hWord1]
  rw [hSubWord1]
  cases hV : wordW w v with
  | zero =>
    have hSub0 : wordW w (pow2W w + 0 - 1) = maskW w := by
      rw [Nat.add_zero]
      exact wordW_of_lt (Nat.sub_lt (pow2W_pos w) (by decide))
    rw [hSub0, Nat.sub_self, nat_zero_mod, Nat.add_zero]
    exact nat_zero_mod (pow2W sh)
  | succ u' =>
    have hU'Lt : u' + 1 < pow2W w := by rw [← hV]; exact hU
    have hSubSucc : wordW w (pow2W w + (u' + 1) - 1) = u' := by
      have hAssoc : pow2W w + (u' + 1) - 1 = pow2W w + ((u' + 1) - 1) :=
        Nat.add_sub_assoc (Nat.zero_lt_succ u') (pow2W w)
      rw [hAssoc, Nat.add_sub_cancel, Nat.add_comm (pow2W w) u']
      dsimp only [wordW]
      rw [nat_add_mod_self_right]
      exact nat_mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self u') hU'Lt)
    have hComp : maskW w - u' = pow2W w - (u' + 1) := by
      dsimp only [maskW]
      exact zpa_mask_sub_succ (pow2W w) u' (Nat.le_of_lt hU'Lt)
    rw [hSubSucc, hComp, nat_add_mod_mod,
        Nat.add_sub_of_le (Nat.le_of_lt hU'Lt),
        zpa_pow_add_split sh w hShLe,
        Nat.mul_comm (pow2W sh) (pow2W (w - sh))]
    exact nat_mul_mod_left (pow2W (w - sh)) (pow2W sh)

/-- **Kani Contract Correspondence (`padding_needed_for`, `util/mod.rs:150`):**
Proves `(1) p < 2 ^ sh`, `(2) (x +_w p) % 2 ^ sh = 0`, and `(3)` exact case
equivalence with `if x % 2 ^ sh == 0 then 0 else 2 ^ sh - (x % 2 ^ sh)` across
all bit-widths `sh < w` and inputs `x : Nat`. -/
theorem padding_needed_for_exact {w sh x : Nat} (hSh : sh < w) :
    let m := pow2W sh
    let sub1 := wordW w (pow2W w + wordW w x - wordW w 1)
    let p := Nat.land (maskW w - sub1) (pow2W sh - 1)
    p < m ∧
    Nat.mod (wordW w (wordW w x + p)) m = 0 ∧
    (Nat.mod x m = 0 → p = 0) ∧
    (Nat.mod x m ≠ 0 → p = m - Nat.mod x m) := by
  intro m sub1 p
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hMaskLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  have hWordMask : wordW w (pow2W sh - 1) = pow2W sh - 1 :=
    wordW_of_lt hMaskLt
  have hZeroLand := zpa_round_up_mask_zero (w := w) (sh := sh) (v := x) hSh
  rw [hWordMask] at hZeroLand
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  have hZeroMod : Nat.mod (wordW w (wordW w x + p)) m = 0 := by
    rw [← hZeroLand]
    dsimp only [m]
    rw [hPowEq, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh]
    rfl
  have hPMod :
      p = Nat.mod (maskW w - sub1) m := by
    dsimp only [p, m]
    rw [hPowEq, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh]
  have hPLt : p < m := by
    rw [hPMod]
    exact nat_mod_lt _ (pow2W_pos sh)
  have hSumMod : Nat.mod (wordW w x + p) m = 0 := by
    have hSplit :
        Nat.mod (wordW w (wordW w x + p)) m = Nat.mod (wordW w x + p) m := by
      change Nat.mod (Nat.mod (wordW w x + p) (pow2W w)) (pow2W sh) =
        Nat.mod (wordW w x + p) (pow2W sh)
      rw [zpa_pow_add_split sh w hShLe]
      exact nat_mod_mod_mul_left (wordW w x + p) (pow2W sh) (pow2W (w - sh))
    rw [← hSplit]
    exact hZeroMod
  have hXMod : Nat.mod (wordW w x) m = Nat.mod x m := by
    dsimp only [wordW, m]
    rw [zpa_pow_add_split sh w hShLe]
    exact nat_mod_mod_mul_left x (pow2W sh) (pow2W (w - sh))
  have hRemSum : Nat.mod (Nat.mod x m + p) m = 0 := by
    rw [← hXMod, nat_mod_add_mod]
    exact hSumMod
  refine ⟨hPLt, hZeroMod, ?_, ?_⟩
  · intro hZero
    rw [hZero, Nat.zero_add] at hRemSum
    rw [nat_mod_eq_of_lt hPLt] at hRemSum
    exact hRemSum
  · intro hNeZero
    have hXPos : 0 < Nat.mod x m := Nat.pos_of_ne_zero hNeZero
    have hXLtM : Nat.mod x m < m := nat_mod_lt x (pow2W_pos sh)
    have hBound : Nat.mod x m + p < m + m := Nat.add_lt_add hXLtM hPLt
    have hNotLt : ¬ Nat.mod x m + p < m := by
      intro hLt
      rw [nat_mod_eq_of_lt hLt] at hRemSum
      have h0 : Nat.mod x m = 0 := by
        cases hMod : Nat.mod x m with
        | zero => rfl
        | succ k =>
          rw [hMod] at hRemSum
          have hSucc := Nat.succ_add k p
          rw [hSucc] at hRemSum
          nomatch hRemSum
      exact hNeZero h0
    have hGeM : m ≤ Nat.mod x m + p := Nat.le_of_not_lt hNotLt
    have hSubLtM : Nat.mod x m + p - m < m := by
      have hS1 : Nat.mod x m + p - m < m + m - m :=
        Nat.sub_lt_sub_right hGeM hBound
      rw [Nat.add_sub_cancel] at hS1
      exact hS1
    have hEqM : Nat.mod x m + p = m := by
      have hDecomp : Nat.mod x m + p = (Nat.mod x m + p - m) + m :=
        Eq.symm (Nat.sub_add_cancel hGeM)
      have hSubMod : Nat.mod (Nat.mod x m + p - m) m = 0 := by
        have hM1 :
            Nat.mod (Nat.mod x m + p - m + m) m =
              Nat.mod (Nat.mod x m + p - m) m :=
          nat_add_mod_self_right (Nat.mod x m + p - m) m
        rw [← hDecomp] at hM1
        rw [← hM1]
        exact hRemSum
      rw [nat_mod_eq_of_lt hSubLtM] at hSubMod
      rw [hSubMod, Nat.zero_add] at hDecomp
      exact hDecomp
    exact (nat_sub_eq_of_eq_add (Eq.trans hEqM.symm (Nat.add_comm _ _))).symm

private theorem zpa_bool_and_intro {a b : Bool}
    (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem zpa_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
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

private theorem zpa_checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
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

private theorem zpa_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid =
      isKnownSafe arena safe nid := by
  dsimp only [isKnownSafe]
  cases idxTrieGet safe nid with
  | none => exact zpa_checkNodeSafeOneStep_resolve envFrz arena safe nid
  | some st =>
    dsimp only
    cases Nat.beq st nid with
    | true => rfl
    | false => exact zpa_checkNodeSafeOneStep_resolve envFrz arena safe nid

private theorem zpa_checkCoreLit_resolve (envFrz : Nat → Nat)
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
        rw [zpa_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zpa_getCoreUnOp_resolve (envFrz : Nat → Nat)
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

private theorem zpa_getCoreBinOp_resolve (envFrz : Nat → Nat)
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

private theorem zpa_checkCoreBin1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 a1 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreBin1 arena nid op a0 a1 = true) :
    checkCoreBin1 (resolveFreezeArena envFrz arena) nid op a0 a1 = true := by
  dsimp only [checkCoreBin1] at h
  dsimp only [checkCoreBin1]
  rw [zpa_getCoreBinOp_resolve]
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
        rw [hOp, hX0, hX1, zpa_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf,
            coreOp_beq_refl, nat_beq_refl, nat_beq_refl]
        rfl

private theorem zpa_checkCoreUn1_resolve_nonFreeze (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (nid : Nat) (op : CoreOp) (a0 : Nat)
    (hNf : OpTag.beq op.tag (.ctrl .freeze) = false)
    (h : checkCoreUn1 arena nid op a0 = true) :
    checkCoreUn1 (resolveFreezeArena envFrz arena) nid op a0 = true := by
  dsimp only [checkCoreUn1] at h
  dsimp only [checkCoreUn1]
  rw [zpa_getCoreUnOp_resolve]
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
      rw [hOp, hX0, zpa_resolveFreezeOp_eq_of_nonFreeze envFrz op hNf,
          coreOp_beq_refl, nat_beq_refl]
      rfl

/-! ## 2. Userland Rule `specRoundUpMaskZero` & Extensible Gate -/

/-- Structural matcher for `((x +_w ((!(x -_w 1)) &_w maskA)) &_w maskB)`,
supporting both shared and duplicated `(2 ^ sh - 1)` mask constant nodes. -/
@[expose] def matchRoundUpLhs (arena : IdxTrie CoreNode)
    (w sh lhs x oneId : Nat) : Bool :=
  let mask := pow2W sh - 1
  match getCoreBinOp arena lhs with
  | none => false
  | some (opL, addId, maskB) =>
    CoreOp.beq opL (CoreOp.land w) &&
    checkCoreLit arena maskB w mask &&
    (match getCoreBinOp arena addId with
    | none => false
    | some (opA, xA, padId) =>
      CoreOp.beq opA (CoreOp.addWrap w) &&
      Nat.beq xA x &&
      (match getCoreBinOp arena padId with
      | none => false
      | some (opP, notId, maskA) =>
        CoreOp.beq opP (CoreOp.land w) &&
        checkCoreLit arena maskA w mask &&
        (match getCoreUnOp arena notId with
        | none => false
        | some (opN, subId) =>
          CoreOp.beq opN (CoreOp.bitNot w) &&
          checkCoreBin1 arena subId (CoreOp.subWrap w) x oneId &&
          checkCoreLit arena oneId w 1)))

private theorem matchRoundUpLhs_eval (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {w sh lhs x oneId : Nat}
    (h : matchRoundUpLhs arena w sh lhs x oneId = true) :
    evalCoreNode env arena lhs =
      evalCoreOp env (CoreOp.land w)
        [evalCoreOp env (CoreOp.addWrap w)
           [evalCoreNode env arena x,
            evalCoreOp env (CoreOp.land w)
              [evalCoreOp env (CoreOp.bitNot w)
                 [evalCoreOp env (CoreOp.subWrap w)
                    [evalCoreNode env arena x, .ok (wordW w 1)]],
               .ok (wordW w (pow2W sh - 1))]],
         .ok (wordW w (pow2W sh - 1))] := by
  dsimp only [matchRoundUpLhs] at h
  cases hL : getCoreBinOp arena lhs with
  | none => rw [hL] at h; nomatch h
  | some pL =>
    cases pL with
    | mk opL aaL =>
      cases aaL with
      | mk addId maskB =>
        rw [hL] at h
        dsimp only at h
        have hOpL := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hMaskB := checkCoreLit_eval env arena
          (bool_and_right (bool_and_left h))
        have hRem1 := bool_and_right h
        cases hA : getCoreBinOp arena addId with
        | none => rw [hA] at hRem1; nomatch hRem1
        | some pA =>
          cases pA with
          | mk opA aaA =>
            cases aaA with
            | mk xA padId =>
              rw [hA] at hRem1
              dsimp only at hRem1
              have hOpA :=
                coreOp_eq_of_beq (bool_and_left (bool_and_left hRem1))
              have hXA := nat_eq_of_beq (bool_and_right (bool_and_left hRem1))
              have hRem2 := bool_and_right hRem1
              cases hP : getCoreBinOp arena padId with
              | none => rw [hP] at hRem2; nomatch hRem2
              | some pP =>
                cases pP with
                | mk opP aaP =>
                  cases aaP with
                  | mk notId maskA =>
                    rw [hP] at hRem2
                    dsimp only at hRem2
                    have hOpP := coreOp_eq_of_beq
                      (bool_and_left (bool_and_left hRem2))
                    have hMaskA := checkCoreLit_eval env arena
                      (bool_and_right (bool_and_left hRem2))
                    have hRem3 := bool_and_right hRem2
                    cases hN : getCoreUnOp arena notId with
                    | none => rw [hN] at hRem3; nomatch hRem3
                    | some pN =>
                      cases pN with
                      | mk opN subId =>
                        rw [hN] at hRem3
                        dsimp only at hRem3
                        have hOpN := coreOp_eq_of_beq
                          (bool_and_left (bool_and_left hRem3))
                        have hSub := checkCoreBin1_eval env arena
                          (bool_and_right (bool_and_left hRem3))
                        have hOne := checkCoreLit_eval env arena
                          (bool_and_right hRem3)
                        rw [getCoreBinOp_eval env arena hL, hOpL,
                            getCoreBinOp_eval env arena hA, hOpA, hXA,
                            getCoreBinOp_eval env arena hP, hOpP,
                            getCoreUnOp_eval env arena hN, hOpN,
                            hSub, hOne, hMaskA, hMaskB]

private theorem matchRoundUpLhs_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w sh lhs x oneId : Nat)
    (h : matchRoundUpLhs arena w sh lhs x oneId = true) :
    matchRoundUpLhs (resolveFreezeArena envFrz arena) w sh lhs x oneId =
      true := by
  dsimp only [matchRoundUpLhs] at h
  dsimp only [matchRoundUpLhs]
  rw [zpa_getCoreBinOp_resolve]
  cases hL : getCoreBinOp arena lhs with
  | none => rw [hL] at h; nomatch h
  | some pL =>
    cases pL with
    | mk opL aaL =>
      cases aaL with
      | mk addId maskB =>
        rw [hL] at h
        dsimp only at h
        have hOpL := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hMaskB := zpa_checkCoreLit_resolve envFrz arena _ _ _
          (bool_and_right (bool_and_left h))
        have hRem1 := bool_and_right h
        dsimp only
        have hResolveL : resolveFreezeOp envFrz opL = CoreOp.land w := by
          rw [hOpL]
          exact zpa_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl
        rw [hResolveL, coreOp_beq_refl, hMaskB, zpa_getCoreBinOp_resolve]
        cases hA : getCoreBinOp arena addId with
        | none => rw [hA] at hRem1; nomatch hRem1
        | some pA =>
          cases pA with
          | mk opA aaA =>
            cases aaA with
            | mk xA padId =>
              rw [hA] at hRem1
              dsimp only at hRem1
              have hOpA := coreOp_eq_of_beq
                (bool_and_left (bool_and_left hRem1))
              have hXA := nat_eq_of_beq (bool_and_right (bool_and_left hRem1))
              have hRem2 := bool_and_right hRem1
              have hResolveA :
                  resolveFreezeOp envFrz opA = CoreOp.addWrap w := by
                rw [hOpA]
                exact zpa_resolveFreezeOp_eq_of_nonFreeze envFrz
                  (CoreOp.addWrap w) rfl
              dsimp only
              rw [hResolveA, hXA, coreOp_beq_refl, nat_beq_refl,
                  zpa_getCoreBinOp_resolve]
              cases hP : getCoreBinOp arena padId with
              | none => rw [hP] at hRem2; nomatch hRem2
              | some pP =>
                cases pP with
                | mk opP aaP =>
                  cases aaP with
                  | mk notId maskA =>
                    rw [hP] at hRem2
                    dsimp only at hRem2
                    have hOpP := coreOp_eq_of_beq
                      (bool_and_left (bool_and_left hRem2))
                    have hMaskA := zpa_checkCoreLit_resolve envFrz arena _ _ _
                      (bool_and_right (bool_and_left hRem2))
                    have hRem3 := bool_and_right hRem2
                    have hResolveP :
                        resolveFreezeOp envFrz opP = CoreOp.land w := by
                      rw [hOpP]
                      exact zpa_resolveFreezeOp_eq_of_nonFreeze envFrz
                        (CoreOp.land w) rfl
                    dsimp only
                    rw [hResolveP, coreOp_beq_refl, hMaskA,
                        zpa_getCoreUnOp_resolve]
                    cases hN : getCoreUnOp arena notId with
                    | none => rw [hN] at hRem3; nomatch hRem3
                    | some pN =>
                      cases pN with
                      | mk opN subId =>
                        rw [hN] at hRem3
                        dsimp only at hRem3
                        have hOpN := coreOp_eq_of_beq
                          (bool_and_left (bool_and_left hRem3))
                        have hSub := zpa_checkCoreBin1_resolve_nonFreeze
                          envFrz arena subId (CoreOp.subWrap w) x oneId rfl
                          (bool_and_right (bool_and_left hRem3))
                        have hOne := zpa_checkCoreLit_resolve envFrz arena
                          oneId w 1 (bool_and_right hRem3)
                        have hResolveN :
                            resolveFreezeOp envFrz opN = CoreOp.bitNot w := by
                          rw [hOpN]
                          exact zpa_resolveFreezeOp_eq_of_nonFreeze envFrz
                            (CoreOp.bitNot w) rfl
                        dsimp only
                        rw [hResolveN, coreOp_beq_refl, hSub, hOne]
                        rfl

/-- Width-parametric round-up alignment rule (`ruleId := 27`, `.refines`):
`((x +_w ((!(x -_w 1)) &_w (2 ^ sh - 1))) &_w (2 ^ sh - 1)) ⊑ 0` for `sh < w`
and safe `x`. Witness fields: `n0 = x`, `n1 = oneId`, `n2 = zeroId`,
`imm0 = sh`. -/
@[expose] def specRoundUpMaskZero : OpenRuleSpec CoreRuleWitness where
  ruleId := 27
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    Nat.blt cw.imm0 cw.w &&
    isKnownSafe arena safe cw.n0 &&
    checkCoreLit arena cw.n2 cw.w 0 &&
    matchRoundUpLhs arena cw.w cw.imm0 lhs cw.n0 cw.n1 &&
    Nat.beq rhs cw.n2

theorem specRoundUpMaskZero_sound :
    OpenRuleSound CoreRuleWitness specRoundUpMaskZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c3 := bool_and_left hChk
  have hLhs := matchRoundUpLhs_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hLit0 := checkCoreLit_eval env arena (bool_and_right c2)
  have c1 := bool_and_left c2
  have hSx := isKnownSafe_sound env arena hSafe (bool_and_right c1)
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c1)
  dsimp only [specRoundUpMaskZero, ValOutcome.evalRel]
  rw [hRhs, hLhs, hLit0]
  cases hX : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hX] at hSx; exact False.elim hSx
  | immediateUB => rw [hX] at hSx; exact False.elim hSx
  | poison => exact True.intro
  | ok v =>
    dsimp only [evalCoreOp, CoreOp.land, CoreOp.addWrap, CoreOp.bitNot,
      CoreOp.subWrap, evalBitOpW, withArg1, withArg2, evalUnaryW, evalBinaryW,
      ValOutcome.seq2, ValOutcome.bind, evalArithAtomW, ValOutcome.Refines]
    have hMaskSelf :
        wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.w + wordW cw.w v -
          wordW cw.w 1)) =
          maskW cw.w - wordW cw.w (pow2W cw.w + wordW cw.w v - wordW cw.w 1) :=
      wordW_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt (pow2W_pos cw.w) (by decide)))
    have hPadLt :
        Nat.land
          (maskW cw.w - wordW cw.w (pow2W cw.w + wordW cw.w v - wordW cw.w 1))
          (wordW cw.w (pow2W cw.imm0 - 1)) < pow2W cw.w :=
      Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right _ _)
        (wordW_lt cw.w _)
    repeat rw [wordW_idem]
    rw [hMaskSelf, wordW_of_lt hPadLt, wordW_of_lt (pow2W_pos cw.w)]
    exact zpa_round_up_mask_zero hShLt

theorem specRoundUpMaskZero_oraclePreserving :
    OraclePreservingSpec specRoundUpMaskZero := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specRoundUpMaskZero] at h
  dsimp only [specRoundUpMaskZero]
  have c3 := bool_and_left h
  have c2 := bool_and_left c3
  have c1 := bool_and_left c2
  refine zpa_bool_and_intro
    (zpa_bool_and_intro
      (zpa_bool_and_intro
        (zpa_bool_and_intro (bool_and_left c1)
          (by rw [zpa_isKnownSafe_resolve]; exact bool_and_right c1))
        (zpa_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c2)))
      (matchRoundUpLhs_resolve envFrz arena _ _ _ _ _ (bool_and_right c3)))
    (bool_and_right h)

/-- Extended 26-rule pack prepending `specRoundUpMaskZero` to
`coreFreezeRuleSpecs` with zero edits to `OpenRulePack` or `FreezeOracle`. -/
@[expose] def padToAlignRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specRoundUpMaskZero :: coreFreezeRuleSpecs

theorem padToAlignRuleSpecs_sound : OpenSpecsSound padToAlignRuleSpecs :=
  ⟨specRoundUpMaskZero_sound, coreFreezeRulePack.sound⟩

theorem padToAlignRuleSpecs_oraclePreserving :
    AllOraclePreserving padToAlignRuleSpecs :=
  ⟨specRoundUpMaskZero_oraclePreserving, coreFreezeRuleSpecs_oraclePreserving⟩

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

/-! ## 3. Shared Synthetic MIR Round-Up Alignment Checker -/

/-- Synthetic straight-line `Trusted.MirAst.Body` modeling the power-of-two
round-up alignment check `(len +_w ((!(len -_w 1)) &_w mask)) &_w mask` used by
`util::padding_needed_for` (`zerocopy/src/util/mod.rs:150`) and
`DstLayout::pad_to_align` (`zerocopy/src/layout.rs:1418–1424`, `1453–1454`). -/
@[expose] def roundUpCheckMirBody (ident : String) (mask : Nat) : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 1
  , locals := [u, u, u, u, u, u]
  , identity := ident
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨2, []⟩
                (.binaryOp .sub (.copy ⟨1, []⟩) (zpaUsizeConst 1))
            , .assign ⟨3, []⟩
                (.unaryOp .not (.move ⟨2, []⟩))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.move ⟨3, []⟩) (zpaUsizeConst mask))
            , .assign ⟨5, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (.move ⟨4, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨5, []⟩) (zpaUsizeConst mask)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def paddingAlign8Body : Body :=
  roundUpCheckMirBody "zerocopy::util::padding_needed_for_aligned_8" 7

@[expose] def padAlign4BaseBody : Body :=
  roundUpCheckMirBody "zerocopy::layout::DstLayout::pad_to_align_base_4" 3

@[expose] def paddingAlign8Lowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize paddingAlign8Body with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

@[expose] def padAlign4BaseLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize padAlign4BaseBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem paddingAlign8Lowered_eq :
    lowerMirBodyToCore .isize paddingAlign8Body = some paddingAlign8Lowered :=
  rfl

theorem padAlign4BaseLowered_eq :
    lowerMirBodyToCore .isize padAlign4BaseBody = some padAlign4BaseLowered :=
  rfl

@[expose] def roundUpZeroOptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 0, args := [] } ]

@[expose] def paddingAlign8FullArena : IdxTrie CoreNode :=
  extendArenaWithOpt paddingAlign8Lowered roundUpZeroOptNodes

@[expose] def padAlign4BaseFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt padAlign4BaseLowered roundUpZeroOptNodes

@[expose] def roundUpZeroSteps (sh : Nat) :
    BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.single (0, .markSafe 0))
    (.single (1, .applyRule 27 8 9
      { w := 64, n0 := 0, n1 := 1, n2 := 9, imm0 := sh }))

theorem paddingAlign8_refines_check :
    verifyOpenDagGoal padToAlignRuleSpecs paddingAlign8FullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact paddingAlign8FullArena
          (fun _ _ => True)))))
      (roundUpZeroSteps 3) paddingAlign8Lowered.retNode 9 .refines = true :=
  rfl

theorem padAlign4Base_refines_check :
    verifyOpenDagGoal padToAlignRuleSpecs padAlign4BaseFullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact padAlign4BaseFullArena
          (fun _ _ => True)))))
      (roundUpZeroSteps 2) padAlign4BaseLowered.retNode 9 .refines = true :=
  rfl

private theorem zpa_lt_cases_8 {n : Nat} (h : n < 8) :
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

private theorem roundUpCheck_allNodesOk (fullArena : IdxTrie CoreNode)
    (mask : Nat)
    (h0 : ∀ env envFrz,
      evalCoreNodeWithOracle env envFrz fullArena 0 = .ok (wordW 64 (env 0)))
    (h1 : ∀ env envFrz,
      evalCoreNodeWithOracle env envFrz fullArena 1 = .ok 1)
    (h2 : ∀ env envFrz,
      evalCoreNodeWithOracle env envFrz fullArena 2 =
        evalCoreOpWithOracle env envFrz (CoreOp.subWrap 64)
          [evalCoreNodeWithOracle env envFrz fullArena 0,
           evalCoreNodeWithOracle env envFrz fullArena 1])
    (h3 : ∀ env envFrz,
      evalCoreNodeWithOracle env envFrz fullArena 3 =
        evalCoreOpWithOracle env envFrz (CoreOp.bitNot 64)
          [evalCoreNodeWithOracle env envFrz fullArena 2])
    (h4 : ∀ env envFrz,
      evalCoreNodeWithOracle env envFrz fullArena 4 = .ok (wordW 64 mask))
    (h5 : ∀ env envFrz,
      evalCoreNodeWithOracle env envFrz fullArena 5 =
        evalCoreOpWithOracle env envFrz (CoreOp.land 64)
          [evalCoreNodeWithOracle env envFrz fullArena 3,
           evalCoreNodeWithOracle env envFrz fullArena 4])
    (h6 : ∀ env envFrz,
      evalCoreNodeWithOracle env envFrz fullArena 6 =
        evalCoreOpWithOracle env envFrz (CoreOp.addWrap 64)
          [evalCoreNodeWithOracle env envFrz fullArena 0,
           evalCoreNodeWithOracle env envFrz fullArena 5])
    (h7 : ∀ env envFrz,
      evalCoreNodeWithOracle env envFrz fullArena 7 = .ok (wordW 64 mask))
    (h8 : ∀ env envFrz,
      evalCoreNodeWithOracle env envFrz fullArena 8 =
        evalCoreOpWithOracle env envFrz (CoreOp.land 64)
          [evalCoreNodeWithOracle env envFrz fullArena 6,
           evalCoreNodeWithOracle env envFrz fullArena 7])
    (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz fullArena 9 := by
  intro nid hLt
  have h2Ok : ∃ v, evalCoreNodeWithOracle env envFrz fullArena 2 = .ok v := by
    rw [h2, h0, h1]; exact ⟨_, rfl⟩
  have h3Ok : ∃ v, evalCoreNodeWithOracle env envFrz fullArena 3 = .ok v := by
    let ⟨v2, hv2⟩ := h2Ok
    rw [h3, hv2]; exact ⟨_, rfl⟩
  have h5Ok : ∃ v, evalCoreNodeWithOracle env envFrz fullArena 5 = .ok v := by
    let ⟨v3, hv3⟩ := h3Ok
    rw [h5, hv3, h4]; exact ⟨_, rfl⟩
  have h6Ok : ∃ v, evalCoreNodeWithOracle env envFrz fullArena 6 = .ok v := by
    let ⟨v5, hv5⟩ := h5Ok
    rw [h6, h0, hv5]; exact ⟨_, rfl⟩
  have h8Ok : ∃ v, evalCoreNodeWithOracle env envFrz fullArena 8 = .ok v := by
    let ⟨v6, hv6⟩ := h6Ok
    rw [h8, hv6, h7]; exact ⟨_, rfl⟩
  cases hB : Nat.blt nid 8 with
  | true =>
    cases zpa_lt_cases_8 ((nat_blt_iff _ _).1 hB) with
    | inl h => rw [h, h0]; exact ⟨_, rfl⟩
    | inr r1 =>
      cases r1 with
      | inl h => rw [h, h1]; exact ⟨_, rfl⟩
      | inr r2 =>
        cases r2 with
        | inl h => rw [h]; exact h2Ok
        | inr r3 =>
          cases r3 with
          | inl h => rw [h]; exact h3Ok
          | inr r4 =>
            cases r4 with
            | inl h => rw [h, h4]; exact ⟨_, rfl⟩
            | inr r5 =>
              cases r5 with
              | inl h => rw [h]; exact h5Ok
              | inr r6 =>
                cases r6 with
                | inl h => rw [h]; exact h6Ok
                | inr h => rw [h, h7]; exact ⟨_, rfl⟩
  | false =>
    have hGe8 : 8 ≤ nid := Nat.le_of_not_lt (fun h => by
      have ht := (nat_blt_iff nid 8).2 h
      rw [hB] at ht; nomatch ht)
    cases hEq8 : Nat.beq nid 8 with
    | true => rw [nat_eq_of_beq hEq8]; exact h8Ok
    | false =>
      have hNe8 : nid ≠ 8 := fun h => by
        rw [h] at hEq8; nomatch hEq8
      have hGt8 : 8 < nid := Nat.lt_of_le_of_ne hGe8 (fun h => hNe8 h.symm)
      exact False.elim (Nat.not_lt_of_ge hGt8 hLt)

private theorem paddingAlign8_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz paddingAlign8FullArena
      paddingAlign8Lowered.nextId :=
  roundUpCheck_allNodesOk paddingAlign8FullArena 7
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun e f => evalCoreNodeWithOracle_arity2 e f paddingAlign8FullArena 2 0 1
      (CoreOp.subWrap 64) rfl (by decide) (by decide))
    (fun e f => evalCoreNodeWithOracle_arity1 e f paddingAlign8FullArena 3 2
      (CoreOp.bitNot 64) rfl (by decide))
    (fun _ _ => rfl)
    (fun e f => evalCoreNodeWithOracle_arity2 e f paddingAlign8FullArena 5 3 4
      (CoreOp.land 64) rfl (by decide) (by decide))
    (fun e f => evalCoreNodeWithOracle_arity2 e f paddingAlign8FullArena 6 0 5
      (CoreOp.addWrap 64) rfl (by decide) (by decide))
    (fun _ _ => rfl)
    (fun e f => evalCoreNodeWithOracle_arity2 e f paddingAlign8FullArena 8 6 7
      (CoreOp.land 64) rfl (by decide) (by decide))
    env envFrz

private theorem padAlign4Base_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz padAlign4BaseFullArena
      padAlign4BaseLowered.nextId :=
  roundUpCheck_allNodesOk padAlign4BaseFullArena 3
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun e f => evalCoreNodeWithOracle_arity2 e f padAlign4BaseFullArena 2 0 1
      (CoreOp.subWrap 64) rfl (by decide) (by decide))
    (fun e f => evalCoreNodeWithOracle_arity1 e f padAlign4BaseFullArena 3 2
      (CoreOp.bitNot 64) rfl (by decide))
    (fun _ _ => rfl)
    (fun e f => evalCoreNodeWithOracle_arity2 e f padAlign4BaseFullArena 5 3 4
      (CoreOp.land 64) rfl (by decide) (by decide))
    (fun e f => evalCoreNodeWithOracle_arity2 e f padAlign4BaseFullArena 6 0 5
      (CoreOp.addWrap 64) rfl (by decide) (by decide))
    (fun _ _ => rfl)
    (fun e f => evalCoreNodeWithOracle_arity2 e f padAlign4BaseFullArena 8 6 7
      (CoreOp.land 64) rfl (by decide) (by decide))
    env envFrz

/-- **End-to-End `util::padding_needed_for(..., 8)` Theorem:**
For every 64-bit `unpadded_size` (`env 0`), `paddingAlign8Body` returns exact
scalar `0` (meaning `(unpadded_size +_w padding) & 7 == 0`) under
`Anneal.MirWp.Returns`. -/
theorem zc_mir_padding_needed_for_aligned_8 (env envFrz : Nat → Nat) :
    Anneal.MirWp.Returns paddingAlign8Body (mirScalarArgs .isize 1 env)
      (mirScalarOfNat .isize 0) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_refines_gate padToAlignRuleSpecs
    padToAlignRuleSpecs_sound padToAlignRuleSpecs_oraclePreserving .isize
    paddingAlign8Body paddingAlign8Lowered roundUpZeroOptNodes
    (fun _ _ => True) [] (roundUpZeroSteps 3) 9 paddingAlign8Lowered_eq
    (by decide) paddingAlign8_refines_check env envFrz True.intro
    (paddingAlign8_allNodesOk env envFrz)
  have hOpt' :
      evalCoreNodeWithOracle env envFrz paddingAlign8FullArena 9 = .ok v :=
    hOpt
  have hTgt : evalCoreNodeWithOracle env envFrz paddingAlign8FullArena 9 =
      .ok 0 := rfl
  rw [hTgt] at hOpt'
  injection hOpt' with hV
  rw [← hV] at hRet
  exact hRet

/-- **End-to-End `DstLayout::pad_to_align` (`SizeInfo::SliceDst`,
`size_align = 4`) `rounded_base` Alignment Theorem:**
For every `size_base` (`env 0`), `padAlign4BaseBody` returns exact scalar `0`
(`rounded_base & 3 == 0`) under `Anneal.MirWp.Returns`. -/
theorem zc_mir_pad_to_align_rounded_base_aligned_4 (env envFrz : Nat → Nat) :
    Anneal.MirWp.Returns padAlign4BaseBody (mirScalarArgs .isize 1 env)
      (mirScalarOfNat .isize 0) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_refines_gate padToAlignRuleSpecs
    padToAlignRuleSpecs_sound padToAlignRuleSpecs_oraclePreserving .isize
    padAlign4BaseBody padAlign4BaseLowered roundUpZeroOptNodes
    (fun _ _ => True) [] (roundUpZeroSteps 2) 9 padAlign4BaseLowered_eq
    (by decide) padAlign4Base_refines_check env envFrz True.intro
    (padAlign4Base_allNodesOk env envFrz)
  have hOpt' : evalCoreNodeWithOracle env envFrz padAlign4BaseFullArena 9 =
      .ok v :=
    hOpt
  have hTgt : evalCoreNodeWithOracle env envFrz padAlign4BaseFullArena 9 =
      .ok 0 := rfl
  rw [hTgt] at hOpt'
  injection hOpt' with hV
  rw [← hV] at hRet
  exact hRet

/-! ## 4. Fail-Closed Negative Controls -/

/-- Counterexample MIR body omitting `.wrapping_sub(1)` (`(!len) & 7`), which
over-pads already-aligned lengths (`len = 8 ↦ rem = 7 ≠ 0`). -/
@[expose] def paddingBugNoSub1Body : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 1
  , locals := [u, u, u, u, u]
  , identity := "anneal::canary::padding_no_sub1_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨2, []⟩ (.unaryOp .not (.copy ⟨1, []⟩))
            , .assign ⟨3, []⟩
                (.binaryOp .bitAnd (.move ⟨2, []⟩) (zpaUsizeConst 7))
            , .assign ⟨4, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (.move ⟨3, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨4, []⟩) (zpaUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

theorem zc_mir_padding_no_sub1_counterexample :
    ¬ Anneal.MirWp.Returns paddingBugNoSub1Body
        (mirScalarArgs .isize 1 (fun _ => 8))
        (mirScalarOfNat .isize 0) := by
  intro h0
  have hRun :
      Anneal.MirWp.Runs paddingBugNoSub1Body 8
        [mirScalarOfNat .isize 8]
        (mirScalarOfNat .isize 7) :=
    rfl
  have hArgs :
      mirScalarArgs .isize 1 (fun _ => 8) = [mirScalarOfNat .isize 8] := rfl
  rw [hArgs] at h0
  have h70 := Anneal.MirWp.run_result_unique hRun h0
  nomatch h70

/-- `specRoundUpMaskZero` isolates and rejects potentially trapping
(`trapAlways`) `x` when not marked safe (`safe = .leaf`) even on a
structurally valid `sh = 3` DAG, and isolates and rejects out-of-range
shifts (`sh = 64` at `w = 64`) on an otherwise matching `outOfRangeLhsArena`
whose mask literals equal `2 ^ 64 - 1` (`matchRoundUpLhs ... = true` holds).
Also records that `ruleId` `27` does not collide with `coreFreezeRuleSpecs`.
-/
theorem specRoundUpMaskZero_fail_closed_neg :
    let trapArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet .leaf
          0 { op := CoreOp.trapAlways 64 0, args := [] })
          1 { op := CoreOp.lit 64 1, args := [] })
          2 { op := CoreOp.lit 64 7, args := [] })
          3 { op := CoreOp.lit 64 0, args := [] })
          4 { op := CoreOp.subWrap 64, args := [0, 1] })
          5 { op := CoreOp.bitNot 64, args := [4] })
          6 { op := CoreOp.land 64, args := [5, 2] })
          7 { op := CoreOp.addWrap 64, args := [0, 6] }
    let trapLhsArena :=
      idxTrieSet trapArena 8 { op := CoreOp.land 64, args := [7, 2] }
    let outOfRangeArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet .leaf
          0 { op := CoreOp.var 64 0, args := [] })
          1 { op := CoreOp.lit 64 1, args := [] })
          2 { op := CoreOp.lit 64 (pow2W 64 - 1), args := [] })
          3 { op := CoreOp.lit 64 0, args := [] })
          4 { op := CoreOp.subWrap 64, args := [0, 1] })
          5 { op := CoreOp.bitNot 64, args := [4] })
          6 { op := CoreOp.land 64, args := [5, 2] })
          7 { op := CoreOp.addWrap 64, args := [0, 6] }
    let outOfRangeLhsArena :=
      idxTrieSet outOfRangeArena 8 { op := CoreOp.land 64, args := [7, 2] }
    coreFreezeRuleSpecs.any (fun s => Nat.beq s.ruleId 27) = false ∧
    matchRoundUpLhs trapLhsArena 64 3 8 0 1 = true ∧
    specRoundUpMaskZero.check trapLhsArena .leaf .leaf 8 3
      { w := 64, n0 := 0, n1 := 1, n2 := 3, imm0 := 3 } = false ∧
    matchRoundUpLhs outOfRangeLhsArena 64 64 8 0 1 = true ∧
    specRoundUpMaskZero.check outOfRangeLhsArena .leaf (idxTrieSet .leaf 0 0)
      8 3 { w := 64, n0 := 0, n1 := 1, n2 := 3, imm0 := 64 } = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyPadToAlign

end
