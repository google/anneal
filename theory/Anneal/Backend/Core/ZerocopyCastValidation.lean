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
# Extensible Open-Rule Proof: `validate_cast_and_convert_metadata`
# (`Anneal.Backend.Core.ZerocopyCastValidation`)

Decoupled Pass-1 (`0`-TCB) extensible `OpenRulePack` verification targeting
zerocopy's `SliceDst` cast validation and suffix alignment identities
(`zerocopy/src/layout.rs:1790-1850`, matching Kani proofs at
`layout.rs:4564-4606` and `layout.rs:4703-4722`):

1. **Selected Size Identity (`slice_dst_validator_selected_size_fits_nat`):**
   Matches `prove_slice_dst_validator_selected_size_fits`: given `0 < m`,
   `maxRounded % m = 0`, `sizePhase ≤ maxRounded`,
   `sizeBase + maxRounded ≤ bytesLen`, and
   `trailing ≤ maxRounded - sizePhase`, defines
   `maxSlice := maxRounded - sizePhase`, `unused := maxSlice - trailing`,
   and `unusedAligned := unused - unused % m`, then proves that
   `maxRounded - unusedAligned` equals
   `(sizePhase + trailing) + padUpNat (sizePhase + trailing) m` and fits
   within `bytesLen` (`sizeBase + (maxRounded - unusedAligned) ≤ bytesLen`).
2. **Suffix Alignment Conservation (`suffix_start_aligned_of_end_aligned`):**
   Matches `prove_aligned_suffix_end_and_size_imply_aligned_start`: when
   `(addr + bytesLen) % m = 0`, `objectSize % m = 0`, and
   `objectSize ≤ bytesLen`, `(addr + (bytesLen - objectSize)) % m = 0`.
3. **Aligned-Difference Closure (`specAlignedDiffMaskZero`, `ruleId := 29`):**
   Certifies aligned difference low-bit annihilation
   (`((a' -_w b') &_w (2 ^ sh - 1)) ⊑ 0`) for `sh < w` and safe `a`, `b`,
   proving soundness, oracle preservation (`castValidationRuleSpecs`), and
   `ext_mir_capture_refines_gate`.
4. **Synthetic Straight-Line MIR Model
   (`zc_mir_slice_dst_aligned_diff_8`):**
   Lowers a synthetic `sliceDstAlignedDiffBody`
   (`((cap & !7) -_w (unused & !7)) & 7`) via `lowerMirBodyToCore .isize`
   and proves `Anneal.MirWp.Returns ... 0`. Verbatim rustc MIR capture of
   `DstLayout::validate_cast_and_convert_metadata` requires slice-layout
   struct fields and `&DstLayout` ref lowering outside Pass-1 `Core`.
5. **Fail-Closed Negative Controls:**
   - Omitting `!` on `unused & 7` falsifies `Returns ... 0` on
     `(cap, unused) = (16, 11)` (`5 ≠ 0`).
   - `specAlignedDiffMaskZero.check` rejects unsafe `trapAlways` inputs and
     out-of-range shifts (`sh = 64` at `w = 64`).
-/

namespace Anneal.Backend.Core.ZerocopyCastValidation

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zcvUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. SliceDst Selected-Size & Suffix Alignment Mathematics -/

@[expose] def padUpNat (x m : Nat) : Nat :=
  if Nat.mod x m = 0 then 0 else m - Nat.mod x m

private theorem zcv_padUpNat_unique {u r m : Nat} (hm : 0 < m) (hrLt : r < m)
    (hZero : Nat.mod (u + r) m = 0) : r = padUpNat u m := by
  have hModAdd : Nat.mod (Nat.mod u m + r) m = 0 := by
    rw [nat_mod_add_mod]
    exact hZero
  have hModLt : Nat.mod u m < m := nat_mod_lt u hm
  cases hU : Nat.mod u m with
  | zero =>
    dsimp only [padUpNat]
    rw [hU]
    simp only [ite_true]
    rw [hU, Nat.zero_add, nat_mod_eq_of_lt hrLt] at hModAdd
    exact hModAdd
  | succ k =>
    dsimp only [padUpNat]
    rw [hU, ite_false_of (Nat.succ_ne_zero k)]
    rw [hU] at hModAdd hModLt
    have hBound : Nat.succ k + r < m + m := Nat.add_lt_add hModLt hrLt
    have hNotLt : ¬ Nat.succ k + r < m := by
      intro hLt
      rw [nat_mod_eq_of_lt hLt] at hModAdd
      have hSucc := Nat.succ_add k r
      rw [hSucc] at hModAdd
      nomatch hModAdd
    have hGeM : m ≤ Nat.succ k + r := Nat.le_of_not_lt hNotLt
    have hSubLt : Nat.succ k + r - m < m := by
      have hS := Nat.sub_lt_sub_right hGeM hBound
      rw [Nat.add_sub_cancel] at hS
      exact hS
    have hDecomp : Nat.succ k + r = (Nat.succ k + r - m) + m :=
      Eq.symm (Nat.sub_add_cancel hGeM)
    have hSubMod : Nat.mod (Nat.succ k + r - m) m = 0 := by
      have hM1 : Nat.mod (Nat.succ k + r - m + m) m =
          Nat.mod (Nat.succ k + r - m) m :=
        nat_add_mod_self_right _ m
      rw [← hDecomp] at hM1
      rw [← hM1]
      exact hModAdd
    rw [nat_mod_eq_of_lt hSubLt] at hSubMod
    rw [hSubMod, Nat.zero_add] at hDecomp
    exact (nat_sub_eq_of_eq_add (Eq.trans hDecomp.symm (Nat.add_comm _ _))).symm

private theorem zcv_div_mod_decomp (a m : Nat) :
    Nat.mod a m + (a - Nat.mod a m) = a := by
  have hModLe : Nat.mod a m ≤ a := nat_mod_le a m
  exact Nat.add_sub_of_le hModLe

private theorem zcv_aligned_sub_mod_eq_zero {a b m : Nat}
    (hb : b ≤ a) (haMod : Nat.mod a m = 0) (hbMod : Nat.mod b m = 0) :
    Nat.mod (a - b) m = 0 := by
  have haDecomp : a = m * Nat.div a m := by
    have h : m * Nat.div a m + Nat.mod a m = a := Nat.div_add_mod a m
    rw [haMod, Nat.add_zero] at h
    exact h.symm
  have hbDecomp : b = m * Nat.div b m := by
    have h : m * Nat.div b m + Nat.mod b m = b := Nat.div_add_mod b m
    rw [hbMod, Nat.add_zero] at h
    exact h.symm
  cases hM : m with
  | zero =>
    rw [hM, nat_mod_zero] at haMod hbMod
    rw [haMod, hbMod]
  | succ m' =>
    have hPos : 0 < m := by rw [hM]; exact Nat.zero_lt_succ m'
    have hDivLe : Nat.div b m ≤ Nat.div a m := by
      rw [haDecomp, hbDecomp] at hb
      exact Nat.le_of_mul_le_mul_left hb hPos
    have hMulSub : m * (Nat.div a m - Nat.div b m) = a - b := by
      rw [Nat.mul_sub_left_distrib, ← haDecomp, ← hbDecomp]
    rw [← hM, ← hMulSub]
    exact nat_mul_mod_right m (Nat.div a m - Nat.div b m)

private theorem zcv_sub_mod_aligned_eq_zero (a m : Nat) :
    Nat.mod (a - Nat.mod a m) m = 0 := by
  cases hM : m with
  | zero =>
    have hSub : a - Nat.mod a 0 = 0 := by
      rw [nat_mod_zero]
      exact Nat.sub_self a
    rw [hSub, nat_mod_zero]
  | succ m' =>
    have hDivMod : m * Nat.div a m + Nat.mod a m = a := Nat.div_add_mod a m
    have hSub : a - Nat.mod a m = m * Nat.div a m :=
      nat_sub_eq_of_eq_add hDivMod.symm
    rw [← hM, hSub]
    exact nat_mul_mod_right m (Nat.div a m)

/-- **Selected Size Fits (`prove_slice_dst_validator_selected_size_fits`):**
Matches `zerocopy/src/layout.rs:1807-1834` and `4564-4606`: removing
`unused_aligned = unused - unused % m` from `maxRounded` produces the exact
rounded slice size `(sizePhase + trailing) + padUpNat (sizePhase + trailing) m`
and preserves `sizeBase + objectSize ≤ bytesLen`. -/
theorem slice_dst_validator_selected_size_fits_nat
    {m sizePhase maxRounded sizeBase bytesLen trailing : Nat}
    (hm : 0 < m)
    (hMaxMod : Nat.mod maxRounded m = 0)
    (hPhaseLe : sizePhase ≤ maxRounded)
    (hBaseBound : sizeBase + maxRounded ≤ bytesLen)
    (hTrailingLe : trailing ≤ maxRounded - sizePhase) :
    let maxSlice := maxRounded - sizePhase
    let unused := maxSlice - trailing
    let unusedAligned := unused - Nat.mod unused m
    let objectSize := maxRounded - unusedAligned
    let u := sizePhase + trailing
    unusedAligned ≤ maxRounded ∧
    objectSize = u + padUpNat u m ∧
    sizeBase + objectSize ≤ bytesLen := by
  intro maxSlice unused unusedAligned objectSize u
  have hUnusedLeMaxSlice : unused ≤ maxSlice := Nat.sub_le maxSlice trailing
  have hMaxSliceLeMax : maxSlice ≤ maxRounded := Nat.sub_le maxRounded sizePhase
  have hUnusedLeMax : unused ≤ maxRounded :=
    Nat.le_trans hUnusedLeMaxSlice hMaxSliceLeMax
  have hUnusedAlignedLeUnused : unusedAligned ≤ unused :=
    Nat.sub_le unused (Nat.mod unused m)
  have hUnusedAlignedLeMax : unusedAligned ≤ maxRounded :=
    Nat.le_trans hUnusedAlignedLeUnused hUnusedLeMax
  have hSumMax : u + unused = maxRounded := by
    have h1 : trailing + unused = maxSlice :=
      Nat.add_sub_of_le hTrailingLe
    have h2 : sizePhase + maxSlice = maxRounded :=
      Nat.add_sub_of_le hPhaseLe
    rw [Nat.add_assoc, h1, h2]
  have hDecompUnused : Nat.mod unused m + unusedAligned = unused :=
    zcv_div_mod_decomp unused m
  have hURDecomp : (u + Nat.mod unused m) + unusedAligned = maxRounded := by
    rw [Nat.add_assoc, hDecompUnused]
    exact hSumMax
  have hAlignedMod : Nat.mod unusedAligned m = 0 :=
    zcv_sub_mod_aligned_eq_zero unused m
  have hSumMod : Nat.mod (u + Nat.mod unused m) m = 0 := by
    have hEqSub : u + Nat.mod unused m = maxRounded - unusedAligned :=
      (nat_sub_eq_of_eq_add hURDecomp.symm).symm
    rw [hEqSub]
    exact zcv_aligned_sub_mod_eq_zero hUnusedAlignedLeMax hMaxMod hAlignedMod
  have hPadEq : Nat.mod unused m = padUpNat u m :=
    zcv_padUpNat_unique hm (nat_mod_lt unused hm) hSumMod
  have hObjEq : objectSize = u + padUpNat u m := by
    dsimp only [objectSize]
    rw [← hPadEq]
    exact nat_sub_eq_of_eq_add hURDecomp.symm
  have hObjLeMax : objectSize ≤ maxRounded :=
    Nat.sub_le maxRounded unusedAligned
  have hBound : sizeBase + objectSize ≤ bytesLen :=
    Nat.le_trans (Nat.add_le_add_left hObjLeMax sizeBase) hBaseBound
  exact ⟨hUnusedAlignedLeMax, hObjEq, hBound⟩

/-- **Suffix Alignment Conservation
(`prove_aligned_suffix_end_and_size_imply_aligned_start`, `layout.rs:4703`):**
For any alignment `m`, if `addr + bytesLen` and `objectSize ≤ bytesLen` are
both multiples of `m`, then `addr + (bytesLen - objectSize)` is also a multiple
of `m`. -/
theorem suffix_start_aligned_of_end_aligned
    {m addr bytesLen objectSize : Nat}
    (hEndMod : Nat.mod (addr + bytesLen) m = 0)
    (hObjMod : Nat.mod objectSize m = 0)
    (hObjLe : objectSize ≤ bytesLen) :
    Nat.mod (addr + (bytesLen - objectSize)) m = 0 := by
  have hSplitLe : objectSize ≤ addr + bytesLen :=
    Nat.le_trans hObjLe (Nat.le_add_left bytesLen addr)
  have hEq : addr + (bytesLen - objectSize) = (addr + bytesLen) - objectSize :=
    Eq.symm (Nat.add_sub_assoc hObjLe addr)
  rw [hEq]
  exact zcv_aligned_sub_mod_eq_zero hSplitLe hEndMod hObjMod

/-! ## 2. Aligned-Difference `OpenRuleSpec` (`specAlignedDiffMaskZero`) -/

private theorem zcv_hiMask_land_mod_zero {w sh v : Nat} (hSh : sh < w) :
    Nat.mod
      (Nat.land (wordW w v) (wordW w (maskW w - wordW w (pow2W sh - 1))))
      (pow2W sh) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hMaskLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  rw [wordW_of_lt hMaskLt]
  have hHiMaskLt : maskW w - (pow2W sh - 1) < pow2W w := by
    have hMaskW : maskW w < pow2W w := Nat.sub_lt (pow2W_pos w) (by decide)
    exact Nat.lt_of_le_of_lt (Nat.sub_le (maskW w) (pow2W sh - 1)) hMaskW
  rw [wordW_of_lt hHiMaskLt]
  have hSplit : pow2W w = pow2W sh * pow2W (w - sh) := by
    have hSum : sh + (w - sh) = w := Nat.add_sub_of_le hShLe
    have hPow := nat_pow_add 2 sh (w - sh)
    rw [hSum] at hPow
    exact hPow
  have hPosWSub : 0 < pow2W (w - sh) := pow2W_pos (w - sh)
  have hHiMul : maskW w - (pow2W sh - 1) = (pow2W (w - sh) - 1) * pow2W sh := by
    have hDecomp : pow2W (w - sh) = (pow2W (w - sh) - 1) + 1 :=
      Eq.symm (Nat.sub_add_cancel hPosWSub)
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
      Nat.add_sub_assoc (pow2W_pos sh) ((pow2W (w - sh) - 1) * pow2W sh)
    rw [hAssoc, Nat.add_sub_cancel]
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  have hDisj :
      Nat.land (Nat.land (wordW w v) (maskW w - (pow2W sh - 1)))
        (pow2W sh - 1) = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [zero_testBit]
    cases Nat.lt_or_ge i sh with
    | inl hiSh =>
      rw [testBit_land, testBit_land, hHiMul]
      have hLowHi :
          Nat.testBit ((pow2W (w - sh) - 1) * pow2W sh) i = false := by
        change Nat.testBit ((pow2W (w - sh) - 1) * HPow.hPow (2 : Nat) sh) i =
          false
        rw [← Nat.shiftLeft_eq]
        change Nat.testBit (Nat.shiftLeft (pow2W (w - sh) - 1) sh) i = false
        rw [testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hiSh),
            Bool.false_and]
      rw [hLowHi, Bool.and_false, Bool.false_and]
    | inr hiGeSh =>
      rw [testBit_land]
      have hLowM : Nat.testBit (pow2W sh - 1) i = false :=
        testBit_eq_false_of_lt (Nat.lt_of_lt_of_le
          (Nat.sub_lt (pow2W_pos sh) (by decide))
          (nat_two_pow_le_of_le hiGeSh))
      rw [hLowM, Bool.and_false]
  rw [hPowEq, ← Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh]
  exact hDisj

private theorem zcv_aligned_diff_mask_zero {w sh a b : Nat} (hSh : sh < w) :
    Nat.land
      (wordW w
        (pow2W w +
          Nat.land (wordW w a) (wordW w (maskW w - wordW w (pow2W sh - 1))) -
          Nat.land (wordW w b) (wordW w (maskW w - wordW w (pow2W sh - 1)))))
      (wordW w (pow2W sh - 1)) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hMaskLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  rw [wordW_of_lt hMaskLt]
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
  rw [hPowEq, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh, ← hPowEq]
  have hSplit : pow2W w = pow2W sh * pow2W (w - sh) := by
    have hSum : sh + (w - sh) = w := Nat.add_sub_of_le hShLe
    have hPow := nat_pow_add 2 sh (w - sh)
    rw [hSum] at hPow
    exact hPow
  have hWordMod (z : Nat) :
      Nat.mod (wordW w z) (pow2W sh) = Nat.mod z (pow2W sh) := by
    dsimp only [wordW]
    rw [hSplit]
    exact nat_mod_mod_mul_left z (pow2W sh) (pow2W (w - sh))
  rw [hWordMod]
  let ha := Nat.land (wordW w a) (wordW w (maskW w - (pow2W sh - 1)))
  let hb := Nat.land (wordW w b) (wordW w (maskW w - (pow2W sh - 1)))
  have haMod : Nat.mod ha (pow2W sh) = 0 := by
    have h := zcv_hiMask_land_mod_zero (v := a) hSh
    rw [wordW_of_lt hMaskLt] at h
    exact h
  have hbMod : Nat.mod hb (pow2W sh) = 0 := by
    have h := zcv_hiMask_land_mod_zero (v := b) hSh
    rw [wordW_of_lt hMaskLt] at h
    exact h
  have hbLt : hb < pow2W w :=
    Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left _ _) (wordW_lt w b)
  have hbLe : hb ≤ pow2W w + ha :=
    Nat.le_trans (Nat.le_of_lt hbLt) (Nat.le_add_right (pow2W w) ha)
  have hAddMod : Nat.mod (pow2W w + ha) (pow2W sh) = 0 := by
    rw [Nat.add_comm (pow2W w) ha, hSplit, nat_add_mul_mod_self_left]
    exact haMod
  change Nat.mod (pow2W w + ha - hb) (pow2W sh) = 0
  exact zcv_aligned_sub_mod_eq_zero hbLe hAddMod hbMod

private theorem zcv_bool_and_intro {a b : Bool}
    (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

private theorem zcv_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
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

private theorem zcv_checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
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

private theorem zcv_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid =
      isKnownSafe arena safe nid := by
  dsimp only [isKnownSafe]
  cases idxTrieGet safe nid with
  | none => exact zcv_checkNodeSafeOneStep_resolve envFrz arena safe nid
  | some st =>
    dsimp only
    cases Nat.beq st nid with
    | true => rfl
    | false => exact zcv_checkNodeSafeOneStep_resolve envFrz arena safe nid

private theorem zcv_checkCoreLit_resolve (envFrz : Nat → Nat)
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
        rw [zcv_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zcv_getCoreUnOp_resolve (envFrz : Nat → Nat)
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
    | cons a0 r =>
      cases r with
      | nil =>
        dsimp only [getCoreUnOp]
        cases Nat.blt a0 nid <;> rfl
      | cons _ _ => rfl

private theorem zcv_getCoreBinOp_resolve (envFrz : Nat → Nat)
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
    | cons a0 r1 =>
      cases r1 with
      | nil => rfl
      | cons a1 r2 =>
        cases r2 with
        | nil =>
          dsimp only [getCoreBinOp]
          cases Nat.blt a0 nid && Nat.blt a1 nid <;> rfl
        | cons _ _ => rfl

@[expose] def checkNotPow2Sub1 (arena : IdxTrie CoreNode)
    (w sh nid : Nat) : Bool :=
  match getCoreUnOp arena nid with
  | none => false
  | some (op, argId) =>
    CoreOp.beq op (CoreOp.bitNot w) &&
    checkCoreLit arena argId w (pow2W sh - 1)

private theorem zcv_checkNotPow2Sub1_eval (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {w sh nid : Nat}
    (h : checkNotPow2Sub1 arena w sh nid = true) :
    evalCoreNode env arena nid =
      evalCoreOp env (CoreOp.bitNot w)
        [.ok (wordW w (pow2W sh - 1))] := by
  dsimp only [checkNotPow2Sub1] at h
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

private theorem zcv_checkNotPow2Sub1_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w sh nid : Nat)
    (h : checkNotPow2Sub1 arena w sh nid = true) :
    checkNotPow2Sub1 (resolveFreezeArena envFrz arena) w sh nid = true := by
  dsimp only [checkNotPow2Sub1] at h
  dsimp only [checkNotPow2Sub1]
  rw [zcv_getCoreUnOp_resolve]
  cases hU : getCoreUnOp arena nid with
  | none => rw [hU] at h; nomatch h
  | some p =>
    cases p with
    | mk op argId =>
      rw [hU] at h
      dsimp only at h
      have hOp := coreOp_eq_of_beq (bool_and_left h)
      have hLit := zcv_checkCoreLit_resolve envFrz arena argId w (pow2W sh - 1)
        (bool_and_right h)
      have hRes : resolveFreezeOp envFrz op = CoreOp.bitNot w := by
        rw [hOp]
        exact zcv_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.bitNot w) rfl
      dsimp only
      rw [hRes, coreOp_beq_refl, hLit]
      rfl

@[expose] def checkMaskedOperand (arena : IdxTrie CoreNode)
    (w sh opId targetId : Nat) : Bool :=
  match getCoreBinOp arena opId with
  | none => false
  | some (op, xId, maskNotId) =>
    CoreOp.beq op (CoreOp.land w) &&
    Nat.beq xId targetId &&
    checkNotPow2Sub1 arena w sh maskNotId

private theorem zcv_checkMaskedOperand_eval (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {w sh opId targetId : Nat}
    (h : checkMaskedOperand arena w sh opId targetId = true) :
    evalCoreNode env arena opId =
      evalCoreOp env (CoreOp.land w)
        [evalCoreNode env arena targetId,
         evalCoreOp env (CoreOp.bitNot w)
           [.ok (wordW w (pow2W sh - 1))]] := by
  dsimp only [checkMaskedOperand] at h
  cases hB : getCoreBinOp arena opId with
  | none => rw [hB] at h; nomatch h
  | some p =>
    cases p with
    | mk op aa =>
      cases aa with
      | mk xId maskNotId =>
        rw [hB] at h
        dsimp only at h
        have hOp := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hX := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have hNot := zcv_checkNotPow2Sub1_eval env arena (bool_and_right h)
        rw [getCoreBinOp_eval env arena hB, hOp, hX, hNot]

private theorem zcv_checkMaskedOperand_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w sh opId targetId : Nat)
    (h : checkMaskedOperand arena w sh opId targetId = true) :
    checkMaskedOperand (resolveFreezeArena envFrz arena) w sh opId targetId =
      true := by
  dsimp only [checkMaskedOperand] at h
  dsimp only [checkMaskedOperand]
  rw [zcv_getCoreBinOp_resolve]
  cases hB : getCoreBinOp arena opId with
  | none => rw [hB] at h; nomatch h
  | some p =>
    cases p with
    | mk op aa =>
      cases aa with
      | mk xId maskNotId =>
        rw [hB] at h
        dsimp only at h
        have hOp := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hX := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have hNot := zcv_checkNotPow2Sub1_resolve envFrz arena w sh maskNotId
          (bool_and_right h)
        have hRes : resolveFreezeOp envFrz op = CoreOp.land w := by
          rw [hOp]
          exact zcv_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl
        dsimp only
        rw [hRes, hX, coreOp_beq_refl, nat_beq_refl, hNot]
        rfl

/-- Userland rule (`ruleId := 29`):
`(((a &_w !(2^sh - 1)) -_w (b &_w !(2^sh - 1))) &_w (2^sh - 1)) ⊑ 0`
for `sh < w` and safe `a`, `b`. Models `max_rounded_bytes - unused_aligned`
and aligned suffix object-size subtraction in `zerocopy/src/layout.rs`. -/
@[expose] def specAlignedDiffMaskZero : OpenRuleSpec CoreRuleWitness :=
  { ruleId := 29
  , polarity := .refines
  , check := fun arena _ safe lhs rhs cw =>
      Nat.blt cw.imm0 cw.w &&
      isKnownSafe arena safe cw.n0 &&
      isKnownSafe arena safe cw.n1 &&
      checkCoreLit arena cw.n2 cw.w (pow2W cw.imm0 - 1) &&
      (match getCoreBinOp arena lhs with
       | none => false
       | some (opOut, subId, lowId) =>
         CoreOp.beq opOut (CoreOp.land cw.w) &&
         Nat.beq lowId cw.n2 &&
         (match getCoreBinOp arena subId with
          | none => false
          | some (opSub, lhsAndId, rhsAndId) =>
            CoreOp.beq opSub (CoreOp.subWrap cw.w) &&
            checkMaskedOperand arena cw.w cw.imm0 lhsAndId cw.n0 &&
            checkMaskedOperand arena cw.w cw.imm0 rhsAndId cw.n1)) &&
      Nat.beq rhs cw.n3 &&
      checkCoreLit arena cw.n3 cw.w 0 }

private theorem zcv_lhs_eval (env : Nat → Nat) (arena : IdxTrie CoreNode)
    {w sh aId bId lowId lhs : Nat}
    (h :
      (match getCoreBinOp arena lhs with
       | none => false
       | some (opOut, subId, lId) =>
         CoreOp.beq opOut (CoreOp.land w) &&
         Nat.beq lId lowId &&
         (match getCoreBinOp arena subId with
          | none => false
          | some (opSub, lhsAndId, rhsAndId) =>
            CoreOp.beq opSub (CoreOp.subWrap w) &&
            checkMaskedOperand arena w sh lhsAndId aId &&
            checkMaskedOperand arena w sh rhsAndId bId)) = true) :
    evalCoreNode env arena lhs =
      evalCoreOp env (CoreOp.land w)
        [evalCoreOp env (CoreOp.subWrap w)
           [evalCoreOp env (CoreOp.land w)
              [evalCoreNode env arena aId,
               evalCoreOp env (CoreOp.bitNot w)
                 [.ok (wordW w (pow2W sh - 1))]],
            evalCoreOp env (CoreOp.land w)
              [evalCoreNode env arena bId,
               evalCoreOp env (CoreOp.bitNot w)
                 [.ok (wordW w (pow2W sh - 1))]]],
         evalCoreNode env arena lowId] := by
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOut aaOut =>
      cases aaOut with
      | mk subId lId =>
        rw [hOut] at h
        dsimp only at h
        have hOpOut := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hLId := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have hSubMatch := bool_and_right h
        cases hSub : getCoreBinOp arena subId with
        | none => rw [hSub] at hSubMatch; nomatch hSubMatch
        | some pSub =>
          cases pSub with
          | mk opSub aaSub =>
            cases aaSub with
            | mk lhsAndId rhsAndId =>
              rw [hSub] at hSubMatch
              dsimp only at hSubMatch
              have hOpSub := coreOp_eq_of_beq
                (bool_and_left (bool_and_left hSubMatch))
              have hMaskA := zcv_checkMaskedOperand_eval env arena
                (bool_and_right (bool_and_left hSubMatch))
              have hMaskB := zcv_checkMaskedOperand_eval env arena
                (bool_and_right hSubMatch)
              rw [getCoreBinOp_eval env arena hOut, hOpOut, hLId,
                  getCoreBinOp_eval env arena hSub, hOpSub, hMaskA, hMaskB]

private theorem zcv_lhs_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) {w sh aId bId lowId lhs : Nat}
    (h :
      (match getCoreBinOp arena lhs with
       | none => false
       | some (opOut, subId, lId) =>
         CoreOp.beq opOut (CoreOp.land w) &&
         Nat.beq lId lowId &&
         (match getCoreBinOp arena subId with
          | none => false
          | some (opSub, lhsAndId, rhsAndId) =>
            CoreOp.beq opSub (CoreOp.subWrap w) &&
            checkMaskedOperand arena w sh lhsAndId aId &&
            checkMaskedOperand arena w sh rhsAndId bId)) = true) :
    (match getCoreBinOp (resolveFreezeArena envFrz arena) lhs with
     | none => false
     | some (opOut, subId, lId) =>
       CoreOp.beq opOut (CoreOp.land w) &&
       Nat.beq lId lowId &&
       (match getCoreBinOp (resolveFreezeArena envFrz arena) subId with
        | none => false
        | some (opSub, lhsAndId, rhsAndId) =>
          CoreOp.beq opSub (CoreOp.subWrap w) &&
          checkMaskedOperand (resolveFreezeArena envFrz arena)
            w sh lhsAndId aId &&
          checkMaskedOperand (resolveFreezeArena envFrz arena)
            w sh rhsAndId bId)) = true := by
  rw [zcv_getCoreBinOp_resolve]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOut aaOut =>
      cases aaOut with
      | mk subId lId =>
        rw [hOut] at h
        dsimp only at h
        have hOpOut := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hLId := nat_eq_of_beq (bool_and_right (bool_and_left h))
        have hSubMatch := bool_and_right h
        have hResOut : resolveFreezeOp envFrz opOut = CoreOp.land w := by
          rw [hOpOut]
          exact zcv_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl
        dsimp only
        rw [hResOut, hLId, coreOp_beq_refl, nat_beq_refl,
            zcv_getCoreBinOp_resolve]
        cases hSub : getCoreBinOp arena subId with
        | none => rw [hSub] at hSubMatch; nomatch hSubMatch
        | some pSub =>
          cases pSub with
          | mk opSub aaSub =>
            cases aaSub with
            | mk lhsAndId rhsAndId =>
              rw [hSub] at hSubMatch
              dsimp only at hSubMatch
              have hOpSub := coreOp_eq_of_beq
                (bool_and_left (bool_and_left hSubMatch))
              have hMaskA := zcv_checkMaskedOperand_resolve envFrz arena w sh
                lhsAndId aId (bool_and_right (bool_and_left hSubMatch))
              have hMaskB := zcv_checkMaskedOperand_resolve envFrz arena w sh
                rhsAndId bId (bool_and_right hSubMatch)
              have hResSub :
                  resolveFreezeOp envFrz opSub = CoreOp.subWrap w := by
                rw [hOpSub]
                exact zcv_resolveFreezeOp_eq_of_nonFreeze envFrz
                  (CoreOp.subWrap w) rfl
              dsimp only
              rw [hResSub, coreOp_beq_refl, hMaskA, hMaskB]
              rfl

theorem specAlignedDiffMaskZero_sound :
    OpenRuleSound CoreRuleWitness specAlignedDiffMaskZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hLit0 := checkCoreLit_eval env arena (bool_and_right hChk)
  have c6 := bool_and_left hChk
  have hRhs := nat_eq_of_beq (bool_and_right c6)
  have c5 := bool_and_left c6
  have hLhs := zcv_lhs_eval env arena (bool_and_right c5)
  have c4 := bool_and_left c5
  have hLow := checkCoreLit_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hSb := isKnownSafe_sound env arena hSafe (bool_and_right c3)
  have c2 := bool_and_left c3
  have hSa := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have hShLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c2)
  dsimp only [specAlignedDiffMaskZero, ValOutcome.evalRel]
  rw [hRhs, hLit0, hLhs, hLow]
  cases hA : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hA] at hSa; exact False.elim hSa
  | immediateUB => rw [hA] at hSa; exact False.elim hSa
  | poison =>
    cases hB : evalCoreNode env arena cw.n1 with
    | trap _ => rw [hB] at hSb; exact False.elim hSb
    | immediateUB => rw [hB] at hSb; exact False.elim hSb
    | poison => exact True.intro
    | ok _ => exact True.intro
  | ok va =>
    cases hB : evalCoreNode env arena cw.n1 with
    | trap _ => rw [hB] at hSb; exact False.elim hSb
    | immediateUB => rw [hB] at hSb; exact False.elim hSb
    | poison => exact True.intro
    | ok vb =>
      dsimp only [evalCoreOp, CoreOp.land, CoreOp.bitNot, CoreOp.subWrap,
        evalBitOpW, evalArithAtomW, withArg1, withArg2,
        evalUnaryW, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
        ValOutcome.Refines]
      have hALt :
          Nat.land (wordW cw.w va)
            (wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.imm0 - 1))) <
            pow2W cw.w :=
        Nat.lt_of_le_of_lt
          (Anneal.NatBitwise.land_le_left _ _) (wordW_lt cw.w va)
      have hBLt :
          Nat.land (wordW cw.w vb)
            (wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.imm0 - 1))) <
            pow2W cw.w :=
        Nat.lt_of_le_of_lt
          (Anneal.NatBitwise.land_le_left _ _) (wordW_lt cw.w vb)
      have hDiffLt :
          Nat.land
            (wordW cw.w
              (pow2W cw.w +
                Nat.land (wordW cw.w va)
                  (wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.imm0 - 1))) -
                Nat.land (wordW cw.w vb)
                  (wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.imm0 - 1)))))
            (wordW cw.w (pow2W cw.imm0 - 1)) < pow2W cw.w :=
        Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left _ _)
          (wordW_lt cw.w _)
      repeat rw [wordW_idem]
      rw [wordW_of_lt hALt, wordW_of_lt hBLt, wordW_of_lt (pow2W_pos cw.w)]
      exact zcv_aligned_diff_mask_zero hShLt

theorem specAlignedDiffMaskZero_oraclePreserving :
    OraclePreservingSpec specAlignedDiffMaskZero := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specAlignedDiffMaskZero] at h
  dsimp only [specAlignedDiffMaskZero]
  have c6 := bool_and_left h
  have c5 := bool_and_left c6
  have c4 := bool_and_left c5
  have c3 := bool_and_left c4
  have c2 := bool_and_left c3
  refine zcv_bool_and_intro
    (zcv_bool_and_intro
      (zcv_bool_and_intro
        (zcv_bool_and_intro
          (zcv_bool_and_intro
            (zcv_bool_and_intro (bool_and_left c2)
              (by rw [zcv_isKnownSafe_resolve]; exact bool_and_right c2))
            (by rw [zcv_isKnownSafe_resolve]; exact bool_and_right c3))
          (zcv_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c4)))
        (zcv_lhs_resolve envFrz arena (bool_and_right c5)))
      (bool_and_right c6))
    (zcv_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right h))

@[expose] def castValidationRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specAlignedDiffMaskZero :: coreFreezeRuleSpecs

theorem castValidationRuleSpecs_sound :
    OpenSpecsSound castValidationRuleSpecs :=
  ⟨specAlignedDiffMaskZero_sound, coreFreezeRulePack.sound⟩

theorem castValidationRuleSpecs_oraclePreserving :
    AllOraclePreserving castValidationRuleSpecs :=
  ⟨specAlignedDiffMaskZero_oraclePreserving,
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

/-! ## 3. Synthetic MIR Model of Aligned-Difference Step -/

/-- Synthetic straight-line `Trusted.MirAst.Body` modeling the aligned
difference property `((cap & !7) -_w (unused & !7)) & 7 == 0` corresponding to
`zerocopy/src/layout.rs:1822-1834` and `4599`. Fixed at alignment `8`; not a
captured `rustc` MIR body for `validate_cast_and_convert_metadata`. -/
@[expose] def sliceDstAlignedDiffBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u, u, u]
  , identity := "anneal::synthetic::slice_dst_aligned_diff_8"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩ (.unaryOp .not (zcvUsizeConst 7))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.copy ⟨3, []⟩))
            , .assign ⟨5, []⟩
                (.binaryOp .bitAnd (.copy ⟨2, []⟩) (.move ⟨3, []⟩))
            , .assign ⟨6, []⟩
                (.binaryOp .sub (.move ⟨4, []⟩) (.move ⟨5, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨6, []⟩) (zcvUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def sliceDstAlignedDiffLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize sliceDstAlignedDiffBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem sliceDstAlignedDiffLowered_eq :
    lowerMirBodyToCore .isize sliceDstAlignedDiffBody =
      some sliceDstAlignedDiffLowered :=
  rfl

@[expose] def sliceDstAlignedDiffOptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 0, args := [] } ]

@[expose] def sliceDstAlignedDiffArena : IdxTrie CoreNode :=
  extendArenaWithOpt sliceDstAlignedDiffLowered sliceDstAlignedDiffOptNodes

@[expose] def sliceDstAlignedDiffSteps :
    BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.single (0, .markSafe 0))
    (.branch
      (.single (1, .markSafe 1))
      (.single (2, .applyRule 29 8 9
        { w := 64, n0 := 0, n1 := 1, n2 := 7, n3 := 9, n4 := 0
        , imm0 := 3 })))

theorem sliceDstAlignedDiff_refines_check :
    verifyOpenDagGoal castValidationRuleSpecs sliceDstAlignedDiffArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact sliceDstAlignedDiffArena
          (fun _ _ => True)))))
      sliceDstAlignedDiffSteps sliceDstAlignedDiffLowered.retNode 9
      .refines = true :=
  rfl

private theorem zcv_lt_cases_10 {n : Nat} (h : n < 10) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨
    n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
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
                    (Or.inr (Or.inl rfl)))))))
                | succ n8 =>
                  cases n8 with
                  | zero =>
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inr (Or.inl rfl))))))))
                  | succ n9 =>
                    cases n9 with
                    | zero =>
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inr rfl))))))))
                    | succ k =>
                      have hGe : 10 ≤ k + 10 :=
                        Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
                          (Nat.succ_le_succ (Nat.succ_le_succ
                            (Nat.succ_le_succ (Nat.succ_le_succ
                              (Nat.succ_le_succ (Nat.succ_le_succ
                                (Nat.succ_le_succ (Nat.zero_le k))))))))))
                      exact False.elim (Nat.not_lt_of_ge hGe h)

private theorem sliceDstAlignedDiff_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz sliceDstAlignedDiffArena
      sliceDstAlignedDiffLowered.nextId := by
  intro nid hLt
  have h3Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz sliceDstAlignedDiffArena 3 =
        .ok v :=
    ⟨_, rfl⟩
  have h4Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz sliceDstAlignedDiffArena 4 =
        .ok v :=
    let ⟨v3, hv3⟩ := h3Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz
            sliceDstAlignedDiffArena 4 0 3 (CoreOp.land 64) rfl (by decide)
            (by decide), hv3]
      exact ⟨_, rfl⟩
  have h5Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz sliceDstAlignedDiffArena 5 =
        .ok v :=
    let ⟨v3, hv3⟩ := h3Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz
            sliceDstAlignedDiffArena 5 1 3 (CoreOp.land 64) rfl (by decide)
            (by decide), hv3]
      exact ⟨_, rfl⟩
  have h6Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz sliceDstAlignedDiffArena 6 =
        .ok v :=
    let ⟨v4, hv4⟩ := h4Ok
    let ⟨v5, hv5⟩ := h5Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz
            sliceDstAlignedDiffArena 6 4 5 (CoreOp.subWrap 64) rfl (by decide)
            (by decide), hv4, hv5]
      exact ⟨_, rfl⟩
  have h8Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz sliceDstAlignedDiffArena 8 =
        .ok v :=
    let ⟨v6, hv6⟩ := h6Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz
            sliceDstAlignedDiffArena 8 6 7 (CoreOp.land 64) rfl (by decide)
            (by decide), hv6]
      exact ⟨_, rfl⟩
  cases zcv_lt_cases_10 (Nat.lt_trans hLt (by decide)) with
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
              cases r6 with
              | inl h => rw [h]; exact h6Ok
              | inr r7 =>
                cases r7 with
                | inl h => rw [h]; exact ⟨_, rfl⟩
                | inr r8 =>
                  cases r8 with
                  | inl h => rw [h]; exact h8Ok
                  | inr h =>
                    have hGe9 : 9 ≤ nid := by rw [h]; decide
                    exact False.elim (Nat.not_lt_of_ge hGe9 hLt)

/-- **Synthetic MIR Aligned-Difference Theorem:**
For all 64-bit `cap` (`env 0`) and `unused` (`env 1`), `sliceDstAlignedDiffBody`
returns exact scalar `0` (`((cap & !7) -_w (unused & !7)) & 7 == 0`) under
`Anneal.MirWp.Returns`. -/
theorem zc_mir_slice_dst_aligned_diff_8 (env : Nat → Nat) :
    Anneal.MirWp.Returns sliceDstAlignedDiffBody (mirScalarArgs .isize 2 env)
      (mirScalarOfNat .isize 0) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_refines_gate castValidationRuleSpecs
    castValidationRuleSpecs_sound castValidationRuleSpecs_oraclePreserving
    .isize sliceDstAlignedDiffBody sliceDstAlignedDiffLowered
    sliceDstAlignedDiffOptNodes (fun _ _ => True) [] sliceDstAlignedDiffSteps
    9 sliceDstAlignedDiffLowered_eq (by decide)
    sliceDstAlignedDiff_refines_check env env True.intro
    (sliceDstAlignedDiff_allNodesOk env env)
  have hOpt' :
      evalCoreNodeWithOracle env env sliceDstAlignedDiffArena 9 = .ok v :=
    hOpt
  have hTgt :
      evalCoreNodeWithOracle env env sliceDstAlignedDiffArena 9 = .ok 0 :=
    rfl
  rw [hTgt] at hOpt'
  injection hOpt' with hV
  rw [← hV] at hRet
  exact hRet

/-! ## 4. Fail-Closed Negative Controls -/

/-- Counterexample MIR body omitting `!` on `unused & 7`
(`(cap & !7) -_w (unused & 7)`), returning `5` (mod 8 = 5) on `(16, 11)`. -/
@[expose] def sliceDstMissingNotBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u, u, u]
  , identity := "anneal::canary::slice_dst_missing_not_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩ (.unaryOp .not (zcvUsizeConst 7))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.copy ⟨3, []⟩))
            , .assign ⟨5, []⟩
                (.binaryOp .bitAnd (.copy ⟨2, []⟩) (zcvUsizeConst 7))
            , .assign ⟨6, []⟩
                (.binaryOp .sub (.move ⟨4, []⟩) (.move ⟨5, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨6, []⟩) (zcvUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

theorem zc_mir_slice_dst_missing_not_counterexample :
    ¬ Anneal.MirWp.Returns sliceDstMissingNotBody
        (mirScalarArgs .isize 2 (fun i => if i = 0 then 16 else 11))
        (mirScalarOfNat .isize 0) := by
  intro h0
  have hRun :
      Anneal.MirWp.Runs sliceDstMissingNotBody 8
        [mirScalarOfNat .isize 16, mirScalarOfNat .isize 11]
        (mirScalarOfNat .isize 5) :=
    rfl
  have hArgs :
      mirScalarArgs .isize 2 (fun i => if i = 0 then 16 else 11) =
        [mirScalarOfNat .isize 16, mirScalarOfNat .isize 11] :=
    rfl
  rw [hArgs] at h0
  have h50 := Anneal.MirWp.run_result_unique hRun h0
  nomatch h50

/-- `specAlignedDiffMaskZero` isolates and rejects potentially trapping
(`trapAlways`) operands when not marked safe, and isolates and rejects
out-of-range shifts (`sh = 64`) on an otherwise matching `2 ^ 64 - 1` DAG. -/
theorem specAlignedDiffMaskZero_fail_closed_neg :
    let trapArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet .leaf
          0 { op := CoreOp.trapAlways 64 0, args := [] })
          1 { op := CoreOp.var 64 1, args := [] })
          2 { op := CoreOp.lit 64 7, args := [] })
          3 { op := CoreOp.bitNot 64, args := [2] })
          4 { op := CoreOp.land 64, args := [0, 3] })
          5 { op := CoreOp.land 64, args := [1, 3] })
          6 { op := CoreOp.subWrap 64, args := [4, 5] })
          7 { op := CoreOp.lit 64 7, args := [] })
          8 { op := CoreOp.land 64, args := [6, 7] })
          9 { op := CoreOp.lit 64 0, args := [] }
    let outOfRangeArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet .leaf
          0 { op := CoreOp.var 64 0, args := [] })
          1 { op := CoreOp.var 64 1, args := [] })
          2 { op := CoreOp.lit 64 (pow2W 64 - 1), args := [] })
          3 { op := CoreOp.bitNot 64, args := [2] })
          4 { op := CoreOp.land 64, args := [0, 3] })
          5 { op := CoreOp.land 64, args := [1, 3] })
          6 { op := CoreOp.subWrap 64, args := [4, 5] })
          7 { op := CoreOp.lit 64 (pow2W 64 - 1), args := [] })
          8 { op := CoreOp.land 64, args := [6, 7] })
          9 { op := CoreOp.lit 64 0, args := [] }
    let safeBoth := idxTrieSet (idxTrieSet .leaf 0 0) 1 1
    checkMaskedOperand trapArena 64 3 4 0 = true ∧
    checkMaskedOperand trapArena 64 3 5 1 = true ∧
    checkCoreLit trapArena 7 64 7 = true ∧
    specAlignedDiffMaskZero.check trapArena .leaf (idxTrieSet .leaf 1 1) 8 9
      { w := 64, n0 := 0, n1 := 1, n2 := 7, n3 := 9, n4 := 0, imm0 := 3 } =
      false ∧
    specAlignedDiffMaskZero.check trapArena .leaf safeBoth 8 9
      { w := 64, n0 := 0, n1 := 1, n2 := 7, n3 := 9, n4 := 0, imm0 := 3 } =
      true ∧
    checkMaskedOperand outOfRangeArena 64 64 4 0 = true ∧
    checkMaskedOperand outOfRangeArena 64 64 5 1 = true ∧
    checkCoreLit outOfRangeArena 7 64 (pow2W 64 - 1) = true ∧
    specAlignedDiffMaskZero.check outOfRangeArena .leaf safeBoth 8 9
      { w := 64, n0 := 0, n1 := 1, n2 := 7, n3 := 9, n4 := 0, imm0 := 64 } =
      false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyCastValidation

end
