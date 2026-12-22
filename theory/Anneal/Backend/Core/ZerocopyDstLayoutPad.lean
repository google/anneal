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
# Extensible Open-Rule Proof: `DstLayout::pad_to_align` Formulae
# (`Anneal.Backend.Core.ZerocopyDstLayoutPad`)

Decoupled Pass-1 (`0`-TCB) verification targeting zerocopy's
`DstLayout::pad_to_align` size-formula transitions for dynamically sized types
(`zerocopy/src/layout.rs:1445-1495`, matching Kani proofs at
`layout.rs:5115-5274`):

1. **Inner-Rounding Commutation (`pad_to_align_inner_rounding_formula`):**
   Matches `prove_dst_layout_pad_to_align_dst_inner_rounding_formula`
   (`layout.rs:5115-5161`): whenever `mOut | mSize`,
   `roundUpNat (sizeBase + roundUpNat u mSize) mOut = roundUpNat sizeBase mOut
   + roundUpNat u mSize`.
2. **Outer-Alignment Absorption (`pad_to_align_outer_alignment_formula`):**
   Matches `prove_dst_layout_pad_to_align_dst_outer_alignment_formula`
   (`layout.rs:5211-5274`): whenever `mSize | mOut`, splitting
   `t = roundUpNat sizeBase mSize + sizePhase` into `newPhase = t % mOut` and
   `newBase = t - newPhase` satisfies
   `roundUpNat (sizeBase + roundUpNat (sizePhase + trailing) mSize) mOut =
   newBase + roundUpNat (newPhase + trailing) mOut`.
3. **Aligned-Inner Outer Padding Annihilation (`specOuterPadAlignedZero`,
   `ruleId := 30`):**
   Extends `coreFreezeRuleSpecs` with `!(y -_w 1) &_w (2 ^ shOut - 1) ⊑ 0`
   whenever `y = x +_w ((!(x -_w 1)) &_w (2 ^ shSize - 1))` and
   `shOut ≤ shSize < w` for safe `x`, proving soundness, oracle preservation
   (`dstLayoutPadRuleSpecs`), and `ext_mir_capture_refines_gate`.
4. **Synthetic Straight-Line MIR Model
   (`zc_mir_pad_to_align_outer_zero_4_8`):**
   Lowers a synthetic `padOuterAligned4Of8Body` (`!(round_up_8(x) - 1) & 3`)
   via `lowerMirBodyToCore .isize` and certifies `Anneal.MirWp.Returns ... 0`.
   Capturing verbatim `DstLayout::pad_to_align` MIR remains out of scope here.
5. **Fail-Closed Negative Controls:**
   - Inverted alignment order (`padding_needed_for(round_up_4(x), 8)`) returns
     `4 ≠ 0` on `x = 1`.
   - `specOuterPadAlignedZero.check` rejects unsafe `trapAlways` inputs and
     inverted shifts (`shOut = 3 > shSize = 2`).
-/

namespace Anneal.Backend.Core.ZerocopyDstLayoutPad

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zdpUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. `DstLayout::pad_to_align` Inner & Outer Formula Proofs -/

@[expose] def padUpNat (x m : Nat) : Nat :=
  if Nat.mod x m = 0 then 0 else m - Nat.mod x m

@[expose] def roundUpNat (x m : Nat) : Nat :=
  x + padUpNat x m

private theorem zdp_padUpNat_lt {x m : Nat} (hm : 0 < m) :
    padUpNat x m < m := by
  dsimp only [padUpNat]
  cases h : Nat.mod x m with
  | zero => simp only [ite_true]; exact hm
  | succ k =>
    rw [ite_false_of (Nat.succ_ne_zero k)]
    exact Nat.sub_lt hm (Nat.zero_lt_succ k)

theorem roundUpNat_ge (x m : Nat) : x ≤ roundUpNat x m :=
  Nat.le_add_right x (padUpNat x m)

theorem roundUpNat_lt {x m : Nat} (hm : 0 < m) : roundUpNat x m < x + m :=
  Nat.add_lt_add_left (zdp_padUpNat_lt hm) x

private theorem zdp_aligned_sub_mod_eq_zero {a b m : Nat}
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

theorem roundUpNat_mod_zero {x m : Nat} (hm : 0 < m) :
    Nat.mod (roundUpNat x m) m = 0 := by
  dsimp only [roundUpNat, padUpNat]
  cases h : Nat.mod x m with
  | zero => simp only [ite_true, Nat.add_zero]; exact h
  | succ k =>
    have hNe0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [ite_false_of hNe0, ← h]
    have hModLt : Nat.mod x m < m := nat_mod_lt x hm
    have hSub : (x - Nat.mod x m) + Nat.mod x m = x :=
      Nat.sub_add_cancel (nat_mod_le x m)
    have hAligned : Nat.mod (x - Nat.mod x m) m = 0 := by
      have hDivMod : m * Nat.div x m + Nat.mod x m = x := Nat.div_add_mod x m
      have hSubEq : x - Nat.mod x m = m * Nat.div x m :=
        nat_sub_eq_of_eq_add hDivMod.symm
      rw [hSubEq]
      exact nat_mul_mod_right m (Nat.div x m)
    have hEqAdd : x + (m - Nat.mod x m) = (x - Nat.mod x m) + m := by
      have h2 : Nat.mod x m + (m - Nat.mod x m) = m :=
        Nat.add_sub_of_le (Nat.le_of_lt hModLt)
      have hL : x + (m - Nat.mod x m) =
          ((x - Nat.mod x m) + Nat.mod x m) + (m - Nat.mod x m) :=
        congr (congrArg Nat.add hSub.symm) rfl
      rw [hL, Nat.add_assoc, h2]
    rw [hEqAdd, Nat.add_comm (x - Nat.mod x m) m, nat_add_mod_self_left]
    exact hAligned

theorem roundUpNat_minimal {x M m : Nat} (hm : 0 < m) (hGe : x ≤ M)
    (hMod : Nat.mod M m = 0) : roundUpNat x m ≤ M := by
  dsimp only [roundUpNat, padUpNat]
  cases h : Nat.mod x m with
  | zero => simp only [ite_true, Nat.add_zero]; exact hGe
  | succ k =>
    have hNe0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [ite_false_of hNe0, ← h]
    cases Nat.lt_or_ge M (x + (m - Nat.mod x m)) with
    | inr hLe => exact hLe
    | inl hGt =>
      have hModLt : Nat.mod x m < m := nat_mod_lt x hm
      have hSubLe : x - Nat.mod x m ≤ x := Nat.sub_le x (Nat.mod x m)
      have hBaseLeM : x - Nat.mod x m ≤ M := Nat.le_trans hSubLe hGe
      have hBaseMod : Nat.mod (x - Nat.mod x m) m = 0 := by
        have hDivMod : m * Nat.div x m + Nat.mod x m = x := Nat.div_add_mod x m
        have hSubEq : x - Nat.mod x m = m * Nat.div x m :=
          nat_sub_eq_of_eq_add hDivMod.symm
        rw [hSubEq]
        exact nat_mul_mod_right m (Nat.div x m)
      have hDiffMod : Nat.mod (M - (x - Nat.mod x m)) m = 0 :=
        zdp_aligned_sub_mod_eq_zero hBaseLeM hMod hBaseMod
      have hSubSum : x - Nat.mod x m + m = x + (m - Nat.mod x m) := by
        have hSub : (x - Nat.mod x m) + Nat.mod x m = x :=
          Nat.sub_add_cancel (nat_mod_le x m)
        have h2 : Nat.mod x m + (m - Nat.mod x m) = m :=
          Nat.add_sub_of_le (Nat.le_of_lt hModLt)
        have h1 :
            (x - Nat.mod x m) + m =
              (x - Nat.mod x m) + (Nat.mod x m + (m - Nat.mod x m)) :=
          congr (congrArg Nat.add rfl) h2.symm
        rw [h1, ← Nat.add_assoc, hSub]
      have hDiffLtM : M - (x - Nat.mod x m) < m := by
        rw [← hSubSum] at hGt
        have hAddSub := Nat.add_sub_of_le hBaseLeM
        have hGt2 : (x - Nat.mod x m) + (M - (x - Nat.mod x m)) <
            (x - Nat.mod x m) + m := by
          rw [hAddSub]; exact hGt
        exact nat_lt_of_add_lt_add_left hGt2
      have hDiffPos : 0 < M - (x - Nat.mod x m) := by
        have hSubEq : x = (x - Nat.mod x m) + Nat.mod x m :=
          Eq.symm (Nat.sub_add_cancel (nat_mod_le x m))
        have hPosR : 0 < Nat.mod x m := by
          rw [h]; exact Nat.zero_lt_succ k
        have hLtX : x - Nat.mod x m < x := by
          have hL := Nat.lt_add_of_pos_right (n := x - Nat.mod x m) hPosR
          rw [← hSubEq] at hL
          exact hL
        exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hLtX hGe)
      rw [nat_mod_eq_of_lt hDiffLtM] at hDiffMod
      rw [hDiffMod] at hDiffPos
      nomatch hDiffPos

theorem roundUpNat_idem {M m : Nat} (hm : 0 < m) (hMod : Nat.mod M m = 0) :
    roundUpNat M m = M :=
  Nat.le_antisymm (roundUpNat_minimal hm (Nat.le_refl M) hMod)
    (roundUpNat_ge M m)

theorem roundUpNat_add_aligned_left {a b m : Nat} (hm : 0 < m)
    (ha : Nat.mod a m = 0) :
    roundUpNat (a + b) m = a + roundUpNat b m := by
  refine Nat.le_antisymm ?_ ?_
  · apply roundUpNat_minimal hm
    · exact Nat.add_le_add_left (roundUpNat_ge b m) a
    · rw [← nat_mod_add_mod a (roundUpNat b m) m, ha, Nat.zero_add]
      exact roundUpNat_mod_zero hm
  · have hGe : a ≤ roundUpNat (a + b) m :=
      Nat.le_trans (Nat.le_add_right a b) (roundUpNat_ge (a + b) m)
    have hBGe : b ≤ roundUpNat (a + b) m - a := by
      have h1 : a + b ≤ a + (roundUpNat (a + b) m - a) := by
        rw [Nat.add_sub_of_le hGe]; exact roundUpNat_ge (a + b) m
      exact Nat.le_of_add_le_add_left h1
    have hDiffMod : Nat.mod (roundUpNat (a + b) m - a) m = 0 :=
      zdp_aligned_sub_mod_eq_zero hGe (roundUpNat_mod_zero hm) ha
    have hMin := roundUpNat_minimal hm hBGe hDiffMod
    have hSum : a + roundUpNat b m ≤ a + (roundUpNat (a + b) m - a) :=
      Nat.add_le_add_left hMin a
    rw [Nat.add_sub_of_le hGe] at hSum
    exact hSum

/-- **Inner-Rounding Formula
(`prove_dst_layout_pad_to_align_dst_inner_rounding_formula`,
`layout.rs:5115`):**
When `mOut` divides `mSize`, rounding `sizeBase + roundUpNat u mSize` up to
`mOut` equals `roundUpNat sizeBase mOut + roundUpNat u mSize`. -/
theorem pad_to_align_inner_rounding_formula
    {mSize mOut sizeBase u : Nat}
    (hmSize : 0 < mSize) (hmOut : 0 < mOut)
    (hDvd : Nat.mod mSize mOut = 0) :
    let roundedInner := roundUpNat u mSize
    roundUpNat (sizeBase + roundedInner) mOut =
      roundUpNat sizeBase mOut + roundedInner := by
  intro roundedInner
  have hInnerMod : Nat.mod roundedInner mOut = 0 := by
    rw [← nat_mod_mod_of_dvd hDvd, roundUpNat_mod_zero hmSize, nat_zero_mod]
  rw [Nat.add_comm sizeBase roundedInner,
      roundUpNat_add_aligned_left hmOut hInnerMod,
      Nat.add_comm roundedInner (roundUpNat sizeBase mOut)]

private theorem zdp_roundUp_add_inner_eq_of_aligned_left
    {a b mSize mOut : Nat} (hmSize : 0 < mSize) (hmOut : 0 < mOut)
    (hDvd : Nat.mod mOut mSize = 0) (ha : Nat.mod a mSize = 0) :
    roundUpNat (a + roundUpNat b mSize) mOut = roundUpNat (a + b) mOut := by
  refine Nat.le_antisymm ?_ ?_
  · have hM := roundUpNat_mod_zero (x := a + b) hmOut
    have hMSize : Nat.mod (roundUpNat (a + b) mOut) mSize = 0 := by
      rw [← nat_mod_mod_of_dvd hDvd, hM, nat_zero_mod]
    have hAGe : a ≤ roundUpNat (a + b) mOut :=
      Nat.le_trans (Nat.le_add_right a b) (roundUpNat_ge (a + b) mOut)
    have hDiffMod : Nat.mod (roundUpNat (a + b) mOut - a) mSize = 0 :=
      zdp_aligned_sub_mod_eq_zero hAGe hMSize ha
    have hBLe : b ≤ roundUpNat (a + b) mOut - a := by
      have h1 := roundUpNat_ge (a + b) mOut
      rw [← Nat.add_sub_of_le hAGe] at h1
      exact Nat.le_of_add_le_add_left h1
    have hBMin := roundUpNat_minimal hmSize hBLe hDiffMod
    have hSum : a + roundUpNat b mSize ≤ roundUpNat (a + b) mOut := by
      have h1 := Nat.add_le_add_left hBMin a
      rw [Nat.add_sub_of_le hAGe] at h1
      exact h1
    exact roundUpNat_minimal hmOut hSum hM
  · exact roundUpNat_minimal hmOut
      (Nat.le_trans (Nat.add_le_add_left (roundUpNat_ge b mSize) a)
        (roundUpNat_ge _ mOut))
      (roundUpNat_mod_zero hmOut)

private theorem zdp_mod_gt_base_ge_add_m {B M m : Nat}
    (hB : Nat.mod B m = 0) (hM : Nat.mod M m = 0) (hLt : B < M) :
    B + m ≤ M := by
  have hDiffMod : Nat.mod (M - B) m = 0 :=
    zdp_aligned_sub_mod_eq_zero (Nat.le_of_lt hLt) hM hB
  have hDiffPos : 0 < M - B := Nat.sub_pos_of_lt hLt
  have hNotLt : ¬ M - B < m := by
    intro hC
    rw [nat_mod_eq_of_lt hC] at hDiffMod
    rw [hDiffMod] at hDiffPos
    nomatch hDiffPos
  have hGe : m ≤ M - B := Nat.le_of_not_lt hNotLt
  have hSum := Nat.add_le_add_left hGe B
  rw [Nat.add_sub_of_le (Nat.le_of_lt hLt)] at hSum
  exact hSum

private theorem zdp_roundUp_pos_rem_decomp {a m k : Nat} (hm : 0 < m)
    (ha : Nat.mod a m = Nat.succ k) :
    Nat.mod (a - Nat.mod a m) m = 0 ∧
    Nat.mod a m < m ∧
    a = (a - Nat.mod a m) + Nat.mod a m ∧
    roundUpNat a m = (a - Nat.mod a m) + m := by
  have hBaseMod : Nat.mod (a - Nat.mod a m) m = 0 := by
    have hDivMod : m * Nat.div a m + Nat.mod a m = a := Nat.div_add_mod a m
    have hSubEq : a - Nat.mod a m = m * Nat.div a m :=
      nat_sub_eq_of_eq_add hDivMod.symm
    rw [hSubEq]
    exact nat_mul_mod_right m (Nat.div a m)
  have hModLt : Nat.mod a m < m := nat_mod_lt a hm
  have hSubAdd : (a - Nat.mod a m) + Nat.mod a m = a :=
    Nat.sub_add_cancel (nat_mod_le a m)
  have hRu : roundUpNat a m = (a - Nat.mod a m) + m := by
    have hNe : ¬ (Nat.mod a m = 0) := by
      intro hc
      rw [hc] at ha
      nomatch ha
    dsimp only [roundUpNat, padUpNat]
    rw [ite_false_of hNe]
    have h1 :
        a + (m - Nat.mod a m) =
          (a - Nat.mod a m) + Nat.mod a m + (m - Nat.mod a m) := by
      rw [hSubAdd]
    rw [h1, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hModLt)]
  exact ⟨hBaseMod, hModLt, hSubAdd.symm, hRu⟩

private theorem zdp_roundUp_swap_inner {a b mSize mOut : Nat}
    (hmSize : 0 < mSize) (hmOut : 0 < mOut)
    (hDvd : Nat.mod mOut mSize = 0) :
    roundUpNat (a + roundUpNat b mSize) mOut =
      roundUpNat (roundUpNat a mSize + b) mOut := by
  cases haMod : Nat.mod a mSize with
  | zero =>
    rw [roundUpNat_idem hmSize haMod]
    exact zdp_roundUp_add_inner_eq_of_aligned_left hmSize hmOut hDvd haMod
  | succ ka =>
    cases hbMod : Nat.mod b mSize with
    | zero =>
      rw [roundUpNat_idem hmSize hbMod, Nat.add_comm (roundUpNat a mSize) b,
          Nat.add_comm a b]
      exact Eq.symm (zdp_roundUp_add_inner_eq_of_aligned_left hmSize hmOut hDvd
        hbMod)
    | succ kb =>
      let ⟨haBaseMod, haLt, haEq, haRu⟩ :=
        zdp_roundUp_pos_rem_decomp hmSize haMod
      let ⟨hbBaseMod, hbLt, hbEq, hbRu⟩ :=
        zdp_roundUp_pos_rem_decomp hmSize hbMod
      let B := (a - Nat.mod a mSize) + (b - Nat.mod b mSize) + mSize
      have hBMod : Nat.mod B mSize = 0 := by
        dsimp only [B]
        rw [← nat_mod_add_mod ((a - Nat.mod a mSize) + (b - Nat.mod b mSize))
              mSize mSize,
            ← nat_mod_add_mod (a - Nat.mod a mSize) (b - Nat.mod b mSize) mSize,
            haBaseMod, Nat.zero_add, hbBaseMod, Nat.zero_add, nat_mod_self]
      have hLhsVal : a + roundUpNat b mSize = B + Nat.mod a mSize := by
        have haS : a = (a - Nat.mod a mSize) + Nat.mod a mSize := haEq
        have hbS : roundUpNat b mSize = (b - Nat.mod b mSize) + mSize := hbRu
        have h1 :
            ((a - Nat.mod a mSize) + Nat.mod a mSize) +
              ((b - Nat.mod b mSize) + mSize) =
              ((a - Nat.mod a mSize) + (b - Nat.mod b mSize) + mSize) +
                Nat.mod a mSize := by
          rw [Nat.add_assoc (a - Nat.mod a mSize) (Nat.mod a mSize) _,
              Nat.add_comm (Nat.mod a mSize) ((b - Nat.mod b mSize) + mSize),
              ← Nat.add_assoc (a - Nat.mod a mSize)
                ((b - Nat.mod b mSize) + mSize) (Nat.mod a mSize),
              ← Nat.add_assoc (a - Nat.mod a mSize) (b - Nat.mod b mSize) mSize]
        exact Eq.trans (congr (congrArg Nat.add haS) hbS) h1
      have hRhsVal : roundUpNat a mSize + b = B + Nat.mod b mSize := by
        have haS : roundUpNat a mSize = (a - Nat.mod a mSize) + mSize := haRu
        have hbS : b = (b - Nat.mod b mSize) + Nat.mod b mSize := hbEq
        have h1 :
            ((a - Nat.mod a mSize) + mSize) +
              ((b - Nat.mod b mSize) + Nat.mod b mSize) =
              ((a - Nat.mod a mSize) + (b - Nat.mod b mSize) + mSize) +
                Nat.mod b mSize := by
          have hs1 :
              ((a - Nat.mod a mSize) + mSize) +
                ((b - Nat.mod b mSize) + Nat.mod b mSize) =
                (a - Nat.mod a mSize) +
                  (mSize + ((b - Nat.mod b mSize) + Nat.mod b mSize)) :=
            Nat.add_assoc _ _ _
          have hs2 :
              mSize + ((b - Nat.mod b mSize) + Nat.mod b mSize) =
                ((b - Nat.mod b mSize) + Nat.mod b mSize) + mSize :=
            Nat.add_comm _ _
          have hs3 :
              ((b - Nat.mod b mSize) + Nat.mod b mSize) + mSize =
                (b - Nat.mod b mSize) + (mSize + Nat.mod b mSize) := by
            rw [Nat.add_assoc, Nat.add_comm (Nat.mod b mSize) mSize]
          have hs4 :
              (a - Nat.mod a mSize) +
                ((b - Nat.mod b mSize) + (mSize + Nat.mod b mSize)) =
                ((a - Nat.mod a mSize) + (b - Nat.mod b mSize) + mSize) +
                  Nat.mod b mSize := by
            rw [← Nat.add_assoc, ← Nat.add_assoc]
          rw [hs1, hs2, hs3, hs4]
        exact Eq.trans (congr (congrArg Nat.add haS) hbS) h1
      refine Nat.le_antisymm ?_ ?_
      · have hMSize : Nat.mod (roundUpNat (roundUpNat a mSize + b) mOut)
            mSize = 0 := by
          rw [← nat_mod_mod_of_dvd hDvd, roundUpNat_mod_zero hmOut,
              nat_zero_mod]
        have hGeRhs := roundUpNat_ge (roundUpNat a mSize + b) mOut
        rw [hRhsVal] at hGeRhs
        have hBLtM : B < roundUpNat (roundUpNat a mSize + b) mOut := by
          rw [hRhsVal]
          exact Nat.lt_of_lt_of_le
            (by
              have hPosB : 0 < Nat.mod b mSize := by
                rw [hbMod]; exact Nat.zero_lt_succ kb
              exact Nat.lt_add_of_pos_right hPosB)
            hGeRhs
        have hBAddLeM := zdp_mod_gt_base_ge_add_m hBMod hMSize hBLtM
        have hLhsLe : a + roundUpNat b mSize ≤
            roundUpNat (roundUpNat a mSize + b) mOut := by
          rw [hLhsVal]
          exact Nat.le_trans (Nat.le_of_lt (Nat.add_lt_add_left haLt B))
            hBAddLeM
        exact roundUpNat_minimal hmOut hLhsLe (roundUpNat_mod_zero hmOut)
      · have hMSize : Nat.mod (roundUpNat (a + roundUpNat b mSize) mOut)
            mSize = 0 := by
          rw [← nat_mod_mod_of_dvd hDvd, roundUpNat_mod_zero hmOut,
              nat_zero_mod]
        have hGeLhs := roundUpNat_ge (a + roundUpNat b mSize) mOut
        rw [hLhsVal] at hGeLhs
        have hBLtM : B < roundUpNat (a + roundUpNat b mSize) mOut := by
          rw [hLhsVal]
          exact Nat.lt_of_lt_of_le
            (by
              have hPosA : 0 < Nat.mod a mSize := by
                rw [haMod]; exact Nat.zero_lt_succ ka
              exact Nat.lt_add_of_pos_right hPosA)
            hGeLhs
        have hBAddLeM := zdp_mod_gt_base_ge_add_m hBMod hMSize hBLtM
        have hRhsLe : roundUpNat a mSize + b ≤
            roundUpNat (a + roundUpNat b mSize) mOut := by
          rw [hRhsVal]
          exact Nat.le_trans (Nat.le_of_lt (Nat.add_lt_add_left hbLt B))
            hBAddLeM
        exact roundUpNat_minimal hmOut hRhsLe (roundUpNat_mod_zero hmOut)

/-- **Outer-Alignment Formula
(`prove_dst_layout_pad_to_align_dst_outer_alignment_formula`,
`layout.rs:5211`):**
When `mSize | mOut`, absorbing `roundedInner` into outer rounding produces
identical object sizes:
`roundUpNat (sizeBase + roundUpNat (sizePhase + trailing) mSize) mOut =
 newBase + roundUpNat (newPhase + trailing) mOut`. -/
theorem pad_to_align_outer_alignment_formula
    {mSize mOut sizeBase sizePhase trailing : Nat}
    (hmSize : 0 < mSize) (hmOut : 0 < mOut)
    (hDvd : Nat.mod mOut mSize = 0) :
    let roundedInner := roundUpNat (sizePhase + trailing) mSize
    let expectedSize := roundUpNat (sizeBase + roundedInner) mOut
    let roundedBase := roundUpNat sizeBase mSize
    let t := roundedBase + sizePhase
    let newPhase := Nat.mod t mOut
    let newBase := t - newPhase
    let actualSize := newBase + roundUpNat (newPhase + trailing) mOut
    actualSize = expectedSize := by
  intro roundedInner expectedSize roundedBase t newPhase newBase actualSize
  have hNewBaseMod : Nat.mod newBase mOut = 0 := by
    have hDivMod : mOut * Nat.div t mOut + Nat.mod t mOut = t :=
      Nat.div_add_mod t mOut
    have hSub : t - Nat.mod t mOut = mOut * Nat.div t mOut :=
      nat_sub_eq_of_eq_add hDivMod.symm
    dsimp only [newBase, newPhase]
    rw [hSub]
    exact nat_mul_mod_right mOut (Nat.div t mOut)
  have hActual :
      actualSize = roundUpNat (t + trailing) mOut := by
    dsimp only [actualSize]
    rw [← roundUpNat_add_aligned_left hmOut hNewBaseMod]
    have hDecomp : newBase + (newPhase + trailing) = t + trailing := by
      dsimp only [newBase, newPhase]
      rw [← Nat.add_assoc, Nat.sub_add_cancel (nat_mod_le t mOut)]
    rw [hDecomp]
  have hSwap := zdp_roundUp_swap_inner (a := sizeBase)
    (b := sizePhase + trailing) hmSize hmOut hDvd
  dsimp only [t] at hActual
  rw [Nat.add_assoc roundedBase sizePhase trailing] at hActual
  rw [hActual, ← hSwap]

/-! ## 2. Aligned-Inner Outer Padding Annihilation
(`specOuterPadAlignedZero`) -/

private theorem zdp_sub1_not_land_zero {w sh y : Nat}
    (hSh : sh < w) (hYLt : y < pow2W w) (hMod : Nat.mod y (pow2W sh) = 0) :
    Nat.land (wordW w (maskW w - wordW w (pow2W w + y - wordW w 1)))
      (wordW w (pow2W sh - 1)) = 0 := by
  have hShLe : sh ≤ w := Nat.le_of_lt hSh
  have hWPos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le sh) hSh
  have hOneLt : 1 < pow2W w := by
    dsimp only [pow2W]
    exact Nat.lt_of_lt_of_le (by decide) (nat_two_pow_le_of_le hWPos)
  have hWord1 : wordW w 1 = 1 := wordW_of_lt hOneLt
  have hMaskLt : pow2W sh - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos sh) (by decide))
      (nat_two_pow_le_of_le hShLe)
  rw [hWord1, wordW_of_lt hMaskLt]
  have hPowEq : pow2W sh = Nat.pow 2 sh := rfl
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
  rw [hPowEq, Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ sh,
      ← hPowEq, hWordMod]
  cases hY : y with
  | zero =>
    have hSub0 : wordW w (pow2W w + 0 - 1) = maskW w := by
      rw [Nat.add_zero]
      exact wordW_of_lt (Nat.sub_lt (pow2W_pos w) (by decide))
    rw [hSub0, Nat.sub_self, nat_zero_mod]
  | succ y' =>
    have hY'Lt : y' + 1 < pow2W w := by rw [← hY]; exact hYLt
    have hSubSucc : wordW w (pow2W w + (y' + 1) - 1) = y' := by
      have hAssoc : pow2W w + (y' + 1) - 1 = pow2W w + ((y' + 1) - 1) :=
        Nat.add_sub_assoc (Nat.zero_lt_succ y') (pow2W w)
      rw [hAssoc, Nat.add_sub_cancel, Nat.add_comm (pow2W w) y']
      dsimp only [wordW]
      rw [nat_add_mod_self_right]
      exact nat_mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self y') hY'Lt)
    have hComp : maskW w - y' = pow2W w - (y' + 1) := by
      dsimp only [maskW]
      have hSub : pow2W w - 1 - y' = pow2W w - (1 + y') :=
        Nat.sub_sub (pow2W w) 1 y'
      rw [hSub, Nat.add_comm 1 y']
    rw [hSubSucc, hComp]
    have hPowWMod : Nat.mod (pow2W w) (pow2W sh) = 0 := by
      rw [hSplit, Nat.mul_comm (pow2W sh) (pow2W (w - sh))]
      exact nat_mul_mod_left (pow2W (w - sh)) (pow2W sh)
    have hYMod : Nat.mod (y' + 1) (pow2W sh) = 0 := by
      rw [← hY]; exact hMod
    exact zdp_aligned_sub_mod_eq_zero (Nat.le_of_lt hY'Lt) hPowWMod hYMod

private theorem zdp_round_up_dvd_zero {w shSize shOut v : Nat}
    (hSize : shSize < w) (hOutLe : shOut ≤ shSize) :
    let sub1 := wordW w (pow2W w + wordW w v - wordW w 1)
    let pad := Nat.land (wordW w (maskW w - sub1)) (wordW w (pow2W shSize - 1))
    let y := wordW w (wordW w v + pad)
    Nat.land
      (wordW w (maskW w - wordW w (pow2W w + y - wordW w 1)))
      (wordW w (pow2W shOut - 1)) = 0 := by
  intro sub1 pad y
  have hOutLt : shOut < w := Nat.lt_of_le_of_lt hOutLe hSize
  have hSizeLe : shSize ≤ w := Nat.le_of_lt hSize
  have hWPos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le shSize) hSize
  have hOneLt : 1 < pow2W w := by
    dsimp only [pow2W]
    exact Nat.lt_of_lt_of_le (by decide) (nat_two_pow_le_of_le hWPos)
  have hWord1 : wordW w 1 = 1 := wordW_of_lt hOneLt
  have hMaskSizeLt : pow2W shSize - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos shSize) (by decide))
      (nat_two_pow_le_of_le hSizeLe)
  have hPowSizeEq : pow2W shSize = Nat.pow 2 shSize := rfl
  have hPowSplit : pow2W w = pow2W shSize * pow2W (w - shSize) := by
    have hSum : shSize + (w - shSize) = w := Nat.add_sub_of_le hSizeLe
    have hPow := nat_pow_add 2 shSize (w - shSize)
    rw [hSum] at hPow
    exact hPow
  have hWordModSize (z : Nat) :
      Nat.mod (wordW w z) (pow2W shSize) = Nat.mod z (pow2W shSize) := by
    dsimp only [wordW]
    rw [hPowSplit]
    exact nat_mod_mod_mul_left z (pow2W shSize) (pow2W (w - shSize))
  have hYModSize : Nat.mod y (pow2W shSize) = 0 := by
    dsimp only [y]
    rw [hWordModSize]
    have hPadMod : Nat.mod pad (pow2W shSize) =
        Nat.mod (maskW w - sub1) (pow2W shSize) := by
      dsimp only [pad]
      rw [wordW_of_lt hMaskSizeLt, hPowSizeEq,
          Anneal.NatBitwise.land_two_pow_sub_one_eq_mod _ shSize,
          ← hPowSizeEq, hWordModSize, nat_mod_mod]
    have hSub1Eq : sub1 = wordW w (pow2W w + wordW w v - 1) := by
      dsimp only [sub1]; rw [hWord1]
    rw [← nat_add_mod_mod (wordW w v) pad (pow2W shSize), hPadMod,
        nat_add_mod_mod, hSub1Eq]
    cases hV : wordW w v with
    | zero =>
      have hSub0 : wordW w (pow2W w + 0 - 1) = maskW w := by
        rw [Nat.add_zero]
        exact wordW_of_lt (Nat.sub_lt (pow2W_pos w) (by decide))
      rw [hSub0, Nat.sub_self, nat_zero_mod]
    | succ u' =>
      have hU'Lt : u' + 1 < pow2W w := by rw [← hV]; exact wordW_lt w v
      have hSubSucc : wordW w (pow2W w + (u' + 1) - 1) = u' := by
        have hAssoc : pow2W w + (u' + 1) - 1 = pow2W w + ((u' + 1) - 1) :=
          Nat.add_sub_assoc (Nat.zero_lt_succ u') (pow2W w)
        rw [hAssoc, Nat.add_sub_cancel, Nat.add_comm (pow2W w) u']
        dsimp only [wordW]
        rw [nat_add_mod_self_right]
        exact nat_mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self u') hU'Lt)
      have hComp : maskW w - u' = pow2W w - (u' + 1) := by
        dsimp only [maskW]
        rw [Nat.sub_sub (pow2W w) 1 u', Nat.add_comm 1 u']
      rw [hSubSucc, hComp, Nat.add_sub_of_le (Nat.le_of_lt hU'Lt),
          hPowSplit, Nat.mul_comm (pow2W shSize) (pow2W (w - shSize))]
      exact nat_mul_mod_left (pow2W (w - shSize)) (pow2W shSize)
  have hPowDvd : pow2W shSize = pow2W shOut * pow2W (shSize - shOut) := by
    have hSum : shOut + (shSize - shOut) = shSize := Nat.add_sub_of_le hOutLe
    have hPow := nat_pow_add 2 shOut (shSize - shOut)
    rw [hSum] at hPow
    exact hPow
  have hYModOut : Nat.mod y (pow2W shOut) = 0 := by
    have h1 := nat_mod_mod_mul_left y (pow2W shOut) (pow2W (shSize - shOut))
    rw [← hPowDvd, hYModSize, nat_zero_mod] at h1
    exact h1.symm
  exact zdp_sub1_not_land_zero hOutLt (wordW_lt w _) hYModOut

private theorem zdp_bool_and_intro {a b : Bool}
    (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]
  rfl

/-- Structural matcher for `(!(y -_w 1)) &_w (2^shOut - 1)` where
`y = x +_w ((!(x -_w 1)) &_w (2^shSize - 1))`. -/
@[expose] def matchOuterPadLhs (arena : IdxTrie CoreNode)
    (w shSize shOut lhs xId oneId : Nat) : Bool :=
  match getCoreBinOp arena lhs with
  | none => false
  | some (opOutL, outNotId, maskOutId) =>
    CoreOp.beq opOutL (CoreOp.land w) &&
    checkCoreLit arena maskOutId w (pow2W shOut - 1) &&
    (match getCoreUnOp arena outNotId with
     | none => false
     | some (opOutN, outSubId) =>
       CoreOp.beq opOutN (CoreOp.bitNot w) &&
       (match getCoreBinOp arena outSubId with
        | none => false
        | some (opOutS, yId, oneOutId) =>
          CoreOp.beq opOutS (CoreOp.subWrap w) &&
          checkCoreLit arena oneOutId w 1 &&
          (match getCoreBinOp arena yId with
           | none => false
           | some (opAdd, xA, inPadId) =>
             CoreOp.beq opAdd (CoreOp.addWrap w) &&
             Nat.beq xA xId &&
             (match getCoreBinOp arena inPadId with
              | none => false
              | some (opInL, inNotId, maskSizeId) =>
                CoreOp.beq opInL (CoreOp.land w) &&
                checkCoreLit arena maskSizeId w (pow2W shSize - 1) &&
                (match getCoreUnOp arena inNotId with
                 | none => false
                 | some (opInN, inSubId) =>
                   CoreOp.beq opInN (CoreOp.bitNot w) &&
                   checkCoreBin1 arena inSubId (CoreOp.subWrap w) xId oneId &&
                   checkCoreLit arena oneId w 1)))))

private theorem matchOuterPadLhs_eval (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {w shSize shOut lhs xId oneId : Nat}
    (h : matchOuterPadLhs arena w shSize shOut lhs xId oneId = true) :
    evalCoreNode env arena lhs =
      evalCoreOp env (CoreOp.land w)
        [evalCoreOp env (CoreOp.bitNot w)
           [evalCoreOp env (CoreOp.subWrap w)
              [evalCoreOp env (CoreOp.addWrap w)
                 [evalCoreNode env arena xId,
                  evalCoreOp env (CoreOp.land w)
                    [evalCoreOp env (CoreOp.bitNot w)
                       [evalCoreOp env (CoreOp.subWrap w)
                          [evalCoreNode env arena xId, .ok (wordW w 1)]],
                     .ok (wordW w (pow2W shSize - 1))]],
               .ok (wordW w 1)]],
         .ok (wordW w (pow2W shOut - 1))] := by
  dsimp only [matchOuterPadLhs] at h
  cases hOL : getCoreBinOp arena lhs with
  | none => rw [hOL] at h; nomatch h
  | some pOL =>
    cases pOL with
    | mk opOutL aaOL =>
      cases aaOL with
      | mk outNotId maskOutId =>
        rw [hOL] at h
        dsimp only at h
        have hOpOL := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hMaskOut := checkCoreLit_eval env arena
          (bool_and_right (bool_and_left h))
        have r1 := bool_and_right h
        cases hON : getCoreUnOp arena outNotId with
        | none => rw [hON] at r1; nomatch r1
        | some pON =>
          cases pON with
          | mk opOutN outSubId =>
            rw [hON] at r1
            dsimp only at r1
            have hOpON := coreOp_eq_of_beq (bool_and_left r1)
            have r2 := bool_and_right r1
            cases hOS : getCoreBinOp arena outSubId with
            | none => rw [hOS] at r2; nomatch r2
            | some pOS =>
              cases pOS with
              | mk opOutS aaOS =>
                cases aaOS with
                | mk yId oneOutId =>
                  rw [hOS] at r2
                  dsimp only at r2
                  have hOpOS := coreOp_eq_of_beq
                    (bool_and_left (bool_and_left r2))
                  have hOneOut := checkCoreLit_eval env arena
                    (bool_and_right (bool_and_left r2))
                  have r3 := bool_and_right r2
                  cases hAdd : getCoreBinOp arena yId with
                  | none => rw [hAdd] at r3; nomatch r3
                  | some pAdd =>
                    cases pAdd with
                    | mk opAdd aaAdd =>
                      cases aaAdd with
                      | mk xA inPadId =>
                        rw [hAdd] at r3
                        dsimp only at r3
                        have hOpAdd := coreOp_eq_of_beq
                          (bool_and_left (bool_and_left r3))
                        have hXA := nat_eq_of_beq
                          (bool_and_right (bool_and_left r3))
                        have r4 := bool_and_right r3
                        cases hIL : getCoreBinOp arena inPadId with
                        | none => rw [hIL] at r4; nomatch r4
                        | some pIL =>
                          cases pIL with
                          | mk opInL aaIL =>
                            cases aaIL with
                            | mk inNotId maskSizeId =>
                              rw [hIL] at r4
                              dsimp only at r4
                              have hOpIL := coreOp_eq_of_beq
                                (bool_and_left (bool_and_left r4))
                              have hMaskSize := checkCoreLit_eval env arena
                                (bool_and_right (bool_and_left r4))
                              have r5 := bool_and_right r4
                              cases hIN : getCoreUnOp arena inNotId with
                              | none => rw [hIN] at r5; nomatch r5
                              | some pIN =>
                                cases pIN with
                                | mk opInN inSubId =>
                                  rw [hIN] at r5
                                  dsimp only at r5
                                  have hOpIN := coreOp_eq_of_beq
                                    (bool_and_left (bool_and_left r5))
                                  have hSub := checkCoreBin1_eval env arena
                                    (bool_and_right (bool_and_left r5))
                                  have hOne := checkCoreLit_eval env arena
                                    (bool_and_right r5)
                                  rw [getCoreBinOp_eval env arena hOL, hOpOL,
                                      hMaskOut,
                                      getCoreUnOp_eval env arena hON, hOpON,
                                      getCoreBinOp_eval env arena hOS, hOpOS,
                                      hOneOut,
                                      getCoreBinOp_eval env arena hAdd, hOpAdd,
                                      hXA,
                                      getCoreBinOp_eval env arena hIL, hOpIL,
                                      hMaskSize,
                                      getCoreUnOp_eval env arena hIN, hOpIN,
                                      hSub, hOne]

/-- Userland rule (`ruleId := 30`):
when `y = x +_w ((!(x -_w 1)) &_w (2^shSize - 1))` and `shOut ≤ shSize < w`
for safe `x` (`cw.n4 = shOut`, `cw.imm0 = shSize`), the outer padding
`!(y -_w 1) &_w (2^shOut - 1)` refines `0`. -/
@[expose] def specOuterPadAlignedZero : OpenRuleSpec CoreRuleWitness :=
  { ruleId := 30
  , polarity := .refines
  , check := fun arena _ safe lhs rhs cw =>
      Nat.blt cw.imm0 cw.w &&
      Nat.ble cw.n4 cw.imm0 &&
      isKnownSafe arena safe cw.n0 &&
      matchOuterPadLhs arena cw.w cw.imm0 cw.n4 lhs cw.n0 cw.n1 &&
      Nat.beq rhs cw.n2 &&
      checkCoreLit arena cw.n2 cw.w 0 }

private theorem matchOuterPadLhs_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w shSize shOut lhs xId oneId : Nat)
    (h : matchOuterPadLhs arena w shSize shOut lhs xId oneId = true) :
    matchOuterPadLhs (resolveFreezeArena envFrz arena)
      w shSize shOut lhs xId oneId = true := by
  have hLit (nid v : Nat) (hL : checkCoreLit arena nid w v = true) :
      checkCoreLit (resolveFreezeArena envFrz arena) nid w v = true := by
    dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena] at hL
    dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena]
    rw [idxTrieGet_map17]
    cases hG : idxTrieGet arena nid with
    | none => rw [hG] at hL; nomatch hL
    | some d =>
      rw [hG] at hL
      dsimp only [resolveFreezeNode] at hL
      dsimp only [resolveFreezeNode]
      cases hA : d.args with
      | cons _ _ => rw [hA] at hL; nomatch hL
      | nil =>
        rw [hA] at hL
        dsimp only at hL
        dsimp only
        cases hTw :
            (OpTag.beq d.op.tag (.ctrl .lit) && Nat.beq d.op.width w) with
        | false => rw [hTw] at hL; nomatch hL
        | true =>
          rw [hTw] at hL
          have hResOp : resolveFreezeOp envFrz d.op = d.op := by
            cases hOp : d.op with
            | mk tag width srcW imm0 imm1 =>
              rw [hOp] at hTw
              have hT := opTag_eq_of_beq (bool_and_left hTw)
              cases tag with
              | ctrl c =>
                cases c with
                | lit => rfl
                | _ => cases hT
              | _ => cases hT
          rw [hResOp, hTw]
          exact hL
  have hBin (nid : Nat) :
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
  have hUn (nid : Nat) :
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
      | cons a0 r1 =>
        cases r1 with
        | nil =>
          dsimp only [getCoreUnOp]
          cases Nat.blt a0 nid <;> rfl
        | cons _ _ => rfl
  dsimp only [matchOuterPadLhs] at h
  dsimp only [matchOuterPadLhs]
  rw [hBin]
  cases hOL : getCoreBinOp arena lhs with
  | none => rw [hOL] at h; nomatch h
  | some pOL =>
    cases pOL with
    | mk opOutL aaOL =>
      cases aaOL with
      | mk outNotId maskOutId =>
        rw [hOL] at h
        dsimp only at h
        have hOpOL := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hMaskOut := hLit maskOutId (pow2W shOut - 1)
          (bool_and_right (bool_and_left h))
        have r1 := bool_and_right h
        have hResOL : resolveFreezeOp envFrz opOutL = CoreOp.land w := by
          rw [hOpOL]; rfl
        dsimp only
        rw [hResOL, coreOp_beq_refl, hMaskOut, hUn]
        cases hON : getCoreUnOp arena outNotId with
        | none => rw [hON] at r1; nomatch r1
        | some pON =>
          cases pON with
          | mk opOutN outSubId =>
            rw [hON] at r1
            dsimp only at r1
            have hOpON := coreOp_eq_of_beq (bool_and_left r1)
            have r2 := bool_and_right r1
            have hResON : resolveFreezeOp envFrz opOutN = CoreOp.bitNot w := by
              rw [hOpON]; rfl
            dsimp only
            rw [hResON, coreOp_beq_refl, hBin]
            cases hOS : getCoreBinOp arena outSubId with
            | none => rw [hOS] at r2; nomatch r2
            | some pOS =>
              cases pOS with
              | mk opOutS aaOS =>
                cases aaOS with
                | mk yId oneOutId =>
                  rw [hOS] at r2
                  dsimp only at r2
                  have hOpOS := coreOp_eq_of_beq
                    (bool_and_left (bool_and_left r2))
                  have hOneOut := hLit oneOutId 1
                    (bool_and_right (bool_and_left r2))
                  have r3 := bool_and_right r2
                  have hResOS :
                      resolveFreezeOp envFrz opOutS = CoreOp.subWrap w := by
                    rw [hOpOS]; rfl
                  dsimp only
                  rw [hResOS, coreOp_beq_refl, hOneOut, hBin]
                  cases hAdd : getCoreBinOp arena yId with
                  | none => rw [hAdd] at r3; nomatch r3
                  | some pAdd =>
                    cases pAdd with
                    | mk opAdd aaAdd =>
                      cases aaAdd with
                      | mk xA inPadId =>
                        rw [hAdd] at r3
                        dsimp only at r3
                        have hOpAdd := coreOp_eq_of_beq
                          (bool_and_left (bool_and_left r3))
                        have hXA := nat_eq_of_beq
                          (bool_and_right (bool_and_left r3))
                        have r4 := bool_and_right r3
                        have hResAdd :
                            resolveFreezeOp envFrz opAdd =
                              CoreOp.addWrap w := by
                          rw [hOpAdd]; rfl
                        dsimp only
                        rw [hResAdd, coreOp_beq_refl, hXA, nat_beq_refl, hBin]
                        cases hIL : getCoreBinOp arena inPadId with
                        | none => rw [hIL] at r4; nomatch r4
                        | some pIL =>
                          cases pIL with
                          | mk opInL aaIL =>
                            cases aaIL with
                            | mk inNotId maskSizeId =>
                              rw [hIL] at r4
                              dsimp only at r4
                              have hOpIL := coreOp_eq_of_beq
                                (bool_and_left (bool_and_left r4))
                              have hMaskSize := hLit maskSizeId
                                (pow2W shSize - 1)
                                (bool_and_right (bool_and_left r4))
                              have r5 := bool_and_right r4
                              have hResIL :
                                  resolveFreezeOp envFrz opInL =
                                    CoreOp.land w := by
                                rw [hOpIL]; rfl
                              dsimp only
                              rw [hResIL, coreOp_beq_refl, hMaskSize, hUn]
                              cases hIN : getCoreUnOp arena inNotId with
                              | none => rw [hIN] at r5; nomatch r5
                              | some pIN =>
                                cases pIN with
                                | mk opInN inSubId =>
                                  rw [hIN] at r5
                                  dsimp only at r5
                                  have hOpIN := coreOp_eq_of_beq
                                    (bool_and_left (bool_and_left r5))
                                  have hSubB :=
                                    bool_and_right (bool_and_left r5)
                                  have hOneB := bool_and_right r5
                                  have hSubRes :
                                      checkCoreBin1
                                        (resolveFreezeArena envFrz arena)
                                        inSubId (CoreOp.subWrap w) xId oneId =
                                        true := by
                                    dsimp only [checkCoreBin1] at hSubB
                                    dsimp only [checkCoreBin1]
                                    rw [hBin]
                                    cases hSB : getCoreBinOp arena inSubId with
                                    | none => rw [hSB] at hSubB; nomatch hSubB
                                    | some pSB =>
                                      cases pSB with
                                      | mk opSB aaSB =>
                                        cases aaSB with
                                        | mk ax bx =>
                                          rw [hSB] at hSubB
                                          dsimp only at hSubB
                                          have hOpSB := coreOp_eq_of_beq
                                            (bool_and_left
                                              (bool_and_left hSubB))
                                          have hAx := nat_eq_of_beq
                                            (bool_and_right
                                              (bool_and_left hSubB))
                                          have hBx := nat_eq_of_beq
                                            (bool_and_right hSubB)
                                          have hResSB :
                                              resolveFreezeOp envFrz opSB =
                                                CoreOp.subWrap w := by
                                            rw [hOpSB]; rfl
                                          dsimp only
                                          rw [hResSB, hAx, hBx, coreOp_beq_refl,
                                              nat_beq_refl, nat_beq_refl]
                                          rfl
                                  have hOneRes := hLit oneId 1 hOneB
                                  have hResIN :
                                      resolveFreezeOp envFrz opInN =
                                        CoreOp.bitNot w := by
                                    rw [hOpIN]; rfl
                                  dsimp only
                                  rw [hResIN, coreOp_beq_refl, hSubRes, hOneRes]
                                  rfl

theorem specOuterPadAlignedZero_sound :
    OpenRuleSound CoreRuleWitness specOuterPadAlignedZero := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hLit0 := checkCoreLit_eval env arena (bool_and_right hChk)
  have c5 := bool_and_left hChk
  have hRhs := nat_eq_of_beq (bool_and_right c5)
  have c4 := bool_and_left c5
  have hLhs := matchOuterPadLhs_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hSafeX := isKnownSafe_sound env arena hSafe (bool_and_right c3)
  have c2 := bool_and_left c3
  have hOutLe := (nat_ble_iff cw.n4 cw.imm0).1 (bool_and_right c2)
  have hSizeLt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_left c2)
  dsimp only [specOuterPadAlignedZero, ValOutcome.evalRel]
  rw [hRhs, hLit0, hLhs]
  cases hX : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hX] at hSafeX; exact False.elim hSafeX
  | immediateUB => rw [hX] at hSafeX; exact False.elim hSafeX
  | poison => exact True.intro
  | ok vx =>
    dsimp only [evalCoreOp, CoreOp.land, CoreOp.bitNot, CoreOp.subWrap,
      CoreOp.addWrap, evalBitOpW, evalArithAtomW, withArg1,
      withArg2, evalUnaryW, evalBinaryW, ValOutcome.seq2, ValOutcome.bind,
      ValOutcome.Refines]
    have hPadLt :
        Nat.land
          (wordW cw.w (maskW cw.w - wordW cw.w
            (pow2W cw.w + wordW cw.w vx - wordW cw.w 1)))
          (wordW cw.w (pow2W cw.imm0 - 1)) < pow2W cw.w :=
      Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left _ _)
        (wordW_lt cw.w _)
    simp only [wordW_idem]
    rw [wordW_of_lt hPadLt, wordW_of_lt (pow2W_pos cw.w)]
    exact zdp_round_up_dvd_zero hSizeLt hOutLe

theorem specOuterPadAlignedZero_oraclePreserving :
    OraclePreservingSpec specOuterPadAlignedZero := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specOuterPadAlignedZero] at h
  dsimp only [specOuterPadAlignedZero]
  have c5 := bool_and_left h
  have c4 := bool_and_left c5
  have c3 := bool_and_left c4
  have c2 := bool_and_left c3
  have hSafeRes :
      isKnownSafe (resolveFreezeArena envFrz arena) safe cw.n0 =
        isKnownSafe arena safe cw.n0 := by
    dsimp only [isKnownSafe, checkNodeSafeOneStep, resolveFreezeArena]
    cases idxTrieGet safe cw.n0 with
    | none =>
      rw [idxTrieGet_map17]
      cases idxTrieGet arena cw.n0 with
      | none => rfl
      | some d => dsimp only [resolveFreezeNode]; rw [resolveFreezeOp_tag]
    | some st =>
      dsimp only
      cases Nat.beq st cw.n0 with
      | true => rfl
      | false =>
        rw [idxTrieGet_map17]
        cases idxTrieGet arena cw.n0 with
        | none => rfl
        | some d => dsimp only [resolveFreezeNode]; rw [resolveFreezeOp_tag]
  have hLit0Res :
      checkCoreLit (resolveFreezeArena envFrz arena) cw.n2 cw.w 0 = true := by
    have hL0 := bool_and_right h
    dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena] at hL0
    dsimp only [checkCoreLit, getCoreLitVal, resolveFreezeArena]
    rw [idxTrieGet_map17]
    cases hG : idxTrieGet arena cw.n2 with
    | none => rw [hG] at hL0; nomatch hL0
    | some d =>
      rw [hG] at hL0
      dsimp only [resolveFreezeNode] at hL0
      dsimp only [resolveFreezeNode]
      cases hA : d.args with
      | cons _ _ => rw [hA] at hL0; nomatch hL0
      | nil =>
        rw [hA] at hL0
        dsimp only at hL0
        dsimp only
        cases hTw :
            (OpTag.beq d.op.tag (.ctrl .lit) && Nat.beq d.op.width cw.w) with
        | false => rw [hTw] at hL0; nomatch hL0
        | true =>
          rw [hTw] at hL0
          have hResOp : resolveFreezeOp envFrz d.op = d.op := by
            cases hOp : d.op with
            | mk tag width srcW imm0 imm1 =>
              rw [hOp] at hTw
              have hT := opTag_eq_of_beq (bool_and_left hTw)
              cases tag with
              | ctrl c =>
                cases c with
                | lit => rfl
                | _ => cases hT
              | _ => cases hT
          rw [hResOp, hTw]
          exact hL0
  refine zdp_bool_and_intro
    (zdp_bool_and_intro
      (zdp_bool_and_intro
        (zdp_bool_and_intro
          (zdp_bool_and_intro (bool_and_left c2) (bool_and_right c2))
          (by rw [hSafeRes]; exact bool_and_right c3))
        (matchOuterPadLhs_resolve envFrz arena cw.w cw.imm0 cw.n4 lhs cw.n0
          cw.n1 (bool_and_right c4)))
      (bool_and_right c5))
    hLit0Res

@[expose] def dstLayoutPadRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specOuterPadAlignedZero :: coreFreezeRuleSpecs

theorem dstLayoutPadRuleSpecs_sound :
    OpenSpecsSound dstLayoutPadRuleSpecs :=
  ⟨specOuterPadAlignedZero_sound, coreFreezeRulePack.sound⟩

theorem dstLayoutPadRuleSpecs_oraclePreserving :
    AllOraclePreserving dstLayoutPadRuleSpecs :=
  ⟨specOuterPadAlignedZero_oraclePreserving,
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

/-! ## 3. Synthetic MIR Model (`padding_needed_for(round_up_8(x), 4)`) -/

/-- Synthetic straight-line `Trusted.MirAst.Body` modeling
`padding_needed_for(round_up(x, 8), 4)` (`!(y -_w 1) & 3` where
`y = x +_w (!(x -_w 1) & 7)`). Fixed at `(8, 4)`; not a captured `rustc` MIR
body for `DstLayout::pad_to_align`. -/
@[expose] def padOuterAligned4Of8Body : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 1
  , locals := [u, u, u, u, u, u, u, u, u]
  , identity := "anneal::synthetic::pad_to_align_outer_4_of_8"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨2, []⟩ (.binaryOp .sub (.copy ⟨1, []⟩) (zdpUsizeConst 1))
            , .assign ⟨3, []⟩ (.unaryOp .not (.move ⟨2, []⟩))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.move ⟨3, []⟩) (zdpUsizeConst 7))
            , .assign ⟨5, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (.move ⟨4, []⟩))
            , .assign ⟨6, []⟩
                (.binaryOp .sub (.move ⟨5, []⟩) (zdpUsizeConst 1))
            , .assign ⟨7, []⟩ (.unaryOp .not (.move ⟨6, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨7, []⟩) (zdpUsizeConst 3)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def padOuterAligned4Of8Lowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize padOuterAligned4Of8Body with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem padOuterAligned4Of8Lowered_eq :
    lowerMirBodyToCore .isize padOuterAligned4Of8Body =
      some padOuterAligned4Of8Lowered :=
  rfl

@[expose] def padOuterAligned4Of8OptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 0, args := [] } ]

@[expose] def padOuterAligned4Of8Arena : IdxTrie CoreNode :=
  extendArenaWithOpt padOuterAligned4Of8Lowered padOuterAligned4Of8OptNodes

@[expose] def padOuterAligned4Of8Steps :
    BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.single (0, .markSafe 0))
    (.single (1, .applyRule 30 11 12
      { w := 64, n0 := 0, n1 := 1, n2 := 12, n3 := 0, n4 := 2, imm0 := 3 }))

theorem padOuterAligned4Of8_refines_check :
    verifyOpenDagGoal dstLayoutPadRuleSpecs padOuterAligned4Of8Arena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact padOuterAligned4Of8Arena
          (fun _ _ => True)))))
      padOuterAligned4Of8Steps padOuterAligned4Of8Lowered.retNode 12
      .refines = true :=
  rfl

private theorem zdp_lt_cases_13 {n : Nat} (h : n < 13) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
    n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by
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
            | zero =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            | succ n6 => cases n6 with
              | zero =>
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl rfl))))))
              | succ n7 => cases n7 with
                | zero =>
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inl rfl)))))))
                | succ n8 => cases n8 with
                  | zero =>
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inr (Or.inr (Or.inl rfl))))))))
                  | succ n9 => cases n9 with
                    | zero =>
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
                    | succ n10 => cases n10 with
                      | zero =>
                        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                          (Or.inr (Or.inr (Or.inr (Or.inr
                            (Or.inl rfl))))))))))
                      | succ n11 => cases n11 with
                        | zero =>
                          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                              (Or.inl rfl)))))))))))
                        | succ n12 => cases n12 with
                          | zero =>
                            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                (Or.inr rfl)))))))))))
                          | succ k =>
                            have hGe : 13 ≤ k + 13 :=
                              Nat.succ_le_succ (Nat.succ_le_succ
                                (Nat.succ_le_succ (Nat.succ_le_succ
                                  (Nat.succ_le_succ (Nat.succ_le_succ
                                    (Nat.succ_le_succ (Nat.succ_le_succ
                                      (Nat.succ_le_succ (Nat.succ_le_succ
                                        (Nat.succ_le_succ (Nat.succ_le_succ
                                          (Nat.succ_le_succ
                                            (Nat.zero_le k)))))))))))))
                            exact False.elim (Nat.not_lt_of_ge hGe h)

private theorem padOuterAligned4Of8_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz padOuterAligned4Of8Arena
      padOuterAligned4Of8Lowered.nextId := by
  intro nid hLt
  have h2Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz padOuterAligned4Of8Arena 2 =
        .ok v := by
    rw [evalCoreNodeWithOracle_arity2 env envFrz padOuterAligned4Of8Arena 2 0 1
      (CoreOp.subWrap 64) rfl (by decide) (by decide)]
    exact ⟨_, rfl⟩
  have h3Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz padOuterAligned4Of8Arena 3 =
        .ok v :=
    let ⟨v2, hv2⟩ := h2Ok
    by
      rw [evalCoreNodeWithOracle_arity1 env envFrz padOuterAligned4Of8Arena 3 2
        (CoreOp.bitNot 64) rfl (by decide), hv2]
      exact ⟨_, rfl⟩
  have h5Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz padOuterAligned4Of8Arena 5 =
        .ok v :=
    let ⟨v3, hv3⟩ := h3Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz
            padOuterAligned4Of8Arena 5 3 4 (CoreOp.land 64) rfl (by decide)
            (by decide), hv3]
      exact ⟨_, rfl⟩
  have h6Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz padOuterAligned4Of8Arena 6 =
        .ok v :=
    let ⟨v5, hv5⟩ := h5Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz
            padOuterAligned4Of8Arena 6 0 5 (CoreOp.addWrap 64) rfl (by decide)
            (by decide), hv5]
      exact ⟨_, rfl⟩
  have h8Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz padOuterAligned4Of8Arena 8 =
        .ok v :=
    let ⟨v6, hv6⟩ := h6Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz
            padOuterAligned4Of8Arena 8 6 7 (CoreOp.subWrap 64) rfl (by decide)
            (by decide), hv6]
      exact ⟨_, rfl⟩
  have h9Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz padOuterAligned4Of8Arena 9 =
        .ok v :=
    let ⟨v8, hv8⟩ := h8Ok
    by
      rw [evalCoreNodeWithOracle_arity1 env envFrz padOuterAligned4Of8Arena 9 8
        (CoreOp.bitNot 64) rfl (by decide), hv8]
      exact ⟨_, rfl⟩
  have h11Ok :
      ∃ v, evalCoreNodeWithOracle env envFrz padOuterAligned4Of8Arena 11 =
        .ok v :=
    let ⟨v9, hv9⟩ := h9Ok
    by
      rw [evalCoreNodeWithOracle_arity2 env envFrz padOuterAligned4Of8Arena 11 9
        10 (CoreOp.land 64) rfl (by decide) (by decide), hv9]
      exact ⟨_, rfl⟩
  cases zdp_lt_cases_13 (Nat.lt_trans hLt (by decide)) with
  | inl h => rw [h]; exact ⟨_, rfl⟩
  | inr r1 => cases r1 with
    | inl h => rw [h]; exact ⟨_, rfl⟩
    | inr r2 => cases r2 with
      | inl h => rw [h]; exact h2Ok
      | inr r3 => cases r3 with
        | inl h => rw [h]; exact h3Ok
        | inr r4 => cases r4 with
          | inl h => rw [h]; exact ⟨_, rfl⟩
          | inr r5 => cases r5 with
            | inl h => rw [h]; exact h5Ok
            | inr r6 => cases r6 with
              | inl h => rw [h]; exact h6Ok
              | inr r7 => cases r7 with
                | inl h => rw [h]; exact ⟨_, rfl⟩
                | inr r8 => cases r8 with
                  | inl h => rw [h]; exact h8Ok
                  | inr r9 => cases r9 with
                    | inl h => rw [h]; exact h9Ok
                    | inr r10 => cases r10 with
                      | inl h => rw [h]; exact ⟨_, rfl⟩
                      | inr r11 => cases r11 with
                        | inl h => rw [h]; exact h11Ok
                        | inr h =>
                          have hGe12 : 12 ≤ nid := by rw [h]; decide
                          exact False.elim (Nat.not_lt_of_ge hGe12 hLt)

/-- **Synthetic MIR Outer-Padding Theorem:**
For every 64-bit input `x` (`env 0`), `padOuterAligned4Of8Body`
unconditionally evaluates to `0` (`Anneal.MirWp.Returns ... 0`). -/
theorem zc_mir_pad_to_align_outer_zero_4_8 (env envFrz : Nat → Nat) :
    Anneal.MirWp.Returns padOuterAligned4Of8Body (mirScalarArgs .isize 1 env)
      (mirScalarOfNat .isize 0) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_refines_gate dstLayoutPadRuleSpecs
    dstLayoutPadRuleSpecs_sound dstLayoutPadRuleSpecs_oraclePreserving .isize
    padOuterAligned4Of8Body padOuterAligned4Of8Lowered
    padOuterAligned4Of8OptNodes (fun _ _ => True) [] padOuterAligned4Of8Steps
    12 padOuterAligned4Of8Lowered_eq (by decide)
    padOuterAligned4Of8_refines_check env envFrz True.intro
    (padOuterAligned4Of8_allNodesOk env envFrz)
  have hOpt' :
      evalCoreNodeWithOracle env envFrz padOuterAligned4Of8Arena 12 = .ok v :=
    hOpt
  have hTgt :
      evalCoreNodeWithOracle env envFrz padOuterAligned4Of8Arena 12 = .ok 0 :=
    rfl
  rw [hTgt] at hOpt'
  injection hOpt' with hV
  rw [← hV] at hRet
  exact hRet

/-! ## 4. Fail-Closed Negative Controls -/

/-- Counterexample MIR body inverting alignment order:
`padding_needed_for(round_up_4(x), 8)` returns `4 ≠ 0` on `x = 1`. -/
@[expose] def padOuterInverted4Of8Body : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 1
  , locals := [u, u, u, u, u, u, u, u, u]
  , identity := "anneal::canary::pad_to_align_inverted_4_8_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨2, []⟩ (.binaryOp .sub (.copy ⟨1, []⟩) (zdpUsizeConst 1))
            , .assign ⟨3, []⟩ (.unaryOp .not (.move ⟨2, []⟩))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.move ⟨3, []⟩) (zdpUsizeConst 3))
            , .assign ⟨5, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (.move ⟨4, []⟩))
            , .assign ⟨6, []⟩
                (.binaryOp .sub (.move ⟨5, []⟩) (zdpUsizeConst 1))
            , .assign ⟨7, []⟩ (.unaryOp .not (.move ⟨6, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨7, []⟩) (zdpUsizeConst 7)) ]
        , terminator := .return_
        , cleanup := false } ] }

theorem zc_mir_pad_to_align_inverted_counterexample :
    ¬ Anneal.MirWp.Returns padOuterInverted4Of8Body
        (mirScalarArgs .isize 1 (fun _ => 1))
        (mirScalarOfNat .isize 0) := by
  intro h0
  have hRun :
      Anneal.MirWp.Runs padOuterInverted4Of8Body 12
        [mirScalarOfNat .isize 1]
        (mirScalarOfNat .isize 4) :=
    rfl
  have hArgs :
      mirScalarArgs .isize 1 (fun _ => 1) = [mirScalarOfNat .isize 1] := rfl
  rw [hArgs] at h0
  have h40 := Anneal.MirWp.run_result_unique hRun h0
  nomatch h40

/-- `specOuterPadAlignedZero` isolates and rejects potentially trapping
(`trapAlways`) `x`, and isolates and rejects inverted shift order
(`shOut = 3 > shSize = 2`) on an otherwise structurally matching DAG. -/
theorem specOuterPadAlignedZero_fail_closed_neg :
    let trapArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
          (idxTrieSet (idxTrieSet .leaf
            0 { op := CoreOp.trapAlways 64 0, args := [] })
            1 { op := CoreOp.lit 64 1, args := [] })
            2 { op := CoreOp.subWrap 64, args := [0, 1] })
            3 { op := CoreOp.bitNot 64, args := [2] })
            4 { op := CoreOp.lit 64 7, args := [] })
            5 { op := CoreOp.land 64, args := [3, 4] })
            6 { op := CoreOp.addWrap 64, args := [0, 5] })
            7 { op := CoreOp.lit 64 1, args := [] })
            8 { op := CoreOp.subWrap 64, args := [6, 7] })
            9 { op := CoreOp.bitNot 64, args := [8] })
            10 { op := CoreOp.lit 64 3, args := [] })
            11 { op := CoreOp.land 64, args := [9, 10] })
            12 { op := CoreOp.lit 64 0, args := [] }
    let invArena : IdxTrie CoreNode :=
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
          (idxTrieSet (idxTrieSet .leaf
            0 { op := CoreOp.var 64 0, args := [] })
            1 { op := CoreOp.lit 64 1, args := [] })
            2 { op := CoreOp.subWrap 64, args := [0, 1] })
            3 { op := CoreOp.bitNot 64, args := [2] })
            4 { op := CoreOp.lit 64 3, args := [] })
            5 { op := CoreOp.land 64, args := [3, 4] })
            6 { op := CoreOp.addWrap 64, args := [0, 5] })
            7 { op := CoreOp.lit 64 1, args := [] })
            8 { op := CoreOp.subWrap 64, args := [6, 7] })
            9 { op := CoreOp.bitNot 64, args := [8] })
            10 { op := CoreOp.lit 64 7, args := [] })
            11 { op := CoreOp.land 64, args := [9, 10] })
            12 { op := CoreOp.lit 64 0, args := [] }
    matchOuterPadLhs trapArena 64 3 2 11 0 1 = true ∧
    specOuterPadAlignedZero.check trapArena .leaf .leaf 11 12
      { w := 64, n0 := 0, n1 := 1, n2 := 12, n3 := 0, n4 := 2, imm0 := 3 } =
      false ∧
    matchOuterPadLhs invArena 64 2 3 11 0 1 = true ∧
    specOuterPadAlignedZero.check invArena .leaf (idxTrieSet .leaf 0 0) 11 12
      { w := 64, n0 := 0, n1 := 1, n2 := 12, n3 := 0, n4 := 3, imm0 := 2 } =
      false :=
  ⟨rfl, rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyDstLayoutPad

end
