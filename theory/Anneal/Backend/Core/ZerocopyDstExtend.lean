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
# Extensible Open-Rule Proof: `DstLayout::extend` Invariants & Alignment
# (`Anneal.Backend.Core.ZerocopyDstExtend`)

Decoupled Pass-1 (`0`-TCB) verification targeting zerocopy's `DstLayout::extend`
(`zerocopy/src/layout.rs:1245-1377`, Kani `prove_dst_layout_extend` at
`layout.rs:4817-4996`):

1. **Alignment Clamping & `packed(N)` Bound (`dst_layout_extend_align_*`):**
   Models `field_align = min(field.align, max_align)` and
   `composite.align = max(base.align, field_align)`; proves power-of-two
   closure and `base.align ≤ max_align → composite.align ≤ max_align`.
2. **`Sized` & `SliceDst` Normalization (`dst_layout_extend_dst_invariants`):**
   Models `padding_needed_for`, `offset = base_size + padding`, and
   `TrailingSliceLayout` extension (`composite_offset = offset + field_offset`,
   `composite_size_base = offset + field_size_base`); proves alignment,
   boundedness, validator prefix invariant
   `composite_size_base + phase ≥ composite_offset`, normalized size formula
   preservation, and `statically_shallow_unpadded` exact equivalence.
3. **Composite Offset Alignment (`specExtendSizeAddAligned`, `ruleId := 32`):**
   Certifies `((base +_w (!(base -_w 1) &_w (2 ^ shA - 1))) +_w
   (t &_w !(2 ^ shB - 1))) &_w (2 ^ shB - 1) ⊑ 0` for `shB ≤ shA < w` and
   safe `base, t`, proving `OpenRuleSound`, `OraclePreservingSpec`, and
   `ext_mir_capture_refines_gate`.
4. **Synthetic Straight-Line MIR Model & Fail-Closed Controls:**
   Lowers a synthetic `dstExtendOffsetCheckBody` (`offset + (t & !3)`) via
   `lowerMirBodyToCore .isize` and proves `Anneal.MirWp.Returns ... 0`, with
   negative controls rejecting missing padding and invalid shift orders
   (`shB > shA`, `shA ≥ w`, `trapAlways`). Verbatim capture of
   `DstLayout::extend` MIR requires `&DstLayout` ref and struct-field lowering
   outside Pass-1 `Core`.
-/

namespace Anneal.Backend.Core.ZerocopyDstExtend

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.NatBitwise
open Anneal.PTree Anneal.MirWp Anneal.Backend Anneal.Backend.Core
open Anneal.PureLift

@[expose] def zdeUsizeConst (n : Nat) : Operand :=
  .constant { ty := .int .isize false, lit := .scalar (BitVec.ofNat 128 n) }

/-! ## 1. Pure `DstLayout::extend` Mathematical Invariants -/

/-- Exact natural-number padding needed to align `n` up to `m`. -/
@[expose] def padNeededNat (n m : Nat) : Nat :=
  let r := Nat.mod n m
  if Nat.beq r 0 then 0 else m - r

/-- Ceiling round-up `n + padNeededNat n m`. -/
@[expose] def roundUpNat (n m : Nat) : Nat :=
  n + padNeededNat n m

/-- Clamp field alignment by optional `#[repr(packed(N))]` maximum. -/
@[expose] def extendFieldAlign (fieldAlign : Nat) (packedMax : Option Nat) :
    Nat :=
  match packedMax with
  | none => fieldAlign
  | some maxAlign => Nat.min fieldAlign maxAlign

/-- Composite struct alignment after `DstLayout::extend`. -/
@[expose] def extendCompositeAlign (baseAlign fieldAlign : Nat)
    (packedMax : Option Nat) : Nat :=
  Nat.max baseAlign (extendFieldAlign fieldAlign packedMax)

/-- Predicate characterizing positive powers of two (`∃ k, m = 2 ^ k`). -/
@[expose] def IsPow2 (m : Nat) : Prop :=
  ∃ k : Nat, m = pow2W k

theorem extendCompositeAlign_isPow2 {baseAlign fieldAlign : Nat}
    {packedMax : Option Nat} (hBase : IsPow2 baseAlign)
    (hField : IsPow2 fieldAlign)
    (hPacked : match packedMax with | none => True | some m => IsPow2 m) :
    IsPow2 (extendCompositeAlign baseAlign fieldAlign packedMax) := by
  let ⟨kb, hB⟩ := hBase
  let ⟨kf, hF⟩ := hField
  have hFA : IsPow2 (extendFieldAlign fieldAlign packedMax) := by
    cases packedMax with
    | none => exact ⟨kf, hF⟩
    | some m =>
      let ⟨km, hM⟩ := hPacked
      dsimp only [extendFieldAlign]
      cases Nat.le_total kf km with
      | inl hLe =>
        have hPowLe : pow2W kf ≤ pow2W km := nat_two_pow_le_of_le hLe
        rw [hF, hM]
        change IsPow2 (if pow2W kf ≤ pow2W km then pow2W kf else pow2W km)
        rw [ite_true_of hPowLe]
        exact ⟨kf, rfl⟩
      | inr hGe =>
        have hPowLe : pow2W km ≤ pow2W kf := nat_two_pow_le_of_le hGe
        rw [hF, hM]
        change IsPow2 (if pow2W kf ≤ pow2W km then pow2W kf else pow2W km)
        cases Nat.lt_or_ge (pow2W kf) (pow2W km) with
        | inl hLt =>
          exact False.elim (Nat.not_lt_of_ge hPowLe hLt)
        | inr hGeP =>
          cases Nat.eq_or_lt_of_le hGeP with
          | inl hEq =>
            rw [hEq, ite_true_of (Nat.le_refl _)]; exact ⟨km, hEq.symm⟩
          | inr hGt =>
            rw [ite_false_of (Nat.not_le_of_gt hGt)]
            exact ⟨km, rfl⟩
  let ⟨kfa, hFAEq⟩ := hFA
  dsimp only [extendCompositeAlign]
  cases Nat.le_total kb kfa with
  | inl hLe =>
    have hPowLe : pow2W kb ≤ pow2W kfa := nat_two_pow_le_of_le hLe
    rw [hB, hFAEq]
    change IsPow2 (if pow2W kb ≤ pow2W kfa then pow2W kfa else pow2W kb)
    rw [ite_true_of hPowLe]
    exact ⟨kfa, rfl⟩
  | inr hGe =>
    have hPowLe : pow2W kfa ≤ pow2W kb := nat_two_pow_le_of_le hGe
    rw [hB, hFAEq]
    change IsPow2 (if pow2W kb ≤ pow2W kfa then pow2W kfa else pow2W kb)
    cases Nat.lt_or_ge (pow2W kb) (pow2W kfa) with
    | inl hLt => exact False.elim (Nat.not_lt_of_ge hPowLe hLt)
    | inr hGeP =>
      cases Nat.eq_or_lt_of_le hGeP with
      | inl hEq => rw [hEq, ite_true_of (Nat.le_refl _)]; exact ⟨kb, rfl⟩
      | inr hGt =>
        rw [ite_false_of (Nat.not_le_of_gt hGt)]
        exact ⟨kb, rfl⟩

/-- Under `#[repr(packed(maxAlign))]` with `baseAlign ≤ maxAlign`,
`extendCompositeAlign` never exceeds `maxAlign` (`layout.rs:4826,4845,4887`).
-/
theorem extendCompositeAlign_le_packed {baseAlign fieldAlign maxAlign : Nat}
    (hBase : baseAlign ≤ maxAlign) :
    extendCompositeAlign baseAlign fieldAlign (some maxAlign) ≤ maxAlign := by
  dsimp only [extendCompositeAlign, extendFieldAlign]
  have hMin : Nat.min fieldAlign maxAlign ≤ maxAlign := by
    change (if fieldAlign ≤ maxAlign then fieldAlign else maxAlign) ≤ maxAlign
    cases Nat.lt_or_ge maxAlign fieldAlign with
    | inl hGt => rw [ite_false_of (Nat.not_le_of_gt hGt)]; exact Nat.le_refl _
    | inr hLe => rw [ite_true_of hLe]; exact hLe
  change (if baseAlign ≤ Nat.min fieldAlign maxAlign then
      Nat.min fieldAlign maxAlign else baseAlign) ≤ maxAlign
  cases Nat.lt_or_ge (Nat.min fieldAlign maxAlign) baseAlign with
  | inl hLt => rw [ite_false_of (Nat.not_le_of_gt hLt)]; exact hBase
  | inr hLe => rw [ite_true_of hLe]; exact hMin

/-- `roundUpNat` satisfies `m ∣ roundUpNat n m`, `n ≤ roundUpNat n m`, and
`roundUpNat n m < n + m` for every `0 < m`. -/
theorem roundUpNat_bounds_mod {n m : Nat} (hm : 0 < m) :
    Nat.mod (roundUpNat n m) m = 0 ∧
      n ≤ roundUpNat n m ∧
      roundUpNat n m < n + m := by
  change
    Nat.mod
        (n + if Nat.beq (Nat.mod n m) 0 = true then 0 else m - Nat.mod n m)
        m = 0 ∧
      n ≤ n +
        (if Nat.beq (Nat.mod n m) 0 = true then 0 else m - Nat.mod n m) ∧
      (n + if Nat.beq (Nat.mod n m) 0 = true then 0 else m - Nat.mod n m) <
        n + m
  cases hZero : Nat.beq (Nat.mod n m) 0 with
  | true =>
    have hMod : Nat.mod n m = 0 := nat_eq_of_beq hZero
    rw [ite_true_of rfl, Nat.add_zero]
    exact ⟨hMod, Nat.le_refl n, Nat.lt_add_of_pos_right hm⟩
  | false =>
    have hNe : Nat.mod n m ≠ 0 := fun h => by rw [h] at hZero; cases hZero
    have hLt : Nat.mod n m < m := nat_mod_lt n hm
    have hPos : 0 < Nat.mod n m := Nat.pos_of_ne_zero hNe
    have hPadLt : m - Nat.mod n m < m := Nat.sub_lt hm hPos
    rw [ite_false_of (fun hc => by cases hc)]
    refine ⟨?_, Nat.le_add_right n _, Nat.add_lt_add_left hPadLt n⟩
    have hDivMod := nat_div_add_mod n m
    have hSum : n + (m - Nat.mod n m) = m * (Nat.div n m + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have h1 : n + (m - Nat.mod n m) =
          (m * Nat.div n m + Nat.mod n m) + (m - Nat.mod n m) := by
        rw [hDivMod]
      rw [h1, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hLt)]
    rw [hSum, Nat.mul_comm, nat_mul_mod_left]

/-- Exact `SliceDst` normalization invariants preserved by `DstLayout::extend`
(`layout.rs:1324-1366` and `layout.rs:4925-4971`): offset shift,
`compositeSizeBase + phase ≥ compositeOffset`, and equality with the unshifted
runtime size formula. -/
theorem dst_layout_extend_dst_invariants
    (baseSize fieldAlign fieldOffset fieldSizeBase sizeAlign sizePhase
      trailingSize : Nat)
    (hFieldInv : fieldOffset ≤ fieldSizeBase + sizePhase) :
    let off := roundUpNat baseSize fieldAlign
    let compOffset := off + fieldOffset
    let compBase := off + fieldSizeBase
    compOffset ≤ compBase + sizePhase ∧
      off + (fieldSizeBase + roundUpNat (sizePhase + trailingSize) sizeAlign) =
        compBase + roundUpNat (sizePhase + trailingSize) sizeAlign := by
  intro off compOffset compBase
  refine ⟨?_, (Nat.add_assoc off fieldSizeBase _).symm⟩
  dsimp only [compOffset, compBase]
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left hFieldInv off

/-- `statically_shallow_unpadded` equivalence (`layout.rs:1372-1374`): composite
is unpadded iff both inputs are unpadded and `baseSize % effAlign = 0`. -/
theorem extend_unpadded_iff {baseUnpad fieldUnpad : Bool}
    {baseSize effAlign : Nat} (hAlign : 0 < effAlign) :
    (baseUnpad && fieldUnpad && Nat.beq (padNeededNat baseSize effAlign) 0) =
        true ↔
      (baseUnpad = true ∧ fieldUnpad = true ∧
        Nat.mod baseSize effAlign = 0) := by
  cases baseUnpad with
  | false =>
    cases fieldUnpad with
    | false =>
      constructor
      · intro h; cases h
      · intro h; cases h.1
    | true =>
      constructor
      · intro h; cases h
      · intro h; cases h.1
  | true =>
    cases fieldUnpad with
    | false =>
      constructor
      · intro h; cases h
      · intro h; cases h.2.1
    | true =>
      dsimp only [padNeededNat]
      cases hZ : Nat.beq (Nat.mod baseSize effAlign) 0 with
      | true =>
        have hM : Nat.mod baseSize effAlign = 0 := nat_eq_of_beq hZ
        rw [ite_true_of rfl]
        exact ⟨fun _ => ⟨rfl, rfl, hM⟩, fun _ => rfl⟩
      | false =>
        have hNe : Nat.mod baseSize effAlign ≠ 0 := fun h => by
          rw [h] at hZ; cases hZ
        have hLt : Nat.mod baseSize effAlign < effAlign :=
          nat_mod_lt baseSize hAlign
        have hSubPos : 0 < effAlign - Nat.mod baseSize effAlign :=
          Nat.sub_pos_of_lt hLt
        have hSubNe :
            Nat.beq (effAlign - Nat.mod baseSize effAlign) 0 = false := by
          cases hB : Nat.beq (effAlign - Nat.mod baseSize effAlign) 0 with
          | false => rfl
          | true =>
            have h0 := nat_eq_of_beq hB
            rw [h0] at hSubPos
            exact False.elim (Nat.lt_irrefl 0 hSubPos)
        rw [ite_false_of (fun hc => by cases hc)]
        constructor
        · intro hF; rw [hSubNe] at hF; cases hF
        · intro ⟨_, _, hM⟩; exact False.elim (hNe hM)

/-! ## 2. Bitwise Congruence & `specExtendSizeAddAligned` (`ruleId := 32`) -/

private theorem zde_pow_add_split (sh w : Nat) (h : sh ≤ w) :
    pow2W w = pow2W sh * pow2W (w - sh) := by
  have hSum : sh + (w - sh) = w := Nat.add_sub_of_le h
  have hPow := nat_pow_add 2 sh (w - sh)
  rw [hSum] at hPow
  exact hPow

private theorem zde_mask_sub_succ (m u : Nat) (hU : u + 1 ≤ m) :
    (m - 1) - u = m - (u + 1) := by
  have hPos : 0 < m := Nat.lt_of_lt_of_le (Nat.zero_lt_succ u) hU
  have hULe : u ≤ m - 1 := by
    have h1 : u + 1 - 1 ≤ m - 1 := Nat.sub_le_sub_right hU 1
    rw [Nat.add_sub_cancel] at h1
    exact h1
  have hAdd : (m - 1 - u) + (u + 1) = m := by
    rw [← Nat.add_assoc, Nat.sub_add_cancel hULe, Nat.sub_add_cancel hPos]
  exact (nat_sub_eq_of_eq_add hAdd.symm).symm

theorem zde_extend_aligned_sum_mask_zero {w shA shB v t : Nat}
    (hBLeA : shB ≤ shA) (hA : shA < w) :
    let maskA := wordW w (pow2W shA - 1)
    let maskB := wordW w (pow2W shB - 1)
    let sub1 := wordW w (pow2W w + wordW w v - wordW w 1)
    let padA := Nat.land (maskW w - sub1) maskA
    let offA := wordW w (wordW w v + padA)
    let alignedT := Nat.land (wordW w t) (maskW w - maskB)
    Nat.land (wordW w (offA + alignedT)) maskB = 0 := by
  intro maskA maskB sub1 padA offA alignedT
  have hShB : shB < w := Nat.lt_of_le_of_lt hBLeA hA
  have hShBLe : shB ≤ w := Nat.le_of_lt hShB
  have hWPos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le shA) hA
  have hOneLt : 1 < pow2W w :=
    Nat.lt_of_lt_of_le (by decide) (nat_two_pow_le_of_le hWPos)
  have hWord1 : wordW w 1 = 1 := wordW_of_lt hOneLt
  have hMaskALt : pow2W shA - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos shA) (by decide))
      (nat_two_pow_le_of_le (Nat.le_of_lt hA))
  have hMaskAEq : maskA = pow2W shA - 1 := wordW_of_lt hMaskALt
  have hMaskBLt : pow2W shB - 1 < pow2W w :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos shB) (by decide))
      (nat_two_pow_le_of_le hShBLe)
  have hMaskBEq : maskB = pow2W shB - 1 := wordW_of_lt hMaskBLt
  have hModSplit : ∀ z : Nat,
      Nat.mod (wordW w z) (pow2W shB) = Nat.mod z (pow2W shB) := by
    intro z
    dsimp only [wordW]
    rw [zde_pow_add_split shB w hShBLe, nat_mod_mod_mul_left]
  have hLandMaskB : ∀ u : Nat, Nat.land u maskB = Nat.mod u (pow2W shB) := by
    intro u
    rw [hMaskBEq]
    exact Anneal.NatBitwise.land_two_pow_sub_one_eq_mod u shB
  have hLandMaskA : ∀ u : Nat, Nat.land u maskA = Nat.mod u (pow2W shA) := by
    intro u
    rw [hMaskAEq]
    exact Anneal.NatBitwise.land_two_pow_sub_one_eq_mod u shA
  have hDvd : Dvd.dvd (pow2W shB) (pow2W shA) := by
    rw [zde_pow_add_split shB shA hBLeA]
    exact nat_dvd_mul_right (pow2W shB) (pow2W (shA - shB))
  have hOffModA : Nat.mod offA (pow2W shA) = 0 := by
    dsimp only [offA, padA, sub1]
    have hModSplitA : ∀ z : Nat,
        Nat.mod (wordW w z) (pow2W shA) = Nat.mod z (pow2W shA) := by
      intro z
      dsimp only [wordW]
      rw [zde_pow_add_split shA w (Nat.le_of_lt hA), nat_mod_mod_mul_left]
    rw [hModSplitA, hWord1]
    have hVPos : 0 < pow2W shA := pow2W_pos shA
    have hSub1 : wordW w (pow2W w + wordW w v - 1) =
        if Nat.beq (wordW w v) 0 then maskW w else wordW w v - 1 := by
      cases hZ : wordW w v with
      | zero =>
        rw [Nat.add_zero]
        dsimp only [wordW, maskW]
        rw [nat_mod_eq_of_lt (Nat.sub_lt (pow2W_pos w) (by decide))]
        rfl
      | succ u =>
        have hSuccLt : u + 1 < pow2W w := by rw [← hZ]; exact wordW_lt w v
        have hEq : pow2W w + (u + 1) - 1 = pow2W w + u := by
          rw [Nat.add_sub_assoc (Nat.zero_lt_succ u) (pow2W w)]
          rfl
        rw [hEq]
        dsimp only [wordW]
        rw [nat_add_mod_self_left, nat_mod_eq_of_lt
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_of_lt hSuccLt))]
        rfl
    rw [hSub1]
    cases hZ : wordW w v with
    | zero =>
      have hIte0 :
          (if Nat.beq 0 0 = true then maskW w else 0 - 1) = maskW w := rfl
      have hZeroLand : Nat.land 0 maskA = 0 := by
        apply eq_of_testBit_eq
        intro k
        rw [testBit_land, zero_testBit, Bool.false_and]
      rw [hIte0, Nat.sub_self, hZeroLand, Nat.zero_add, nat_zero_mod]
    | succ u =>
      have hSuccLt : u + 1 < pow2W w := by rw [← hZ]; exact wordW_lt w v
      have hNotZero : Nat.beq (u + 1) 0 = false := rfl
      rw [hNotZero, ite_false_of (fun hc => by cases hc)]
      have hNotSub : maskW w - u = pow2W w - (u + 1) :=
        zde_mask_sub_succ (pow2W w) u (Nat.le_of_lt hSuccLt)
      have hSuccMod : Nat.mod (u + 1) (pow2W shA) =
          Nat.mod (Nat.mod (u + 1) (pow2W shA)) (pow2W shA) :=
        (nat_mod_mod _ _).symm
      rw [Nat.add_sub_cancel, hNotSub, hLandMaskA]
      have hPowWMod : Nat.mod (pow2W w - (u + 1)) (pow2W shA) =
          Nat.mod (pow2W shA - Nat.mod (u + 1) (pow2W shA)) (pow2W shA) := by
        have hSplitW := zde_pow_add_split shA w (Nat.le_of_lt hA)
        have hWGe : pow2W shA ≤ pow2W w :=
          nat_two_pow_le_of_le (Nat.le_of_lt hA)
        have hModU : Nat.mod (u + 1) (pow2W shA) < pow2W shA :=
          nat_mod_lt (u + 1) hVPos
        have hModLeW : Nat.mod (u + 1) (pow2W shA) ≤ u + 1 :=
          Nat.mod_le (u + 1) (pow2W shA)
        have hDiff : pow2W w - (u + 1) + (u + 1) = pow2W w :=
          Nat.sub_add_cancel (Nat.le_of_lt hSuccLt)
        let q := Nat.div (u + 1) (pow2W shA)
        let r := Nat.mod (u + 1) (pow2W shA)
        have hEqQ : pow2W w = pow2W shA * pow2W (w - shA) := hSplitW
        have hAddMod :
            Nat.mod ((pow2W w - (u + 1)) + (u + 1)) (pow2W shA) = 0 := by
          rw [hDiff, hEqQ, Nat.mul_comm, nat_mul_mod_left]
        have hLHS :
            Nat.mod (Nat.mod (pow2W w - (u + 1)) (pow2W shA) + r)
              (pow2W shA) = 0 := by
          rw [nat_mod_add_mod, nat_add_mod_mod, hAddMod]
        have hRHS :
            Nat.mod ((pow2W shA - r) + r) (pow2W shA) = 0 := by
          rw [Nat.sub_add_cancel (Nat.le_of_lt hModU), nat_mod_self]
        cases hR : r with
        | zero =>
          have hR' : Nat.mod (u + 1) (pow2W shA) = 0 := hR
          rw [hR] at hLHS
          rw [Nat.add_zero, nat_mod_mod] at hLHS
          rw [hLHS, hR', Nat.sub_zero, nat_mod_self]
        | succ rk =>
          have hRLt : r < pow2W shA := hModU
          have hModA : Nat.mod (pow2W w - (u + 1)) (pow2W shA) < pow2W shA :=
            nat_mod_lt _ hVPos
          have hA1 :
              Nat.mod (pow2W w - (u + 1)) (pow2W shA) + r = pow2W shA := by
            have hBound :
                Nat.mod (pow2W w - (u + 1)) (pow2W shA) + r <
                  pow2W shA + pow2W shA :=
              Nat.add_lt_add hModA hRLt
            have hPosSum : 0 < Nat.mod (pow2W w - (u + 1)) (pow2W shA) + r := by
              rw [hR]
              exact Nat.add_pos_right _ (Nat.zero_lt_succ rk)
            cases Nat.lt_or_ge
                (Nat.mod (pow2W w - (u + 1)) (pow2W shA) + r) (pow2W shA) with
            | inl hSm =>
              rw [nat_mod_eq_of_lt hSm] at hLHS
              rw [hLHS] at hPosSum
              exact False.elim (Nat.lt_irrefl 0 hPosSum)
            | inr hGe1 =>
              have hSub :
                  Nat.mod (pow2W w - (u + 1)) (pow2W shA) + r - pow2W shA <
                    pow2W shA :=
                Nat.sub_lt_left_of_lt_add hGe1 hBound
              have hDecomp :
                  Nat.mod (pow2W w - (u + 1)) (pow2W shA) + r =
                    pow2W shA +
                      ((Nat.mod (pow2W w - (u + 1)) (pow2W shA) + r) -
                        pow2W shA) :=
                (Nat.add_sub_of_le hGe1).symm
              rw [hDecomp, nat_add_mod_self_left, nat_mod_eq_of_lt hSub] at hLHS
              rw [hLHS, Nat.add_zero] at hDecomp
              exact hDecomp
          have hEqFinal :
              Nat.mod (pow2W w - (u + 1)) (pow2W shA) = pow2W shA - r :=
            (nat_sub_eq_of_eq_add hA1.symm).symm
          rw [hEqFinal, nat_mod_eq_of_lt (Nat.sub_lt hVPos
            (by change 0 < r; rw [hR]; exact Nat.zero_lt_succ rk))]
      rw [hPowWMod, nat_add_mod_mod]
      cases hZModB : Nat.beq (Nat.mod (u + 1) (pow2W shA)) 0 with
      | true =>
        have hZMod : Nat.mod (u + 1) (pow2W shA) = 0 := nat_eq_of_beq hZModB
        rw [hZMod, Nat.sub_zero, nat_add_mod_self_right, hZMod]
      | false =>
        have hModL : Nat.mod (u + 1) (pow2W shA) ≤ pow2W shA :=
          Nat.le_of_lt (nat_mod_lt (u + 1) hVPos)
        have hModEq :
            Nat.mod ((u + 1) + (pow2W shA - Nat.mod (u + 1) (pow2W shA)))
              (pow2W shA) =
              Nat.mod (Nat.mod (u + 1) (pow2W shA) +
                (pow2W shA - Nat.mod (u + 1) (pow2W shA))) (pow2W shA) :=
          (nat_mod_add_mod _ _ _).symm
        rw [Nat.add_sub_of_le hModL, nat_mod_self] at hModEq
        exact hModEq
  have hOffModB : Nat.mod offA (pow2W shB) = 0 := by
    have hModDvd : Nat.mod (pow2W shA) (pow2W shB) = 0 := by
      rw [zde_pow_add_split shB shA hBLeA, Nat.mul_comm]
      exact nat_mul_mod_left (pow2W (shA - shB)) (pow2W shB)
    have hM := nat_mod_mod_of_dvd (a := offA) hModDvd
    rw [hOffModA, nat_zero_mod] at hM
    exact hM.symm
  have hTModB : Nat.mod alignedT (pow2W shB) = 0 := by
    have hHiMul :
        maskW w - (pow2W shB - 1) = (pow2W (w - shB) - 1) * pow2W shB := by
      have hSplit := zde_pow_add_split shB w hShBLe
      have hPosShB : 0 < pow2W shB := pow2W_pos shB
      have hPosWSub : 0 < pow2W (w - shB) := pow2W_pos (w - shB)
      have hDecomp : pow2W (w - shB) = (pow2W (w - shB) - 1) + 1 :=
        Eq.symm (Nat.sub_add_cancel hPosWSub)
      have hDist :
          pow2W w = (pow2W (w - shB) - 1) * pow2W shB + pow2W shB := by
        rw [hSplit, Nat.mul_comm (pow2W shB) (pow2W (w - shB))]
        have hMul : ((pow2W (w - shB) - 1) + 1) * pow2W shB =
            (pow2W (w - shB) - 1) * pow2W shB + pow2W shB := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [← hDecomp] at hMul
        exact hMul
      dsimp only [maskW]
      rw [hDist, Nat.add_sub_assoc hPosShB _, Nat.add_sub_cancel]
    have hZeroLand : Nat.land alignedT maskB = 0 := by
      dsimp only [alignedT]
      rw [hMaskBEq]
      apply eq_of_testBit_eq
      intro k
      rw [testBit_land, zero_testBit]
      cases Nat.lt_or_ge k shB with
      | inl hLt =>
        rw [testBit_land, hHiMul]
        have hPowEq : pow2W shB = Nat.pow 2 shB := rfl
        have hZeroBit :
            Nat.testBit ((pow2W (w - shB) - 1) * pow2W shB) k = false := by
          change
            Nat.testBit ((pow2W (w - shB) - 1) * HPow.hPow (2 : Nat) shB) k =
              false
          rw [← Nat.shiftLeft_eq]
          change
            Nat.testBit (Nat.shiftLeft (pow2W (w - shB) - 1) shB) k = false
          rw [testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hLt),
            Bool.false_and]
        rw [hZeroBit, Bool.and_false, Bool.false_and]
      | inr hGe =>
        have hPow : pow2W shB - 1 < Nat.pow 2 k :=
          Nat.lt_of_lt_of_le (Nat.sub_lt (pow2W_pos shB) (by decide))
            (nat_two_pow_le_of_le hGe)
        rw [testBit_eq_false_of_lt hPow, Bool.and_false]
    rw [← hZeroLand, hMaskBEq]
    exact Eq.symm (Anneal.NatBitwise.land_two_pow_sub_one_eq_mod alignedT shB)
  rw [hLandMaskB, hModSplit, ← nat_mod_add_mod, hOffModB, Nat.zero_add]
  exact hTModB

/-! ## 3. Userland Rule `specExtendSizeAddAligned` & Extensible Gate -/

private theorem zde_resolveFreezeOp_eq_of_nonFreeze (envFrz : Nat → Nat)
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

private theorem zde_checkNodeSafeOneStep_resolve (envFrz : Nat → Nat)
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

private theorem zde_isKnownSafe_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (safe : IdxTrie Nat) (nid : Nat) :
    isKnownSafe (resolveFreezeArena envFrz arena) safe nid =
      isKnownSafe arena safe nid := by
  dsimp only [isKnownSafe]
  cases idxTrieGet safe nid with
  | none => exact zde_checkNodeSafeOneStep_resolve envFrz arena safe nid
  | some st =>
    dsimp only
    cases Nat.beq st nid with
    | true => rfl
    | false => exact zde_checkNodeSafeOneStep_resolve envFrz arena safe nid

private theorem zde_checkCoreLit_resolve (envFrz : Nat → Nat)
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
        rw [zde_resolveFreezeOp_eq_of_nonFreeze envFrz d.op hNf, hTw]
        exact h

private theorem zde_getCoreUnOp_resolve (envFrz : Nat → Nat)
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

private theorem zde_getCoreBinOp_resolve (envFrz : Nat → Nat)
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

/-- Structural matcher for composite `DstLayout::extend` offset-alignment
node: `((base +_w ((!(base -_w 1)) &_w maskA)) +_w (t &_w !maskB)) &_w
maskB`. -/
@[expose] def matchExtendSumLhs (arena : IdxTrie CoreNode)
    (w shA shB lhs baseId tId oneId : Nat) : Bool :=
  let maskA := pow2W shA - 1
  let maskB := pow2W shB - 1
  match getCoreBinOp arena lhs with
  | none => false
  | some (opOuter, sumId, maskBOutId) =>
    CoreOp.beq opOuter (CoreOp.land w) &&
    checkCoreLit arena maskBOutId w maskB &&
    (match getCoreBinOp arena sumId with
    | none => false
    | some (opAdd, offId, alTId) =>
      CoreOp.beq opAdd (CoreOp.addWrap w) &&
      (match getCoreBinOp arena offId with
      | none => false
      | some (opOffAdd, bId, padId) =>
        CoreOp.beq opOffAdd (CoreOp.addWrap w) &&
        Nat.beq bId baseId &&
        (match getCoreBinOp arena padId with
        | none => false
        | some (opPad, notId, maskAId) =>
          CoreOp.beq opPad (CoreOp.land w) &&
          checkCoreLit arena maskAId w maskA &&
          (match getCoreUnOp arena notId with
          | none => false
          | some (opNot, subId) =>
            CoreOp.beq opNot (CoreOp.bitNot w) &&
            checkCoreBin1 arena subId (CoreOp.subWrap w) baseId oneId &&
            checkCoreLit arena oneId w 1 &&
            (match getCoreBinOp arena alTId with
            | none => false
            | some (opAlT, tArgId, notMaskBId) =>
              CoreOp.beq opAlT (CoreOp.land w) &&
              Nat.beq tArgId tId &&
              (match getCoreUnOp arena notMaskBId with
              | none => false
              | some (opNotB, maskBInId) =>
                CoreOp.beq opNotB (CoreOp.bitNot w) &&
                checkCoreLit arena maskBInId w maskB))))))

private theorem matchExtendSumLhs_eval (env : Nat → Nat)
    (arena : IdxTrie CoreNode) {w shA shB lhs baseId tId oneId : Nat}
    (h : matchExtendSumLhs arena w shA shB lhs baseId tId oneId = true) :
    evalCoreNode env arena lhs =
      evalCoreOp env (CoreOp.land w)
        [evalCoreOp env (CoreOp.addWrap w)
           [evalCoreOp env (CoreOp.addWrap w)
              [evalCoreNode env arena baseId,
               evalCoreOp env (CoreOp.land w)
                 [evalCoreOp env (CoreOp.bitNot w)
                    [evalCoreOp env (CoreOp.subWrap w)
                       [evalCoreNode env arena baseId, .ok (wordW w 1)]],
                  .ok (wordW w (pow2W shA - 1))]],
            evalCoreOp env (CoreOp.land w)
              [evalCoreNode env arena tId,
               evalCoreOp env (CoreOp.bitNot w)
                 [.ok (wordW w (pow2W shB - 1))]]],
         .ok (wordW w (pow2W shB - 1))] := by
  dsimp only [matchExtendSumLhs] at h
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOuter aaOut =>
      cases aaOut with
      | mk sumId maskBOutId =>
        rw [hOut] at h; dsimp only at h
        have hOpOuter := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hMaskBOut := checkCoreLit_eval env arena
          (bool_and_right (bool_and_left h))
        have hRem1 := bool_and_right h
        cases hSum : getCoreBinOp arena sumId with
        | none => rw [hSum] at hRem1; nomatch hRem1
        | some pSum =>
          cases pSum with
          | mk opAdd aaSum =>
            cases aaSum with
            | mk offId alTId =>
              rw [hSum] at hRem1; dsimp only at hRem1
              have hOpAdd := coreOp_eq_of_beq (bool_and_left hRem1)
              have hRem2 := bool_and_right hRem1
              cases hOff : getCoreBinOp arena offId with
              | none => rw [hOff] at hRem2; nomatch hRem2
              | some pOff =>
                cases pOff with
                | mk opOffAdd aaOff =>
                  cases aaOff with
                  | mk bId padId =>
                    rw [hOff] at hRem2; dsimp only at hRem2
                    have hOpOffAdd := coreOp_eq_of_beq
                      (bool_and_left (bool_and_left hRem2))
                    have hBId := nat_eq_of_beq
                      (bool_and_right (bool_and_left hRem2))
                    have hRem3 := bool_and_right hRem2
                    cases hPad : getCoreBinOp arena padId with
                    | none => rw [hPad] at hRem3; nomatch hRem3
                    | some pPad =>
                      cases pPad with
                      | mk opPad aaPad =>
                        cases aaPad with
                        | mk notId maskAId =>
                          rw [hPad] at hRem3; dsimp only at hRem3
                          have hOpPad := coreOp_eq_of_beq
                            (bool_and_left (bool_and_left hRem3))
                          have hMaskA := checkCoreLit_eval env arena
                            (bool_and_right (bool_and_left hRem3))
                          have hRem4 := bool_and_right hRem3
                          cases hNot : getCoreUnOp arena notId with
                          | none => rw [hNot] at hRem4; nomatch hRem4
                          | some pNot =>
                            cases pNot with
                            | mk opNot subId =>
                              rw [hNot] at hRem4; dsimp only at hRem4
                              have hRem5 := bool_and_right hRem4
                              have hc3 := bool_and_left hRem4
                              have hOne := checkCoreLit_eval env arena
                                (bool_and_right hc3)
                              have hc2 := bool_and_left hc3
                              have hSub := checkCoreBin1_eval env arena
                                (bool_and_right hc2)
                              have hOpNot := coreOp_eq_of_beq
                                (bool_and_left hc2)
                              cases hAl : getCoreBinOp arena alTId with
                              | none => rw [hAl] at hRem5; nomatch hRem5
                              | some pAl =>
                                cases pAl with
                                | mk opAlT aaAl =>
                                  cases aaAl with
                                  | mk tArgId notMaskBId =>
                                    rw [hAl] at hRem5; dsimp only at hRem5
                                    have hOpAlT := coreOp_eq_of_beq
                                      (bool_and_left (bool_and_left hRem5))
                                    have hTArg := nat_eq_of_beq
                                      (bool_and_right (bool_and_left hRem5))
                                    have hRem6 := bool_and_right hRem5
                                    cases hNotB :
                                        getCoreUnOp arena notMaskBId with
                                    | none => rw [hNotB] at hRem6; nomatch hRem6
                                    | some pNotB =>
                                      cases pNotB with
                                      | mk opNotB maskBInId =>
                                        rw [hNotB] at hRem6; dsimp only at hRem6
                                        have hOpNotB := coreOp_eq_of_beq
                                          (bool_and_left hRem6)
                                        have hMaskBIn := checkCoreLit_eval env
                                          arena (bool_and_right hRem6)
                                        rw [getCoreBinOp_eval env arena hOut,
                                          hOpOuter,
                                          getCoreBinOp_eval env arena hSum,
                                          hOpAdd,
                                          getCoreBinOp_eval env arena hOff,
                                          hOpOffAdd, hBId,
                                          getCoreBinOp_eval env arena hPad,
                                          hOpPad,
                                          getCoreUnOp_eval env arena hNot,
                                          hOpNot, hSub, hOne, hMaskA,
                                          getCoreBinOp_eval env arena hAl,
                                          hOpAlT, hTArg,
                                          getCoreUnOp_eval env arena hNotB,
                                          hOpNotB, hMaskBIn, hMaskBOut]

private theorem matchExtendSumLhs_resolve (envFrz : Nat → Nat)
    (arena : IdxTrie CoreNode) (w shA shB lhs baseId tId oneId : Nat)
    (h : matchExtendSumLhs arena w shA shB lhs baseId tId oneId = true) :
    matchExtendSumLhs (resolveFreezeArena envFrz arena)
      w shA shB lhs baseId tId oneId = true := by
  dsimp only [matchExtendSumLhs] at h
  dsimp only [matchExtendSumLhs]
  rw [zde_getCoreBinOp_resolve]
  cases hOut : getCoreBinOp arena lhs with
  | none => rw [hOut] at h; nomatch h
  | some pOut =>
    cases pOut with
    | mk opOuter aaOut =>
      cases aaOut with
      | mk sumId maskBOutId =>
        rw [hOut] at h; dsimp only at h
        have hOpOuter := coreOp_eq_of_beq (bool_and_left (bool_and_left h))
        have hMaskBOut := zde_checkCoreLit_resolve envFrz arena _ _ _
          (bool_and_right (bool_and_left h))
        have hRem1 := bool_and_right h
        dsimp only
        have hROut : resolveFreezeOp envFrz opOuter = CoreOp.land w := by
          rw [hOpOuter]
          exact zde_resolveFreezeOp_eq_of_nonFreeze envFrz (CoreOp.land w) rfl
        rw [hROut, coreOp_beq_refl, hMaskBOut, zde_getCoreBinOp_resolve]
        cases hSum : getCoreBinOp arena sumId with
        | none => rw [hSum] at hRem1; nomatch hRem1
        | some pSum =>
          cases pSum with
          | mk opAdd aaSum =>
            cases aaSum with
            | mk offId alTId =>
              rw [hSum] at hRem1; dsimp only at hRem1
              have hOpAdd := coreOp_eq_of_beq (bool_and_left hRem1)
              have hRem2 := bool_and_right hRem1
              have hRAdd :
                  resolveFreezeOp envFrz opAdd = CoreOp.addWrap w := by
                rw [hOpAdd]
                exact zde_resolveFreezeOp_eq_of_nonFreeze envFrz
                  (CoreOp.addWrap w) rfl
              dsimp only
              rw [hRAdd, coreOp_beq_refl, zde_getCoreBinOp_resolve]
              cases hOff : getCoreBinOp arena offId with
              | none => rw [hOff] at hRem2; nomatch hRem2
              | some pOff =>
                cases pOff with
                | mk opOffAdd aaOff =>
                  cases aaOff with
                  | mk bId padId =>
                    rw [hOff] at hRem2; dsimp only at hRem2
                    have hOpOffAdd := coreOp_eq_of_beq
                      (bool_and_left (bool_and_left hRem2))
                    have hBId := nat_eq_of_beq
                      (bool_and_right (bool_and_left hRem2))
                    have hRem3 := bool_and_right hRem2
                    have hROffAdd :
                        resolveFreezeOp envFrz opOffAdd = CoreOp.addWrap w := by
                      rw [hOpOffAdd]
                      exact zde_resolveFreezeOp_eq_of_nonFreeze envFrz
                        (CoreOp.addWrap w) rfl
                    dsimp only
                    rw [hROffAdd, hBId, coreOp_beq_refl, nat_beq_refl,
                      zde_getCoreBinOp_resolve]
                    cases hPad : getCoreBinOp arena padId with
                    | none => rw [hPad] at hRem3; nomatch hRem3
                    | some pPad =>
                      cases pPad with
                      | mk opPad aaPad =>
                        cases aaPad with
                        | mk notId maskAId =>
                          rw [hPad] at hRem3; dsimp only at hRem3
                          have hOpPad := coreOp_eq_of_beq
                            (bool_and_left (bool_and_left hRem3))
                          have hMaskA := zde_checkCoreLit_resolve envFrz arena
                            _ _ _ (bool_and_right (bool_and_left hRem3))
                          have hRem4 := bool_and_right hRem3
                          have hRPad :
                              resolveFreezeOp envFrz opPad = CoreOp.land w := by
                            rw [hOpPad]
                            exact zde_resolveFreezeOp_eq_of_nonFreeze envFrz
                              (CoreOp.land w) rfl
                          dsimp only
                          rw [hRPad, coreOp_beq_refl, hMaskA,
                            zde_getCoreUnOp_resolve]
                          cases hNot : getCoreUnOp arena notId with
                          | none => rw [hNot] at hRem4; nomatch hRem4
                          | some pNot =>
                            cases pNot with
                            | mk opNot subId =>
                              rw [hNot] at hRem4; dsimp only at hRem4
                              have hRem5 := bool_and_right hRem4
                              have hc3 := bool_and_left hRem4
                              have hOne := zde_checkCoreLit_resolve envFrz
                                arena _ _ _ (bool_and_right hc3)
                              have hc2 := bool_and_left hc3
                              have hSubChk := bool_and_right hc2
                              have hOpNot := coreOp_eq_of_beq
                                (bool_and_left hc2)
                              have hSub : checkCoreBin1
                                  (resolveFreezeArena envFrz arena) subId
                                  (CoreOp.subWrap w) baseId oneId = true := by
                                dsimp only [checkCoreBin1] at hSubChk
                                dsimp only [checkCoreBin1]
                                rw [zde_getCoreBinOp_resolve]
                                cases hB : getCoreBinOp arena subId with
                                | none => rw [hB] at hSubChk; nomatch hSubChk
                                | some u =>
                                  cases u with
                                  | mk op2 aa =>
                                    cases aa with
                                    | mk x0 x1 =>
                                      rw [hB] at hSubChk
                                      dsimp only at hSubChk
                                      dsimp only
                                      have hX1 := nat_eq_of_beq
                                        (bool_and_right hSubChk)
                                      have cc := bool_and_left hSubChk
                                      have hX0 := nat_eq_of_beq
                                        (bool_and_right cc)
                                      have hOp2 := coreOp_eq_of_beq
                                        (bool_and_left cc)
                                      rw [hOp2, hX0, hX1,
                                        zde_resolveFreezeOp_eq_of_nonFreeze
                                          envFrz (CoreOp.subWrap w) rfl,
                                        coreOp_beq_refl, nat_beq_refl,
                                        nat_beq_refl]
                                      rfl
                              have hRNot : resolveFreezeOp envFrz opNot =
                                  CoreOp.bitNot w := by
                                rw [hOpNot]
                                exact zde_resolveFreezeOp_eq_of_nonFreeze envFrz
                                  (CoreOp.bitNot w) rfl
                              dsimp only
                              rw [hRNot, coreOp_beq_refl, hSub, hOne,
                                zde_getCoreBinOp_resolve]
                              cases hAl : getCoreBinOp arena alTId with
                              | none => rw [hAl] at hRem5; nomatch hRem5
                              | some pAl =>
                                cases pAl with
                                | mk opAlT aaAl =>
                                  cases aaAl with
                                  | mk tArgId notMaskBId =>
                                    rw [hAl] at hRem5; dsimp only at hRem5
                                    have hOpAlT := coreOp_eq_of_beq
                                      (bool_and_left (bool_and_left hRem5))
                                    have hTArg := nat_eq_of_beq
                                      (bool_and_right (bool_and_left hRem5))
                                    have hRem6 := bool_and_right hRem5
                                    have hRAlT :
                                        resolveFreezeOp envFrz opAlT =
                                          CoreOp.land w := by
                                      rw [hOpAlT]
                                      exact zde_resolveFreezeOp_eq_of_nonFreeze
                                        envFrz (CoreOp.land w) rfl
                                    dsimp only
                                    rw [hRAlT, hTArg, coreOp_beq_refl,
                                      nat_beq_refl, zde_getCoreUnOp_resolve]
                                    cases hNotB :
                                        getCoreUnOp arena notMaskBId with
                                    | none => rw [hNotB] at hRem6; nomatch hRem6
                                    | some pNotB =>
                                      cases pNotB with
                                      | mk opNotB maskBInId =>
                                        rw [hNotB] at hRem6; dsimp only at hRem6
                                        have hOpNotB := coreOp_eq_of_beq
                                          (bool_and_left hRem6)
                                        have hMaskBIn :=
                                          zde_checkCoreLit_resolve
                                            envFrz arena _ _ _
                                            (bool_and_right hRem6)
                                        have hRNotB :
                                            resolveFreezeOp envFrz opNotB =
                                              CoreOp.bitNot w := by
                                          rw [hOpNotB]
                                          exact
                                            zde_resolveFreezeOp_eq_of_nonFreeze
                                              envFrz (CoreOp.bitNot w) rfl
                                        dsimp only
                                        rw [hRNotB, coreOp_beq_refl, hMaskBIn]
                                        rfl

/-- Width-parametric composite offset-alignment rule (`ruleId := 32`,
`.refines`): `((base +_w (!(base -_w 1) &_w (2 ^ shA - 1))) +_w
(t &_w !(2 ^ shB - 1))) &_w (2 ^ shB - 1) ⊑ 0` for `shB ≤ shA < w` and safe
`base, t`. Witness fields: `n0 = baseId`, `n1 = tId`, `n2 = oneId`,
`n3 = zeroId`, `imm0 = shA`, `imm1 = shB`. -/
@[expose] def specExtendSizeAddAligned : OpenRuleSpec CoreRuleWitness where
  ruleId := 32
  polarity := .refines
  check := fun arena _ safe lhs rhs cw =>
    Nat.ble cw.imm1 cw.imm0 &&
    Nat.blt cw.imm0 cw.w &&
    isKnownSafe arena safe cw.n0 &&
    isKnownSafe arena safe cw.n1 &&
    checkCoreLit arena cw.n3 cw.w 0 &&
    matchExtendSumLhs arena cw.w cw.imm0 cw.imm1 lhs cw.n0 cw.n1 cw.n2 &&
    Nat.beq rhs cw.n3

theorem specExtendSizeAddAligned_sound :
    OpenRuleSound CoreRuleWitness specExtendSizeAddAligned := by
  intro env arena _ safe lhs rhs cw _ hSafe hChk
  have hRhs := nat_eq_of_beq (bool_and_right hChk)
  have c4 := bool_and_left hChk
  have hLhs := matchExtendSumLhs_eval env arena (bool_and_right c4)
  have c3 := bool_and_left c4
  have hLit0 := checkCoreLit_eval env arena (bool_and_right c3)
  have c2 := bool_and_left c3
  have hSt := isKnownSafe_sound env arena hSafe (bool_and_right c2)
  have c1 := bool_and_left c2
  have hSb := isKnownSafe_sound env arena hSafe (bool_and_right c1)
  have c0 := bool_and_left c1
  have hShALt := (nat_blt_iff cw.imm0 cw.w).1 (bool_and_right c0)
  have hBLeA := (nat_ble_iff cw.imm1 cw.imm0).1 (bool_and_left c0)
  dsimp only [specExtendSizeAddAligned, ValOutcome.evalRel]
  rw [hRhs, hLhs, hLit0]
  cases hBase : evalCoreNode env arena cw.n0 with
  | trap _ => rw [hBase] at hSb; exact False.elim hSb
  | immediateUB => rw [hBase] at hSb; exact False.elim hSb
  | poison =>
    cases hT : evalCoreNode env arena cw.n1 with
    | trap _ => rw [hT] at hSt; exact False.elim hSt
    | immediateUB => rw [hT] at hSt; exact False.elim hSt
    | poison => exact True.intro
    | ok _ => exact True.intro
  | ok vb =>
    cases hT : evalCoreNode env arena cw.n1 with
    | trap _ => rw [hT] at hSt; exact False.elim hSt
    | immediateUB => rw [hT] at hSt; exact False.elim hSt
    | poison => exact True.intro
    | ok vt =>
      dsimp only [evalCoreOp, CoreOp.land, CoreOp.addWrap, CoreOp.bitNot,
        CoreOp.subWrap, evalBitOpW, withArg1, withArg2, evalUnaryW, evalBinaryW,
        ValOutcome.seq2, ValOutcome.bind, evalArithAtomW, ValOutcome.Refines]
      have hMaskSelf :
          wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.w + wordW cw.w vb -
            wordW cw.w 1)) =
            maskW cw.w -
              wordW cw.w (pow2W cw.w + wordW cw.w vb - wordW cw.w 1) :=
        wordW_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt (pow2W_pos cw.w) (by decide)))
      have hNotMaskBSelf :
          wordW cw.w (maskW cw.w - wordW cw.w (pow2W cw.imm1 - 1)) =
            maskW cw.w - wordW cw.w (pow2W cw.imm1 - 1) :=
        wordW_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt (pow2W_pos cw.w) (by decide)))
      have hPadLt :
          Nat.land (maskW cw.w - wordW cw.w (pow2W cw.w + wordW cw.w vb -
            wordW cw.w 1)) (wordW cw.w (pow2W cw.imm0 - 1)) < pow2W cw.w :=
        Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right _ _)
          (wordW_lt cw.w _)
      have hAlTLt :
          Nat.land (wordW cw.w vt)
            (maskW cw.w - wordW cw.w (pow2W cw.imm1 - 1)) < pow2W cw.w :=
        Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_left _ _)
          (wordW_lt cw.w _)
      repeat rw [wordW_idem]
      rw [hMaskSelf, hNotMaskBSelf, wordW_of_lt hPadLt, wordW_of_lt hAlTLt,
        wordW_of_lt (pow2W_pos cw.w)]
      exact zde_extend_aligned_sum_mask_zero hBLeA hShALt

theorem specExtendSizeAddAligned_oraclePreserving :
    OraclePreservingSpec specExtendSizeAddAligned := by
  intro envFrz arena _ safe lhs rhs cw h
  dsimp only [specExtendSizeAddAligned] at h
  dsimp only [specExtendSizeAddAligned]
  have c4 := bool_and_left h
  have c3 := bool_and_left c4
  have c2 := bool_and_left c3
  have c1 := bool_and_left c2
  have c0 := bool_and_left c1
  have hAnd : ∀ {a b : Bool}, a = true → b = true → (a && b) = true := by
    intro a b ha hb; rw [ha, hb]; rfl
  refine hAnd (hAnd (hAnd (hAnd (hAnd (hAnd (bool_and_left c0)
    (bool_and_right c0))
    (by rw [zde_isKnownSafe_resolve]; exact bool_and_right c1))
    (by rw [zde_isKnownSafe_resolve]; exact bool_and_right c2))
    (zde_checkCoreLit_resolve envFrz arena _ _ _ (bool_and_right c3)))
    (matchExtendSumLhs_resolve envFrz arena _ _ _ _ _ _ _
      (bool_and_right c4)))
    (bool_and_right h)

/-- Extended rule pack prepending `specExtendSizeAddAligned`. -/
@[expose] def dstExtendRuleSpecs : List (OpenRuleSpec CoreRuleWitness) :=
  specExtendSizeAddAligned :: coreFreezeRuleSpecs

theorem dstExtendRuleSpecs_sound : OpenSpecsSound dstExtendRuleSpecs :=
  ⟨specExtendSizeAddAligned_sound, coreFreezeRulePack.sound⟩

theorem dstExtendRuleSpecs_oraclePreserving :
    AllOraclePreserving dstExtendRuleSpecs :=
  ⟨specExtendSizeAddAligned_oraclePreserving,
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

/-- Synthetic straight-line `Trusted.MirAst.Body` modeling the offset + aligned
trailing-offset sum
`((base +_w (!(base -_w 1) &_w 7)) +_w (trailing_off &_w !3)) &_w 3`.
Fixed at alignments `(8, 4)`; not a captured `rustc` MIR body for
`DstLayout::extend`. -/
@[expose] def dstExtendOffsetCheckBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u, u, u, u, u, u]
  , identity := "anneal::synthetic::dst_extend_offset_aligned_4"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩
                (.binaryOp .sub (.copy ⟨1, []⟩) (zdeUsizeConst 1))
            , .assign ⟨4, []⟩ (.unaryOp .not (.move ⟨3, []⟩))
            , .assign ⟨5, []⟩
                (.binaryOp .bitAnd (.move ⟨4, []⟩) (zdeUsizeConst 7))
            , .assign ⟨6, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (.move ⟨5, []⟩))
            , .assign ⟨7, []⟩ (.unaryOp .not (zdeUsizeConst 3))
            , .assign ⟨8, []⟩
                (.binaryOp .bitAnd (.copy ⟨2, []⟩) (.move ⟨7, []⟩))
            , .assign ⟨9, []⟩
                (.binaryOp .add (.move ⟨6, []⟩) (.move ⟨8, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨9, []⟩) (zdeUsizeConst 3)) ]
        , terminator := .return_
        , cleanup := false } ] }

@[expose] def dstExtendLowered : LoweredMirCore :=
  match lowerMirBodyToCore .isize dstExtendOffsetCheckBody with
  | some l => l
  | none => { width := 64, arena := .leaf, nextId := 0, retNode := 0 }

theorem dstExtendLowered_eq :
    lowerMirBodyToCore .isize dstExtendOffsetCheckBody =
      some dstExtendLowered :=
  rfl

@[expose] def dstExtendOptNodes : List CoreNode :=
  [ { op := CoreOp.lit 64 0, args := [] } ]

@[expose] def dstExtendFullArena : IdxTrie CoreNode :=
  extendArenaWithOpt dstExtendLowered dstExtendOptNodes

@[expose] def dstExtendSteps : BinSeq (Nat × OpenStep CoreRuleWitness) :=
  .branch
    (.branch (.single (0, .markSafe 0)) (.single (1, .markSafe 1)))
    (.single (2, .applyRule 32 13 14
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 14, imm0 := 3, imm1 := 2 }))

theorem dstExtend_refines_check :
    verifyOpenDagGoal dstExtendRuleSpecs dstExtendFullArena
      (buildCoreCtxTrie (certifiedFactList
        ([] : List (CertifiedPureLiftFact dstExtendFullArena
          (fun _ _ => True)))))
      dstExtendSteps dstExtendLowered.retNode 14 .refines = true :=
  rfl

private theorem zde_lt_cases_14 {n : Nat} (h : n < 14) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
    n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by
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
      (Or.inr (Or.inl rfl)))))))))
  | succ n10 => cases n10 with
  | zero =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl rfl))))))))))
  | succ n11 => cases n11 with
  | zero =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  | succ n12 => cases n12 with
  | zero =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  | succ n13 => cases n13 with
  | zero =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))
  | succ k =>
    have hGe : 14 ≤ k + 14 :=
      Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
              (Nat.zero_le k))))))))))))))
    exact False.elim (Nat.not_lt_of_ge hGe h)

private theorem dstExtend_allNodesOk (env envFrz : Nat → Nat) :
    AllNodesOkBelow env envFrz dstExtendFullArena dstExtendLowered.nextId := by
  intro nid hLt
  have h0 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 0 =
      .ok (wordW 64 (env 0)) := rfl
  have h1 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 1 =
      .ok (wordW 64 (env 1)) := rfl
  have h2 :
      evalCoreNodeWithOracle env envFrz dstExtendFullArena 2 = .ok 1 := rfl
  have h3Ok : ∃ v, evalCoreNodeWithOracle env envFrz dstExtendFullArena 3 =
      .ok v := by
    have h3 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 3 =
        evalCoreOpWithOracle env envFrz (CoreOp.subWrap 64)
          [evalCoreNodeWithOracle env envFrz dstExtendFullArena 0,
           evalCoreNodeWithOracle env envFrz dstExtendFullArena 2] := rfl
    rw [h3, h0, h2]; exact ⟨_, rfl⟩
  have h4Ok : ∃ v, evalCoreNodeWithOracle env envFrz dstExtendFullArena 4 =
      .ok v := by
    let ⟨v3, hv3⟩ := h3Ok
    have h4 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 4 =
        evalCoreOpWithOracle env envFrz (CoreOp.bitNot 64)
          [evalCoreNodeWithOracle env envFrz dstExtendFullArena 3] := rfl
    rw [h4, hv3]; exact ⟨_, rfl⟩
  have h5 :
      evalCoreNodeWithOracle env envFrz dstExtendFullArena 5 = .ok 7 := rfl
  have h6Ok : ∃ v, evalCoreNodeWithOracle env envFrz dstExtendFullArena 6 =
      .ok v := by
    let ⟨v4, hv4⟩ := h4Ok
    have h6 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 6 =
        evalCoreOpWithOracle env envFrz (CoreOp.land 64)
          [evalCoreNodeWithOracle env envFrz dstExtendFullArena 4,
           evalCoreNodeWithOracle env envFrz dstExtendFullArena 5] := rfl
    rw [h6, hv4, h5]; exact ⟨_, rfl⟩
  have h7Ok : ∃ v, evalCoreNodeWithOracle env envFrz dstExtendFullArena 7 =
      .ok v := by
    let ⟨v6, hv6⟩ := h6Ok
    have h7 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 7 =
        evalCoreOpWithOracle env envFrz (CoreOp.addWrap 64)
          [evalCoreNodeWithOracle env envFrz dstExtendFullArena 0,
           evalCoreNodeWithOracle env envFrz dstExtendFullArena 6] := rfl
    rw [h7, h0, hv6]; exact ⟨_, rfl⟩
  have h8 :
      evalCoreNodeWithOracle env envFrz dstExtendFullArena 8 = .ok 3 := rfl
  have h9Ok : ∃ v, evalCoreNodeWithOracle env envFrz dstExtendFullArena 9 =
      .ok v := by
    have h9 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 9 =
        evalCoreOpWithOracle env envFrz (CoreOp.bitNot 64)
          [evalCoreNodeWithOracle env envFrz dstExtendFullArena 8] := rfl
    rw [h9, h8]; exact ⟨_, rfl⟩
  have h10Ok : ∃ v, evalCoreNodeWithOracle env envFrz dstExtendFullArena 10 =
      .ok v := by
    let ⟨v9, hv9⟩ := h9Ok
    have h10 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 10 =
        evalCoreOpWithOracle env envFrz (CoreOp.land 64)
          [evalCoreNodeWithOracle env envFrz dstExtendFullArena 1,
           evalCoreNodeWithOracle env envFrz dstExtendFullArena 9] := rfl
    rw [h10, h1, hv9]; exact ⟨_, rfl⟩
  have h11Ok : ∃ v, evalCoreNodeWithOracle env envFrz dstExtendFullArena 11 =
      .ok v := by
    let ⟨v7, hv7⟩ := h7Ok
    let ⟨v10, hv10⟩ := h10Ok
    have h11 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 11 =
        evalCoreOpWithOracle env envFrz (CoreOp.addWrap 64)
          [evalCoreNodeWithOracle env envFrz dstExtendFullArena 7,
           evalCoreNodeWithOracle env envFrz dstExtendFullArena 10] := rfl
    rw [h11, hv7, hv10]; exact ⟨_, rfl⟩
  have h12 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 12 = .ok 3 :=
    rfl
  have h13Ok : ∃ v, evalCoreNodeWithOracle env envFrz dstExtendFullArena 13 =
      .ok v := by
    let ⟨v11, hv11⟩ := h11Ok
    have h13 : evalCoreNodeWithOracle env envFrz dstExtendFullArena 13 =
        evalCoreOpWithOracle env envFrz (CoreOp.land 64)
          [evalCoreNodeWithOracle env envFrz dstExtendFullArena 11,
           evalCoreNodeWithOracle env envFrz dstExtendFullArena 12] := rfl
    rw [h13, hv11, h12]; exact ⟨_, rfl⟩
  cases zde_lt_cases_14 hLt with
  | inl h => rw [h, h0]; exact ⟨_, rfl⟩
  | inr r1 => cases r1 with
  | inl h => rw [h, h1]; exact ⟨_, rfl⟩
  | inr r2 => cases r2 with
  | inl h => rw [h, h2]; exact ⟨_, rfl⟩
  | inr r3 => cases r3 with
  | inl h => rw [h]; exact h3Ok
  | inr r4 => cases r4 with
  | inl h => rw [h]; exact h4Ok
  | inr r5 => cases r5 with
  | inl h => rw [h, h5]; exact ⟨_, rfl⟩
  | inr r6 => cases r6 with
  | inl h => rw [h]; exact h6Ok
  | inr r7 => cases r7 with
  | inl h => rw [h]; exact h7Ok
  | inr r8 => cases r8 with
  | inl h => rw [h, h8]; exact ⟨_, rfl⟩
  | inr r9 => cases r9 with
  | inl h => rw [h]; exact h9Ok
  | inr r10 => cases r10 with
  | inl h => rw [h]; exact h10Ok
  | inr r11 => cases r11 with
  | inl h => rw [h]; exact h11Ok
  | inr r12 => cases r12 with
  | inl h => rw [h, h12]; exact ⟨_, rfl⟩
  | inr h => rw [h]; exact h13Ok

/-- **Synthetic MIR Composite Offset Alignment Theorem:**
For arbitrary 64-bit `base` and `trailing_offset`,
`((base + padding_needed_for(base, 8)) + (trailing_offset & !3)) & 3 == 0`
under `Anneal.MirWp.Returns`. -/
theorem zc_mir_dst_extend_composite_offset_8_4 (env : Nat → Nat) :
    Anneal.MirWp.Returns dstExtendOffsetCheckBody
      (mirScalarArgs .isize 2 env) (mirScalarOfNat .isize 0) := by
  let ⟨v, hOpt, hRet⟩ := ext_mir_capture_refines_gate dstExtendRuleSpecs
    dstExtendRuleSpecs_sound dstExtendRuleSpecs_oraclePreserving .isize
    dstExtendOffsetCheckBody dstExtendLowered dstExtendOptNodes
    (fun _ _ => True) [] dstExtendSteps 14 dstExtendLowered_eq (by decide)
    dstExtend_refines_check env env True.intro
    (dstExtend_allNodesOk env env)
  have hTgt : evalCoreNodeWithOracle env env dstExtendFullArena 14 =
      .ok 0 := rfl
  change evalCoreNodeWithOracle env env
      (extendArenaWithOpt dstExtendLowered dstExtendOptNodes) 14 = .ok 0 at hTgt
  rw [hTgt] at hOpt
  injection hOpt with hV
  rw [← hV] at hRet
  exact hRet

/-- Negative MIR control: omitting inter-field padding on `base = 1` leaves
`(1 + (4 & !3)) & 3 = 1 ≠ 0`. -/
@[expose] def dstExtendMissingPadBugBody : Body :=
  let u := MirTy.int .isize false
  { argumentCount := 2
  , locals := [u, u, u, u, u, u]
  , identity := "anneal::canary::dst_extend_missing_pad_neg"
  , basicBlocks :=
      [ { statements :=
            [ .assign ⟨3, []⟩ (.unaryOp .not (zdeUsizeConst 3))
            , .assign ⟨4, []⟩
                (.binaryOp .bitAnd (.copy ⟨2, []⟩) (.move ⟨3, []⟩))
            , .assign ⟨5, []⟩
                (.binaryOp .add (.copy ⟨1, []⟩) (.move ⟨4, []⟩))
            , .assign ⟨0, []⟩
                (.binaryOp .bitAnd (.move ⟨5, []⟩) (zdeUsizeConst 3)) ]
        , terminator := .return_
        , cleanup := false } ] }

theorem zc_mir_dst_extend_unaligned_counterexample :
    ¬ Anneal.MirWp.Returns dstExtendMissingPadBugBody
        [mirScalarOfNat .isize 1, mirScalarOfNat .isize 4]
        (mirScalarOfNat .isize 0) := by
  intro h0
  have hRun :
      Anneal.MirWp.Runs dstExtendMissingPadBugBody 8
        [mirScalarOfNat .isize 1, mirScalarOfNat .isize 4]
        (mirScalarOfNat .isize 1) :=
    rfl
  have h10 := Anneal.MirWp.run_result_unique hRun h0
  nomatch h10

/-- `specExtendSizeAddAligned` fails closed on unsafe `trapAlways` operands,
inverted shift orders (`shB = 3 > shA = 2`), and out-of-range shifts
(`shA = 64` at `w = 64`), and does not collide with `coreFreezeRuleSpecs`. -/
theorem specExtendSizeAddAligned_fail_closed_neg :
    let mkArena := fun op0 op1 maskALit maskBLit =>
      idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
        (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet (idxTrieSet
          (idxTrieSet (idxTrieSet .leaf
            0 op0)
            1 op1)
            2 { op := CoreOp.lit 64 1, args := [] })
            3 { op := CoreOp.subWrap 64, args := [0, 2] })
            4 { op := CoreOp.bitNot 64, args := [3] })
            5 { op := CoreOp.lit 64 maskALit, args := [] })
            6 { op := CoreOp.land 64, args := [4, 5] })
            7 { op := CoreOp.addWrap 64, args := [0, 6] })
            8 { op := CoreOp.lit 64 maskBLit, args := [] })
            9 { op := CoreOp.bitNot 64, args := [8] })
            10 { op := CoreOp.land 64, args := [1, 9] })
            11 { op := CoreOp.addWrap 64, args := [7, 10] })
            12 { op := CoreOp.lit 64 0, args := [] })
            13 { op := CoreOp.land 64, args := [11, 8] }
    let trapArena := mkArena
      { op := CoreOp.trapAlways 64 0, args := [] }
      { op := CoreOp.var 64 1, args := [] } 7 3
    let badOrderArena := mkArena
      { op := CoreOp.var 64 0, args := [] }
      { op := CoreOp.var 64 1, args := [] } 3 7
    let outOfRangeArena := mkArena
      { op := CoreOp.var 64 0, args := [] }
      { op := CoreOp.var 64 1, args := [] } (pow2W 64 - 1) 7
    let safeBoth := idxTrieSet (idxTrieSet .leaf 0 0) 1 0
    coreFreezeRuleSpecs.any (fun s => Nat.beq s.ruleId 32) = false ∧
    matchExtendSumLhs trapArena 64 3 2 13 0 1 2 = true ∧
    specExtendSizeAddAligned.check trapArena .leaf (idxTrieSet .leaf 1 0) 13 12
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 12, imm0 := 3, imm1 := 2 } =
      false ∧
    specExtendSizeAddAligned.check trapArena .leaf safeBoth 13 12
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 12, imm0 := 3, imm1 := 2 } =
      true ∧
    matchExtendSumLhs badOrderArena 64 2 3 13 0 1 2 = true ∧
    specExtendSizeAddAligned.check badOrderArena .leaf safeBoth 13 12
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 12, imm0 := 2, imm1 := 3 } =
      false ∧
    matchExtendSumLhs outOfRangeArena 64 64 3 13 0 1 2 = true ∧
    specExtendSizeAddAligned.check outOfRangeArena .leaf safeBoth 13 12
      { w := 64, n0 := 0, n1 := 1, n2 := 2, n3 := 12, imm0 := 64, imm1 := 3 } =
      false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyDstExtend

end
