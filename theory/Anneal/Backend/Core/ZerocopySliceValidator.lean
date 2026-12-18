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
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.Backend.Core.OpTag

public section

/-!
# Finite-Width Slice-DST Validator Bounds
(`Anneal.Backend.Core.ZerocopySliceValidator`)

Zero-TCB Pass-1 `[hand-transcribed model]` proving finite-`w`-bit
(checked-arithmetic, overflow-aware) counterparts of five Kani harnesses from
`google/zerocopy` (`491825bcdbd10e1357c10658819c148da26a9cdd`):

1. **`slice_dst_validator_selected_size_fits`
   (`zerocopy/src/layout.rs:4563-4605`):** Exact finite-width identity showing
   `size_base + (max_rounded_bytes - round_down(max_slice - trailing, 2^sh))`
   equals `slice_dst_size_for_trailing_bytes(trailing)` (with zero intermediate
   overflow) and satisfies `object_size ≤ bytes_len`.
2. **`slice_dst_validator_rejects_larger_trailing_size`
   (`zerocopy/src/layout.rs:4609-4622`):** Maximality of `max_trailing_bytes`:
   any `larger > max_trailing_bytes(bytes_len)` whose `slice_dst_size` does not
   overflow yields `object_size > bytes_len`.
3. **`slice_formula_contains_trailing_slice`
   (`zerocopy/src/layout.rs:4625-4642`):** Whenever `size_base + size_phase ≥
   offset` and `slice_dst_size_for_trailing_bytes` succeeds, `offset +
   trailing_size` does not overflow and is `≤ object_size`.
4. **`finalized_slice_formula_is_aligned`
   (`zerocopy/src/layout.rs:4645-4659`):** Whenever `outer_sh ≤ inner_sh` and
   `size_base & (2^outer_sh - 1) = 0`, any non-overflowing `object_size`
   satisfies `object_size & (2^outer_sh - 1) = 0`.
5. **`size_offset_eq_add` & `size_formula_bounds_size_offset`
   (`zerocopy/src/layout.rs:217-234`, `4726-4741`, `#[cfg(kani_slow)]`):**
   Proves the disjoint-bit OR `round_down(size_base, 2^sh) | size_phase` equals
   `round_down(size_base, 2^sh) + size_phase`, and proves `size_offset +
   trailing_size` does not overflow and is `≤ object_size`.

Gap & Scope: All theorems verify finite-`w`-bit (`pow2W w`) checked-arithmetic
models hand-transcribed from `zerocopy@491825bc` (extending fixed-width Kani
harnesses to arbitrary word width `w : Nat`); live Rust MIR capture is not
modeled here. Intentionally excluded from `Anneal.Backend.Core` umbrella so
parallel `Anneal.Backend.Core.*` PRs merge without shared-file conflicts.
-/

namespace Anneal.Backend.Core.ZerocopySliceValidator

open Anneal.InitLemmas Anneal.NatBitwise Anneal.Backend.Core

/-! ## 1. Finite-`w`-Bit Checked Arithmetic & Layout Primitives -/

/-- Checked `w`-bit unsigned addition (`usize::checked_add`). -/
@[expose] def checkedAddW (w a b : Nat) : Option Nat :=
  if Nat.blt (a + b) (pow2W w) then some (a + b) else none

/-- Checked `w`-bit unsigned subtraction (`usize::checked_sub`). -/
@[expose] def checkedSubW (a b : Nat) : Option Nat :=
  if Nat.ble b a then some (a - b) else none

/-- Power-of-two round-down `x & !(2^sh - 1)` at width `w`
(`util::round_down_to_next_multiple_of_alignment`, `util/mod.rs:237`). -/
@[expose] def roundDownW (w sh x : Nat) : Nat :=
  Nat.land x (maskW w - (pow2W sh - 1))

/-- Padding needed to round `x` up to a multiple of `2^sh`
(`util::padding_needed_for`, `util/mod.rs:169`). -/
@[expose] def paddingNeededFor (sh x : Nat) : Nat :=
  let r := Nat.mod x (pow2W sh)
  if Nat.beq r 0 then 0 else pow2W sh - r

/-- Finite-`w`-bit model of `TrailingSliceLayout::size_offset`
(`zerocopy/src/layout.rs:221-234`): `round_down(size_base, 2^sh) | size_phase`.
-/
@[expose] def sizeOffsetW (w sh sizeBase sizePhase : Nat) : Nat :=
  Nat.lor (roundDownW w sh sizeBase) sizePhase

/-- Finite-`w`-bit model of `TrailingSliceLayout::max_trailing_bytes`
(`zerocopy/src/layout.rs:246-261`, `proofs::max_trailing_bytes` at
`4065-4072`). -/
@[expose] def maxTrailingBytesW (w sh sizeBase sizePhase availBytes : Nat) :
    Option Nat :=
  match checkedSubW availBytes sizeBase with
  | none => none
  | some rem => checkedSubW (roundDownW w sh rem) sizePhase

/-- Finite-`w`-bit model of `proofs::slice_dst_size_for_trailing_bytes`
(`zerocopy/src/layout.rs:4035-4045`). -/
@[expose] def sliceDstSizeForTrailingW
    (w sh sizeBase sizePhase trailing : Nat) : Option Nat :=
  match checkedAddW w sizePhase trailing with
  | none => none
  | some unrounded =>
    match checkedAddW w unrounded (paddingNeededFor sh unrounded) with
    | none => none
    | some rounded => checkedAddW w sizeBase rounded

/-! ## 2. Exact Bitwise / Arithmetic Bridges -/

private theorem zsv_ite_true {α : Sort u} {t e : α} :
    (if true = true then t else e) = t := rfl

private theorem zsv_ite_false {α : Sort u} {t e : α} :
    (if false = true then t else e) = e := rfl

private theorem zsv_checkedAddW_eq_some_iff {w a b r : Nat} :
    checkedAddW w a b = some r ↔ a + b < pow2W w ∧ r = a + b := by
  dsimp only [checkedAddW]
  cases Nat.lt_or_ge (a + b) (pow2W w) with
  | inl hLt =>
    rw [nat_blt_true hLt, zsv_ite_true]
    constructor
    · intro h; injection h with hEq; exact ⟨hLt, hEq.symm⟩
    · intro h; rw [h.2]
  | inr hGe =>
    rw [nat_blt_false hGe, zsv_ite_false]
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_of_ge hGe h.1)

private theorem zsv_checkedSubW_eq_some_iff {a b r : Nat} :
    checkedSubW a b = some r ↔ b ≤ a ∧ r = a - b := by
  dsimp only [checkedSubW]
  cases Nat.lt_or_ge a b with
  | inl hLt =>
    have hBle : Nat.ble b a = false := by
      cases h : Nat.ble b a with
      | false => rfl
      | true =>
        exact False.elim (Nat.not_lt_of_ge ((nat_ble_iff b a).1 h) hLt)
    rw [hBle, zsv_ite_false]
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_of_ge h.1 hLt)
  | inr hGe =>
    rw [(nat_ble_iff b a).2 hGe, zsv_ite_true]
    constructor
    · intro h; injection h with hEq; exact ⟨hGe, hEq.symm⟩
    · intro h; rw [h.2]

private theorem zsv_pow2_add_split {sh w : Nat} (h : sh ≤ w) :
    pow2W w = pow2W sh * pow2W (w - sh) := by
  have hSum : sh + (w - sh) = w := Nat.add_sub_of_le h
  have hPow := nat_pow_add 2 sh (w - sh)
  rw [hSum] at hPow
  exact hPow

private theorem zsv_hiMask_testBit {sh w i : Nat} (hSh : sh ≤ w) :
    (maskW w - (pow2W sh - 1)).testBit i =
      (decide (sh ≤ i) && decide (i < w)) := by
  have hSplit := zsv_pow2_add_split hSh
  have hPosSh := pow2W_pos sh
  have hPosSub := pow2W_pos (w - sh)
  have hHiMul :
      maskW w - (pow2W sh - 1) = (pow2W (w - sh) - 1) * pow2W sh := by
    have hDec : pow2W (w - sh) = (pow2W (w - sh) - 1) + 1 :=
      (Nat.sub_add_cancel hPosSub).symm
    have hDist :
        pow2W w = (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
      rw [hSplit, Nat.mul_comm (pow2W sh) (pow2W (w - sh))]
      have hM : ((pow2W (w - sh) - 1) + 1) * pow2W sh =
          (pow2W (w - sh) - 1) * pow2W sh + pow2W sh := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [← hDec] at hM
      exact hM
    dsimp only [maskW]
    rw [hDist, Nat.add_sub_assoc hPosSh, Nat.add_sub_cancel]
  rw [hHiMul]
  have hSl : (pow2W (w - sh) - 1) * pow2W sh =
      Nat.shiftLeft (pow2W (w - sh) - 1) sh :=
    (Nat.shiftLeft_eq (pow2W (w - sh) - 1) sh).symm
  rw [hSl, testBit_shiftLeft]
  cases Nat.lt_or_ge i sh with
  | inl hLt =>
    rw [decide_eq_false (Nat.not_le_of_gt hLt), Bool.false_and, Bool.false_and]
  | inr hGe =>
    rw [decide_eq_true hGe, Bool.true_and, Bool.true_and]
    have hm : (pow2W (w - sh) - 1).testBit (i - sh) =
        decide (i - sh < w - sh) :=
      testBit_two_pow_sub_one (w - sh) (i - sh)
    rw [hm]
    cases Nat.lt_or_ge i w with
    | inl hiW =>
      have hSubLt : i - sh < w - sh := by
        have h1 : sh + (i - sh) < sh + (w - sh) := by
          rw [Nat.add_sub_of_le hGe, Nat.add_sub_of_le hSh]; exact hiW
        cases Nat.lt_or_ge (i - sh) (w - sh) with
        | inl h => exact h
        | inr hG =>
          exact False.elim (Nat.not_lt_of_ge (Nat.add_le_add_left hG sh) h1)
      rw [decide_eq_true hSubLt, decide_eq_true hiW]
    | inr hiGe =>
      have hSubGe : w - sh ≤ i - sh := Nat.sub_le_sub_right hiGe sh
      rw [decide_eq_false (Nat.not_lt_of_ge hSubGe),
          decide_eq_false (Nat.not_lt_of_ge hiGe)]

/-- For `x < 2^w` and `sh ≤ w`, `roundDownW w sh x + (x % 2^sh) = x` and
`roundDownW w sh x = x - (x % 2^sh)`. -/
theorem roundDownW_add_mod {w sh x : Nat} (hSh : sh ≤ w)
    (hx : x < pow2W w) :
    roundDownW w sh x + Nat.mod x (pow2W sh) = x := by
  let hi := roundDownW w sh x
  let lo := Nat.mod x (pow2W sh)
  have hDisj : Nat.land hi lo = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, zero_testBit]
    dsimp only [hi, lo, roundDownW]
    rw [testBit_land, zsv_hiMask_testBit hSh]
    have hModBit : (Nat.mod x (pow2W sh)).testBit i =
        (decide (i < sh) && x.testBit i) :=
      testBit_mod_two_pow x sh i
    rw [hModBit]
    cases Nat.lt_or_ge i sh with
    | inl hLt =>
      rw [decide_eq_false (Nat.not_le_of_gt hLt), Bool.false_and,
          Bool.and_false, Bool.false_and]
    | inr hGe =>
      rw [decide_eq_false (Nat.not_lt_of_ge hGe), Bool.false_and,
          Bool.and_false]
  have hLor : Nat.lor hi lo = x := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_lor]
    dsimp only [hi, lo, roundDownW]
    rw [testBit_land, zsv_hiMask_testBit hSh]
    have hModBit : (Nat.mod x (pow2W sh)).testBit i =
        (decide (i < sh) && x.testBit i) :=
      testBit_mod_two_pow x sh i
    rw [hModBit]
    cases Nat.lt_or_ge i w with
    | inr hGeW =>
      have hx0 : x.testBit i = false :=
        testBit_eq_false_of_lt
          (Nat.lt_of_lt_of_le hx
            (Nat.pow_le_pow_right (by decide : 0 < 2) hGeW))
      rw [hx0, Bool.false_and, Bool.and_false, Bool.false_or]
    | inl hLtW =>
      rw [decide_eq_true hLtW, Bool.and_true]
      cases Nat.lt_or_ge i sh with
      | inl hLtS =>
        rw [decide_eq_false (Nat.not_le_of_gt hLtS), decide_eq_true hLtS,
            Bool.and_false, Bool.true_and, Bool.false_or]
      | inr hGeS =>
        rw [decide_eq_true hGeS, decide_eq_false (Nat.not_lt_of_ge hGeS),
            Bool.and_true, Bool.false_and, Bool.or_false]
  have hSum := lor_add_land hi lo
  rw [hLor, hDisj, Nat.add_zero] at hSum
  exact hSum.symm

theorem roundDownW_eq_sub_mod {w sh x : Nat} (hSh : sh ≤ w)
    (hx : x < pow2W w) :
    roundDownW w sh x = x - Nat.mod x (pow2W sh) := by
  have h := roundDownW_add_mod hSh hx
  have hSub := congrArg (fun z => z - Nat.mod x (pow2W sh)) h
  rw [Nat.add_sub_cancel] at hSub
  exact hSub

theorem roundDownW_le {w sh x : Nat} (hSh : sh ≤ w) (hx : x < pow2W w) :
    roundDownW w sh x ≤ x := by
  have hLe := Nat.le_add_right (roundDownW w sh x) (Nat.mod x (pow2W sh))
  rw [roundDownW_add_mod hSh hx] at hLe
  exact hLe

theorem roundDownW_mod_zero {w sh x : Nat} (hSh : sh ≤ w) (hx : x < pow2W w) :
    Nat.mod (roundDownW w sh x) (pow2W sh) = 0 := by
  have hDM := nat_div_add_mod x (pow2W sh)
  have hEq : roundDownW w sh x = pow2W sh * Nat.div x (pow2W sh) :=
    Nat.add_right_cancel (Eq.trans (roundDownW_add_mod hSh hx) hDM.symm)
  rw [hEq, Nat.mul_comm]
  exact Nat.mul_mod_left (Nat.div x (pow2W sh)) (pow2W sh)

theorem roundDownW_land_zero {w sh x : Nat} (hSh : sh ≤ w) (hx : x < pow2W w) :
    Nat.land (roundDownW w sh x) (pow2W sh - 1) = 0 := by
  have h : Nat.land (roundDownW w sh x) (Nat.pow 2 sh - 1) =
      Nat.mod (roundDownW w sh x) (Nat.pow 2 sh) :=
    land_two_pow_sub_one_eq_mod _ sh
  exact Eq.trans h (roundDownW_mod_zero hSh hx)

theorem paddingNeededFor_lt (sh x : Nat) :
    paddingNeededFor sh x < pow2W sh := by
  dsimp only [paddingNeededFor]
  cases hR : Nat.mod x (pow2W sh) with
  | zero => exact pow2W_pos sh
  | succ r' =>
    have hNe : Nat.beq (r' + 1) 0 = false := rfl
    rw [hNe, zsv_ite_false]
    exact Nat.sub_lt (pow2W_pos sh) (Nat.zero_lt_succ r')

theorem add_paddingNeededFor_mod_zero (sh x : Nat) :
    Nat.mod (x + paddingNeededFor sh x) (pow2W sh) = 0 := by
  dsimp only [paddingNeededFor]
  have hPos := pow2W_pos sh
  have hDM := nat_div_add_mod x (pow2W sh)
  have hModLt := nat_mod_lt x hPos
  cases hR : Nat.mod x (pow2W sh) with
  | zero =>
    have hZ : Nat.beq 0 0 = true := rfl
    rw [hZ, zsv_ite_true, Nat.add_zero, hR]
  | succ r' =>
    rw [hR] at hDM hModLt
    have hNe : Nat.beq (r' + 1) 0 = false := rfl
    rw [hNe, zsv_ite_false]
    have hEq : x + (pow2W sh - (r' + 1)) =
        (Nat.div x (pow2W sh) + 1) * pow2W sh := by
      have h1 :
          (pow2W sh * Nat.div x (pow2W sh) + (r' + 1)) +
            (pow2W sh - (r' + 1)) =
          (Nat.div x (pow2W sh) + 1) * pow2W sh := by
        rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hModLt),
            Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      rw [hDM] at h1
      exact h1
    rw [hEq]
    exact Nat.mul_mod_left _ (pow2W sh)

/-- Tightness of `x + paddingNeededFor sh x`: it is the least multiple of
`2^sh` that is `≥ x`. -/
theorem add_paddingNeededFor_le_of_mod_zero {sh x m : Nat}
    (hMod : Nat.mod m (pow2W sh) = 0) (hLe : x ≤ m) :
    x + paddingNeededFor sh x ≤ m := by
  have hDMm := nat_div_add_mod m (pow2W sh)
  rw [hMod, Nat.add_zero] at hDMm
  have hDMx := nat_div_add_mod x (pow2W sh)
  have hPos := pow2W_pos sh
  dsimp only [paddingNeededFor]
  cases hR : Nat.mod x (pow2W sh) with
  | zero =>
    have hZ : Nat.beq 0 0 = true := rfl
    rw [hZ, zsv_ite_true, Nat.add_zero]
    exact hLe
  | succ r' =>
    rw [hR] at hDMx
    have hNe : Nat.beq (r' + 1) 0 = false := rfl
    rw [hNe, zsv_ite_false]
    have hModLt := nat_mod_lt x hPos
    rw [hR] at hModLt
    have hXpad : x + (pow2W sh - (r' + 1)) =
        pow2W sh * (Nat.div x (pow2W sh) + 1) := by
      have h1 :
          (pow2W sh * Nat.div x (pow2W sh) + (r' + 1)) +
            (pow2W sh - (r' + 1)) =
          pow2W sh * (Nat.div x (pow2W sh) + 1) := by
        rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hModLt),
            Nat.mul_succ]
      rw [hDMx] at h1
      exact h1
    have hQlt : Nat.div x (pow2W sh) < Nat.div m (pow2W sh) := by
      cases Nat.lt_or_ge (Nat.div x (pow2W sh)) (Nat.div m (pow2W sh)) with
      | inl h => exact h
      | inr hGe =>
        have h1 : m < x := by
          rw [← hDMm, ← hDMx]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (pow2W sh) hGe)
            (Nat.lt_add_of_pos_right (Nat.zero_lt_succ r'))
        exact False.elim (Nat.not_lt_of_ge hLe h1)
    rw [hXpad, ← hDMm]
    exact Nat.mul_le_mul_left (pow2W sh) hQlt

/-! ## 3. Main Theorems Matching `zerocopy/src/layout.rs` -/

/-- **Theorem 1 (`prove_slice_dst_validator_selected_size_fits`,
`zerocopy/src/layout.rs:4563-4605`):**
Under exact finite-`w`-bit checked arithmetic, the validator's fast-path
object-size calculation `size_base + (max_rounded_bytes -
round_down(max_slice_bytes - trailing, 2^sh))` equals
`slice_dst_size_for_trailing_bytes(trailing)` (with no intermediate overflow)
and satisfies `object_size ≤ bytes_len`. -/
theorem slice_dst_validator_selected_size_fits
    {w sh sizeBase sizePhase maxRounded bytesLen trailing maxSlice maxObj : Nat}
    (hSh : sh ≤ w)
    (hMaxRndLt : maxRounded < pow2W w)
    (hMaxRndMod : Nat.mod maxRounded (pow2W sh) = 0)
    (hMaxSlice : checkedSubW maxRounded sizePhase = some maxSlice)
    (hMaxObj : checkedAddW w sizeBase maxRounded = some maxObj)
    (hMaxObjLe : maxObj ≤ bytesLen)
    (hTrailLe : trailing ≤ maxSlice) :
    let unusedBytes := maxSlice - trailing
    let unusedAligned := roundDownW w sh unusedBytes
    let objectSize := sizeBase + (maxRounded - unusedAligned)
    sliceDstSizeForTrailingW w sh sizeBase sizePhase trailing =
        some objectSize ∧
      objectSize ≤ bytesLen := by
  intro unusedBytes unusedAligned objectSize
  have ⟨hPhaseLeRnd, hMaxSliceEq⟩ := zsv_checkedSubW_eq_some_iff.mp hMaxSlice
  have ⟨hMaxObjLt, hMaxObjEq⟩ := zsv_checkedAddW_eq_some_iff.mp hMaxObj
  have hUnrLe : sizePhase + trailing ≤ maxRounded := by
    have h1 := Nat.add_le_add_left hTrailLe sizePhase
    rw [hMaxSliceEq, Nat.add_sub_of_le hPhaseLeRnd] at h1
    exact h1
  have hUnrLt : sizePhase + trailing < pow2W w :=
    Nat.lt_of_le_of_lt hUnrLe hMaxRndLt
  have hUnusedLt : unusedBytes < pow2W w :=
    Nat.lt_of_le_of_lt (Nat.sub_le maxSlice trailing)
      (Nat.lt_of_le_of_lt (by rw [hMaxSliceEq]; exact Nat.sub_le _ _) hMaxRndLt)
  have hUnusedAdd : unusedBytes + (sizePhase + trailing) = maxRounded := by
    dsimp only [unusedBytes]
    rw [hMaxSliceEq, Nat.sub_sub, Nat.sub_add_cancel hUnrLe]
  have hUnAlLe : unusedAligned ≤ unusedBytes := roundDownW_le hSh hUnusedLt
  have hUnAlLeRnd : unusedAligned ≤ maxRounded :=
    Nat.le_trans hUnAlLe (by rw [← hUnusedAdd]; exact Nat.le_add_right _ _)
  have hRoundedEq :
      (sizePhase + trailing) + paddingNeededFor sh (sizePhase + trailing) =
        maxRounded - unusedAligned := by
    have hDiffMod : Nat.mod (maxRounded - unusedAligned) (pow2W sh) = 0 := by
      have hDM1 := nat_div_add_mod maxRounded (pow2W sh)
      rw [hMaxRndMod, Nat.add_zero] at hDM1
      have hDM2 := nat_div_add_mod unusedAligned (pow2W sh)
      rw [roundDownW_mod_zero hSh hUnusedLt, Nat.add_zero] at hDM2
      have hEq : maxRounded - unusedAligned =
          (Nat.div maxRounded (pow2W sh) -
            Nat.div unusedAligned (pow2W sh)) * pow2W sh := by
        rw [Nat.sub_mul, Nat.mul_comm _ (pow2W sh),
            Nat.mul_comm _ (pow2W sh), hDM1, hDM2]
      rw [hEq]
      exact Nat.mul_mod_left _ (pow2W sh)
    have hGeUnr : sizePhase + trailing ≤ maxRounded - unusedAligned := by
      have h1 : unusedAligned + (sizePhase + trailing) ≤ maxRounded := by
        rw [← hUnusedAdd]
        exact Nat.add_le_add_right hUnAlLe (sizePhase + trailing)
      have h2 : unusedAligned + (sizePhase + trailing) ≤
          unusedAligned + (maxRounded - unusedAligned) := by
        rw [Nat.add_sub_of_le hUnAlLeRnd]; exact h1
      exact Nat.le_of_add_le_add_left h2
    have hLe1 := add_paddingNeededFor_le_of_mod_zero hDiffMod hGeUnr
    have hGapLt : (maxRounded - unusedAligned) - (sizePhase + trailing) <
        pow2W sh := by
      have hEqGap : (maxRounded - unusedAligned) - (sizePhase + trailing) =
          Nat.mod unusedBytes (pow2W sh) := by
        have hAdd : (sizePhase + trailing) + unusedAligned +
            Nat.mod unusedBytes (pow2W sh) = maxRounded := by
          rw [Nat.add_assoc, roundDownW_add_mod hSh hUnusedLt, Nat.add_comm]
          exact hUnusedAdd
        have h1 : unusedAligned +
            ((maxRounded - unusedAligned) - (sizePhase + trailing) +
              (sizePhase + trailing)) =
            unusedAligned +
              (Nat.mod unusedBytes (pow2W sh) + (sizePhase + trailing)) := by
          rw [Nat.sub_add_cancel hGeUnr, Nat.add_sub_of_le hUnAlLeRnd]
          rw [Nat.add_comm (Nat.mod unusedBytes (pow2W sh)),
              ← Nat.add_assoc, Nat.add_comm unusedAligned, hAdd]
        exact Nat.add_right_cancel (Nat.add_left_cancel h1)
      rw [hEqGap]
      exact nat_mod_lt unusedBytes (pow2W_pos sh)
    cases Nat.lt_or_ge ((sizePhase + trailing) +
        paddingNeededFor sh (sizePhase + trailing))
        (maxRounded - unusedAligned) with
    | inr hGe => exact Nat.le_antisymm hLe1 hGe
    | inl hLt =>
      have hPos := pow2W_pos sh
      have hPadMod := add_paddingNeededFor_mod_zero sh (sizePhase + trailing)
      have hDMp := nat_div_add_mod
        ((sizePhase + trailing) + paddingNeededFor sh (sizePhase + trailing))
        (pow2W sh)
      rw [hPadMod, Nat.add_zero] at hDMp
      have hDMd := nat_div_add_mod (maxRounded - unusedAligned) (pow2W sh)
      rw [hDiffMod, Nat.add_zero] at hDMd
      have hQlt : Nat.div
          ((sizePhase + trailing) + paddingNeededFor sh (sizePhase + trailing))
          (pow2W sh) <
          Nat.div (maxRounded - unusedAligned) (pow2W sh) := by
        cases Nat.lt_or_ge
            (Nat.div ((sizePhase + trailing) +
              paddingNeededFor sh (sizePhase + trailing)) (pow2W sh))
            (Nat.div (maxRounded - unusedAligned) (pow2W sh)) with
        | inl h => exact h
        | inr hG =>
          have h1 := Nat.mul_le_mul_left (pow2W sh) hG
          rw [hDMp, hDMd] at h1
          exact False.elim (Nat.not_lt_of_ge h1 hLt)
      have hStep : ((sizePhase + trailing) +
          paddingNeededFor sh (sizePhase + trailing)) + pow2W sh ≤
          maxRounded - unusedAligned := by
        have h1 : pow2W sh * (Nat.div ((sizePhase + trailing) +
            paddingNeededFor sh (sizePhase + trailing)) (pow2W sh) + 1) ≤
            pow2W sh * Nat.div (maxRounded - unusedAligned) (pow2W sh) :=
          Nat.mul_le_mul_left (pow2W sh) hQlt
        rw [Nat.mul_succ, hDMp, hDMd] at h1
        exact h1
      have hContr : pow2W sh ≤
          (maxRounded - unusedAligned) - (sizePhase + trailing) := by
        have h1 : (sizePhase + trailing) + pow2W sh ≤
            maxRounded - unusedAligned :=
          Nat.le_trans (Nat.add_le_add_right
            (Nat.le_add_right _ _) (pow2W sh)) hStep
        have h2 : (sizePhase + trailing) + pow2W sh ≤
            (sizePhase + trailing) +
              ((maxRounded - unusedAligned) - (sizePhase + trailing)) := by
          rw [Nat.add_sub_of_le hGeUnr]; exact h1
        exact Nat.le_of_add_le_add_left h2
      exact False.elim (Nat.not_lt_of_ge hContr hGapLt)
  have hObjLeMax : objectSize ≤ maxObj := by
    dsimp only [objectSize]
    rw [hMaxObjEq]
    exact Nat.add_le_add_left (Nat.sub_le maxRounded unusedAligned) sizeBase
  have hObjLt : objectSize < pow2W w := by
    rw [hMaxObjEq] at hObjLeMax
    exact Nat.lt_of_le_of_lt hObjLeMax hMaxObjLt
  have hRndLt : maxRounded - unusedAligned < pow2W w :=
    Nat.lt_of_le_of_lt (Nat.sub_le maxRounded unusedAligned) hMaxRndLt
  refine ⟨?_, Nat.le_trans hObjLeMax hMaxObjLe⟩
  dsimp only [sliceDstSizeForTrailingW]
  rw [zsv_checkedAddW_eq_some_iff.mpr ⟨hUnrLt, rfl⟩]
  dsimp only
  rw [zsv_checkedAddW_eq_some_iff.mpr ⟨by rw [hRoundedEq]; exact hRndLt, rfl⟩]
  dsimp only
  rw [hRoundedEq]
  exact zsv_checkedAddW_eq_some_iff.mpr ⟨hObjLt, rfl⟩

/-- **Theorem 2 (`prove_slice_dst_validator_rejects_larger_trailing_size`,
`zerocopy/src/layout.rs:4609-4622`):**
Whenever `maxTrailingBytesW` returns `some maxSlice` and `larger > maxSlice`,
any non-overflowing `sliceDstSizeForTrailingW` exceeds `bytesLen`. -/
theorem slice_dst_validator_rejects_larger_trailing_size
    {w sh sizeBase sizePhase bytesLen maxSlice larger objSize : Nat}
    (hSh : sh ≤ w)
    (hBytesLt : bytesLen < pow2W w)
    (hMax : maxTrailingBytesW w sh sizeBase sizePhase bytesLen = some maxSlice)
    (hLarger : maxSlice < larger)
    (hObj : sliceDstSizeForTrailingW w sh sizeBase sizePhase larger =
      some objSize) :
    bytesLen < objSize := by
  dsimp only [maxTrailingBytesW] at hMax
  cases hSub1 : checkedSubW bytesLen sizeBase with
  | none => rw [hSub1] at hMax; cases hMax
  | some rem =>
    rw [hSub1] at hMax
    dsimp only at hMax
    have ⟨hBaseLeBytes, hRemEq⟩ := zsv_checkedSubW_eq_some_iff.mp hSub1
    have ⟨hPhaseLeRnd, hMaxEq⟩ := zsv_checkedSubW_eq_some_iff.mp hMax
    have hRemLt : rem < pow2W w :=
      Nat.lt_of_le_of_lt (by rw [hRemEq]; exact Nat.sub_le _ _) hBytesLt
    dsimp only [sliceDstSizeForTrailingW] at hObj
    cases hA1 : checkedAddW w sizePhase larger with
    | none => rw [hA1] at hObj; cases hObj
    | some unr =>
      rw [hA1] at hObj; dsimp only at hObj
      cases hA2 : checkedAddW w unr (paddingNeededFor sh unr) with
      | none => rw [hA2] at hObj; cases hObj
      | some rnd =>
        rw [hA2] at hObj; dsimp only at hObj
        have ⟨_, hUnrEq⟩ := zsv_checkedAddW_eq_some_iff.mp hA1
        have ⟨_, hRndEq⟩ := zsv_checkedAddW_eq_some_iff.mp hA2
        have ⟨_, hObjEq⟩ := zsv_checkedAddW_eq_some_iff.mp hObj
        have hRndGt : roundDownW w sh rem < rnd := by
          have hUnrGt : roundDownW w sh rem < unr := by
            rw [hUnrEq]
            have h1 : sizePhase + maxSlice < sizePhase + larger :=
              Nat.add_lt_add_left hLarger sizePhase
            rw [hMaxEq, Nat.add_sub_of_le hPhaseLeRnd] at h1
            exact h1
          exact Nat.lt_of_lt_of_le hUnrGt
            (by rw [hRndEq]; exact Nat.le_add_right _ _)
        have hRndMod : Nat.mod rnd (pow2W sh) = 0 := by
          rw [hRndEq]; exact add_paddingNeededFor_mod_zero sh unr
        have hRemLeRnd : rem < rnd := by
          have hDM1 := nat_div_add_mod (roundDownW w sh rem) (pow2W sh)
          rw [roundDownW_mod_zero hSh hRemLt, Nat.add_zero] at hDM1
          have hDM2 := nat_div_add_mod rnd (pow2W sh)
          rw [hRndMod, Nat.add_zero] at hDM2
          have hQlt : Nat.div (roundDownW w sh rem) (pow2W sh) <
              Nat.div rnd (pow2W sh) := by
            cases Nat.lt_or_ge (Nat.div (roundDownW w sh rem) (pow2W sh))
                (Nat.div rnd (pow2W sh)) with
            | inl h => exact h
            | inr hGe =>
              have h1 := Nat.mul_le_mul_left (pow2W sh) hGe
              rw [hDM1, hDM2] at h1
              exact False.elim (Nat.not_lt_of_ge h1 hRndGt)
          have hStep : roundDownW w sh rem + pow2W sh ≤ rnd := by
            have h1 := Nat.mul_le_mul_left (pow2W sh) hQlt
            rw [Nat.mul_succ, hDM1, hDM2] at h1
            exact h1
          have hRemLtNext : rem < roundDownW w sh rem + pow2W sh := by
            have hLt := Nat.add_lt_add_left (nat_mod_lt rem (pow2W_pos sh))
              (roundDownW w sh rem)
            rw [roundDownW_add_mod hSh hRemLt] at hLt
            exact hLt
          exact Nat.lt_of_lt_of_le hRemLtNext hStep
        rw [hObjEq, ← Nat.add_sub_of_le hBaseLeBytes, ← hRemEq]
        exact Nat.add_lt_add_left hRemLeRnd sizeBase

/-- **Theorem 3 (`prove_slice_formula_contains_trailing_slice`,
`zerocopy/src/layout.rs:4625-4642`):**
Whenever `sizeBase + sizePhase ≥ offset` and `sliceDstSizeForTrailingW`
returns `some objSize`, `offset + trailing` does not overflow and is
`≤ objSize`. -/
theorem slice_formula_contains_trailing_slice
    {w sh sizeBase sizePhase offset trailing unroundedMin objSize : Nat}
    (hMin : checkedAddW w sizeBase sizePhase = some unroundedMin)
    (hOffLe : offset ≤ unroundedMin)
    (hObj : sliceDstSizeForTrailingW w sh sizeBase sizePhase trailing =
      some objSize) :
    checkedAddW w offset trailing = some (offset + trailing) ∧
      offset + trailing ≤ objSize := by
  have ⟨_, hMinEq⟩ := zsv_checkedAddW_eq_some_iff.mp hMin
  dsimp only [sliceDstSizeForTrailingW] at hObj
  cases hA1 : checkedAddW w sizePhase trailing with
  | none => rw [hA1] at hObj; cases hObj
  | some unr =>
    rw [hA1] at hObj; dsimp only at hObj
    cases hA2 : checkedAddW w unr (paddingNeededFor sh unr) with
    | none => rw [hA2] at hObj; cases hObj
    | some rnd =>
      rw [hA2] at hObj; dsimp only at hObj
      have ⟨_, hUnrEq⟩ := zsv_checkedAddW_eq_some_iff.mp hA1
      have ⟨_, hRndEq⟩ := zsv_checkedAddW_eq_some_iff.mp hA2
      have ⟨hObjLt, hObjEq⟩ := zsv_checkedAddW_eq_some_iff.mp hObj
      have hLe : offset + trailing ≤ objSize := by
        have h1 : offset + trailing ≤ (sizeBase + sizePhase) + trailing := by
          rw [← hMinEq]; exact Nat.add_le_add_right hOffLe trailing
        have h2 : (sizeBase + sizePhase) + trailing = sizeBase + unr := by
          rw [Nat.add_assoc, hUnrEq]
        have h3 : sizeBase + unr ≤ sizeBase + rnd := by
          rw [hRndEq]; exact Nat.add_le_add_left (Nat.le_add_right _ _) sizeBase
        rw [hObjEq]
        exact Nat.le_trans h1 (by rw [h2]; exact h3)
      have hEndLt : offset + trailing < pow2W w := by
        rw [hObjEq] at hLe
        exact Nat.lt_of_le_of_lt hLe hObjLt
      exact ⟨zsv_checkedAddW_eq_some_iff.mpr ⟨hEndLt, rfl⟩, hLe⟩

/-- **Theorem 4 (`prove_finalized_slice_formula_is_aligned`,
`zerocopy/src/layout.rs:4645-4659`):**
Whenever `outerSh ≤ innerSh` and `sizeBase & (2^outerSh - 1) = 0`, any
non-overflowing `objSize` satisfies `objSize & (2^outerSh - 1) = 0`. -/
theorem finalized_slice_formula_is_aligned
    {w innerSh outerSh sizeBase sizePhase trailing objSize : Nat}
    (hLe : outerSh ≤ innerSh)
    (hBaseAligned : Nat.land sizeBase (pow2W outerSh - 1) = 0)
    (hObj : sliceDstSizeForTrailingW w innerSh sizeBase sizePhase trailing =
      some objSize) :
    Nat.land objSize (pow2W outerSh - 1) = 0 := by
  dsimp only [sliceDstSizeForTrailingW] at hObj
  cases hA1 : checkedAddW w sizePhase trailing with
  | none => rw [hA1] at hObj; cases hObj
  | some unr =>
    rw [hA1] at hObj; dsimp only at hObj
    cases hA2 : checkedAddW w unr (paddingNeededFor innerSh unr) with
    | none => rw [hA2] at hObj; cases hObj
    | some rnd =>
      rw [hA2] at hObj; dsimp only at hObj
      have ⟨_, hRndEq⟩ := zsv_checkedAddW_eq_some_iff.mp hA2
      have ⟨_, hObjEq⟩ := zsv_checkedAddW_eq_some_iff.mp hObj
      have hBaseMod : Nat.mod sizeBase (pow2W outerSh) = 0 := by
        have h := land_two_pow_sub_one_eq_mod sizeBase outerSh
        exact Eq.trans h.symm hBaseAligned
      have hRndInnerMod : Nat.mod rnd (pow2W innerSh) = 0 := by
        rw [hRndEq]; exact add_paddingNeededFor_mod_zero innerSh unr
      have hRndOuterMod : Nat.mod rnd (pow2W outerSh) = 0 := by
        have hDM := nat_div_add_mod rnd (pow2W innerSh)
        rw [hRndInnerMod, Nat.add_zero] at hDM
        have hPow : pow2W innerSh = pow2W outerSh * pow2W (innerSh - outerSh) :=
          zsv_pow2_add_split hLe
        rw [← hDM, hPow, Nat.mul_assoc, Nat.mul_comm (pow2W outerSh)]
        exact Nat.mul_mod_left _ (pow2W outerSh)
      have hDM1 := nat_div_add_mod sizeBase (pow2W outerSh)
      rw [hBaseMod, Nat.add_zero] at hDM1
      have hDM2 := nat_div_add_mod rnd (pow2W outerSh)
      rw [hRndOuterMod, Nat.add_zero] at hDM2
      have hObjMod : Nat.mod objSize (pow2W outerSh) = 0 := by
        rw [hObjEq, ← hDM1, ← hDM2, ← Nat.mul_add, Nat.mul_comm]
        exact Nat.mul_mod_left _ (pow2W outerSh)
      exact Eq.trans (land_two_pow_sub_one_eq_mod objSize outerSh) hObjMod

/-- **Theorem 5a (`TrailingSliceLayout::size_offset` contract,
`zerocopy/src/layout.rs:217-234`):**
The bitwise OR `round_down(size_base, 2^sh) | size_phase` equals
`round_down(size_base, 2^sh) + size_phase` because the aligned base and phase
have disjoint bits. -/
theorem size_offset_eq_add {w sh sizeBase sizePhase : Nat}
    (hSh : sh ≤ w) (hPhaseLt : sizePhase < pow2W sh) :
    sizeOffsetW w sh sizeBase sizePhase =
      roundDownW w sh sizeBase + sizePhase := by
  dsimp only [sizeOffsetW]
  have hDisj : Nat.land (roundDownW w sh sizeBase) sizePhase = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, zero_testBit]
    dsimp only [roundDownW]
    rw [testBit_land, zsv_hiMask_testBit hSh]
    cases Nat.lt_or_ge i sh with
    | inl hLt =>
      rw [decide_eq_false (Nat.not_le_of_gt hLt), Bool.false_and,
          Bool.and_false, Bool.false_and]
    | inr hGe =>
      have hp0 : sizePhase.testBit i = false :=
        testBit_eq_false_of_lt
          (Nat.lt_of_lt_of_le hPhaseLt
            (Nat.pow_le_pow_right (by decide : 0 < 2) hGe))
      rw [hp0, Bool.and_false]
  have h := lor_add_land (roundDownW w sh sizeBase) sizePhase
  rw [hDisj, Nat.add_zero] at h
  exact h

/-- **Theorem 5b (`prove_size_formula_bounds_size_offset`,
`zerocopy/src/layout.rs:4726-4741`, `#[cfg(kani_slow)]`):**
For every non-overflowing `objSize`, `sizeOffsetW + trailing` does not overflow
and satisfies `sizeOffsetW + trailing ≤ objSize`. -/
theorem size_formula_bounds_size_offset
    {w sh sizeBase sizePhase trailing objSize : Nat}
    (hSh : sh ≤ w) (hBaseLt : sizeBase < pow2W w)
    (hPhaseLt : sizePhase < pow2W sh)
    (hObj : sliceDstSizeForTrailingW w sh sizeBase sizePhase trailing =
      some objSize) :
    let off := sizeOffsetW w sh sizeBase sizePhase
    checkedAddW w off trailing = some (off + trailing) ∧
      off + trailing ≤ objSize := by
  intro off
  have hOffEq : off = roundDownW w sh sizeBase + sizePhase :=
    size_offset_eq_add hSh hPhaseLt
  have hOffLe : off ≤ sizeBase + sizePhase := by
    rw [hOffEq]
    exact Nat.add_le_add_right (roundDownW_le hSh hBaseLt) sizePhase
  dsimp only [sliceDstSizeForTrailingW] at hObj
  cases hA1 : checkedAddW w sizePhase trailing with
  | none => rw [hA1] at hObj; cases hObj
  | some unr =>
    rw [hA1] at hObj; dsimp only at hObj
    cases hA2 : checkedAddW w unr (paddingNeededFor sh unr) with
    | none => rw [hA2] at hObj; cases hObj
    | some rnd =>
      rw [hA2] at hObj; dsimp only at hObj
      have ⟨_, hUnrEq⟩ := zsv_checkedAddW_eq_some_iff.mp hA1
      have ⟨_, hRndEq⟩ := zsv_checkedAddW_eq_some_iff.mp hA2
      have ⟨hObjLt, hObjEq⟩ := zsv_checkedAddW_eq_some_iff.mp hObj
      have hLe : off + trailing ≤ objSize := by
        have h1 : off + trailing ≤ (sizeBase + sizePhase) + trailing :=
          Nat.add_le_add_right hOffLe trailing
        have h2 : (sizeBase + sizePhase) + trailing = sizeBase + unr := by
          rw [Nat.add_assoc, hUnrEq]
        have h3 : sizeBase + unr ≤ sizeBase + rnd := by
          rw [hRndEq]; exact Nat.add_le_add_left (Nat.le_add_right _ _) sizeBase
        rw [hObjEq]
        exact Nat.le_trans h1 (by rw [h2]; exact h3)
      have hLt : off + trailing < pow2W w := by
        rw [hObjEq] at hLe; exact Nat.lt_of_le_of_lt hLe hObjLt
      exact ⟨zsv_checkedAddW_eq_some_iff.mpr ⟨hLt, rfl⟩, hLe⟩

/-! ## 4. Concrete 64-Bit Canaries & Fail-Closed Negative Controls -/

/-- Concrete 64-bit witnesses covering validator fit, maximality rejection,
`size_offset` OR-vs-add equality, alignment, and fail-closed overflow (`none`)
near `u64::MAX`. -/
theorem zsv_canaries_and_negative_controls :
    -- Positive: align=8 (sh=3), sizeBase=16, phase=3, bytesLen=40
    maxTrailingBytesW 64 3 16 3 40 = some 21 ∧
      sliceDstSizeForTrailingW 64 3 16 3 21 = some 40 ∧
      sizeOffsetW 64 3 16 3 = 19 ∧
      -- Negative control 1: larger trailing size (22 > 21) exceeds bytesLen 40
      sliceDstSizeForTrailingW 64 3 16 3 22 = some 48 ∧
      -- Negative control 2: overflow near u64::MAX returns none fail-closed
      sliceDstSizeForTrailingW 64 3 16 3 (pow2W 64 - 4) = none ∧
      -- Negative control 3: unaligned sizeBase=17 fails 8-byte alignment
      Nat.land 17 (pow2W 3 - 1) ≠ 0 := by
  decide

end Anneal.Backend.Core.ZerocopySliceValidator

end
