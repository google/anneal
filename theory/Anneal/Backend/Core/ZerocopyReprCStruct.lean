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
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.Backend.Core.OpTag

public section

/-!
# Unbounded `#[repr(C)]` Struct Layout Composition
(`Anneal.Backend.Core.ZerocopyReprCStruct`)

Zero-TCB Pass-1 `[hand-transcribed model]` of `proofs::extended_layout`,
`proofs::padded_layout`, and `proofs::repr_c_layout` from `google/zerocopy`
(`491825bcdbd10e1357c10658819c148da26a9cdd`,
`zerocopy/src/layout.rs:1158-1195`, `4080-4205`).

In `google/zerocopy`, Kani's inline harness (`layout.rs:1161-1168`,
`#[cfg(all(kani, kani_slow))]`, `#[kani::unwind(4)]`) checks
`DstLayout::for_repr_c_struct == proofs::repr_c_layout` up to three fields
(`[DstLayout; 3]`), noting *"Arbitrary-length composition is not established by
this bound."* This module proves unbounded arbitrary-length properties of the
hand-transcribed `repr_c_layout` spec model over any
`fields : List DstLayoutModel` by structural list induction (complementing,
not discharging, Kani's contract check on live Rust code):

1. **Finalized Sized Alignment & Size Lower Bound
   (`repr_c_struct_sized_aligned_and_ge_sum`):** For any all-sized
   `fields : List DstLayoutModel`, `reprCLayoutModel` yields `some res` with
   `res.alignShift = maxEffAlignShift initAlign packed fields`,
   `res.sizeInfo = .sized finalSize`, `finalSize % 2^res.alignShift = 0`,
   `finalSize & (2^res.alignShift - 1) = 0`, and
   `sumFieldSizes fields ≤ finalSize`.
2. **Finalized Trailing-DST Composition (`repr_c_struct_dst_size_formula`):**
   For any `N`-field sized prefix followed by a trailing slice DST field,
   `reprCLayoutModel` yields `some res` with alignment
   `maxEffAlignShift initAlign packed (prefixFields ++ [dstField])`, prefix
   end `prefSz ≥ sumFieldSizes prefixFields`, rounded placement
   `fieldOff = rcRoundUp prefSz (effAlignShift dstField.alignShift packed)`,
   and evaluated object size equal to
   `rcRoundUp (fieldOff + dstSizeFormula tr trailing) res.alignShift` (aligned
   to `2^res.alignShift`) for every `trailing : Nat`.
3. **`#[repr(C, packed(1))]` Zero-Padding Law
   (`repr_c_struct_packed1_no_padding`):** When `repr(packed(1))`
   (`packed = some 0`) and `reprAlign = none`, any all-sized field list has
   final alignment `1`, exact size `sumFieldSizes fields`, and
   `unpadded = allFieldsUnpadded fields`.
4. **Fail-Closed Mid-Struct DST Rejection
   (`repr_c_struct_rejects_mid_dst`):** Placing a slice DST before any
   subsequent field causes `reprCLayoutModel` to return `none` across arbitrary
   prefix/suffix lengths (`layout.rs:4097`).
5. **Beyond-3-Field Witnesses (`repr_c_four_and_five_field_canaries`):**
   Concrete 4-field and 5-field `#[repr(C)]` struct witnesses (4-field sized,
   4-field DST, 5-field `packed(1)`, and 4-field mid-DST rejection).

Gap & Scope: All theorems prove unbounded-`Nat` properties of a
`[hand-transcribed model]` of `proofs::repr_c_layout`. Finite-`usize` overflow
and `None` paths (`checked_add`, `round_up`, non-power-of-two alignment
rejections at `layout.rs:4091-4095`), the `RoundingAlignAndPhase` invariant
(`sizePhase < 2^innerShift`), per-field offset formulas for all-sized structs,
and equivalence with live `for_repr_c_struct` Rust MIR are NOT modeled here.
Intentionally excluded from `Anneal.Backend.Core` umbrella so parallel
`Anneal.Backend.Core.*` PRs merge without shared-file conflicts.
-/

namespace Anneal.Backend.Core.ZerocopyReprCStruct

open Anneal.InitLemmas Anneal.NatBitwise Anneal.Backend.Core

/-! ## 1. Unbounded `DstLayout` Model & `roundUp` Lemmas -/

/-- Unbounded `Nat` round-up of `n` to a multiple of `2^sh`. -/
@[expose] def rcRoundUp (n sh : Nat) : Nat :=
  Nat.div (n + (pow2W sh - 1)) (pow2W sh) * pow2W sh

/-- Unbounded model of `TrailingSliceLayout` (`layout.rs:153-195`). -/
structure TrailingDstModel where
  offset     : Nat
  elemSize   : Nat
  sizeBase   : Nat
  innerShift : Nat
  sizePhase  : Nat

/-- Unbounded model of `SizeInfo` (`layout.rs:47-50`). -/
inductive SizeInfoModel where
  | sized (size : Nat)
  | sliceDst (trailing : TrailingDstModel)

/-- Unbounded model of `DstLayout` (`layout.rs:34-42`), encoding power-of-two
alignment `2^alignShift` via its exponent `alignShift : Nat`. -/
structure DstLayoutModel where
  alignShift : Nat
  sizeInfo   : SizeInfoModel
  unpadded   : Bool

/-- Unbounded DST object size formula matching
`size_base + round_up(size_phase + trailing, 2^innerShift)`. -/
@[expose] def dstSizeFormula (t : TrailingDstModel) (trailing : Nat) : Nat :=
  t.sizeBase + rcRoundUp (t.sizePhase + trailing) t.innerShift

/-- Effective field alignment shift under optional `repr(packed(2^p))`. -/
@[expose] def effAlignShift (fieldShift : Nat) (packed : Option Nat) : Nat :=
  match packed with
  | none => fieldShift
  | some p => Nat.min fieldShift p

/-- Exact `[hand-transcribed model]` of `proofs::extended_layout`
(`zerocopy/src/layout.rs:4080-4109`). Returns `none` iff `prefix` is unsized.
-/
@[expose] def extendLayoutModel (prefixLayout field : DstLayoutModel)
    (packed : Option Nat) : Option DstLayoutModel :=
  match prefixLayout.sizeInfo with
  | .sliceDst _ => none
  | .sized prefixSize =>
    let fAlign := effAlignShift field.alignShift packed
    let fieldOff := rcRoundUp prefixSize fAlign
    let nextInfo :=
      match field.sizeInfo with
      | .sized sz => SizeInfoModel.sized (fieldOff + sz)
      | .sliceDst tr =>
        SizeInfoModel.sliceDst
          { offset := fieldOff + tr.offset
          , elemSize := tr.elemSize
          , sizeBase := fieldOff + tr.sizeBase
          , innerShift := tr.innerShift
          , sizePhase := tr.sizePhase }
    some
      { alignShift := Nat.max prefixLayout.alignShift fAlign
      , sizeInfo := nextInfo
      , unpadded := prefixLayout.unpadded && field.unpadded &&
          Nat.beq fieldOff prefixSize }

/-- Exact `[hand-transcribed model]` of `proofs::padded_layout`
(`zerocopy/src/layout.rs:4135-4172`). -/
@[expose] def padLayoutModel (layout : DstLayoutModel) : DstLayoutModel :=
  match layout.sizeInfo with
  | .sized sz =>
    let rounded := rcRoundUp sz layout.alignShift
    { alignShift := layout.alignShift
    , sizeInfo := .sized rounded
    , unpadded := layout.unpadded && Nat.beq rounded sz }
  | .sliceDst tr =>
    let (newBase, newShift, newPhase) :=
      if Nat.ble layout.alignShift tr.innerShift then
        (rcRoundUp tr.sizeBase layout.alignShift, tr.innerShift, tr.sizePhase)
      else
        let fixed := rcRoundUp tr.sizeBase tr.innerShift + tr.sizePhase
        let nPhase := Nat.mod fixed (pow2W layout.alignShift)
        (fixed - nPhase, layout.alignShift, nPhase)
    { alignShift := layout.alignShift
    , sizeInfo := .sliceDst
        { offset := tr.offset
        , elemSize := tr.elemSize
        , sizeBase := newBase
        , innerShift := newShift
        , sizePhase := newPhase }
    , unpadded := layout.unpadded }

/-- Fold `extendLayoutModel` across an arbitrary list of fields (`List.foldl`
counterpart of the `while i < fields.len()` loop in `for_repr_c_struct`,
`layout.rs:1170-1180`). -/
@[expose] def extendFieldsModel (acc : Option DstLayoutModel)
    (packed : Option Nat) : List DstLayoutModel → Option DstLayoutModel
  | [] => acc
  | f :: fs =>
    match acc with
    | none => none
    | some cur => extendFieldsModel (extendLayoutModel cur f packed) packed fs

/-- Exact `[hand-transcribed model]` of `DstLayout::for_repr_c_struct` and
`proofs::repr_c_layout` (`zerocopy/src/layout.rs:1158-1195`, `4187-4205`) for
arbitrary-length field lists. -/
@[expose] def reprCLayoutModel (reprAlign packed : Option Nat)
    (fields : List DstLayoutModel) : Option DstLayoutModel :=
  let initAlign :=
    match reprAlign with
    | none => 0
    | some a => a
  let init : DstLayoutModel :=
    { alignShift := initAlign, sizeInfo := .sized 0, unpadded := true }
  match extendFieldsModel (some init) packed fields with
  | none => none
  | some composed => some (padLayoutModel composed)

/-! ### Arithmetic Helpers (`0` Banned Tactics) -/

private theorem rc_pow2_pos (k : Nat) : 0 < pow2W k := pow2W_pos k

private theorem rc_pow2_add (a : Nat) :
    ∀ b : Nat, pow2W (a + b) = pow2W a * pow2W b
  | 0 => (Nat.mul_one (pow2W a)).symm
  | b + 1 => by
    have ih := rc_pow2_add a b
    have h1 : pow2W (a + (b + 1)) = pow2W (a + b) * 2 := rfl
    have h2 : pow2W (b + 1) = pow2W b * 2 := rfl
    rw [h1, ih, h2, Nat.mul_assoc]

private theorem rc_pow2_le_of_le {a b : Nat} (h : a ≤ b) :
    pow2W a ≤ pow2W b := by
  have hEq : a + (b - a) = b := Nat.add_sub_of_le h
  have hMul := Nat.mul_le_mul_left (pow2W a) (rc_pow2_pos (b - a))
  rw [Nat.mul_one, ← rc_pow2_add, hEq] at hMul
  exact hMul

private theorem rc_mul_add_div {m : Nat} (hM : 0 < m) (q r : Nat) :
    Nat.div (m * q + r) m = q + Nat.div r m := by
  rw [Nat.add_comm, Nat.mul_comm m q]
  have h : Nat.div (r + q * m) m = Nat.div r m + q :=
    Nat.add_mul_div_right r q hM
  rw [h, Nat.add_comm]

private theorem rc_roundUp_zero_shift (n : Nat) : rcRoundUp n 0 = n := by
  dsimp only [rcRoundUp]
  have h1 : pow2W 0 = 1 := rfl
  rw [h1]
  have hSub : (1 : Nat) - 1 = 0 := rfl
  rw [hSub, Nat.add_zero, nat_div_one, Nat.mul_one]

private theorem rc_roundUp_ge (n sh : Nat) : n ≤ rcRoundUp n sh := by
  dsimp only [rcRoundUp]
  have hPos := rc_pow2_pos sh
  have hDM := Nat.div_add_mod (n + (pow2W sh - 1)) (pow2W sh)
  change pow2W sh * Nat.div (n + (pow2W sh - 1)) (pow2W sh) +
      Nat.mod (n + (pow2W sh - 1)) (pow2W sh) = n + (pow2W sh - 1) at hDM
  have hModLe : Nat.mod (n + (pow2W sh - 1)) (pow2W sh) ≤ pow2W sh - 1 :=
    Nat.le_pred_of_lt (nat_mod_lt _ hPos)
  have h1 :
      pow2W sh * Nat.div (n + (pow2W sh - 1)) (pow2W sh) +
        Nat.mod (n + (pow2W sh - 1)) (pow2W sh) ≤
      pow2W sh * Nat.div (n + (pow2W sh - 1)) (pow2W sh) +
        (pow2W sh - 1) :=
    Nat.add_le_add_left hModLe _
  rw [hDM, Nat.mul_comm] at h1
  exact Nat.le_of_add_le_add_right h1

private theorem rc_roundUp_mod_zero (n sh : Nat) :
    Nat.mod (rcRoundUp n sh) (pow2W sh) = 0 := by
  dsimp only [rcRoundUp]
  exact Nat.mul_mod_left _ (pow2W sh)

private theorem rc_roundUp_land_zero (n sh : Nat) :
    Nat.land (rcRoundUp n sh) (pow2W sh - 1) = 0 := by
  change Nat.land (rcRoundUp n sh) (Nat.pow 2 sh - 1) = 0
  rw [land_two_pow_sub_one_eq_mod _ sh]
  exact rc_roundUp_mod_zero n sh

private theorem rc_roundUp_add_mul (q r sh : Nat) :
    rcRoundUp (q * pow2W sh + r) sh = q * pow2W sh + rcRoundUp r sh := by
  dsimp only [rcRoundUp]
  have hPos := rc_pow2_pos sh
  rw [Nat.add_assoc, Nat.mul_comm q (pow2W sh),
      rc_mul_add_div hPos q (r + (pow2W sh - 1)), Nat.add_mul,
      Nat.mul_comm (pow2W sh) q]

private theorem rc_roundUp_eq_self_of_mod_zero {n sh : Nat}
    (hMod : Nat.mod n (pow2W sh) = 0) : rcRoundUp n sh = n := by
  have hDM := Nat.div_add_mod n (pow2W sh)
  change pow2W sh * Nat.div n (pow2W sh) + Nat.mod n (pow2W sh) = n at hDM
  rw [hMod, Nat.add_zero, Nat.mul_comm] at hDM
  have hZ : rcRoundUp 0 sh = 0 := by
    dsimp only [rcRoundUp]
    have hSubLt : pow2W sh - 1 < pow2W sh :=
      Nat.sub_lt (rc_pow2_pos sh) (by decide)
    rw [Nat.zero_add, nat_div_eq_of_lt hSubLt, Nat.zero_mul]
  have hR := rc_roundUp_add_mul (Nat.div n (pow2W sh)) 0 sh
  rw [Nat.add_zero, hZ, Nat.add_zero, hDM] at hR
  exact hR

private theorem rc_mod_of_le_shift {n shLo shHi : Nat} (hLe : shLo ≤ shHi)
    (hHi : Nat.mod n (pow2W shHi) = 0) : Nat.mod n (pow2W shLo) = 0 := by
  have hDM := Nat.div_add_mod n (pow2W shHi)
  change pow2W shHi * Nat.div n (pow2W shHi) + Nat.mod n (pow2W shHi) = n at hDM
  rw [hHi, Nat.add_zero] at hDM
  have hPow : pow2W shHi = pow2W (shHi - shLo) * pow2W shLo := by
    have hEq : shHi - shLo + shLo = shHi := Nat.sub_add_cancel hLe
    have hA := rc_pow2_add (shHi - shLo) shLo
    rw [hEq] at hA; exact hA
  rw [← hDM, hPow, Nat.mul_assoc, Nat.mul_comm (pow2W shLo), ← Nat.mul_assoc]
  exact Nat.mul_mod_left _ (pow2W shLo)

private theorem rc_div_le_div_right {a b c : Nat} (h : a ≤ b) :
    Nat.div a c ≤ Nat.div b c := by
  cases c with
  | zero =>
    have hA : Nat.div a 0 = 0 := Nat.div_zero a
    have hB : Nat.div b 0 = 0 := Nat.div_zero b
    rw [hA, hB]
    exact Nat.le_refl 0
  | succ c' =>
    have hPos : 0 < c' + 1 := Nat.zero_lt_succ c'
    have hBM : b < (Nat.div b (c' + 1) + 1) * (c' + 1) := by
      have hDM := Nat.div_add_mod b (c' + 1)
      change (c' + 1) * Nat.div b (c' + 1) + Nat.mod b (c' + 1) = b at hDM
      have hStep :
          (c' + 1) * Nat.div b (c' + 1) + Nat.mod b (c' + 1) <
          (c' + 1) * Nat.div b (c' + 1) + (c' + 1) :=
        Nat.add_lt_add_left (nat_mod_lt b hPos) _
      rw [hDM] at hStep
      have hRhs :
          (Nat.div b (c' + 1) + 1) * (c' + 1) =
          (c' + 1) * Nat.div b (c' + 1) + (c' + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      rw [hRhs]
      exact hStep
    have hALt : a < (Nat.div b (c' + 1) + 1) * (c' + 1) :=
      Nat.lt_of_le_of_lt h hBM
    have hDivLt : Nat.div a (c' + 1) < Nat.div b (c' + 1) + 1 :=
      (Nat.div_lt_iff_lt_mul hPos).mpr hALt
    exact Nat.le_of_lt_succ hDivLt

private theorem rc_roundUp_roundUp_of_le {n a b : Nat} (hLe : a ≤ b) :
    rcRoundUp (rcRoundUp n a) b = rcRoundUp n b := by
  have hPosB := rc_pow2_pos b
  have hRGe := rc_roundUp_ge n a
  have hPow : pow2W b = pow2W (b - a) * pow2W a := by
    have hEq : b - a + a = b := Nat.sub_add_cancel hLe
    have hA := rc_pow2_add (b - a) a
    rw [hEq] at hA; exact hA
  have hRbModA : Nat.mod (rcRoundUp n b) (pow2W a) = 0 :=
    rc_mod_of_le_shift hLe (rc_roundUp_mod_zero n b)
  have hRbGeN : n ≤ rcRoundUp n b := rc_roundUp_ge n b
  have hRaLeRb : rcRoundUp n a ≤ rcRoundUp n b := by
    dsimp only [rcRoundUp]
    have hPosA := rc_pow2_pos a
    have hRbEq : rcRoundUp n b = Nat.div (rcRoundUp n b) (pow2W a) * pow2W a :=
      by
        have h := Nat.div_add_mod (rcRoundUp n b) (pow2W a)
        change pow2W a * Nat.div (rcRoundUp n b) (pow2W a) +
            Nat.mod (rcRoundUp n b) (pow2W a) = rcRoundUp n b at h
        rw [hRbModA, Nat.add_zero, Nat.mul_comm] at h; exact h.symm
    have hDivLe :
        Nat.div (n + (pow2W a - 1)) (pow2W a) ≤
          Nat.div (rcRoundUp n b) (pow2W a) := by
      have hLt :
          n + (pow2W a - 1) <
            (Nat.div (rcRoundUp n b) (pow2W a) + 1) * pow2W a := by
        rw [Nat.add_mul, Nat.one_mul, ← hRbEq]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hRbGeN (pow2W a - 1))
          (Nat.add_lt_add_left (Nat.sub_lt hPosA (by decide)) _)
      have hDivLt :
          Nat.div (n + (pow2W a - 1)) (pow2W a) <
            Nat.div (rcRoundUp n b) (pow2W a) + 1 :=
        (Nat.div_lt_iff_lt_mul hPosA).mpr hLt
      exact Nat.le_of_lt_succ hDivLt
    have hMul := Nat.mul_le_mul_right (pow2W a) hDivLe
    rw [← hRbEq] at hMul
    exact hMul
  have hLe1 : rcRoundUp n b ≤ rcRoundUp (rcRoundUp n a) b := by
    dsimp only [rcRoundUp]
    exact Nat.mul_le_mul_right (pow2W b)
      (rc_div_le_div_right (Nat.add_le_add_right hRGe (pow2W b - 1)))
  have hLe2 : rcRoundUp (rcRoundUp n a) b ≤ rcRoundUp n b := by
    have hEq := rc_roundUp_eq_self_of_mod_zero (rc_roundUp_mod_zero n b)
    rw [← hEq]
    dsimp only [rcRoundUp]
    exact Nat.mul_le_mul_right (pow2W b)
      (rc_div_le_div_right (Nat.add_le_add_right hRaLeRb (pow2W b - 1)))
  exact Nat.le_antisymm hLe2 hLe1

/-! ## 2. Unbounded Arbitrary-Length `#[repr(C)]` Composition Theorems -/

/-- Predicate holding iff every field in `fields` is `.sized`. -/
@[expose] def AllSized : List DstLayoutModel → Prop
  | [] => True
  | f :: fs => (∃ sz, f.sizeInfo = .sized sz) ∧ AllSized fs

/-- Sum of sizes of all `.sized` fields (`0` for `.sliceDst`). -/
@[expose] def sumFieldSizes : List DstLayoutModel → Nat
  | [] => 0
  | f :: fs =>
    match f.sizeInfo with
    | .sized sz => sz + sumFieldSizes fs
    | .sliceDst _ => sumFieldSizes fs

/-- Maximum effective alignment exponent across `initAlign` and `fields`. -/
@[expose] def maxEffAlignShift (initAlign : Nat) (packed : Option Nat) :
    List DstLayoutModel → Nat
  | [] => initAlign
  | f :: fs =>
    maxEffAlignShift (Nat.max initAlign (effAlignShift f.alignShift packed))
      packed fs

/-- Conjunction of `f.unpadded` across `fields`. -/
@[expose] def allFieldsUnpadded : List DstLayoutModel → Bool
  | [] => true
  | f :: fs => f.unpadded && allFieldsUnpadded fs

private theorem rc_extendFields_none (packed : Option Nat) :
    ∀ fs : List DstLayoutModel, extendFieldsModel none packed fs = none
  | [] => rfl
  | _ :: _ => rfl

private theorem rc_extendFields_append (acc : Option DstLayoutModel)
    (packed : Option Nat) :
    ∀ (xs ys : List DstLayoutModel),
      extendFieldsModel acc packed (xs ++ ys) =
        extendFieldsModel (extendFieldsModel acc packed xs) packed ys
  | [], _ => rfl
  | f :: xs, ys => by
    cases acc with
    | none =>
      dsimp only [List.cons_append, extendFieldsModel]
      rw [rc_extendFields_none]
    | some cur =>
      dsimp only [List.cons_append, extendFieldsModel]
      exact rc_extendFields_append (extendLayoutModel cur f packed) packed xs ys

private theorem rc_extendFields_allSized_aux (packed : Option Nat) :
    ∀ (fs : List DstLayoutModel) (cur : DstLayoutModel) (curSz : Nat),
      cur.sizeInfo = .sized curSz →
      AllSized fs →
      ∃ res resSz,
        extendFieldsModel (some cur) packed fs = some res ∧
        res.sizeInfo = .sized resSz ∧
        res.alignShift = maxEffAlignShift cur.alignShift packed fs ∧
        curSz + sumFieldSizes fs ≤ resSz
  | [], cur, curSz, hCur, _ =>
    ⟨cur, curSz, rfl, hCur, rfl, by
      dsimp only [sumFieldSizes]; rw [Nat.add_zero]; exact Nat.le_refl curSz⟩
  | f :: fs, cur, curSz, hCur, hAll => by
    cases hAll.1 with
    | intro fSz hfSz =>
      dsimp only [extendFieldsModel, extendLayoutModel]
      rw [hCur, hfSz]
      dsimp only
      let fAlign := effAlignShift f.alignShift packed
      let fieldOff := rcRoundUp curSz fAlign
      let next : DstLayoutModel :=
        { alignShift := Nat.max cur.alignShift fAlign
        , sizeInfo := .sized (fieldOff + fSz)
        , unpadded := cur.unpadded && f.unpadded &&
            Nat.beq fieldOff curSz }
      cases rc_extendFields_allSized_aux packed fs next (fieldOff + fSz) rfl
          hAll.2 with
      | intro res hRest =>
        cases hRest with
        | intro resSz hProps =>
          refine ⟨res, resSz, hProps.1, hProps.2.1, hProps.2.2.1, ?_⟩
          dsimp only [sumFieldSizes]
          rw [hfSz]
          dsimp only
          have hOffGe : curSz ≤ fieldOff := rc_roundUp_ge curSz fAlign
          have hStep : curSz + (fSz + sumFieldSizes fs) ≤
              (fieldOff + fSz) + sumFieldSizes fs := by
            rw [← Nat.add_assoc]
            exact Nat.add_le_add_right (Nat.add_le_add_right hOffGe fSz) _
          exact Nat.le_trans hStep hProps.2.2.2

/-- **Unbounded All-Sized `#[repr(C)]` Spec Model Theorem:**
For ANY arbitrary-length list `fields : List DstLayoutModel` of sized fields,
`reprCLayoutModel` always succeeds (`some res`) with:
1. `res.alignShift = maxEffAlignShift initAlign packed fields`,
2. `res.sizeInfo = .sized finalSize`,
3. `finalSize % 2^res.alignShift = 0` and `finalSize & (2^res.alignShift - 1)
   = 0`, and
4. `sumFieldSizes fields ≤ finalSize`. -/
theorem repr_c_struct_sized_aligned_and_ge_sum
    (reprAlign packed : Option Nat) (fields : List DstLayoutModel)
    (hAll : AllSized fields) :
    let initAlign := match reprAlign with | none => 0 | some a => a
    ∃ res finalSize,
      reprCLayoutModel reprAlign packed fields = some res ∧
      res.alignShift = maxEffAlignShift initAlign packed fields ∧
      res.sizeInfo = .sized finalSize ∧
      Nat.mod finalSize (pow2W res.alignShift) = 0 ∧
      Nat.land finalSize (pow2W res.alignShift - 1) = 0 ∧
      sumFieldSizes fields ≤ finalSize := by
  intro initAlign
  let init : DstLayoutModel :=
    { alignShift := initAlign, sizeInfo := .sized 0, unpadded := true }
  cases rc_extendFields_allSized_aux packed fields init 0 rfl hAll with
  | intro comp hRest =>
    cases hRest with
    | intro compSz hC =>
      refine ⟨padLayoutModel comp, rcRoundUp compSz comp.alignShift, ?_, ?_,
        ?_, ?_, ?_, ?_⟩
      · dsimp only [reprCLayoutModel]
        change (match extendFieldsModel (some init) packed fields with
          | none => none | some c => some (padLayoutModel c)) = _
        rw [hC.1]
      · dsimp only [padLayoutModel]; rw [hC.2.1]; exact hC.2.2.1
      · dsimp only [padLayoutModel]; rw [hC.2.1]
      · dsimp only [padLayoutModel]; rw [hC.2.1]
        exact rc_roundUp_mod_zero compSz comp.alignShift
      · dsimp only [padLayoutModel]; rw [hC.2.1]
        exact rc_roundUp_land_zero compSz comp.alignShift
      · have hGeSum : sumFieldSizes fields ≤ compSz := by
          have h := hC.2.2.2; rw [Nat.zero_add] at h; exact h
        exact Nat.le_trans hGeSum (rc_roundUp_ge compSz comp.alignShift)

/-- **Unbounded Trailing-DST `#[repr(C)]` Composition Theorem:**
For ANY arbitrary-length sized prefix `prefixFields` followed by a trailing
slice DST field `dstField`, `reprCLayoutModel` succeeds (`some res`) with a
`.sliceDst` layout placed at `fieldOff = rcRoundUp prefSz fAlign` (where
`prefSz ≥ sumFieldSizes prefixFields` is the composed prefix size), whose
evaluated object size for every `trailing : Nat` equals
`rcRoundUp (fieldOff + dstSizeFormula tr trailing) res.alignShift` and is
aligned to `2^res.alignShift`. -/
theorem repr_c_struct_dst_size_formula
    (reprAlign packed : Option Nat) (prefixFields : List DstLayoutModel)
    (hPref : AllSized prefixFields) (dstField : DstLayoutModel)
    (tr : TrailingDstModel) (hDst : dstField.sizeInfo = .sliceDst tr) :
    let initAlign := match reprAlign with | none => 0 | some a => a
    let init : DstLayoutModel :=
      { alignShift := initAlign, sizeInfo := .sized 0, unpadded := true }
    ∃ res resTr prefComp prefSz fieldOff,
      extendFieldsModel (some init) packed prefixFields = some prefComp ∧
      prefComp.sizeInfo = .sized prefSz ∧
      sumFieldSizes prefixFields ≤ prefSz ∧
      fieldOff = rcRoundUp prefSz (effAlignShift dstField.alignShift packed) ∧
      sumFieldSizes prefixFields ≤ fieldOff ∧
      reprCLayoutModel reprAlign packed (prefixFields ++ [dstField]) =
        some res ∧
      res.alignShift =
        maxEffAlignShift initAlign packed (prefixFields ++ [dstField]) ∧
      res.sizeInfo = .sliceDst resTr ∧
      resTr.offset = fieldOff + tr.offset ∧
      resTr.elemSize = tr.elemSize ∧
      (∀ trailing,
        dstSizeFormula resTr trailing =
          rcRoundUp (fieldOff + dstSizeFormula tr trailing) res.alignShift ∧
        Nat.mod (dstSizeFormula resTr trailing) (pow2W res.alignShift) = 0) :=
  by
  intro initAlign init
  cases rc_extendFields_allSized_aux packed prefixFields init 0 rfl hPref with
  | intro prefComp hRest =>
    cases hRest with
    | intro prefSz hP =>
      let fAlign := effAlignShift dstField.alignShift packed
      let fieldOff := rcRoundUp prefSz fAlign
      have hPrefGeSum : sumFieldSizes prefixFields ≤ prefSz := by
        have h := hP.2.2.2; rw [Nat.zero_add] at h; exact h
      have hOffGeSum : sumFieldSizes prefixFields ≤ fieldOff :=
        Nat.le_trans hPrefGeSum (rc_roundUp_ge prefSz fAlign)
      let compTr : TrailingDstModel :=
        { offset := fieldOff + tr.offset
        , elemSize := tr.elemSize
        , sizeBase := fieldOff + tr.sizeBase
        , innerShift := tr.innerShift
        , sizePhase := tr.sizePhase }
      let comp : DstLayoutModel :=
        { alignShift := Nat.max prefComp.alignShift fAlign
        , sizeInfo := .sliceDst compTr
        , unpadded := prefComp.unpadded && dstField.unpadded &&
            Nat.beq fieldOff prefSz }
      have hFold :
          extendFieldsModel (some init) packed (prefixFields ++ [dstField]) =
            some comp := by
        rw [rc_extendFields_append, hP.1]
        dsimp only [extendFieldsModel, extendLayoutModel]
        rw [hP.2.1, hDst]
      have hMaxAlign :
          maxEffAlignShift initAlign packed (prefixFields ++ [dstField]) =
            comp.alignShift := by
        have hAux : ∀ (xs : List DstLayoutModel) (a : Nat),
            maxEffAlignShift a packed (xs ++ [dstField]) =
              Nat.max (maxEffAlignShift a packed xs) fAlign := by
          intro xs
          induction xs with
          | nil => intro a; rfl
          | cons x rest ih =>
            intro a
            dsimp only [List.cons_append, maxEffAlignShift]
            exact ih _
        rw [hAux prefixFields initAlign, ← hP.2.2.1]
      cases hCmp : Nat.ble comp.alignShift tr.innerShift with
      | true =>
        have hLe : comp.alignShift ≤ tr.innerShift :=
          (nat_ble_iff comp.alignShift tr.innerShift).1 hCmp
        let resTr : TrailingDstModel :=
          { offset := compTr.offset
          , elemSize := compTr.elemSize
          , sizeBase := rcRoundUp compTr.sizeBase comp.alignShift
          , innerShift := tr.innerShift
          , sizePhase := tr.sizePhase }
        let res : DstLayoutModel :=
          { alignShift := comp.alignShift
          , sizeInfo := .sliceDst resTr
          , unpadded := comp.unpadded }
        have hPad : padLayoutModel comp = res := by
          dsimp only [padLayoutModel, comp, compTr]
          rw [hCmp]; rfl
        refine ⟨res, resTr, prefComp, prefSz, fieldOff, hP.1, hP.2.1,
          hPrefGeSum, rfl, hOffGeSum, ?_, hMaxAlign.symm, rfl, rfl, rfl, ?_⟩
        · dsimp only [reprCLayoutModel]
          change (match extendFieldsModel (some init) packed
              (prefixFields ++ [dstField]) with
            | none => none | some c => some (padLayoutModel c)) = _
          rw [hFold]; dsimp only; rw [hPad]
        · intro trailing
          have hInnerMod :
              Nat.mod (rcRoundUp (tr.sizePhase + trailing) tr.innerShift)
                (pow2W comp.alignShift) = 0 :=
            rc_mod_of_le_shift hLe
              (rc_roundUp_mod_zero (tr.sizePhase + trailing) tr.innerShift)
          have hInnerMul :
              rcRoundUp (tr.sizePhase + trailing) tr.innerShift =
                Nat.div (rcRoundUp (tr.sizePhase + trailing) tr.innerShift)
                  (pow2W comp.alignShift) * pow2W comp.alignShift := by
            have h := Nat.div_add_mod
              (rcRoundUp (tr.sizePhase + trailing) tr.innerShift)
              (pow2W comp.alignShift)
            change pow2W comp.alignShift * _ + Nat.mod _ _ = _ at h
            rw [hInnerMod, Nat.add_zero, Nat.mul_comm] at h; exact h.symm
          have hEq :
              dstSizeFormula resTr trailing =
                rcRoundUp (fieldOff + dstSizeFormula tr trailing)
                  comp.alignShift := by
            dsimp only [dstSizeFormula, resTr, compTr]
            rw [← Nat.add_assoc, hInnerMul,
                Nat.add_comm (fieldOff + tr.sizeBase),
                rc_roundUp_add_mul _ (fieldOff + tr.sizeBase) comp.alignShift,
                Nat.add_comm]
          refine ⟨hEq, ?_⟩
          rw [hEq]
          exact rc_roundUp_mod_zero _ comp.alignShift
      | false =>
        have hGt : tr.innerShift < comp.alignShift :=
          Nat.lt_of_not_ge (fun hGe => by
            rw [(nat_ble_iff _ _).2 hGe] at hCmp; cases hCmp)
        have hLeInner : tr.innerShift ≤ comp.alignShift := Nat.le_of_lt hGt
        let fixed := rcRoundUp compTr.sizeBase tr.innerShift + tr.sizePhase
        let nPhase := Nat.mod fixed (pow2W comp.alignShift)
        let resTr : TrailingDstModel :=
          { offset := compTr.offset
          , elemSize := compTr.elemSize
          , sizeBase := fixed - nPhase
          , innerShift := comp.alignShift
          , sizePhase := nPhase }
        let res : DstLayoutModel :=
          { alignShift := comp.alignShift
          , sizeInfo := .sliceDst resTr
          , unpadded := comp.unpadded }
        have hPad : padLayoutModel comp = res := by
          dsimp only [padLayoutModel, comp, compTr]
          rw [hCmp]; rfl
        refine ⟨res, resTr, prefComp, prefSz, fieldOff, hP.1, hP.2.1,
          hPrefGeSum, rfl, hOffGeSum, ?_, hMaxAlign.symm, rfl, rfl, rfl, ?_⟩
        · dsimp only [reprCLayoutModel]
          change (match extendFieldsModel (some init) packed
              (prefixFields ++ [dstField]) with
            | none => none | some c => some (padLayoutModel c)) = _
          rw [hFold]; dsimp only; rw [hPad]
        · intro trailing
          have hDM := Nat.div_add_mod fixed (pow2W comp.alignShift)
          change pow2W comp.alignShift * Nat.div fixed (pow2W comp.alignShift) +
              nPhase = fixed at hDM
          have hBaseEq : fixed - nPhase =
              Nat.div fixed (pow2W comp.alignShift) * pow2W comp.alignShift :=
            by
              have hS := Nat.add_sub_cancel
                (Nat.div fixed (pow2W comp.alignShift) * pow2W comp.alignShift)
                nPhase
              rw [Nat.mul_comm] at hDM
              rw [hDM] at hS
              exact hS
          have hBaseAdd : fixed - nPhase + nPhase = fixed := by
            rw [hBaseEq, Nat.mul_comm]; exact hDM
          have hStep1 :
              dstSizeFormula resTr trailing =
                rcRoundUp (fixed + trailing) comp.alignShift := by
            dsimp only [dstSizeFormula, resTr]
            rw [hBaseEq, ← rc_roundUp_add_mul, ← Nat.add_assoc, ← hBaseEq,
                hBaseAdd]
          have hEqFinal :
              dstSizeFormula resTr trailing =
                rcRoundUp (fieldOff + dstSizeFormula tr trailing)
                  comp.alignShift := by
            rw [hStep1]
            dsimp only [dstSizeFormula, fixed, compTr]
            have hBaseMod :=
              rc_roundUp_mod_zero (fieldOff + tr.sizeBase) tr.innerShift
            have hBaseMul :
                rcRoundUp (fieldOff + tr.sizeBase) tr.innerShift =
                  Nat.div (rcRoundUp (fieldOff + tr.sizeBase) tr.innerShift)
                    (pow2W tr.innerShift) * pow2W tr.innerShift := by
              have h := Nat.div_add_mod
                (rcRoundUp (fieldOff + tr.sizeBase) tr.innerShift)
                (pow2W tr.innerShift)
              change pow2W tr.innerShift * _ + Nat.mod _ _ = _ at h
              rw [hBaseMod, Nat.add_zero, Nat.mul_comm] at h; exact h.symm
            have hLhs :
                rcRoundUp
                  (rcRoundUp (fieldOff + tr.sizeBase) tr.innerShift +
                    tr.sizePhase + trailing)
                  comp.alignShift =
                rcRoundUp
                  (rcRoundUp
                    (rcRoundUp (fieldOff + tr.sizeBase) tr.innerShift +
                      (tr.sizePhase + trailing))
                    tr.innerShift)
                  comp.alignShift := by
              rw [Nat.add_assoc, rc_roundUp_roundUp_of_le hLeInner]
            rw [hLhs, hBaseMul, rc_roundUp_add_mul, ← hBaseMul]
            have hInnerMod :=
              rc_roundUp_mod_zero (tr.sizePhase + trailing) tr.innerShift
            have hInnerMul :
                rcRoundUp (tr.sizePhase + trailing) tr.innerShift =
                  Nat.div (rcRoundUp (tr.sizePhase + trailing) tr.innerShift)
                    (pow2W tr.innerShift) * pow2W tr.innerShift := by
              have h := Nat.div_add_mod
                (rcRoundUp (tr.sizePhase + trailing) tr.innerShift)
                (pow2W tr.innerShift)
              change pow2W tr.innerShift * _ + Nat.mod _ _ = _ at h
              rw [hInnerMod, Nat.add_zero, Nat.mul_comm] at h; exact h.symm
            have hRhs :
                rcRoundUp
                  (fieldOff + (tr.sizeBase +
                    rcRoundUp (tr.sizePhase + trailing) tr.innerShift))
                  comp.alignShift =
                rcRoundUp
                  (rcRoundUp
                    (fieldOff + tr.sizeBase +
                      rcRoundUp (tr.sizePhase + trailing) tr.innerShift)
                    tr.innerShift)
                  comp.alignShift := by
              rw [Nat.add_assoc, rc_roundUp_roundUp_of_le hLeInner]
            rw [hRhs, hInnerMul, Nat.add_comm (fieldOff + tr.sizeBase),
                rc_roundUp_add_mul, Nat.add_comm]
          refine ⟨hEqFinal, ?_⟩
          rw [hEqFinal]
          exact rc_roundUp_mod_zero _ comp.alignShift

private theorem rc_extendFields_packed1_aux :
    ∀ (fs : List DstLayoutModel) (curSz : Nat) (curUnp : Bool),
      AllSized fs →
      extendFieldsModel
        (some { alignShift := 0, sizeInfo := .sized curSz, unpadded := curUnp })
        (some 0) fs =
      some { alignShift := 0
           , sizeInfo := .sized (curSz + sumFieldSizes fs)
           , unpadded := curUnp && allFieldsUnpadded fs }
  | [], curSz, curUnp, _ => by
    dsimp only [extendFieldsModel, sumFieldSizes, allFieldsUnpadded]
    rw [Nat.add_zero, Bool.and_true]
  | f :: fs, curSz, curUnp, hAll => by
    cases hAll.1 with
    | intro fSz hfSz =>
      dsimp only [extendFieldsModel, extendLayoutModel, effAlignShift,
        sumFieldSizes, allFieldsUnpadded]
      rw [hfSz]
      dsimp only
      have hMin : Nat.min f.alignShift 0 = 0 := by
        cases f.alignShift <;> rfl
      rw [hMin, rc_roundUp_zero_shift, nat_beq_refl curSz, Bool.and_true]
      have hMax : Nat.max 0 0 = 0 := rfl
      rw [hMax, rc_extendFields_packed1_aux fs (curSz + fSz)
            (curUnp && f.unpadded) hAll.2,
          Nat.add_assoc, Bool.and_assoc]

/-- **Unbounded `#[repr(C, packed(1))]` Zero-Padding Law:**
For ANY arbitrary-length all-sized field list with `repr_align = none` and
`repr(packed(1))` (`packed = some 0`), `reprCLayoutModel` yields alignment `1`,
exact byte size `sumFieldSizes fields` (zero inter-field or trailing padding),
and `unpadded = allFieldsUnpadded fields`. -/
theorem repr_c_struct_packed1_no_padding (fields : List DstLayoutModel)
    (hAll : AllSized fields) :
    reprCLayoutModel none (some 0) fields =
      some { alignShift := 0
           , sizeInfo := .sized (sumFieldSizes fields)
           , unpadded := allFieldsUnpadded fields } := by
  dsimp only [reprCLayoutModel]
  rw [rc_extendFields_packed1_aux fields 0 true hAll, Nat.zero_add,
      Bool.true_and]
  dsimp only [padLayoutModel]
  rw [rc_roundUp_zero_shift, nat_beq_refl, Bool.and_true]

/-- **Fail-Closed Mid-Struct DST Rejection (`layout.rs:4097`):**
Whenever a slice DST appears anywhere before a non-empty suffix `post`,
`reprCLayoutModel` returns `none` regardless of prefix or suffix length. -/
theorem repr_c_struct_rejects_mid_dst (reprAlign packed : Option Nat)
    (pre : List DstLayoutModel) (dst next : DstLayoutModel)
    (post : List DstLayoutModel) (tr : TrailingDstModel)
    (hDst : dst.sizeInfo = .sliceDst tr) :
    reprCLayoutModel reprAlign packed (pre ++ dst :: next :: post) = none := by
  dsimp only [reprCLayoutModel]
  rw [rc_extendFields_append]
  cases hPre : extendFieldsModel
      (some { alignShift := match reprAlign with | none => 0 | some a => a
            , sizeInfo := .sized 0
            , unpadded := true })
      packed pre with
  | none => rfl
  | some cur =>
    dsimp only [extendFieldsModel, extendLayoutModel]
    cases hCur : cur.sizeInfo with
    | sliceDst _ => rfl
    | sized curSz =>
      rw [hDst]
      dsimp only [extendFieldsModel, extendLayoutModel]
      rw [rc_extendFields_none]

/-! ## 3. Beyond-Kani Multi-Field Witnesses (4-Field & 5-Field Structs) -/

/-- Concrete 4-field `#[repr(C)]` struct (`u8`, `u32`, `u8`, `u64`), 4-field
`#[repr(C)]` DST struct (`u8`, `u16`, `u8`, `[u32]`), and 5-field
`#[repr(C, packed(1))]` struct (`u8`, `u64`, `u16`, `u32`, `u8`) — concrete
spec-model witnesses beyond Kani's 3-field `#[kani::unwind(4)]` harness
(`layout.rs:1163`). -/
theorem repr_c_four_and_five_field_canaries :
    let fU8 : DstLayoutModel := ⟨0, .sized 1, true⟩
    let fU16 : DstLayoutModel := ⟨1, .sized 2, true⟩
    let fU32 : DstLayoutModel := ⟨2, .sized 4, true⟩
    let fU64 : DstLayoutModel := ⟨3, .sized 8, true⟩
    let fSliceU32 : DstLayoutModel := ⟨2, .sliceDst ⟨0, 4, 0, 2, 0⟩, true⟩
    -- 4-field sized struct: offsets 0, 4, 8, 16 -> size 24, align 8, padded
    reprCLayoutModel none none [fU8, fU32, fU8, fU64] =
      some ⟨3, .sized 24, false⟩ ∧
    -- 4-field DST struct: offsets 0, 2, 4, 8 -> offset 8, align 4
    reprCLayoutModel none none [fU8, fU16, fU8, fSliceU32] =
      some ⟨2, .sliceDst ⟨8, 4, 8, 2, 0⟩, false⟩ ∧
    -- 5-field packed(1) struct: exact sum 1+8+2+4+1 = 16, align 1, unpadded
    reprCLayoutModel none (some 0) [fU8, fU64, fU16, fU32, fU8] =
      some ⟨0, .sized 16, true⟩ ∧
    -- Negative control: mid-struct DST in 4-field struct rejected fail-closed
    reprCLayoutModel none none [fU8, fSliceU32, fU16, fU8] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end Anneal.Backend.Core.ZerocopyReprCStruct

end
