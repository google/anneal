-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Stdlib.Common
public import Anneal.Stdlib.SysrootNum

public section

namespace Anneal.Stdlib.SignedOverflow

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.SysrootNum

/-!
# Verified Signed Overflowing Arithmetic (`Anneal.Stdlib.SignedOverflow`)

Pure specifications, algebraic laws, trusted `CoreContracts` bridges, and
zero-`CoreCallOp` Profile v2 MIR models covering signed overflowing arithmetic
(`CoreCallOp.numOverflowing{Add,Sub,Mul} w true`) across all six integer
widths (`i8`, `i16`, `i32`, `i64`, `i128`, `isize`), closing the signed
follow-up gap noted in `Anneal.Stdlib.NumAlign`:
- `iN::overflowing_add` (`CoreCallOp.numOverflowingAdd w true`,
  `BinOp.addWithOverflow`)
- `iN::overflowing_sub` (`CoreCallOp.numOverflowingSub w true`,
  `BinOp.subWithOverflow`)
- `iN::overflowing_mul` (`CoreCallOp.numOverflowingMul w true`,
  `BinOp.mulWithOverflow`)

Highlights include exact two's-complement wrap-plus-overflow characterization
over `Int`, sign-based no-overflow theorems (opposite-sign addition and
same-sign subtraction), asymmetric `INT_MIN` wraparound laws
(`INT_MIN - 1 = (INT_MAX, true)`, `INT_MIN * (-1) = (INT_MIN, true)`,
`0 - INT_MIN = (INT_MIN, true)`), agreement with `SysrootNum.specWrapInt`,
trusted `CoreContracts` bridges (`infallible` and `outcome`), and bidirectional
equivalence with zero-`CoreCallOp` Profile v2 MIR bodies.

Gap: all operational MIR bodies in this module use synthetic
`anneal::stdlib_model::signed_overflow::*` identities and by-value signatures
rather than captured sysroot `core::num` MIR; automated bridging to captured
sysroot `core` bodies remains separate from this library.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Exact signed overflow predicate at width `w`: `true` iff mathematical `x`
lies outside `[-2^(bits-1), 2^(bits-1))`. -/
@[expose] def specSignedOverflowFlag (w : IntWidth) (x : Int) : Bool :=
  decide (x < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
    x ≥ Int.ofNat (intWidthHalfModulus w))

/-- Pure specification of a signed overflowing arithmetic outcome at width
`w`: `(wrapped_signed_value, overflowed)`. -/
@[expose] noncomputable def specSignedOverflowingPair (w : IntWidth)
    (x : Int) : Int × Bool :=
  (specWrapInt w true x, specSignedOverflowFlag w x)

/-- Pure mathematical specification of `iN::overflowing_add(a, b)` at signed
width `w`. -/
@[expose] noncomputable def specSignedOverflowingAdd (w : IntWidth)
    (a b : Int) : Int × Bool :=
  specSignedOverflowingPair w (a + b)

/-- Pure mathematical specification of `iN::overflowing_sub(a, b)` at signed
width `w`. -/
@[expose] noncomputable def specSignedOverflowingSub (w : IntWidth)
    (a b : Int) : Int × Bool :=
  specSignedOverflowingPair w (a - b)

/-- Pure mathematical specification of `iN::overflowing_mul(a, b)` at signed
width `w`. -/
@[expose] noncomputable def specSignedOverflowingMul (w : IntWidth)
    (a b : Int) : Int × Bool :=
  specSignedOverflowingPair w (a * b)

/-- Encode a signed `(Int, Bool)` overflowing pair at width `w` as a Profile v2
`.tuple [.scalar (encodeScalar w true p.1), .bool p.2]` value. -/
@[expose] noncomputable def sintOverflowingPairVal (w : IntWidth)
    (p : Int × Bool) : Val :=
  .tuple [.scalar (encodeScalar w true p.1), .bool p.2]

private theorem so_bool_beq_refl (b : Bool) : (b == b) = true := by
  cases b <;> rfl

private theorem so_tuple_beq_refl (w : IntWidth) :
    MirTy.beq (.tuple [.int w true, .bool]) (.tuple [.int w true, .bool]) =
      true := by
  cases w <;> rfl

private theorem so_same_sint_guard_false (w : IntWidth) :
    (!(IntWidth.beq w w && (true == true))) = false := by
  rw [stdlib_intWidth_beq_refl w]
  rfl

private theorem so_neg_half_eq_negSucc (w : IntWidth) :
    Neg.neg (Int.ofNat (intWidthHalfModulus w)) =
      Int.negSucc (intWidthHalfModulus w - 1) := by
  have hPos := intWidthHalfModulus_pos w
  cases hH : intWidthHalfModulus w with
  | zero => rw [hH] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ k => rfl

private theorem so_int_sub_ofNat_negSucc (a b : Nat) :
    Int.ofNat a - Int.negSucc b = Int.ofNat (a + (b + 1)) :=
  rfl

private theorem so_int_negSucc_add_negSucc (a b : Nat) :
    Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) :=
  rfl

private theorem so_int_negSucc_sub_ofNat (a b : Nat) :
    Int.negSucc a - Int.ofNat b = Int.negSucc (a + b) := by
  cases b with
  | zero => rfl
  | succ b' => rfl

private theorem so_int_negSucc_sub_negSucc (a b : Nat) :
    Int.negSucc a - Int.negSucc b = Int.subNatNat (b + 1) (a + 1) :=
  rfl

private theorem so_int_mul_comm (a b : Int) : a * b = b * a := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => exact congrArg Int.ofNat (Nat.mul_comm x y)
    | negSucc y =>
      change Int.negOfNat (x * (y + 1)) = Int.negOfNat ((y + 1) * x)
      rw [Nat.mul_comm x (y + 1)]
  | negSucc x =>
    cases b with
    | ofNat y =>
      change Int.negOfNat ((x + 1) * y) = Int.negOfNat (y * (x + 1))
      rw [Nat.mul_comm (x + 1) y]
    | negSucc y =>
      change Int.ofNat ((x + 1) * (y + 1)) = Int.ofNat ((y + 1) * (x + 1))
      rw [Nat.mul_comm (x + 1) (y + 1)]

private theorem so_int_not_ofNat_lt_zero (n : Nat) :
    ¬ (Int.ofNat n < 0) :=
  fun h => int_not_lt_of_ge (int_ofNat_zero_le n) h

private theorem so_int_add_comm (a b : Int) : a + b = b + a := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => exact congrArg Int.ofNat (Nat.add_comm x y)
    | negSucc y => rfl
  | negSucc x =>
    cases b with
    | ofNat y => rfl
    | negSucc y =>
      rw [so_int_negSucc_add_negSucc, so_int_negSucc_add_negSucc,
        Nat.add_comm x y]

private theorem so_int_not_le_of_lt {a b : Int} (h : a < b) : ¬ (b ≤ a) :=
  fun hLe => int_not_lt_of_ge hLe h

private theorem so_int_not_lt_of_ge {a b : Int} (h : b ≤ a) : ¬ (a < b) :=
  int_not_lt_of_ge h

private theorem so_int_le_of_not_lt {a b : Int} (h : ¬ a < b) : b ≤ a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact (int_ofNat_le_iff n m).mpr
        (Nat.le_of_not_lt fun hLt => h ((int_ofNat_lt_iff m n).mpr hLt))
    | negSucc n => exact int_negSucc_le_ofNat n m
  | negSucc m =>
    cases b with
    | ofNat n => exact False.elim (h (int_negSucc_lt_ofNat m n))
    | negSucc n =>
      exact (int_negSucc_le_negSucc_iff n m).mpr
        (Nat.le_of_not_lt fun hLt =>
          h ((int_negSucc_lt_negSucc_iff m n).mpr hLt))

private theorem so_subNatNat_in_signed_bounds (w : IntWidth) {p q : Nat}
    (hp : p ≤ intWidthHalfModulus w) (hq : q ≤ intWidthHalfModulus w)
    (hpLt : p < intWidthHalfModulus w ∨ 0 < q) :
    scalarInBounds w true (Int.subNatNat p q) := by
  unfold scalarInBounds scalarMinInt scalarUpperBoundInt
  rw [so_neg_half_eq_negSucc w]
  cases Nat.lt_or_ge p q with
  | inr hGe =>
    rw [int_subNatNat_of_le hGe]
    have hLt : p - q < intWidthHalfModulus w := by
      cases hpLt with
      | inl hp' => exact Nat.lt_of_le_of_lt (Nat.sub_le p q) hp'
      | inr hqPos =>
        have hSubLt : p - q < p :=
          Nat.sub_lt (Nat.lt_of_lt_of_le hqPos hGe) hqPos
        exact Nat.lt_of_lt_of_le hSubLt hp
    exact ⟨int_negSucc_le_ofNat _ _, (int_ofNat_lt_iff _ _).mpr hLt⟩
  | inl hLt =>
    rw [int_subNatNat_of_lt hLt]
    have hPos : 0 < q - p := Nat.sub_pos_of_lt hLt
    have hLe : q - p - 1 ≤ intWidthHalfModulus w - 1 :=
      Nat.sub_le_sub_right (Nat.le_trans (Nat.sub_le q p) hq) 1
    exact ⟨(int_negSucc_le_negSucc_iff _ _).mpr hLe, int_negSucc_lt_ofNat _ _⟩

private theorem so_encodeScalar_specWrapInt (w : IntWidth) (x : Int) :
    encodeScalar w true (specWrapInt w true x) = encodeScalar w true x := by
  rw [← decodeScalar_encodeScalar w true x]
  exact encodeScalar_decodeScalar (checkValV2_encodeScalar w true x)

/-- Exact equivalence between `specSignedOverflowFlag` returning `true` and
lying outside `scalarInBounds w true x`. -/
theorem specSignedOverflowFlag_eq_true_iff (w : IntWidth) (x : Int) :
    specSignedOverflowFlag w x = true ↔ ¬ scalarInBounds w true x := by
  unfold specSignedOverflowFlag scalarInBounds scalarMinInt scalarUpperBoundInt
  constructor
  · intro hFlag hIn
    have hOr : x < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
        Int.ofNat (intWidthHalfModulus w) ≤ x := of_decide_eq_true hFlag
    cases hOr with
    | inl hLt => exact so_int_not_le_of_lt hLt hIn.1
    | inr hGe => exact so_int_not_lt_of_ge hGe hIn.2
  · intro hNotIn
    apply decide_eq_true
    cases hLo : decide (x < Neg.neg (Int.ofNat (intWidthHalfModulus w))) with
    | true => exact Or.inl (of_decide_eq_true hLo)
    | false =>
      cases hHi : decide (Int.ofNat (intWidthHalfModulus w) ≤ x) with
      | true => exact Or.inr (of_decide_eq_true hHi)
      | false =>
        have h1 : Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ x :=
          so_int_le_of_not_lt (of_decide_eq_false hLo)
        have h2 : x < Int.ofNat (intWidthHalfModulus w) := by
          have hNotGe := of_decide_eq_false hHi
          cases hLt : decide (x < Int.ofNat (intWidthHalfModulus w)) with
          | true => exact of_decide_eq_true hLt
          | false =>
            exact False.elim (hNotGe
              (so_int_le_of_not_lt (of_decide_eq_false hLt)))
        exact False.elim (hNotIn ⟨h1, h2⟩)

/-- `specSignedOverflowFlag w x = false` iff `scalarInBounds w true x`. -/
theorem specSignedOverflowFlag_eq_false_iff (w : IntWidth) (x : Int) :
    specSignedOverflowFlag w x = false ↔ scalarInBounds w true x := by
  have h := specSignedOverflowFlag_eq_true_iff w x
  constructor
  · intro hF
    cases hLo : decide (x < Neg.neg (Int.ofNat (intWidthHalfModulus w))) with
    | true =>
      have hT : specSignedOverflowFlag w x = true := by
        unfold specSignedOverflowFlag
        exact decide_eq_true (Or.inl (of_decide_eq_true hLo))
      rw [hT] at hF; cases hF
    | false =>
      cases hHi : decide (Int.ofNat (intWidthHalfModulus w) ≤ x) with
      | true =>
        have hT : specSignedOverflowFlag w x = true := by
          unfold specSignedOverflowFlag
          exact decide_eq_true (Or.inr (of_decide_eq_true hHi))
        rw [hT] at hF; cases hF
      | false =>
        have h1 : Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ x :=
          so_int_le_of_not_lt (of_decide_eq_false hLo)
        have h2 : x < Int.ofNat (intWidthHalfModulus w) := by
          have hNotGe := of_decide_eq_false hHi
          cases hLt : decide (x < Int.ofNat (intWidthHalfModulus w)) with
          | true => exact of_decide_eq_true hLt
          | false =>
            exact False.elim (hNotGe
              (so_int_le_of_not_lt (of_decide_eq_false hLt)))
        exact ⟨h1, h2⟩
  · intro hIn
    cases hF : specSignedOverflowFlag w x with
    | false => rfl
    | true => exact False.elim (h.mp hF hIn)

/-- The wrapped value of `specSignedOverflowingPair` equals `specWrapInt`. -/
theorem specSignedOverflowingPair_fst_eq_specWrapInt (w : IntWidth) (x : Int) :
    (specSignedOverflowingPair w x).1 = specWrapInt w true x := rfl

/-- `specSignedOverflowingPair` returns the exact un-wrapped value iff the
overflow flag is `false`. -/
theorem specSignedOverflowingPair_eq_self_iff_not_ovf (w : IntWidth) (x : Int) :
    (specSignedOverflowingPair w x).1 = x ↔
      (specSignedOverflowingPair w x).2 = false := by
  exact (specWrapInt_eq_self_iff w true x).trans
    (specSignedOverflowFlag_eq_false_iff w x).symm

/-- Agreement with `SysrootNum.specSysrootWrappingAdd/Sub/Mul` on the wrapped
component. -/
theorem specSignedOverflowing_fst_eq_sysrootWrapping (w : IntWidth)
    (a b : Int) :
    (specSignedOverflowingAdd w a b).1 = specSysrootWrappingAdd w true a b ∧
    (specSignedOverflowingSub w a b).1 = specSysrootWrappingSub w true a b ∧
    (specSignedOverflowingMul w a b).1 = specSysrootWrappingMul w true a b :=
  ⟨rfl, rfl, rfl⟩

/-- When `scalarInBounds w true x` holds, `specSignedOverflowingPair w x`
returns `(x, false)`. -/
theorem specSignedOverflowingPair_of_inBounds {w : IntWidth} {x : Int}
    (h : scalarInBounds w true x) :
    specSignedOverflowingPair w x = (x, false) := by
  unfold specSignedOverflowingPair
  rw [specWrapInt_eq_self_of_inBounds h,
    (specSignedOverflowFlag_eq_false_iff w x).mpr h]

/-- `specSignedOverflowingAdd` is commutative. -/
theorem specSignedOverflowingAdd_comm (w : IntWidth) (a b : Int) :
    specSignedOverflowingAdd w a b = specSignedOverflowingAdd w b a := by
  unfold specSignedOverflowingAdd
  rw [so_int_add_comm a b]

/-- `specSignedOverflowingMul` is commutative. -/
theorem specSignedOverflowingMul_comm (w : IntWidth) (a b : Int) :
    specSignedOverflowingMul w a b = specSignedOverflowingMul w b a := by
  unfold specSignedOverflowingMul
  rw [so_int_mul_comm a b]

/-- Adding two in-bounds signed integers with opposite signs never overflows
and yields `(a + b, false)`. -/
theorem specSignedOverflowingAdd_opposite_signs_no_overflow {w : IntWidth}
    {a b : Int} (ha : scalarInBounds w true a) (hb : scalarInBounds w true b)
    (hOpp : (0 ≤ a ∧ b < 0) ∨ (a < 0 ∧ 0 ≤ b)) :
    specSignedOverflowingAdd w a b = (a + b, false) := by
  apply specSignedOverflowingPair_of_inBounds
  unfold scalarInBounds scalarMinInt scalarUpperBoundInt at ha hb
  rw [so_neg_half_eq_negSucc w] at ha hb
  cases hOpp with
  | inl hANegB =>
    cases a with
    | negSucc m => exact False.elim (int_not_ofNat_le_negSucc 0 m hANegB.1)
    | ofNat m =>
      cases b with
      | ofNat n => exact False.elim (so_int_not_ofNat_lt_zero n hANegB.2)
      | negSucc n =>
        have hmLt := (int_ofNat_lt_iff m (intWidthHalfModulus w)).mp ha.2
        have hnLe : n + 1 ≤ intWidthHalfModulus w := by
          have hn := (int_negSucc_le_negSucc_iff _ _).mp hb.1
          exact Nat.succ_le_of_lt
            (Nat.lt_of_le_of_lt hn
              (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one))
        exact so_subNatNat_in_signed_bounds w (Nat.le_of_lt hmLt) hnLe
          (Or.inl hmLt)
  | inr hNegAPosB =>
    cases a with
    | ofNat m => exact False.elim (so_int_not_ofNat_lt_zero m hNegAPosB.1)
    | negSucc m =>
      cases b with
      | negSucc n => exact False.elim (int_not_ofNat_le_negSucc 0 n hNegAPosB.2)
      | ofNat n =>
        have hnLt := (int_ofNat_lt_iff n (intWidthHalfModulus w)).mp hb.2
        have hmLe : m + 1 ≤ intWidthHalfModulus w := by
          have hm := (int_negSucc_le_negSucc_iff _ _).mp ha.1
          exact Nat.succ_le_of_lt
            (Nat.lt_of_le_of_lt hm
              (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one))
        rw [so_int_add_comm]
        exact so_subNatNat_in_signed_bounds w (Nat.le_of_lt hnLt) hmLe
          (Or.inl hnLt)

/-- Subtracting two in-bounds signed integers with the same sign never
overflows and yields `(a - b, false)`. -/
theorem specSignedOverflowingSub_same_signs_no_overflow {w : IntWidth}
    {a b : Int} (ha : scalarInBounds w true a) (hb : scalarInBounds w true b)
    (hSame : (0 ≤ a ∧ 0 ≤ b) ∨ (a < 0 ∧ b < 0)) :
    specSignedOverflowingSub w a b = (a - b, false) := by
  apply specSignedOverflowingPair_of_inBounds
  unfold scalarInBounds scalarMinInt scalarUpperBoundInt at ha hb
  rw [so_neg_half_eq_negSucc w] at ha hb
  cases hSame with
  | inl hPos =>
    cases a with
    | negSucc m => exact False.elim (int_not_ofNat_le_negSucc 0 m hPos.1)
    | ofNat m =>
      cases b with
      | negSucc n => exact False.elim (int_not_ofNat_le_negSucc 0 n hPos.2)
      | ofNat n =>
        have hmLt := (int_ofNat_lt_iff m (intWidthHalfModulus w)).mp ha.2
        have hnLt := (int_ofNat_lt_iff n (intWidthHalfModulus w)).mp hb.2
        rw [int_ofNat_sub_eq_subNatNat]
        exact so_subNatNat_in_signed_bounds w (Nat.le_of_lt hmLt)
          (Nat.le_of_lt hnLt) (Or.inl hmLt)
  | inr hNeg =>
    cases a with
    | ofNat m => exact False.elim (so_int_not_ofNat_lt_zero m hNeg.1)
    | negSucc m =>
      cases b with
      | ofNat n => exact False.elim (so_int_not_ofNat_lt_zero n hNeg.2)
      | negSucc n =>
        have hmLe : m + 1 ≤ intWidthHalfModulus w := by
          have hm := (int_negSucc_le_negSucc_iff _ _).mp ha.1
          exact Nat.succ_le_of_lt
            (Nat.lt_of_le_of_lt hm
              (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one))
        have hnLe : n + 1 ≤ intWidthHalfModulus w := by
          have hn := (int_negSucc_le_negSucc_iff _ _).mp hb.1
          exact Nat.succ_le_of_lt
            (Nat.lt_of_le_of_lt hn
              (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one))
        rw [so_int_negSucc_sub_negSucc]
        exact so_subNatNat_in_signed_bounds w hnLe hmLe
          (Or.inr (Nat.zero_lt_succ m))

/-- `I_MAX.overflowing_add(1) = (I_MIN, true)` across all six widths. -/
theorem specSignedOverflowingAdd_max_one (w : IntWidth) :
    specSignedOverflowingAdd w (scalarMaxInt w true) 1 =
      (scalarMinInt w true, true) := by
  have hSum : scalarMaxInt w true + 1 = Int.ofNat (intWidthHalfModulus w) := by
    change Int.ofNat (intWidthHalfModulus w - 1) + Int.ofNat 1 =
      Int.ofNat (intWidthHalfModulus w)
    exact congrArg Int.ofNat (Nat.sub_add_cancel (intWidthHalfModulus_pos w))
  unfold specSignedOverflowingAdd specSignedOverflowingPair
  rw [hSum]
  have hOvf : specSignedOverflowFlag w (Int.ofNat (intWidthHalfModulus w)) =
      true := by
    apply (specSignedOverflowFlag_eq_true_iff w _).mpr
    intro hIn
    exact so_int_not_le_of_lt hIn.2 (int_le_refl _)
  have hModLt : intWidthHalfModulus w < uintMod w :=
    intWidthHalfModulus_lt_modulus w
  have hWrap : specWrapInt w true (Int.ofNat (intWidthHalfModulus w)) =
      scalarMinInt w true := by
    change (if Nat.blt (specWrapBits w (Int.ofNat (intWidthHalfModulus w)))
          (intWidthHalfModulus w) then
        Int.ofNat (specWrapBits w (Int.ofNat (intWidthHalfModulus w)))
      else
        Int.negSucc (uintMod w -
          specWrapBits w (Int.ofNat (intWidthHalfModulus w)) - 1)) =
      Neg.neg (Int.ofNat (intWidthHalfModulus w))
    rw [specWrapBits_ofNat, nat_mod_eq_of_lt hModLt,
      nat_blt_false (Nat.le_refl _), so_neg_half_eq_negSucc w]
    change Int.negSucc (uintMod w - intWidthHalfModulus w - 1) =
      Int.negSucc (intWidthHalfModulus w - 1)
    have hHalfSub : uintMod w - intWidthHalfModulus w =
        intWidthHalfModulus w := by
      change intWidthModulus w - intWidthHalfModulus w = intWidthHalfModulus w
      rw [intWidthModulus_eq_half_add_half w, Nat.add_sub_cancel]
    rw [hHalfSub]
  rw [hWrap, hOvf]

/-- `I_MIN.overflowing_sub(1) = (I_MAX, true)` across all six widths. -/
theorem specSignedOverflowingSub_min_one (w : IntWidth) :
    specSignedOverflowingSub w (scalarMinInt w true) 1 =
      (scalarMaxInt w true, true) := by
  have hDiff : scalarMinInt w true - 1 =
      Int.negSucc (intWidthHalfModulus w) := by
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) - Int.ofNat 1 = _
    rw [so_neg_half_eq_negSucc w, so_int_negSucc_sub_ofNat,
      Nat.sub_add_cancel (intWidthHalfModulus_pos w)]
  unfold specSignedOverflowingSub specSignedOverflowingPair
  rw [hDiff]
  have hOvf : specSignedOverflowFlag w (Int.negSucc (intWidthHalfModulus w)) =
      true := by
    apply (specSignedOverflowFlag_eq_true_iff w _).mpr
    intro hIn
    have hGe : Int.negSucc (intWidthHalfModulus w - 1) ≤
        Int.negSucc (intWidthHalfModulus w) := by
      have hMin := hIn.1
      change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤
        Int.negSucc (intWidthHalfModulus w) at hMin
      rw [so_neg_half_eq_negSucc w] at hMin
      exact hMin
    have hLe := (int_negSucc_le_negSucc_iff _ _).mp hGe
    exact Nat.not_le_of_gt
      (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one) hLe
  have hModLt : intWidthHalfModulus w < uintMod w :=
    intWidthHalfModulus_lt_modulus w
  have hSubMod : uintMod w - (intWidthHalfModulus w + 1) =
      intWidthHalfModulus w - 1 := by
    change intWidthModulus w - (intWidthHalfModulus w + 1) =
      intWidthHalfModulus w - 1
    rw [intWidthModulus_eq_half_add_half w, ← Nat.sub_sub, Nat.add_sub_cancel]
  have hWrap : specWrapInt w true (Int.negSucc (intWidthHalfModulus w)) =
      scalarMaxInt w true := by
    change (if Nat.blt (specWrapBits w (Int.negSucc (intWidthHalfModulus w)))
          (intWidthHalfModulus w) then
        Int.ofNat (specWrapBits w (Int.negSucc (intWidthHalfModulus w)))
      else
        Int.negSucc (uintMod w -
          specWrapBits w (Int.negSucc (intWidthHalfModulus w)) - 1)) =
      Int.ofNat (intWidthHalfModulus w - 1)
    rw [specWrapBits_negSucc, nat_mod_eq_of_lt hModLt, hSubMod,
      nat_blt_true (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one)]
    rfl
  rw [hWrap, hOvf]

/-- `I_MIN.overflowing_mul(-1) = (I_MIN, true)` across all six widths. -/
theorem specSignedOverflowingMul_min_neg_one (w : IntWidth) :
    specSignedOverflowingMul w (scalarMinInt w true) (Neg.neg 1) =
      (scalarMinInt w true, true) := by
  have hProd : scalarMinInt w true * Neg.neg 1 =
      Int.ofNat (intWidthHalfModulus w) := by
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) * Int.negSucc 0 = _
    rw [so_neg_half_eq_negSucc w]
    change Int.ofNat ((intWidthHalfModulus w - 1 + 1) * (0 + 1)) = _
    rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w), Nat.mul_one]
  unfold specSignedOverflowingMul specSignedOverflowingPair
  rw [hProd]
  have hMax := specSignedOverflowingAdd_max_one w
  unfold specSignedOverflowingAdd specSignedOverflowingPair at hMax
  have hMaxEq :
      scalarMaxInt w true + 1 = Int.ofNat (intWidthHalfModulus w) := by
    change Int.ofNat (intWidthHalfModulus w - 1) + Int.ofNat 1 = _
    exact congrArg Int.ofNat (Nat.sub_add_cancel (intWidthHalfModulus_pos w))
  rw [hMaxEq] at hMax
  exact hMax

/-- `(0_iN).overflowing_sub(I_MIN) = (I_MIN, true)` across all six widths. -/
theorem specSignedOverflowingSub_zero_min (w : IntWidth) :
    specSignedOverflowingSub w 0 (scalarMinInt w true) =
      (scalarMinInt w true, true) := by
  have hDiff : 0 - scalarMinInt w true = Int.ofNat (intWidthHalfModulus w) := by
    change Int.ofNat 0 - Neg.neg (Int.ofNat (intWidthHalfModulus w)) = _
    rw [so_neg_half_eq_negSucc w, so_int_sub_ofNat_negSucc, Nat.zero_add,
      Nat.sub_add_cancel (intWidthHalfModulus_pos w)]
  unfold specSignedOverflowingSub specSignedOverflowingPair
  rw [hDiff]
  have hMax := specSignedOverflowingAdd_max_one w
  unfold specSignedOverflowingAdd specSignedOverflowingPair at hMax
  have hMaxEq :
      scalarMaxInt w true + 1 = Int.ofNat (intWidthHalfModulus w) := by
    change Int.ofNat (intWidthHalfModulus w - 1) + Int.ofNat 1 = _
    exact congrArg Int.ofNat (Nat.sub_add_cancel (intWidthHalfModulus_pos w))
  rw [hMaxEq] at hMax
  exact hMax

/-! ## Trusted `CoreContracts` Bridges (`s = true`) -/

private theorem so_truncateScalarWithHostOverflow_signed (w : IntWidth)
    (v : Int) :
    truncateScalarWithHostOverflow w true v =
      .ok (encodeScalar w true v, specSignedOverflowFlag w v) := by
  unfold truncateScalarWithHostOverflow intHostOverflow
  rw [truncateScalar_signed_eq w v]
  dsimp only
  change Except.ok (encodeScalar w true v,
      ((decide (v < Neg.neg (HPow.hPow (2 : Int) 127)) ||
          decide (v ≥ HPow.hPow (2 : Int) 127)) ||
        (signExtendBits w (truncateBits w (bvOfInt 128 v)) !=
          bvToInt (bvOfInt 128 v)))) =
    Except.ok (encodeScalar w true v, specSignedOverflowFlag w v)
  rw [signed_overflow_flag_eq w v]
  rfl

private def soCoreMath (op : BinOp) (l r : Int) : Int :=
  match op with
  | .add => l + r
  | .sub => l - r
  | _ => l * r

private theorem so_pair_eq (w : IntWidth) (x : Int) :
    Val.tuple [.scalar (encodeScalar w true x),
      .bool (specSignedOverflowFlag w x)] =
      sintOverflowingPairVal w (specSignedOverflowingPair w x) := by
  unfold sintOverflowingPairVal specSignedOverflowingPair
  dsimp only
  rw [so_encodeScalar_specWrapInt w x]

private theorem so_execOverflowingArith_signed (op : BinOp) (w : IntWidth)
    (lSv rSv : ScalarVal) (m : MemoryState)
    (hOp : op = .add ∨ op = .sub ∨ op = .mul) :
    execOverflowingArith op w true lSv rSv m =
      .ok (sintOverflowingPairVal w
        (specSignedOverflowingPair w
          (soCoreMath op (decodeScalar lSv) (decodeScalar rSv))), m) := by
  cases hOp with
  | inl h =>
    subst h
    unfold execOverflowingArith soCoreMath
    dsimp only
    rw [so_truncateScalarWithHostOverflow_signed w _]
    exact congrArg (fun p => Except.ok (p, m)) (so_pair_eq w _)
  | inr hRest =>
    cases hRest with
    | inl h =>
      subst h
      unfold execOverflowingArith soCoreMath
      dsimp only
      rw [so_truncateScalarWithHostOverflow_signed w _]
      exact congrArg (fun p => Except.ok (p, m)) (so_pair_eq w _)
    | inr h =>
      subst h
      unfold execOverflowingArith soCoreMath
      dsimp only
      rw [so_truncateScalarWithHostOverflow_signed w _]
      exact congrArg (fun p => Except.ok (p, m)) (so_pair_eq w _)

/-- Bridge between trusted `CoreCallOp.numOverflowingAdd w true` (`infallible`)
and `specSignedOverflowingAdd` across all six signed widths. -/
theorem coreCall_signedNumOverflowingAdd_eq_spec {m : MemoryState}
    {w : IntWidth} (a b : ScalarVal) :
    execCoreContractOpInfallible m (.numOverflowingAdd w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.tuple [.int w true, .bool]) =
      .ok (sintOverflowingPairVal w
        (specSignedOverflowingAdd w (decodeScalar a) (decodeScalar b)), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, so_bool_beq_refl true, so_tuple_beq_refl w,
    ite_false_of (fun hc => by cases hc)]
  exact so_execOverflowingArith_signed .add w a b m (Or.inl rfl)

/-- Bridge between trusted `CoreCallOp.numOverflowingAdd w true` (`outcome`)
and `specSignedOverflowingAdd` across all six signed widths. -/
theorem coreCall_signedNumOverflowingAdd_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} (a b : ScalarVal) :
    execCoreContractOpOutcome m (.numOverflowingAdd w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.tuple [.int w true, .bool]) =
      .ok (sintOverflowingPairVal w
        (specSignedOverflowingAdd w (decodeScalar a) (decodeScalar b))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numOverflowingAdd w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.tuple [.int w true, .bool])) = _
  rw [coreCall_signedNumOverflowingAdd_eq_spec a b]
  rfl

/-- Bridge between trusted `CoreCallOp.numOverflowingSub w true` (`infallible`)
and `specSignedOverflowingSub` across all six signed widths. -/
theorem coreCall_signedNumOverflowingSub_eq_spec {m : MemoryState}
    {w : IntWidth} (a b : ScalarVal) :
    execCoreContractOpInfallible m (.numOverflowingSub w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.tuple [.int w true, .bool]) =
      .ok (sintOverflowingPairVal w
        (specSignedOverflowingSub w (decodeScalar a) (decodeScalar b)), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, so_bool_beq_refl true, so_tuple_beq_refl w,
    ite_false_of (fun hc => by cases hc)]
  exact so_execOverflowingArith_signed .sub w a b m (Or.inr (Or.inl rfl))

/-- Bridge between trusted `CoreCallOp.numOverflowingSub w true` (`outcome`)
and `specSignedOverflowingSub` across all six signed widths. -/
theorem coreCall_signedNumOverflowingSub_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} (a b : ScalarVal) :
    execCoreContractOpOutcome m (.numOverflowingSub w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.tuple [.int w true, .bool]) =
      .ok (sintOverflowingPairVal w
        (specSignedOverflowingSub w (decodeScalar a) (decodeScalar b))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numOverflowingSub w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.tuple [.int w true, .bool])) = _
  rw [coreCall_signedNumOverflowingSub_eq_spec a b]
  rfl

/-- Bridge between trusted `CoreCallOp.numOverflowingMul w true` (`infallible`)
and `specSignedOverflowingMul` across all six signed widths. -/
theorem coreCall_signedNumOverflowingMul_eq_spec {m : MemoryState}
    {w : IntWidth} (a b : ScalarVal) :
    execCoreContractOpInfallible m (.numOverflowingMul w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.tuple [.int w true, .bool]) =
      .ok (sintOverflowingPairVal w
        (specSignedOverflowingMul w (decodeScalar a) (decodeScalar b)), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, so_bool_beq_refl true, so_tuple_beq_refl w,
    ite_false_of (fun hc => by cases hc)]
  exact so_execOverflowingArith_signed .mul w a b m (Or.inr (Or.inr rfl))

/-- Bridge between trusted `CoreCallOp.numOverflowingMul w true` (`outcome`)
and `specSignedOverflowingMul` across all six signed widths. -/
theorem coreCall_signedNumOverflowingMul_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} (a b : ScalarVal) :
    execCoreContractOpOutcome m (.numOverflowingMul w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.tuple [.int w true, .bool]) =
      .ok (sintOverflowingPairVal w
        (specSignedOverflowingMul w (decodeScalar a) (decodeScalar b))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numOverflowingMul w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.tuple [.int w true, .bool])) = _
  rw [coreCall_signedNumOverflowingMul_eq_spec a b]
  rfl

/-! ## Zero-`CoreCallOp` Profile v2 MIR Bodies & Static Admission -/

/-- Shared constructor for zero-`CoreCallOp` signed overflowing arithmetic
bodies `iN::overflowing_{add,sub,mul}`. Locals: `_0 : (iN, bool)`, `_1 : iN`,
`_2 : iN`. -/
@[expose] noncomputable def sintOverflowingOpBody (id : String) (op : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.tuple [.int w true, .bool], .int w true, .int w true]
    basicBlocks := [
      -- bb0: _0 = BinOp(_1, _2); return
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `iN::overflowing_add(self, rhs) -> (iN, bool)`. -/
@[expose] noncomputable def sintOverflowingAddBody (w : IntWidth) : Body :=
  sintOverflowingOpBody "anneal::stdlib_model::signed_overflow::overflowing_add"
    .addWithOverflow w

/-- Pure-MIR `Body` for `iN::overflowing_sub(self, rhs) -> (iN, bool)`. -/
@[expose] noncomputable def sintOverflowingSubBody (w : IntWidth) : Body :=
  sintOverflowingOpBody "anneal::stdlib_model::signed_overflow::overflowing_sub"
    .subWithOverflow w

/-- Pure-MIR `Body` for `iN::overflowing_mul(self, rhs) -> (iN, bool)`. -/
@[expose] noncomputable def sintOverflowingMulBody (w : IntWidth) : Body :=
  sintOverflowingOpBody "anneal::stdlib_model::signed_overflow::overflowing_mul"
    .mulWithOverflow w

/-- `sintOverflowingAddBody w` is statically admitted under Profile v2. -/
theorem sintOverflowingAddBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintOverflowingAddBody w))
      (sintOverflowingAddBody w) = true := by
  cases w <;> rfl

/-- `sintOverflowingSubBody w` is statically admitted under Profile v2. -/
theorem sintOverflowingSubBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintOverflowingSubBody w))
      (sintOverflowingSubBody w) = true := by
  cases w <;> rfl

/-- `sintOverflowingMulBody w` is statically admitted under Profile v2. -/
theorem sintOverflowingMulBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintOverflowingMulBody w))
      (sintOverflowingMulBody w) = true := by
  cases w <;> rfl

/-! ## Operational Profile v2 Execution & `CoreContracts` Equivalence -/

private theorem so_checkVal_sint_meta {w : IntWidth} {sv : ScalarVal}
    (h : checkVal (.scalar sv) (.int w true) = true) :
    sv.width = w ∧ sv.signed = true := by
  let ⟨bits, hEq, _⟩ := checkVal_int_iff.mp h
  injection hEq with hSv
  subst hSv
  exact ⟨rfl, rfl⟩

private def soMirMath (op : BinOp) (l r : Int) : Int :=
  match op with
  | .addWithOverflow => l + r
  | .subWithOverflow => l - r
  | _ => l * r

private theorem so_evalWithOverflow_signed_of_res (w : IntWidth)
    (result : Int) :
    (match truncateScalar w true result with
      | Except.error k => Except.error k
      | Except.ok (val, lossy) =>
        if ((decide (result < Neg.neg (HPow.hPow (2 : Int) 127)) ||
              decide (result ≥ HPow.hPow (2 : Int) 127)) || lossy) && false
        then Except.error FaultKind.undefined
        else if true
        then Except.ok (Val.tuple [Val.scalar val,
          Val.bool ((decide (result < Neg.neg (HPow.hPow (2 : Int) 127)) ||
            decide (result ≥ HPow.hPow (2 : Int) 127)) || lossy)])
        else Except.ok (Val.scalar val)) =
      Except.ok
        (sintOverflowingPairVal w (specSignedOverflowingPair w result)) := by
  rw [truncateScalar_signed_eq w result]
  dsimp only
  rw [ite_bool_false (Bool.and_false _), ite_bool_true rfl,
    signed_overflow_flag_eq w result]
  exact congrArg Except.ok (so_pair_eq w result)

private theorem so_evalBinOp_withOverflow_signed {op : BinOp}
    (hOp : op = .addWithOverflow ∨ op = .subWithOverflow ∨
      op = .mulWithOverflow)
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    evalBinOp op (.scalar a) (.scalar b) =
      .ok (sintOverflowingPairVal w
        (specSignedOverflowingPair w
          (soMirMath op (decodeScalar a) (decodeScalar b)))) := by
  let ⟨haW, haS⟩ := so_checkVal_sint_meta hA
  let ⟨hbW, hbS⟩ := so_checkVal_sint_meta hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      cases hOp with
      | inl h =>
        subst h
        dsimp only [evalBinOp, soMirMath]
        rw [ite_bool_false (b := BinOp.addWithOverflow.isShift) rfl,
          ite_bool_false (so_same_sint_guard_false w)]
        dsimp only [evalArithOp]
        rw [ite_bool_false (b := (false && _)) rfl,
          ite_bool_false (b := (true && false && _)) rfl]
        exact so_evalWithOverflow_signed_of_res w _
      | inr hRest =>
        cases hRest with
        | inl h =>
          subst h
          dsimp only [evalBinOp, soMirMath]
          rw [ite_bool_false (b := BinOp.subWithOverflow.isShift) rfl,
            ite_bool_false (so_same_sint_guard_false w)]
          dsimp only [evalArithOp]
          rw [ite_bool_false (b := (false && _)) rfl,
            ite_bool_false (b := (true && false && _)) rfl]
          exact so_evalWithOverflow_signed_of_res w _
        | inr h =>
          subst h
          dsimp only [evalBinOp, soMirMath]
          rw [ite_bool_false (b := BinOp.mulWithOverflow.isShift) rfl,
            ite_bool_false (so_same_sint_guard_false w)]
          dsimp only [evalArithOp]
          rw [ite_bool_false (b := (false && _)) rfl,
            ite_bool_false (b := (true && false && _)) rfl]
          exact so_evalWithOverflow_signed_of_res w _

private theorem so_init_sintOverflowingOp (id : String) (op : BinOp)
    (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    initStateV2 (stdlibProg (sintOverflowingOpBody id op w))
        { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) := by
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w true, .int w true] = true := by
    change (checkVal (.scalar a) (.int w true) &&
      (checkVal (.scalar b) (.int w true) && true)) = true
    rw [hA, hB]; rfl
  exact stdlib_init_ok hCM
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) hChkArgs
    (by cases w <;> rfl) (by cases w <;> rfl)
    (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)

private theorem so_sintOverflowingOp_exec (id : String) {op : BinOp}
    (hOp : op = .addWithOverflow ∨ op = .subWithOverflow ∨
      op = .mulWithOverflow)
    (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintOverflowingOpBody id op w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (sintOverflowingPairVal w
        (specSignedOverflowingPair w
          (soMirMath op (decodeScalar a) (decodeScalar b)))) := by
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; exact (fun hc => by cases hc)
    | inr hRest =>
      cases hRest with
      | inl h => rw [h]; exact (fun hc => by cases hc)
      | inr h => rw [h]; exact (fun hc => by cases hc)
  apply pureStdlibResultV2_of_runs
    (so_init_sintOverflowingOp id op w cm a b hCM hA hB)
  have hResChk : checkValV2
      (sintOverflowingPairVal w
        (specSignedOverflowingPair w
          (soMirMath op (decodeScalar a) (decodeScalar b))))
      (.tuple [.int w true, .bool]) = true :=
    checkValV2_tuple2 (checkValV2_encodeScalar w true _) rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (sintOverflowingPairVal w
        (specSignedOverflowingPair w
          (soMirMath op (decodeScalar a) (decodeScalar b))))),
     .immediate (some (.scalar a)),
     .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok hNotOff
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (so_evalBinOp_withOverflow_signed hOp hA hB))
      (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl) rfl
  apply runsV2_done (out := .returned
    ⟨sintOverflowingPairVal w
      (specSignedOverflowingPair w
        (soMirMath op (decodeScalar a) (decodeScalar b))), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
  · rfl

private inductive SoReachesV2Head (p : Program) : State → State → Prop where
  | refl (s : State) : SoReachesV2Head p s s
  | head {s₁ s₂ s₃ : State} :
      StepV2 p s₁ (.step s₂) → SoReachesV2Head p s₂ s₃ →
      SoReachesV2Head p s₁ s₃

private theorem so_reachesV2Head_trans {p : Program} {a b c : State}
    (h1 : SoReachesV2Head p a b) (h2 : SoReachesV2Head p b c) :
    SoReachesV2Head p a c := by
  induction h1 with
  | refl _ => exact h2
  | head hSt _ ih => exact .head hSt (ih h2)

private theorem so_reachesV2_to_head {p : Program} {a b : State}
    (h : ReachesV2 p a b) : SoReachesV2Head p a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hSt ih => exact so_reachesV2Head_trans ih (.head hSt (.refl _))

private theorem so_stepV2_det {p : Program} {s : State}
    {r1 r2 : StepResult State TerminalOut}
    (hNoFmt : programHasNoFmtWriteStr p = true)
    (h1 : StepV2 p s r1) (h2 : StepV2 p s r2) : r1 = r2 := by
  let ⟨c1, _, hE1⟩ := h1
  let ⟨c2, _, hE2⟩ := h2
  rw [evalStepV2Choice_eq_of_noFmt hNoFmt c1 s] at hE1
  rw [evalStepV2Choice_eq_of_noFmt hNoFmt c2 s] at hE2
  rw [← hE1, hE2]

private theorem so_reachesV2Head_det_done {p : Program} {s0 s1 : State}
    {o1 o2 : TerminalOut}
    (hNoFmt : programHasNoFmtWriteStr p = true)
    (hR1 : SoReachesV2Head p s0 s1) :
    ∀ {s2 : State},
      StepV2 p s1 (.done o1) → SoReachesV2Head p s0 s2 →
      StepV2 p s2 (.done o2) → o1 = o2 := by
  induction hR1 with
  | refl s =>
    intro s2 hD1 hR2 hD2
    cases hR2 with
    | refl =>
      have hEq := so_stepV2_det hNoFmt hD1 hD2
      injection hEq
    | head hSt _ =>
      have hEq := so_stepV2_det hNoFmt hD1 hSt
      cases hEq
  | head hSt1 _ ih =>
    intro s2 hD1 hR2 hD2
    cases hR2 with
    | refl =>
      have hEq := so_stepV2_det hNoFmt hSt1 hD2
      cases hEq
    | head hSt2 hRest2 =>
      have hEq := so_stepV2_det hNoFmt hSt1 hSt2
      injection hEq with hMid
      subst hMid
      exact ih hD1 hRest2 hD2

private theorem so_pureStdlibResultV2_ret_unique {b : Body} {q : Query}
    {v1 v2 : Val} (h1 : PureStdlibResultV2 b q v1)
    (h2 : PureStdlibResultV2 b q v2)
    (hNoFmt : programHasNoFmtWriteStr (stdlibProg b) = true := by rfl) :
    v1 = v2 := by
  let ⟨hWf1, hBeh1, _⟩ := h1
  let ⟨_, hBeh2, _⟩ := h2
  let ⟨⟨s0, hInit, _⟩, _⟩ := hWf1
  unfold BehaviorV2 ReachesResultV2 at hBeh1 hBeh2
  rw [hInit] at hBeh1 hBeh2
  let ⟨s1, hR1, hD1⟩ := hBeh1
  let ⟨s2, hR2, hD2⟩ := hBeh2
  have hOut : TerminalOut.returned ⟨v1, q.callerMem⟩ =
      TerminalOut.returned ⟨v2, q.callerMem⟩ :=
    so_reachesV2Head_det_done hNoFmt (so_reachesV2_to_head hR1) hD1
      (so_reachesV2_to_head hR2) hD2
  injection hOut with hRet
  injection hRet

/-- `iN::overflowing_add` executes cleanly in Profile v2 across all six signed
widths, preserves caller memory, and returns `specSignedOverflowingAdd`. -/
theorem sintOverflowingAdd_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintOverflowingAddBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (sintOverflowingPairVal w
        (specSignedOverflowingAdd w (decodeScalar a) (decodeScalar b))) :=
  so_sintOverflowingOp_exec
    "anneal::stdlib_model::signed_overflow::overflowing_add" (Or.inl rfl) w cm
    a b hCM hA hB

/-- `iN::overflowing_sub` executes cleanly in Profile v2 across all six signed
widths, preserves caller memory, and returns `specSignedOverflowingSub`. -/
theorem sintOverflowingSub_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintOverflowingSubBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (sintOverflowingPairVal w
        (specSignedOverflowingSub w (decodeScalar a) (decodeScalar b))) :=
  so_sintOverflowingOp_exec
    "anneal::stdlib_model::signed_overflow::overflowing_sub"
    (Or.inr (Or.inl rfl)) w cm a b hCM hA hB

/-- `iN::overflowing_mul` executes cleanly in Profile v2 across all six signed
widths, preserves caller memory, and returns `specSignedOverflowingMul`. -/
theorem sintOverflowingMul_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintOverflowingMulBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (sintOverflowingPairVal w
        (specSignedOverflowingMul w (decodeScalar a) (decodeScalar b))) :=
  so_sintOverflowingOp_exec
    "anneal::stdlib_model::signed_overflow::overflowing_mul"
    (Or.inr (Or.inr rfl)) w cm a b hCM hA hB

/-- Exact bidirectional correspondence between the pure-MIR
`sintOverflowingAddBody` execution and trusted
`CoreCallOp.numOverflowingAdd w true`. -/
theorem sintOverflowingAdd_corresponds_to_coreCall (w : IntWidth)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) (res : Val) :
    PureStdlibResultV2 (sintOverflowingAddBody w)
        { args := [.scalar a, .scalar b], callerMem := cm } res ↔
      execCoreContractOpInfallible (entryMemoryWithCaller cm)
          (.numOverflowingAdd w true)
          [(.int w true, .scalar a), (.int w true, .scalar b)]
          (.tuple [.int w true, .bool]) =
        .ok (res, entryMemoryWithCaller cm) := by
  have hExec := sintOverflowingAdd_exec w cm a b hCM hA hB
  have hCore := coreCall_signedNumOverflowingAdd_eq_spec
    (m := entryMemoryWithCaller cm) (w := w) a b
  constructor
  · intro hRes
    have hEq := so_pureStdlibResultV2_ret_unique hExec hRes
    rw [← hEq]
    exact hCore
  · intro hEqCore
    rw [hCore] at hEqCore
    injection hEqCore with hPair
    have hVal : sintOverflowingPairVal w
        (specSignedOverflowingAdd w (decodeScalar a) (decodeScalar b)) =
        res := congrArg Prod.fst hPair
    rw [← hVal]
    exact hExec

/-- Exact bidirectional correspondence between the pure-MIR
`sintOverflowingSubBody` execution and trusted
`CoreCallOp.numOverflowingSub w true`. -/
theorem sintOverflowingSub_corresponds_to_coreCall (w : IntWidth)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) (res : Val) :
    PureStdlibResultV2 (sintOverflowingSubBody w)
        { args := [.scalar a, .scalar b], callerMem := cm } res ↔
      execCoreContractOpInfallible (entryMemoryWithCaller cm)
          (.numOverflowingSub w true)
          [(.int w true, .scalar a), (.int w true, .scalar b)]
          (.tuple [.int w true, .bool]) =
        .ok (res, entryMemoryWithCaller cm) := by
  have hExec := sintOverflowingSub_exec w cm a b hCM hA hB
  have hCore := coreCall_signedNumOverflowingSub_eq_spec
    (m := entryMemoryWithCaller cm) (w := w) a b
  constructor
  · intro hRes
    have hEq := so_pureStdlibResultV2_ret_unique hExec hRes
    rw [← hEq]
    exact hCore
  · intro hEqCore
    rw [hCore] at hEqCore
    injection hEqCore with hPair
    have hVal : sintOverflowingPairVal w
        (specSignedOverflowingSub w (decodeScalar a) (decodeScalar b)) =
        res := congrArg Prod.fst hPair
    rw [← hVal]
    exact hExec

/-- Exact bidirectional correspondence between the pure-MIR
`sintOverflowingMulBody` execution and trusted
`CoreCallOp.numOverflowingMul w true`. -/
theorem sintOverflowingMul_corresponds_to_coreCall (w : IntWidth)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) (res : Val) :
    PureStdlibResultV2 (sintOverflowingMulBody w)
        { args := [.scalar a, .scalar b], callerMem := cm } res ↔
      execCoreContractOpInfallible (entryMemoryWithCaller cm)
          (.numOverflowingMul w true)
          [(.int w true, .scalar a), (.int w true, .scalar b)]
          (.tuple [.int w true, .bool]) =
        .ok (res, entryMemoryWithCaller cm) := by
  have hExec := sintOverflowingMul_exec w cm a b hCM hA hB
  have hCore := coreCall_signedNumOverflowingMul_eq_spec
    (m := entryMemoryWithCaller cm) (w := w) a b
  constructor
  · intro hRes
    have hEq := so_pureStdlibResultV2_ret_unique hExec hRes
    rw [← hEq]
    exact hCore
  · intro hEqCore
    rw [hCore] at hEqCore
    injection hEqCore with hPair
    have hVal : sintOverflowingPairVal w
        (specSignedOverflowingMul w (decodeScalar a) (decodeScalar b)) =
        res := congrArg Prod.fst hPair
    rw [← hVal]
    exact hExec

end Anneal.Stdlib.SignedOverflow

end
