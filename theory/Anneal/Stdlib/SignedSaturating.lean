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

namespace Anneal.Stdlib.SignedSaturating

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.SysrootNum

/-!
# Verified Signed Saturating Arithmetic (`Anneal.Stdlib.SignedSaturating`)

Pure mathematical specifications, range preservation and clamping laws, trusted
`CoreContracts` bridges, and zero-`CoreCallOp` Profile v2 MIR models covering
signed saturating arithmetic across all six widths (`i8`, `i16`, `i32`, `i64`,
`i128`, `isize`):
- `iN::saturating_add` (`CoreCallOp.numSaturatingAdd w true`)
- `iN::saturating_sub`
- `iN::saturating_mul`

Every MIR model lowers `overflowing_{add,sub,mul}` via primitive
`BinOp.*WithOverflow`, branches on overflow and sign predicates using
`BinOp.lt` and `SwitchInt`, and clamps overflowing inputs to `iN::MIN` or
`iN::MAX` with zero trusted `CoreCallOp` axioms.

Gap & Standalone Scope: all operational MIR bodies in this module use
synthetic `anneal::stdlib_model::signed_saturating::*` identities and
by-value signatures rather than captured sysroot `core::num` MIR; automated
bridging to captured sysroot `core` bodies remains separate from this library.
Intentionally excluded from `Anneal.Stdlib` and `Anneal.Stdlib.Canaries` in
this PR (concrete `i8` boundary and operational canaries are proved locally
below) so parallel `Anneal.Stdlib.*` additions merge conflict-free before a
consolidated umbrella-export pass.
-/

/-! ## Pure Specifications, Bounds, & Clamping Laws -/

/-- Exact signed overflow predicate at width `w`: `true` iff mathematical `x`
lies outside `[-2^(bits-1), 2^(bits-1))`. -/
@[expose] def specSignedOverflowFlag (w : IntWidth) (x : Int) : Bool :=
  decide (x < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
    x ≥ Int.ofNat (intWidthHalfModulus w))

/-- Pure mathematical specification of signed saturation at width `w`:
preserves in-bounds `x : Int` and clamps out-of-bounds values to
`scalarMinInt w true` (`x < 0`) or `scalarMaxInt w true` (`0 ≤ x`). -/
@[expose] noncomputable def specSignedSaturatingInt (w : IntWidth) (x : Int) :
    Int :=
  if specSignedOverflowFlag w x then
    if decide (x < 0) then scalarMinInt w true else scalarMaxInt w true
  else
    specWrapInt w true x

private theorem ss_bool_beq_refl (b : Bool) : (b == b) = true := by
  cases b <;> rfl

private theorem ss_same_sint_guard_false (w : IntWidth) :
    (!(IntWidth.beq w w && (true == true))) = false := by
  rw [stdlib_intWidth_beq_refl w]
  rfl

private theorem ss_neg_half_eq_negSucc (w : IntWidth) :
    Neg.neg (Int.ofNat (intWidthHalfModulus w)) =
      Int.negSucc (intWidthHalfModulus w - 1) := by
  have hPos := intWidthHalfModulus_pos w
  cases hH : intWidthHalfModulus w with
  | zero => rw [hH] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ k => rfl

private theorem ss_int_not_le_of_lt {a b : Int} (h : a < b) : ¬ (b ≤ a) :=
  fun hLe => int_not_lt_of_ge hLe h

private theorem ss_int_le_of_not_lt {a b : Int} (h : ¬ a < b) : b ≤ a := by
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

private theorem ss_int_add_zero (a : Int) : a + 0 = a := by
  cases a with
  | ofNat x => exact congrArg Int.ofNat (Nat.add_zero x)
  | negSucc x => rfl

private theorem ss_int_zero_add (a : Int) : 0 + a = a := by
  cases a with
  | ofNat x => exact congrArg Int.ofNat (Nat.zero_add x)
  | negSucc x => rfl

private theorem ss_int_sub_zero (a : Int) : a - 0 = a := by
  change a + (0 : Int) = a
  exact ss_int_add_zero a

private theorem ss_int_zero_mul (a : Int) : 0 * a = 0 := by
  cases a with
  | ofNat x => exact congrArg Int.ofNat (Nat.zero_mul x)
  | negSucc x => change Int.negOfNat (0 * (x + 1)) = 0; rw [Nat.zero_mul]; rfl

private theorem ss_int_mul_zero (a : Int) : a * 0 = 0 := by
  cases a with
  | ofNat x => exact congrArg Int.ofNat (Nat.mul_zero x)
  | negSucc x => change Int.negOfNat ((x + 1) * 0) = 0; rw [Nat.mul_zero]; rfl

private theorem ss_int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact (int_ofNat_le_iff m n).mpr
        (Nat.le_of_lt ((int_ofNat_lt_iff m n).mp h))
    | negSucc n =>
      exact False.elim (int_not_lt_of_ge (int_negSucc_le_ofNat n m) h)
  | negSucc m =>
    cases b with
    | ofNat n => exact int_negSucc_le_ofNat m n
    | negSucc n =>
      exact (int_negSucc_le_negSucc_iff m n).mpr
        (Nat.le_of_lt ((int_negSucc_lt_negSucc_iff m n).mp h))

private theorem ss_int_lt_of_le_of_ne {a b : Int} (hLe : a ≤ b)
    (hNe : a ≠ b) : a < b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact (int_ofNat_lt_iff m n).mpr
        (Nat.lt_of_le_of_ne ((int_ofNat_le_iff m n).mp hLe)
          (fun h => hNe (congrArg Int.ofNat h)))
    | negSucc n => exact False.elim (int_not_ofNat_le_negSucc m n hLe)
  | negSucc m =>
    cases b with
    | ofNat n => exact int_negSucc_lt_ofNat m n
    | negSucc n =>
      exact (int_negSucc_lt_negSucc_iff m n).mpr
        (Nat.lt_of_le_of_ne ((int_negSucc_le_negSucc_iff m n).mp hLe)
          (fun h => hNe (congrArg Int.negSucc h.symm)))

private theorem ss_int_add_comm (a b : Int) : a + b = b + a := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => exact congrArg Int.ofNat (Nat.add_comm x y)
    | negSucc y => rfl
  | negSucc x =>
    cases b with
    | ofNat y => rfl
    | negSucc y =>
      change Int.negSucc (x + y + 1) = Int.negSucc (y + x + 1)
      rw [Nat.add_comm x y]

private theorem ss_int_add_lt_zero {a b : Int} (ha : a < 0) (hb : b < 0) :
    a + b < 0 := by
  cases a with
  | ofNat x =>
    exact False.elim (int_not_lt_of_ge (int_ofNat_zero_le x) ha)
  | negSucc m =>
    cases b with
    | ofNat y =>
      exact False.elim (int_not_lt_of_ge (int_ofNat_zero_le y) hb)
    | negSucc n =>
      change Int.negSucc (m + n + 1) < 0
      exact int_negSucc_lt_ofNat _ 0

private theorem ss_int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    0 < a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact (int_ofNat_lt_iff 0 (m * n)).mpr
        (Nat.mul_pos ((int_ofNat_lt_iff 0 m).mp ha)
          ((int_ofNat_lt_iff 0 n).mp hb))
    | negSucc n =>
      exact False.elim (int_not_lt_of_ge (int_negSucc_le_ofNat n 0) hb)
  | negSucc m =>
    exact False.elim (int_not_lt_of_ge (int_negSucc_le_ofNat m 0) ha)

private theorem ss_int_mul_pos_of_neg_of_neg {a b : Int} (ha : a < 0)
    (hb : b < 0) : 0 < a * b := by
  cases a with
  | ofNat m => exact False.elim (int_not_lt_of_ge (int_ofNat_zero_le m) ha)
  | negSucc m =>
    cases b with
    | ofNat n => exact False.elim (int_not_lt_of_ge (int_ofNat_zero_le n) hb)
    | negSucc n =>
      change (0 : Int) < Int.ofNat ((m + 1) * (n + 1))
      exact (int_ofNat_lt_iff 0 _).mpr
        (Nat.mul_pos (Nat.zero_lt_succ m) (Nat.zero_lt_succ n))

private theorem ss_int_mul_neg_of_neg_of_pos {a b : Int} (ha : a < 0)
    (hb : 0 < b) : a * b < 0 := by
  cases a with
  | ofNat m => exact False.elim (int_not_lt_of_ge (int_ofNat_zero_le m) ha)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have hn : 0 < n := (int_ofNat_lt_iff 0 n).mp hb
      change Int.negOfNat ((m + 1) * n) < 0
      cases hP : (m + 1) * n with
      | zero =>
        have hPos := Nat.mul_pos (Nat.zero_lt_succ m) hn
        rw [hP] at hPos
        exact False.elim (Nat.lt_irrefl 0 hPos)
      | succ k =>
        change Int.negSucc k < 0
        exact int_negSucc_lt_ofNat k 0
    | negSucc n =>
      exact False.elim (int_not_lt_of_ge (int_negSucc_le_ofNat n 0) hb)

private theorem ss_int_mul_neg_of_pos_of_neg {a b : Int} (ha : 0 < a)
    (hb : b < 0) : a * b < 0 := by
  cases b with
  | ofNat n => exact False.elim (int_not_lt_of_ge (int_ofNat_zero_le n) hb)
  | negSucc n =>
    cases a with
    | ofNat m =>
      have hm : 0 < m := (int_ofNat_lt_iff 0 m).mp ha
      change Int.negOfNat (m * (n + 1)) < 0
      cases hP : m * (n + 1) with
      | zero =>
        have hPos := Nat.mul_pos hm (Nat.zero_lt_succ n)
        rw [hP] at hPos
        exact False.elim (Nat.lt_irrefl 0 hPos)
      | succ k =>
        change Int.negSucc k < 0
        exact int_negSucc_lt_ofNat k 0
    | negSucc m =>
      exact False.elim (int_not_lt_of_ge (int_negSucc_le_ofNat m 0) ha)

private theorem ss_int_add_one_sub_one (x : Int) : (x + 1) - 1 = x := by
  cases x with
  | ofNat n =>
    change Int.ofNat (n + 1) - Int.ofNat 1 = Int.ofNat n
    rw [int_ofNat_sub_of_le (Nat.le_add_left 1 n), Nat.add_sub_cancel]
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ k => rfl

private theorem ss_int_sub_one_add_one (x : Int) : (x - 1) + 1 = x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      change (Int.ofNat (k + 1) - Int.ofNat 1) + 1 = Int.ofNat (k + 1)
      rw [int_ofNat_sub_of_le (Nat.le_add_left 1 k), Nat.add_sub_cancel]
      rfl
  | negSucc n => rfl

private theorem ss_int_sub_one_le_sub_one {b c : Int} (h : b ≤ c) :
    b - 1 ≤ c - 1 := by
  cases b with
  | ofNat m =>
    cases c with
    | ofNat n =>
      cases m with
      | zero =>
        cases n with
        | zero => exact int_le_refl _
        | succ k =>
          change Int.negSucc 0 ≤ Int.ofNat (k + 1) - Int.ofNat 1
          rw [int_ofNat_sub_of_le (Nat.le_add_left 1 k)]
          exact int_negSucc_le_ofNat 0 _
      | succ m' =>
        cases n with
        | zero =>
          exact False.elim (Nat.not_lt_of_le ((int_ofNat_le_iff _ _).mp h)
            (Nat.zero_lt_succ m'))
        | succ n' =>
          change Int.ofNat (m' + 1) - Int.ofNat 1 ≤
            Int.ofNat (n' + 1) - Int.ofNat 1
          rw [int_ofNat_sub_of_le (Nat.le_add_left 1 m'),
            int_ofNat_sub_of_le (Nat.le_add_left 1 n'), Nat.add_sub_cancel,
            Nat.add_sub_cancel]
          exact (int_ofNat_le_iff m' n').mpr
            (Nat.le_of_succ_le_succ ((int_ofNat_le_iff (m' + 1) (n' + 1)).mp h))
    | negSucc n => exact False.elim (int_not_ofNat_le_negSucc m n h)
  | negSucc m =>
    cases c with
    | ofNat n =>
      cases n with
      | zero =>
        exact (int_negSucc_le_negSucc_iff (m + 1) 0).mpr (Nat.zero_le (m + 1))
      | succ k =>
        change Int.negSucc (m + 1) ≤ Int.ofNat (k + 1) - Int.ofNat 1
        rw [int_ofNat_sub_of_le (Nat.le_add_left 1 k)]
        exact int_negSucc_le_ofNat (m + 1) _
    | negSucc n =>
      exact (int_negSucc_le_negSucc_iff (m + 1) (n + 1)).mpr
        (Nat.succ_le_succ ((int_negSucc_le_negSucc_iff m n).mp h))

private theorem ss_int_sub_one_lt_sub_one {b c : Int} (h : b < c) :
    b - 1 < c - 1 := by
  have hSub := ss_int_sub_one_le_sub_one h
  rw [ss_int_add_one_sub_one] at hSub
  change (b - 1) + 1 ≤ c - 1
  rw [ss_int_sub_one_add_one]
  exact hSub

private theorem ss_int_add_ofNat_succ (k : Nat) (x : Int) :
    Int.ofNat (k + 1) + x = (Int.ofNat k + x) + 1 := by
  cases x with
  | ofNat m => exact congrArg Int.ofNat (Nat.add_right_comm k 1 m)
  | negSucc m =>
    change Int.subNatNat (k + 1) (m + 1) = Int.subNatNat k (m + 1) + 1
    cases Nat.lt_or_ge k (m + 1) with
    | inr hLe =>
      rw [int_subNatNat_of_le (Nat.le_succ_of_le hLe), int_subNatNat_of_le hLe]
      have hSub : (k + 1) - (m + 1) = (k - (m + 1)) + 1 := by
        rw [Nat.add_comm k 1, Nat.add_sub_assoc hLe 1, Nat.add_comm]
      exact congrArg Int.ofNat hSub
    | inl hLt =>
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hLt) with
      | inl hEq =>
        subst hEq
        rw [int_subNatNat_of_le (Nat.le_refl _), Nat.sub_self,
          int_subNatNat_of_lt (Nat.lt_succ_self _)]
        change Int.ofNat 0 = Int.negSucc ((k + 1) - k - 1) + 1
        rw [Nat.add_sub_cancel_left]
        rfl
      | inr hStrict =>
        rw [int_subNatNat_of_lt (Nat.succ_lt_succ hStrict),
          int_subNatNat_of_lt hLt]
        have hSub1 : m + 1 - (k + 1) - 1 = m - k - 1 := by
          rw [Nat.succ_sub_succ_eq_sub]
        have hSub2 : m + 1 - k - 1 = (m - k - 1) + 1 := by
          change (m + 1 - k) - 1 = (m - k - 1) + 1
          have hStep : m + 1 - k = (m - k) + 1 := by
            rw [Nat.add_comm m 1, Nat.add_sub_assoc (Nat.le_of_lt hStrict) 1,
              Nat.add_comm]
          rw [hStep, Nat.add_sub_cancel]
          exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hStrict)).symm
        rw [hSub1, hSub2]
        rfl

private theorem ss_int_negSucc_zero_add (x : Int) :
    Int.negSucc 0 + x = x - 1 := by
  cases x with
  | ofNat m =>
    change Int.subNatNat m 1 = Int.ofNat m - Int.ofNat 1
    exact (int_ofNat_sub_eq_subNatNat m 1).symm
  | negSucc m =>
    change Int.negSucc (0 + m + 1) = Int.negSucc (m + 1)
    rw [Nat.zero_add]

private theorem ss_int_add_negSucc_succ (k : Nat) (x : Int) :
    Int.negSucc (k + 1) + x = (Int.negSucc k + x) - 1 := by
  cases x with
  | ofNat m =>
    change Int.subNatNat m (k + 2) = Int.subNatNat m (k + 1) - 1
    cases Nat.lt_or_ge m (k + 1) with
    | inl hLt =>
      rw [int_subNatNat_of_lt (Nat.lt_trans hLt (Nat.lt_succ_self _)),
        int_subNatNat_of_lt hLt]
      change Int.negSucc (k + 2 - m - 1) =
        Int.negSucc (k + 1 - m - 1 + 1)
      have hSub : k + 2 - m - 1 = k + 1 - m - 1 + 1 := by
        have hStep : k + 2 - m = (k + 1 - m) + 1 := by
          rw [show k + 2 = 1 + (k + 1) from Nat.add_comm (k + 1) 1,
            Nat.add_sub_assoc (Nat.le_of_lt hLt) 1, Nat.add_comm]
        rw [hStep, Nat.add_sub_cancel]
        exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt hLt)).symm
      rw [hSub]
    | inr hGe =>
      cases Nat.eq_or_lt_of_le hGe with
      | inl hEq =>
        subst hEq
        rw [int_subNatNat_of_lt (Nat.lt_succ_self _),
          int_subNatNat_of_le (Nat.le_refl _), Nat.sub_self]
        change Int.negSucc ((k + 1 + 1) - (k + 1) - 1) = (0 : Int) - 1
        rw [Nat.add_sub_cancel_left]
        rfl
      | inr hGt =>
        rw [int_subNatNat_of_le hGt, int_subNatNat_of_le hGe]
        change Int.ofNat (m - (k + 2)) =
          Int.ofNat (m - (k + 1)) - Int.ofNat 1
        rw [int_ofNat_sub_of_le (Nat.sub_pos_of_lt hGt), Nat.sub_sub]
  | negSucc m =>
    change Int.negSucc (k + 1 + m + 1) = Int.negSucc (k + m + 1 + 1)
    rw [Nat.add_right_comm k 1 m]

private theorem ss_int_add_ofNat_le_left (k : Nat) {b c : Int} (h : b ≤ c) :
    Int.ofNat k + b ≤ Int.ofNat k + c := by
  induction k with
  | zero =>
    change (0 : Int) + b ≤ (0 : Int) + c
    rw [ss_int_zero_add, ss_int_zero_add]
    exact h
  | succ k ih =>
    rw [ss_int_add_ofNat_succ, ss_int_add_ofNat_succ]
    exact int_add_one_le_add_one ih

private theorem ss_int_add_negSucc_le_left (k : Nat) {b c : Int} (h : b ≤ c) :
    Int.negSucc k + b ≤ Int.negSucc k + c := by
  induction k with
  | zero =>
    rw [ss_int_negSucc_zero_add, ss_int_negSucc_zero_add]
    exact ss_int_sub_one_le_sub_one h
  | succ k ih =>
    rw [ss_int_add_negSucc_succ, ss_int_add_negSucc_succ]
    exact ss_int_sub_one_le_sub_one ih

private theorem ss_int_add_le_left (a : Int) {b c : Int} (h : b ≤ c) :
    a + b ≤ a + c := by
  cases a with
  | ofNat k => exact ss_int_add_ofNat_le_left k h
  | negSucc k => exact ss_int_add_negSucc_le_left k h

private theorem ss_int_add_ofNat_lt_left (k : Nat) {b c : Int} (h : b < c) :
    Int.ofNat k + b < Int.ofNat k + c := by
  induction k with
  | zero =>
    change (0 : Int) + b < (0 : Int) + c
    rw [ss_int_zero_add, ss_int_zero_add]
    exact h
  | succ k ih =>
    rw [ss_int_add_ofNat_succ, ss_int_add_ofNat_succ]
    exact int_add_one_le_add_one ih

private theorem ss_int_add_negSucc_lt_left (k : Nat) {b c : Int} (h : b < c) :
    Int.negSucc k + b < Int.negSucc k + c := by
  induction k with
  | zero =>
    rw [ss_int_negSucc_zero_add, ss_int_negSucc_zero_add]
    exact ss_int_sub_one_lt_sub_one h
  | succ k ih =>
    rw [ss_int_add_negSucc_succ, ss_int_add_negSucc_succ]
    exact ss_int_sub_one_lt_sub_one ih

private theorem ss_int_add_lt_left (a : Int) {b c : Int} (h : b < c) :
    a + b < a + c := by
  cases a with
  | ofNat k => exact ss_int_add_ofNat_lt_left k h
  | negSucc k => exact ss_int_add_negSucc_lt_left k h

private theorem ss_int_add_le_add {a b c d : Int} (h1 : a ≤ c) (h2 : b ≤ d) :
    a + b ≤ c + d := by
  have hL : a + b ≤ a + d := ss_int_add_le_left a h2
  have hR : a + d ≤ c + d := by
    rw [ss_int_add_comm a d, ss_int_add_comm c d]
    exact ss_int_add_le_left d h1
  exact int_le_trans hL hR

private theorem ss_int_add_lt_add_of_le_of_lt {a b c d : Int} (h1 : a ≤ c)
    (h2 : b < d) : a + b < c + d := by
  have hL : a + b < a + d := ss_int_add_lt_left a h2
  have hR : a + d ≤ c + d := by
    rw [ss_int_add_comm a d, ss_int_add_comm c d]
    exact ss_int_add_le_left d h1
  exact int_lt_of_lt_of_le hL hR

private theorem ss_int_add_lt_add_of_lt_of_le {a b c d : Int} (h1 : a < c)
    (h2 : b ≤ d) : a + b < c + d := by
  rw [ss_int_add_comm a b, ss_int_add_comm c d]
  exact ss_int_add_lt_add_of_le_of_lt h2 h1

private theorem ss_int_neg_le_neg {a b : Int} (h : a ≤ b) :
    Neg.neg b ≤ Neg.neg a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      cases m with
      | zero =>
        cases n with
        | zero => exact int_le_refl _
        | succ k => exact int_negSucc_le_ofNat k 0
      | succ m' =>
        cases n with
        | zero =>
          exact False.elim (Nat.not_lt_of_le ((int_ofNat_le_iff _ _).mp h)
            (Nat.zero_lt_succ m'))
        | succ n' =>
          exact (int_negSucc_le_negSucc_iff n' m').mpr
            (Nat.le_of_succ_le_succ ((int_ofNat_le_iff _ _).mp h))
    | negSucc n => exact False.elim (int_not_ofNat_le_negSucc m n h)
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => exact int_ofNat_zero_le (m + 1)
      | succ k => exact int_negSucc_le_ofNat k (m + 1)
    | negSucc n =>
      exact (int_ofNat_le_iff (n + 1) (m + 1)).mpr
        (Nat.succ_le_succ ((int_negSucc_le_negSucc_iff m n).mp h))

private theorem ss_int_sub_eq_add_neg (a b : Int) :
    a - b = a + Neg.neg b := by
  cases b with
  | ofNat n =>
    cases n with
    | zero =>
      change a - 0 = a + 0
      rw [ss_int_sub_zero, ss_int_add_zero]
    | succ k => rfl
  | negSucc n => rfl

private theorem ss_int_sub_lt_sub_of_lt_of_le {a b c d : Int} (h1 : a < c)
    (h2 : d ≤ b) : a - b < c - d := by
  rw [ss_int_sub_eq_add_neg, ss_int_sub_eq_add_neg]
  exact ss_int_add_lt_add_of_lt_of_le h1 (ss_int_neg_le_neg h2)

private theorem ss_int_sub_le_sub {a b c d : Int} (h1 : a ≤ c) (h2 : d ≤ b) :
    a - b ≤ c - d := by
  rw [ss_int_sub_eq_add_neg, ss_int_sub_eq_add_neg]
  exact ss_int_add_le_add h1 (ss_int_neg_le_neg h2)

private theorem ss_int_neg_sub_half (w : IntWidth) :
    (0 : Int) - Neg.neg (Int.ofNat (intWidthHalfModulus w)) =
      Int.ofNat (intWidthHalfModulus w) := by
  rw [ss_neg_half_eq_negSucc w]
  change Int.ofNat 0 - Int.negSucc (intWidthHalfModulus w - 1) = _
  change Int.ofNat (0 + (intWidthHalfModulus w - 1 + 1)) = _
  rw [Nat.zero_add, Nat.sub_add_cancel (intWidthHalfModulus_pos w)]

private theorem ss_int_neg_half_add_half (w : IntWidth) :
    Neg.neg (Int.ofNat (intWidthHalfModulus w)) +
      Int.ofNat (intWidthHalfModulus w) = 0 := by
  rw [ss_neg_half_eq_negSucc w]
  change Int.subNatNat (intWidthHalfModulus w)
    ((intWidthHalfModulus w - 1) + 1) = 0
  rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w)]
  rw [int_subNatNat_of_le (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem ss_int_encodeScalar_specWrapInt (w : IntWidth) (x : Int) :
    encodeScalar w true (specWrapInt w true x) = encodeScalar w true x := by
  rw [← decodeScalar_encodeScalar w true x]
  exact encodeScalar_decodeScalar (checkValV2_encodeScalar w true x)

theorem specSignedOverflowFlag_eq_true_iff (w : IntWidth) (x : Int) :
    specSignedOverflowFlag w x = true ↔ ¬ scalarInBounds w true x := by
  unfold specSignedOverflowFlag scalarInBounds scalarMinInt scalarUpperBoundInt
  constructor
  · intro hFlag hIn
    have hOr : x < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
        Int.ofNat (intWidthHalfModulus w) ≤ x := of_decide_eq_true hFlag
    cases hOr with
    | inl hLt => exact ss_int_not_le_of_lt hLt hIn.1
    | inr hGe => exact int_not_lt_of_ge hGe hIn.2
  · intro hNotIn
    apply decide_eq_true
    cases hLo : decide (x < Neg.neg (Int.ofNat (intWidthHalfModulus w))) with
    | true => exact Or.inl (of_decide_eq_true hLo)
    | false =>
      cases hHi : decide (Int.ofNat (intWidthHalfModulus w) ≤ x) with
      | true => exact Or.inr (of_decide_eq_true hHi)
      | false =>
        have h1 : Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ x :=
          ss_int_le_of_not_lt (of_decide_eq_false hLo)
        have h2 : x < Int.ofNat (intWidthHalfModulus w) := by
          have hNotGe := of_decide_eq_false hHi
          cases hLt : decide (x < Int.ofNat (intWidthHalfModulus w)) with
          | true => exact of_decide_eq_true hLt
          | false =>
            exact False.elim (hNotGe
              (ss_int_le_of_not_lt (of_decide_eq_false hLt)))
        exact False.elim (hNotIn ⟨h1, h2⟩)

/-- `specSignedSaturatingInt w x` always produces a representable signed integer
in `scalarInBounds w true`. -/
theorem scalarInBounds_specSignedSaturatingInt (w : IntWidth) (x : Int) :
    scalarInBounds w true (specSignedSaturatingInt w x) := by
  unfold specSignedSaturatingInt
  cases specSignedOverflowFlag w x with
  | false => exact specWrapInt_inBounds w true x
  | true =>
    cases decide (x < 0) with
    | true => exact scalarInBounds_min w true
    | false => exact scalarInBounds_max w true

/-- Saturation is the identity on representable signed inputs. -/
theorem specSignedSaturatingInt_of_inBounds {w : IntWidth} {x : Int}
    (h : scalarInBounds w true x) :
    specSignedSaturatingInt w x = x := by
  have hFalse : specSignedOverflowFlag w x = false := by
    cases hF : specSignedOverflowFlag w x with
    | false => rfl
    | true =>
      exact False.elim ((specSignedOverflowFlag_eq_true_iff w x).mp hF h)
  unfold specSignedSaturatingInt
  rw [hFalse]
  exact specWrapInt_eq_self_of_inBounds h

/-- `I_MAX.saturating_add(1) = I_MAX` across all six signed widths. -/
theorem specSignedSaturatingAdd_max_one (w : IntWidth) :
    specSignedSaturatingInt w (scalarMaxInt w true + 1) =
      scalarMaxInt w true := by
  have hEq : scalarMaxInt w true + 1 = Int.ofNat (intWidthHalfModulus w) := by
    change Int.ofNat (intWidthHalfModulus w - 1) + Int.ofNat 1 = _
    exact congrArg Int.ofNat (Nat.sub_add_cancel (intWidthHalfModulus_pos w))
  have hNotIn : ¬ scalarInBounds w true (scalarMaxInt w true + 1) := by
    intro hIn
    rw [hEq] at hIn
    exact int_not_lt_of_ge (int_le_refl _) hIn.2
  have hFlag : specSignedOverflowFlag w (scalarMaxInt w true + 1) = true :=
    (specSignedOverflowFlag_eq_true_iff w _).mpr hNotIn
  have hNonNeg : decide (scalarMaxInt w true + 1 < 0) = false := by
    rw [hEq]
    exact decide_eq_false
      (fun hLt => int_not_lt_of_ge (int_ofNat_zero_le _) hLt)
  unfold specSignedSaturatingInt
  rw [hFlag, hNonNeg]
  rfl

/-- `I_MIN.saturating_sub(1) = I_MIN` across all six signed widths. -/
theorem specSignedSaturatingSub_min_one (w : IntWidth) :
    specSignedSaturatingInt w (scalarMinInt w true - 1) =
      scalarMinInt w true := by
  have hMin : scalarMinInt w true - 1 =
      Int.negSucc (intWidthHalfModulus w) := by
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) - 1 = _
    rw [ss_neg_half_eq_negSucc w]
    change Int.negSucc (intWidthHalfModulus w - 1 + 1) = _
    rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w)]
  have hNotIn : ¬ scalarInBounds w true (scalarMinInt w true - 1) := by
    intro hIn
    have hGe : Int.negSucc (intWidthHalfModulus w - 1) ≤
        Int.negSucc (intWidthHalfModulus w) := by
      have hMin' := hIn.1
      rw [hMin] at hMin'
      change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤
        Int.negSucc (intWidthHalfModulus w) at hMin'
      rw [ss_neg_half_eq_negSucc w] at hMin'
      exact hMin'
    exact Nat.not_le_of_gt
      (Nat.sub_lt (intWidthHalfModulus_pos w) Nat.zero_lt_one)
      ((int_negSucc_le_negSucc_iff _ _).mp hGe)
  have hFlag : specSignedOverflowFlag w (scalarMinInt w true - 1) = true :=
    (specSignedOverflowFlag_eq_true_iff w _).mpr hNotIn
  have hNeg : decide (scalarMinInt w true - 1 < 0) = true := by
    rw [hMin]
    exact decide_eq_true (int_negSucc_lt_ofNat _ 0)
  unfold specSignedSaturatingInt
  rw [hFlag, hNeg]
  rfl

/-- `I_MIN.saturating_mul(-1) = I_MAX` across all six signed widths. -/
theorem specSignedSaturatingMul_min_neg_one (w : IntWidth) :
    specSignedSaturatingInt w (scalarMinInt w true * Neg.neg 1) =
      scalarMaxInt w true := by
  have hProd : scalarMinInt w true * Neg.neg 1 =
      Int.ofNat (intWidthHalfModulus w) := by
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) * Int.negSucc 0 = _
    rw [ss_neg_half_eq_negSucc w]
    change Int.ofNat ((intWidthHalfModulus w - 1 + 1) * (0 + 1)) = _
    rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w), Nat.mul_one]
  have hEq : scalarMaxInt w true + 1 = Int.ofNat (intWidthHalfModulus w) := by
    change Int.ofNat (intWidthHalfModulus w - 1) + Int.ofNat 1 = _
    exact congrArg Int.ofNat (Nat.sub_add_cancel (intWidthHalfModulus_pos w))
  rw [hProd, ← hEq]
  exact specSignedSaturatingAdd_max_one w

/-! ## Trusted `CoreContracts` Bridges (`s = true`) -/

private theorem ss_signedMinInt_eq (w : IntWidth) :
    signedMinInt w = scalarMinInt w true := by
  cases w <;> rfl

private theorem ss_signedMaxInt_eq (w : IntWidth) :
    signedMaxInt w = scalarMaxInt w true := by
  cases w <;> rfl

private theorem ss_truncateScalarWithHostOverflow_signed (w : IntWidth)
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

private theorem ss_saturateScalar_signed_eq_spec (w : IntWidth) (v : Int) :
    saturateScalar w true v =
      .ok (encodeScalar w true (specSignedSaturatingInt w v)) := by
  unfold saturateScalar
  rw [ss_truncateScalarWithHostOverflow_signed w v]
  dsimp only
  cases hF : specSignedOverflowFlag w v with
  | false =>
    change Except.ok (encodeScalar w true v) =
      Except.ok (encodeScalar w true (specSignedSaturatingInt w v))
    have hSpec :
        specSignedSaturatingInt w v = specWrapInt w true v := by
      unfold specSignedSaturatingInt
      rw [hF]
      rfl
    rw [hSpec, ss_int_encodeScalar_specWrapInt w v]
  | true =>
    cases hNeg : decide (v < 0) with
    | true =>
      change Except.ok
          ⟨w, true, truncateBits w (bvOfInt 128 (signedMinInt w))⟩ =
        Except.ok (encodeScalar w true (specSignedSaturatingInt w v))
      rw [ss_signedMinInt_eq w]
      have hSpec :
          specSignedSaturatingInt w v = scalarMinInt w true := by
        unfold specSignedSaturatingInt
        rw [hF, hNeg]
        rfl
      rw [hSpec]
      rfl
    | false =>
      change Except.ok
          ⟨w, true, truncateBits w (bvOfInt 128 (signedMaxInt w))⟩ =
        Except.ok (encodeScalar w true (specSignedSaturatingInt w v))
      rw [ss_signedMaxInt_eq w]
      have hSpec :
          specSignedSaturatingInt w v = scalarMaxInt w true := by
        unfold specSignedSaturatingInt
        rw [hF, hNeg]
        rfl
      rw [hSpec]
      rfl

/-- Bridge between trusted `CoreCallOp.numSaturatingAdd w true` (`infallible`)
and `specSignedSaturatingInt` across all six signed widths. -/
theorem coreCall_signedNumSaturatingAdd_eq_spec {m : MemoryState} {w : IntWidth}
    (a b : ScalarVal) :
    execCoreContractOpInfallible m (.numSaturatingAdd w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)] (.int w true) =
      .ok (.scalar (encodeScalar w true
        (specSignedSaturatingInt w (decodeScalar a + decodeScalar b))), m) := by
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, ss_bool_beq_refl true,
    mirTy_int_beq_refl w true, ite_false_of (fun hc => by cases hc)]
  rw [ss_saturateScalar_signed_eq_spec w _]

/-- Bridge between trusted `CoreCallOp.numSaturatingAdd w true` (`outcome`) and
`specSignedSaturatingInt` across all six signed widths. -/
theorem coreCall_signedNumSaturatingAdd_outcome_eq_spec {m : MemoryState}
    {w : IntWidth} (a b : ScalarVal) :
    execCoreContractOpOutcome m (.numSaturatingAdd w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)] (.int w true) =
      .ok (.scalar (encodeScalar w true
        (specSignedSaturatingInt w (decodeScalar a + decodeScalar b)))) m := by
  change CoreCallOutcome.ofExcept
    (execCoreContractOpInfallible m (.numSaturatingAdd w true)
      [(.int w true, .scalar a), (.int w true, .scalar b)]
      (.int w true)) = _
  rw [coreCall_signedNumSaturatingAdd_eq_spec a b]
  rfl

/-! ## Zero-`CoreCallOp` Profile v2 MIR Bodies & Static Admission -/

/-- Canonical bit-pattern for `iN::MIN` (`2^(bits - 1)` in `[0, 2^128)`). -/
@[expose] noncomputable def sintMinConst (w : IntWidth) : Operand :=
  .constant ⟨.int w true, .scalar (BitVec.ofNat 128 (intWidthHalfModulus w))⟩

/-- Canonical bit-pattern for `iN::MAX` (`2^(bits - 1) - 1` in `[0, 2^128)`).
-/
@[expose] noncomputable def sintMaxConst (w : IntWidth) : Operand :=
  .constant ⟨.int w true,
    .scalar (BitVec.ofNat 128 (intWidthHalfModulus w - 1))⟩

/-- Canonical `0_iN` constant operand. -/
@[expose] noncomputable def sintZeroConst (w : IntWidth) : Operand :=
  .constant ⟨.int w true, .scalar 0⟩

/-- Shared constructor for zero-`CoreCallOp` signed saturating addition and
subtraction bodies `iN::saturating_{add,sub}`.
Locals: `_0 : iN`, `_1 : iN`, `_2 : iN`, `_3 : (iN, bool)`, `_4 : bool`. -/
@[expose] noncomputable def sintSatAddSubBody (id : String) (op : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .int w true,
      .tuple [.int w true, .bool], .bool]
    basicBlocks := [
      -- bb0: _3 = BinOp(_1, _2); switchInt(_3.1) -> [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, [.field 1 .bool]⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      -- bb1: _0 = _3.0; return
      , { statements := [
            .assign ⟨0, []⟩ (.use (.copy ⟨3, [.field 0 (.int w true)]⟩))
          ]
          terminator := .return_ }
      -- bb2: _4 = (_1 < 0); switchInt(_4) -> [0: bb3, _: bb4]
      , { statements := [
            .assign ⟨4, []⟩
              (.binaryOp .lt (.copy ⟨1, []⟩) (sintZeroConst w))
          ]
          terminator := .switchInt (.copy ⟨4, []⟩)
            { branches := [(0, 3)], otherwise := 4 } }
      -- bb3: _0 = iN::MAX; return
      , { statements := [
            .assign ⟨0, []⟩ (.use (sintMaxConst w))
          ]
          terminator := .return_ }
      -- bb4: _0 = iN::MIN; return
      , { statements := [
            .assign ⟨0, []⟩ (.use (sintMinConst w))
          ]
          terminator := .return_ }
    ] }

/-- Zero-`CoreCallOp` Profile v2 MIR body for `iN::saturating_mul`.
Locals: `_0 : iN`, `_1 : iN`, `_2 : iN`, `_3 : (iN, bool)`, `_4.._6 : bool`. -/
@[expose] noncomputable def sintSaturatingMulBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_saturating::saturating_mul"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .int w true,
      .tuple [.int w true, .bool], .bool, .bool, .bool]
    basicBlocks := [
      -- bb0: _3 = mulWithOverflow(_1, _2); switchInt(_3.1) -> [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .mulWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, [.field 1 .bool]⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      -- bb1: _0 = _3.0; return
      , { statements := [
            .assign ⟨0, []⟩ (.use (.copy ⟨3, [.field 0 (.int w true)]⟩))
          ]
          terminator := .return_ }
      -- bb2: _4 = (_1 < 0); _5 = (_2 < 0); _6 = (_4 != _5); switchInt(_6)
      , { statements := [
            .assign ⟨4, []⟩
              (.binaryOp .lt (.copy ⟨1, []⟩) (sintZeroConst w)),
            .assign ⟨5, []⟩
              (.binaryOp .lt (.copy ⟨2, []⟩) (sintZeroConst w)),
            .assign ⟨6, []⟩
              (.binaryOp .ne (.copy ⟨4, []⟩) (.copy ⟨5, []⟩))
          ]
          terminator := .switchInt (.copy ⟨6, []⟩)
            { branches := [(0, 3)], otherwise := 4 } }
      -- bb3: _0 = iN::MAX; return
      , { statements := [
            .assign ⟨0, []⟩ (.use (sintMaxConst w))
          ]
          terminator := .return_ }
      -- bb4: _0 = iN::MIN; return
      , { statements := [
            .assign ⟨0, []⟩ (.use (sintMinConst w))
          ]
          terminator := .return_ }
    ] }

@[expose] noncomputable def sintSaturatingAddBody (w : IntWidth) : Body :=
  sintSatAddSubBody
    "anneal::stdlib_model::signed_saturating::saturating_add"
    .addWithOverflow w

@[expose] noncomputable def sintSaturatingSubBody (w : IntWidth) : Body :=
  sintSatAddSubBody
    "anneal::stdlib_model::signed_saturating::saturating_sub"
    .subWithOverflow w

theorem sintSaturatingAddBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintSaturatingAddBody w))
      (sintSaturatingAddBody w) = true := by
  cases w <;> rfl

theorem sintSaturatingSubBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintSaturatingSubBody w))
      (sintSaturatingSubBody w) = true := by
  cases w <;> rfl

theorem sintSaturatingMulBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintSaturatingMulBody w))
      (sintSaturatingMulBody w) = true := by
  cases w <;> rfl

/-! ## Operational Profile v2 Execution & `CoreContracts` Equivalence -/

private theorem ss_checkVal_sint_meta {w : IntWidth} {sv : ScalarVal}
    (h : checkVal (.scalar sv) (.int w true) = true) :
    sv.width = w ∧ sv.signed = true := by
  let ⟨bits, hEq, _⟩ := checkVal_int_iff.mp h
  injection hEq with hSv
  subst hSv
  exact ⟨rfl, rfl⟩

private theorem ss_encodeScalar_half_eq (w : IntWidth) :
    encodeScalar w true (scalarMinInt w true) =
      ⟨w, true, truncateBits w (BitVec.ofNat 128 (intWidthHalfModulus w))⟩ := by
  cases w <;> rfl

private theorem ss_encodeScalar_halfSub1_eq (w : IntWidth) :
    encodeScalar w true (scalarMaxInt w true) =
      ⟨w, true,
        truncateBits w (BitVec.ofNat 128 (intWidthHalfModulus w - 1))⟩ := by
  cases w <;> rfl

private theorem ss_zeroConst_decode (w : IntWidth) :
    decodeScalar ⟨w, true, truncateBits w (0 : BitVec 128)⟩ = 0 := by
  cases w <;> rfl

private theorem ss_const_slot_ok {bodyLocals : List MirTy}
    {locs : List LocalSlot} {cm : CallerMemory} (w : IntWidth)
    (bv : BitVec 128) (hTrunc : truncateBits w bv = bv) :
    evalOperandToSlotV2 bodyLocals locs (entryMemoryWithCaller cm)
        (.constant ⟨.int w true, .scalar bv⟩) =
      .ok (.int w true,
        some (.scalar ⟨w, true, bv⟩),
        locs, entryMemoryWithCaller cm) := by
  unfold evalOperandToSlotV2 evalConstLit
  dsimp only
  have hBne : (truncateBits w bv != bv) = false := by
    unfold bne
    rw [hTrunc, beq_self_eq_true]
    rfl
  rw [hBne, ite_false_of (fun hc => by cases hc)]
  rw [hTrunc]

private theorem ss_half_trunc (w : IntWidth) :
    truncateBits w (BitVec.ofNat 128 (intWidthHalfModulus w)) =
      BitVec.ofNat 128 (intWidthHalfModulus w) := by
  cases w <;> rfl

private theorem ss_halfSub1_trunc (w : IntWidth) :
    truncateBits w (BitVec.ofNat 128 (intWidthHalfModulus w - 1)) =
      BitVec.ofNat 128 (intWidthHalfModulus w - 1) := by
  cases w <;> rfl

private theorem ss_maxConst_slot_ok {bodyLocals : List MirTy}
    {locs : List LocalSlot} {cm : CallerMemory} (w : IntWidth) :
    evalOperandToSlotV2 bodyLocals locs (entryMemoryWithCaller cm)
        (sintMaxConst w) =
      .ok (.int w true,
        some (.scalar (encodeScalar w true (scalarMaxInt w true))),
        locs, entryMemoryWithCaller cm) := by
  have h := ss_const_slot_ok (bodyLocals := bodyLocals) (locs := locs)
    (cm := cm) w (BitVec.ofNat 128 (intWidthHalfModulus w - 1))
    (ss_halfSub1_trunc w)
  rw [ss_encodeScalar_halfSub1_eq w, ss_halfSub1_trunc w]
  exact h

private theorem ss_minConst_slot_ok {bodyLocals : List MirTy}
    {locs : List LocalSlot} {cm : CallerMemory} (w : IntWidth) :
    evalOperandToSlotV2 bodyLocals locs (entryMemoryWithCaller cm)
        (sintMinConst w) =
      .ok (.int w true,
        some (.scalar (encodeScalar w true (scalarMinInt w true))),
        locs, entryMemoryWithCaller cm) := by
  have h := ss_const_slot_ok (bodyLocals := bodyLocals) (locs := locs)
    (cm := cm) w (BitVec.ofNat 128 (intWidthHalfModulus w))
    (ss_half_trunc w)
  rw [ss_encodeScalar_half_eq w, ss_half_trunc w]
  exact h

private theorem ss_const_prim_ok {bodyLocals : List MirTy}
    {locs : List LocalSlot} {cm : CallerMemory} (w : IntWidth)
    (bv : BitVec 128) (hTrunc : truncateBits w bv = bv) :
    evalPrimitiveOperandV2 bodyLocals locs (entryMemoryWithCaller cm)
        (.constant ⟨.int w true, .scalar bv⟩) =
      .ok (.scalar ⟨w, true, bv⟩, locs, entryMemoryWithCaller cm) := by
  unfold evalPrimitiveOperandV2
  rw [ss_const_slot_ok w bv hTrunc]
  cases w <;> rfl

private theorem ss_zero_trunc (w : IntWidth) :
    truncateBits w (0 : BitVec 128) = 0 := by
  cases w <;> rfl

private def ssMirMath (op : BinOp) (l r : Int) : Int :=
  match op with
  | .addWithOverflow => l + r
  | .subWithOverflow => l - r
  | _ => l * r

private theorem ss_evalWithOverflow_signed_of_res (w : IntWidth)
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
      Except.ok (Val.tuple [.scalar (encodeScalar w true result),
        .bool (specSignedOverflowFlag w result)]) := by
  rw [truncateScalar_signed_eq w result]
  dsimp only
  rw [ite_bool_false (Bool.and_false _), ite_bool_true rfl,
    signed_overflow_flag_eq w result]
  rfl

private theorem ss_evalBinOp_withOverflow_signed {op : BinOp}
    (hOp : op = .addWithOverflow ∨ op = .subWithOverflow ∨
      op = .mulWithOverflow)
    {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    evalBinOp op (.scalar a) (.scalar b) =
      .ok (Val.tuple [.scalar (encodeScalar w true
          (ssMirMath op (decodeScalar a) (decodeScalar b))),
        .bool (specSignedOverflowFlag w
          (ssMirMath op (decodeScalar a) (decodeScalar b)))]) := by
  let ⟨haW, haS⟩ := ss_checkVal_sint_meta hA
  let ⟨hbW, hbS⟩ := ss_checkVal_sint_meta hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      cases hOp with
      | inl h =>
        subst h
        dsimp only [evalBinOp, ssMirMath]
        rw [ite_bool_false (b := BinOp.addWithOverflow.isShift) rfl,
          ite_bool_false (ss_same_sint_guard_false w)]
        dsimp only [evalArithOp]
        rw [ite_bool_false (b := (false && _)) rfl,
          ite_bool_false (b := (true && false && _)) rfl]
        exact ss_evalWithOverflow_signed_of_res w _
      | inr hRest =>
        cases hRest with
        | inl h =>
          subst h
          dsimp only [evalBinOp, ssMirMath]
          rw [ite_bool_false (b := BinOp.subWithOverflow.isShift) rfl,
            ite_bool_false (ss_same_sint_guard_false w)]
          dsimp only [evalArithOp]
          rw [ite_bool_false (b := (false && _)) rfl,
            ite_bool_false (b := (true && false && _)) rfl]
          exact ss_evalWithOverflow_signed_of_res w _
        | inr h =>
          subst h
          dsimp only [evalBinOp, ssMirMath]
          rw [ite_bool_false (b := BinOp.mulWithOverflow.isShift) rfl,
            ite_bool_false (ss_same_sint_guard_false w)]
          dsimp only [evalArithOp]
          rw [ite_bool_false (b := (false && _)) rfl,
            ite_bool_false (b := (true && false && _)) rfl]
          exact ss_evalWithOverflow_signed_of_res w _

private theorem ss_add_overflow_sign_eq {w : IntWidth} {x y : Int}
    (hx : scalarInBounds w true x) (hy : scalarInBounds w true y)
    (hOvf : specSignedOverflowFlag w (x + y) = true) :
    decide (x < 0) = decide (x + y < 0) := by
  have hNotIn : ¬ scalarInBounds w true (x + y) :=
    (specSignedOverflowFlag_eq_true_iff w _).mp hOvf
  cases hXNeg : decide (x < 0) with
  | true =>
    have hxLt : x < 0 := of_decide_eq_true hXNeg
    have hyLt : y < 0 := by
      cases hYNeg : decide (y < 0) with
      | true => exact of_decide_eq_true hYNeg
      | false =>
        have hyGe : 0 ≤ y := ss_int_le_of_not_lt (of_decide_eq_false hYNeg)
        have hLo : scalarMinInt w true ≤ x + y := by
          have h := ss_int_add_le_add hx.1 hyGe
          rw [ss_int_add_zero] at h
          exact h
        have hHi : x + y < scalarUpperBoundInt w true := by
          have h := ss_int_add_lt_add_of_le_of_lt (ss_int_le_of_lt hxLt) hy.2
          rw [ss_int_zero_add] at h
          exact h
        exact False.elim (hNotIn ⟨hLo, hHi⟩)
    exact Eq.symm (decide_eq_true (ss_int_add_lt_zero hxLt hyLt))
  | false =>
    have hxGe : 0 ≤ x := ss_int_le_of_not_lt (of_decide_eq_false hXNeg)
    have hyGe : 0 ≤ y := by
      cases hYNeg : decide (y < 0) with
      | false => exact ss_int_le_of_not_lt (of_decide_eq_false hYNeg)
      | true =>
        have hyLt : y < 0 := of_decide_eq_true hYNeg
        have hLo : scalarMinInt w true ≤ x + y := by
          have h := ss_int_add_le_add hxGe hy.1
          rw [ss_int_zero_add] at h
          exact h
        have hHi : x + y < scalarUpperBoundInt w true := by
          have h := ss_int_add_lt_add_of_le_of_lt (ss_int_le_of_lt hyLt) hx.2
          rw [ss_int_zero_add] at h
          rw [ss_int_add_comm] at h
          exact h
        exact False.elim (hNotIn ⟨hLo, hHi⟩)
    have hNonNeg : 0 ≤ x + y := by
      have h := ss_int_add_le_add hxGe hyGe
      rw [ss_int_zero_add] at h
      exact h
    exact Eq.symm (decide_eq_false (int_not_lt_of_ge hNonNeg))

private theorem ss_sub_overflow_sign_eq {w : IntWidth} {x y : Int}
    (hx : scalarInBounds w true x) (hy : scalarInBounds w true y)
    (hOvf : specSignedOverflowFlag w (x - y) = true) :
    decide (x < 0) = decide (x - y < 0) := by
  have hNotIn : ¬ scalarInBounds w true (x - y) :=
    (specSignedOverflowFlag_eq_true_iff w _).mp hOvf
  cases hXNeg : decide (x < 0) with
  | true =>
    have hxLt : x < 0 := of_decide_eq_true hXNeg
    have hyPos : 0 < y := by
      cases hYPos : decide (0 < y) with
      | true => exact of_decide_eq_true hYPos
      | false =>
        have hyLe : y ≤ 0 := ss_int_le_of_not_lt (of_decide_eq_false hYPos)
        have hLo : scalarMinInt w true ≤ x - y := by
          have h := ss_int_sub_le_sub hx.1 hyLe
          rw [ss_int_sub_zero] at h
          exact h
        have hHi : x - y < scalarUpperBoundInt w true := by
          have h := ss_int_sub_lt_sub_of_lt_of_le hxLt hy.1
          change _ <
            (0 : Int) - Neg.neg (Int.ofNat (intWidthHalfModulus w)) at h
          rw [ss_int_neg_sub_half w] at h
          exact h
        exact False.elim (hNotIn ⟨hLo, hHi⟩)
    have hDiffNeg : x - y < 0 := by
      have h := ss_int_sub_lt_sub_of_lt_of_le hxLt (ss_int_le_of_lt hyPos)
      rw [ss_int_sub_zero] at h
      exact h
    exact Eq.symm (decide_eq_true hDiffNeg)
  | false =>
    have hxGe : 0 ≤ x := ss_int_le_of_not_lt (of_decide_eq_false hXNeg)
    have hyNeg : y < 0 := by
      cases hYNeg : decide (y < 0) with
      | true => exact of_decide_eq_true hYNeg
      | false =>
        have hyGe : 0 ≤ y := ss_int_le_of_not_lt (of_decide_eq_false hYNeg)
        have hLo : scalarMinInt w true ≤ x - y := by
          have h := ss_int_sub_le_sub hxGe (ss_int_le_of_lt hy.2)
          change (0 : Int) - Int.ofNat (intWidthHalfModulus w) ≤ x - y at h
          have hEq : (0 : Int) - Int.ofNat (intWidthHalfModulus w) =
              scalarMinInt w true := by
            unfold scalarMinInt
            rw [ite_true_of rfl, ss_neg_half_eq_negSucc w]
            change Int.ofNat 0 - Int.ofNat (intWidthHalfModulus w) =
              Int.negSucc (intWidthHalfModulus w - 1)
            rw [int_ofNat_sub_of_lt (intWidthHalfModulus_pos w), Nat.sub_zero]
          rw [hEq] at h
          exact h
        have hHi : x - y < scalarUpperBoundInt w true := by
          have h := ss_int_sub_lt_sub_of_lt_of_le hx.2 hyGe
          rw [ss_int_sub_zero] at h
          exact h
        exact False.elim (hNotIn ⟨hLo, hHi⟩)
    have hDiffGe : 0 ≤ x - y := by
      have h := ss_int_sub_le_sub hxGe (ss_int_le_of_lt hyNeg)
      rw [ss_int_sub_zero] at h
      exact h
    exact Eq.symm (decide_eq_false (int_not_lt_of_ge hDiffGe))

private theorem ss_mul_overflow_sign_eq {w : IntWidth} {x y : Int}
    (hOvf : specSignedOverflowFlag w (x * y) = true) :
    (decide (x < 0) != decide (y < 0)) = decide (x * y < 0) := by
  have hNotIn : ¬ scalarInBounds w true (x * y) :=
    (specSignedOverflowFlag_eq_true_iff w _).mp hOvf
  have hxNe : x ≠ 0 := by
    intro hx0
    rw [hx0, ss_int_zero_mul] at hNotIn
    exact hNotIn (scalarInBounds_zero w true)
  have hyNe : y ≠ 0 := by
    intro hy0
    rw [hy0, ss_int_mul_zero] at hNotIn
    exact hNotIn (scalarInBounds_zero w true)
  cases hxNeg : decide (x < 0) with
  | true =>
    have hxLt : x < 0 := of_decide_eq_true hxNeg
    cases hyNeg : decide (y < 0) with
    | true =>
      have hyLt : y < 0 := of_decide_eq_true hyNeg
      have hPos : 0 < x * y := ss_int_mul_pos_of_neg_of_neg hxLt hyLt
      exact Eq.symm (decide_eq_false (int_not_lt_of_ge (ss_int_le_of_lt hPos)))
    | false =>
      have hyGe : 0 ≤ y := ss_int_le_of_not_lt (of_decide_eq_false hyNeg)
      have hyPos : 0 < y :=
        ss_int_lt_of_le_of_ne hyGe (fun h => hyNe h.symm)
      have hNeg : x * y < 0 := ss_int_mul_neg_of_neg_of_pos hxLt hyPos
      exact Eq.symm (decide_eq_true hNeg)
  | false =>
    have hxGe : 0 ≤ x := ss_int_le_of_not_lt (of_decide_eq_false hxNeg)
    have hxPos : 0 < x := ss_int_lt_of_le_of_ne hxGe (fun h => hxNe h.symm)
    cases hyNeg : decide (y < 0) with
    | true =>
      have hyLt : y < 0 := of_decide_eq_true hyNeg
      have hNeg : x * y < 0 := ss_int_mul_neg_of_pos_of_neg hxPos hyLt
      exact Eq.symm (decide_eq_true hNeg)
    | false =>
      have hyGe : 0 ≤ y := ss_int_le_of_not_lt (of_decide_eq_false hyNeg)
      have hyPos : 0 < y :=
        ss_int_lt_of_le_of_ne hyGe (fun h => hyNe h.symm)
      have hPos : 0 < x * y := ss_int_mul_pos hxPos hyPos
      exact Eq.symm (decide_eq_false (int_not_lt_of_ge (ss_int_le_of_lt hPos)))

private theorem ss_init_sintSatAddSub (id : String) (op : BinOp)
    (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    initStateV2 (stdlibProg (sintSatAddSubBody id op w))
        { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none]) := by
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

private theorem ss_sintSatAddSub_exec (id : String) {op : BinOp}
    (hOp : op = .addWithOverflow ∨ op = .subWithOverflow)
    (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintSatAddSubBody id op w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true (specSignedSaturatingInt w
        (ssMirMath op (decodeScalar a) (decodeScalar b))))) := by
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; exact (fun hc => by cases hc)
    | inr h => rw [h]; exact (fun hc => by cases hc)
  have hOp3 : op = .addWithOverflow ∨ op = .subWithOverflow ∨
      op = .mulWithOverflow := by
    cases hOp with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (Or.inl h)
  let ⟨haW, haS⟩ := ss_checkVal_sint_meta hA
  let ⟨hbW, hbS⟩ := ss_checkVal_sint_meta hB
  apply pureStdlibResultV2_of_runs
    (ss_init_sintSatAddSub id op w cm a b hCM hA hB)
  let resMath := ssMirMath op (decodeScalar a) (decodeScalar b)
  let wrapSv := encodeScalar w true resMath
  have hWrapChk : checkValV2 (.scalar wrapSv) (.int w true) = true :=
    checkValV2_encodeScalar w true resMath
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.tuple [.scalar wrapSv,
       .bool (specSignedOverflowFlag w resMath)])),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok hNotOff
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (ss_evalBinOp_withOverflow_signed hOp3 hA hB))
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_tuple2 hWrapChk rfl) rfl rfl)
      rfl
  cases hOvf : specSignedOverflowFlag w resMath with
  | false =>
    have hSpec :
        encodeScalar w true (specSignedSaturatingInt w resMath) = wrapSv := by
      have hW :
          specSignedSaturatingInt w resMath = specWrapInt w true resMath := by
        unfold specSignedSaturatingInt
        rw [hOvf]
        rfl
      rw [hW]
      exact ss_int_encodeScalar_specWrapInt w resMath
    rw [hSpec]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool false])),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar wrapSv)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool false])),
       .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (stdlib_evalOperandToSlotV2_copy_field rfl rfl
            (stdlib_projectValFieldV2_tuple2_fst (mirTy_int_beq_refl w true)))
          (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hWrapChk rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar wrapSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    have hUnfold :
        specSignedSaturatingInt w resMath =
          if decide (resMath < 0) then scalarMinInt w true
          else scalarMaxInt w true := by
      unfold specSignedSaturatingInt
      rw [hOvf]
      rfl
    rw [hUnfold]
    have haIn : scalarInBounds w true (decodeScalar a) := by
      have h := decodeScalar_inBounds a; rw [haW, haS] at h; exact h
    have hbIn : scalarInBounds w true (decodeScalar b) := by
      have h := decodeScalar_inBounds b; rw [hbW, hbS] at h; exact h
    have hSignEq : decide (decodeScalar a < 0) = decide (resMath < 0) := by
      cases hOp with
      | inl h =>
        subst h
        exact ss_add_overflow_sign_eq haIn hbIn hOvf
      | inr h =>
        subst h
        exact ss_sub_overflow_sign_eq haIn hbIn hOvf
    rw [← hSignEq]
    have hLtOp : evalBinOp .lt (.scalar a)
        (.scalar ⟨w, true, 0⟩) =
        .ok (.bool (decide (decodeScalar a < 0))) := by
      unfold evalBinOp BinOp.isShift
      dsimp only
      rw [haW, haS, stdlib_intWidth_beq_refl w, ss_bool_beq_refl true]
      have hZ0 : decodeScalar ⟨w, true, 0⟩ = 0 := by
        have h := ss_zeroConst_decode w
        rw [ss_zero_trunc w] at h
        exact h
      rw [hZ0]
      rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool true])),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool true])),
       .immediate (some (.bool (decide (decodeScalar a < 0))))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (ss_const_prim_ok w 0 (ss_zero_trunc w))
          hLtOp)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    cases decide (decodeScalar a < 0) with
    | false =>
      let maxSv := encodeScalar w true (scalarMaxInt w true)
      have hMaxChk : checkValV2 (.scalar maxSv) (.int w true) = true :=
        checkValV2_encodeScalar w true _
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)),
         .immediate (some (.tuple [.scalar wrapSv, .bool true])),
         .immediate (some (.bool false))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate (some (.scalar maxSv)),
         .immediate (some (.scalar a)), .immediate (some (.scalar b)),
         .immediate (some (.tuple [.scalar wrapSv, .bool true])),
         .immediate (some (.bool false))])
      · have hConst := ss_maxConst_slot_ok
          (bodyLocals := (sintSatAddSubBody id op w).locals)
          (locs := [.immediate none, .immediate (some (.scalar a)),
            .immediate (some (.scalar b)),
            .immediate (some (.tuple [.scalar wrapSv, .bool true])),
            .immediate (some (.bool false))])
          (cm := cm) w
        exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok hConst (mirTy_int_beq_refl w true))
          (stdlib_writePlaceDestV2_local_imm hMaxChk rfl rfl)
          rfl
      apply runsV2_done (out := .returned ⟨.scalar maxSv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl
    | true =>
      let minSv := encodeScalar w true (scalarMinInt w true)
      have hMinChk : checkValV2 (.scalar minSv) (.int w true) = true :=
        checkValV2_encodeScalar w true _
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)),
         .immediate (some (.tuple [.scalar wrapSv, .bool true])),
         .immediate (some (.bool true))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 4 1
        [.immediate (some (.scalar minSv)),
         .immediate (some (.scalar a)), .immediate (some (.scalar b)),
         .immediate (some (.tuple [.scalar wrapSv, .bool true])),
         .immediate (some (.bool true))])
      · have hConst := ss_minConst_slot_ok
          (bodyLocals := (sintSatAddSubBody id op w).locals)
          (locs := [.immediate none, .immediate (some (.scalar a)),
            .immediate (some (.scalar b)),
            .immediate (some (.tuple [.scalar wrapSv, .bool true])),
            .immediate (some (.bool true))])
          (cm := cm) w
        exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok hConst (mirTy_int_beq_refl w true))
          (stdlib_writePlaceDestV2_local_imm hMinChk rfl rfl)
          rfl
      apply runsV2_done (out := .returned ⟨.scalar minSv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl

private theorem ss_init_sintSaturatingMul (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    initStateV2 (stdlibProg (sintSaturatingMulBody w))
        { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none,
         .immediate none, .immediate none]) := by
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

private inductive SsReachesV2Head (p : Program) : State → State → Prop where
  | refl (s : State) : SsReachesV2Head p s s
  | head {s₁ s₂ s₃ : State} :
      StepV2 p s₁ (.step s₂) → SsReachesV2Head p s₂ s₃ →
      SsReachesV2Head p s₁ s₃

private theorem ss_reachesV2Head_trans {p : Program} {a b c : State}
    (h1 : SsReachesV2Head p a b) (h2 : SsReachesV2Head p b c) :
    SsReachesV2Head p a c := by
  induction h1 with
  | refl _ => exact h2
  | head hSt _ ih => exact .head hSt (ih h2)

private theorem ss_reachesV2_to_head {p : Program} {a b : State}
    (h : ReachesV2 p a b) : SsReachesV2Head p a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hSt ih => exact ss_reachesV2Head_trans ih (.head hSt (.refl _))

private theorem ss_stepV2_det {p : Program} {s : State}
    {r1 r2 : StepResult State TerminalOut}
    (hNoFmt : programHasNoFmtWriteStr p = true)
    (h1 : StepV2 p s r1) (h2 : StepV2 p s r2) : r1 = r2 := by
  let ⟨c1, _, hE1⟩ := h1
  let ⟨c2, _, hE2⟩ := h2
  rw [evalStepV2Choice_eq_of_noFmt hNoFmt c1 s] at hE1
  rw [evalStepV2Choice_eq_of_noFmt hNoFmt c2 s] at hE2
  rw [← hE1, hE2]

private theorem ss_reachesV2Head_det_done {p : Program} {s0 s1 : State}
    {o1 o2 : TerminalOut}
    (hNoFmt : programHasNoFmtWriteStr p = true)
    (hR1 : SsReachesV2Head p s0 s1) :
    ∀ {s2 : State},
      StepV2 p s1 (.done o1) → SsReachesV2Head p s0 s2 →
      StepV2 p s2 (.done o2) → o1 = o2 := by
  induction hR1 with
  | refl s =>
    intro s2 hD1 hR2 hD2
    cases hR2 with
    | refl =>
      have hEq := ss_stepV2_det hNoFmt hD1 hD2
      injection hEq
    | head hSt _ =>
      have hEq := ss_stepV2_det hNoFmt hD1 hSt
      cases hEq
  | head hSt1 _ ih =>
    intro s2 hD1 hR2 hD2
    cases hR2 with
    | refl =>
      have hEq := ss_stepV2_det hNoFmt hSt1 hD2
      cases hEq
    | head hSt2 hRest2 =>
      have hEq := ss_stepV2_det hNoFmt hSt1 hSt2
      injection hEq with hMid
      subst hMid
      exact ih hD1 hRest2 hD2

private theorem ss_pureStdlibResultV2_ret_unique {b : Body} {q : Query}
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
    ss_reachesV2Head_det_done hNoFmt (ss_reachesV2_to_head hR1) hD1
      (ss_reachesV2_to_head hR2) hD2
  injection hOut with hRet
  injection hRet

/-- `iN::saturating_add` executes cleanly in Profile v2 across all six signed
widths, preserves caller memory, and returns `encodeScalar w true
(specSignedSaturatingInt w (decodeScalar a + decodeScalar b))`. -/
theorem sintSaturatingAdd_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintSaturatingAddBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSignedSaturatingInt w (decodeScalar a + decodeScalar b)))) :=
  ss_sintSatAddSub_exec
    "anneal::stdlib_model::signed_saturating::saturating_add" (Or.inl rfl) w cm
    a b hCM hA hB

/-- `iN::saturating_sub` executes cleanly in Profile v2 across all six signed
widths, preserves caller memory, and returns `encodeScalar w true
(specSignedSaturatingInt w (decodeScalar a - decodeScalar b))`. -/
theorem sintSaturatingSub_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintSaturatingSubBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSignedSaturatingInt w (decodeScalar a - decodeScalar b)))) :=
  ss_sintSatAddSub_exec
    "anneal::stdlib_model::signed_saturating::saturating_sub" (Or.inr rfl) w cm
    a b hCM hA hB

/-- `iN::saturating_mul` executes cleanly in Profile v2 across all six signed
widths, preserves caller memory, and returns `encodeScalar w true
(specSignedSaturatingInt w (decodeScalar a * decodeScalar b))`. -/
theorem sintSaturatingMul_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintSaturatingMulBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSignedSaturatingInt w (decodeScalar a * decodeScalar b)))) := by
  let ⟨haW, haS⟩ := ss_checkVal_sint_meta hA
  let ⟨hbW, hbS⟩ := ss_checkVal_sint_meta hB
  apply pureStdlibResultV2_of_runs
    (ss_init_sintSaturatingMul w cm a b hCM hA hB)
  let resMath := decodeScalar a * decodeScalar b
  let wrapSv := encodeScalar w true resMath
  have hWrapChk : checkValV2 (.scalar wrapSv) (.int w true) = true :=
    checkValV2_encodeScalar w true resMath
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.tuple [.scalar wrapSv,
       .bool (specSignedOverflowFlag w resMath)])),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (ss_evalBinOp_withOverflow_signed (Or.inr (Or.inr rfl)) hA hB))
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_tuple2 hWrapChk rfl) rfl rfl)
      rfl
  cases hOvf : specSignedOverflowFlag w resMath with
  | false =>
    have hSpec :
        encodeScalar w true (specSignedSaturatingInt w resMath) = wrapSv := by
      have hW :
          specSignedSaturatingInt w resMath = specWrapInt w true resMath := by
        unfold specSignedSaturatingInt
        rw [hOvf]
        rfl
      rw [hW]
      exact ss_int_encodeScalar_specWrapInt w resMath
    rw [hSpec]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool false])),
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar wrapSv)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool false])),
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (stdlib_evalOperandToSlotV2_copy_field rfl rfl
            (stdlib_projectValFieldV2_tuple2_fst (mirTy_int_beq_refl w true)))
          (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hWrapChk rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar wrapSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    have hUnfold :
        specSignedSaturatingInt w resMath =
          if decide (resMath < 0) then scalarMinInt w true
          else scalarMaxInt w true := by
      unfold specSignedSaturatingInt
      rw [hOvf]
      rfl
    rw [hUnfold]
    rw [← ss_mul_overflow_sign_eq hOvf]
    have hLtA : evalBinOp .lt (.scalar a)
        (.scalar ⟨w, true, 0⟩) =
        .ok (.bool (decide (decodeScalar a < 0))) := by
      unfold evalBinOp BinOp.isShift
      dsimp only
      rw [haW, haS, stdlib_intWidth_beq_refl w, ss_bool_beq_refl true]
      have hZ0 : decodeScalar ⟨w, true, 0⟩ = 0 := by
        have h := ss_zeroConst_decode w
        rw [ss_zero_trunc w] at h
        exact h
      rw [hZ0]
      rfl
    have hLtB : evalBinOp .lt (.scalar b)
        (.scalar ⟨w, true, 0⟩) =
        .ok (.bool (decide (decodeScalar b < 0))) := by
      unfold evalBinOp BinOp.isShift
      dsimp only
      rw [hbW, hbS, stdlib_intWidth_beq_refl w, ss_bool_beq_refl true]
      have hZ0 : decodeScalar ⟨w, true, 0⟩ = 0 := by
        have h := ss_zeroConst_decode w
        rw [ss_zero_trunc w] at h
        exact h
      rw [hZ0]
      rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool true])),
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool true])),
       .immediate (some (.bool (decide (decodeScalar a < 0)))),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (ss_const_prim_ok w 0 (ss_zero_trunc w))
          hLtA)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 2
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool true])),
       .immediate (some (.bool (decide (decodeScalar a < 0)))),
       .immediate (some (.bool (decide (decodeScalar b < 0)))),
       .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (ss_const_prim_ok w 0 (ss_zero_trunc w))
          hLtB)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 3
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool true])),
       .immediate (some (.bool (decide (decodeScalar a < 0)))),
       .immediate (some (.bool (decide (decodeScalar b < 0)))),
       .immediate (some (.bool (decide (decodeScalar a < 0) !=
         decide (decodeScalar b < 0))))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          rfl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    cases (decide (decodeScalar a < 0) != decide (decodeScalar b < 0)) with
    | false =>
      let maxSv := encodeScalar w true (scalarMaxInt w true)
      have hMaxChk : checkValV2 (.scalar maxSv) (.int w true) = true :=
        checkValV2_encodeScalar w true _
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)),
         .immediate (some (.tuple [.scalar wrapSv, .bool true])),
         .immediate (some (.bool (decide (decodeScalar a < 0)))),
         .immediate (some (.bool (decide (decodeScalar b < 0)))),
         .immediate (some (.bool false))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate (some (.scalar maxSv)),
         .immediate (some (.scalar a)), .immediate (some (.scalar b)),
         .immediate (some (.tuple [.scalar wrapSv, .bool true])),
         .immediate (some (.bool (decide (decodeScalar a < 0)))),
         .immediate (some (.bool (decide (decodeScalar b < 0)))),
         .immediate (some (.bool false))])
      · have hConst := ss_maxConst_slot_ok
          (bodyLocals := (sintSaturatingMulBody w).locals)
          (locs := [.immediate none, .immediate (some (.scalar a)),
            .immediate (some (.scalar b)),
            .immediate (some (.tuple [.scalar wrapSv, .bool true])),
            .immediate (some (.bool (decide (decodeScalar a < 0)))),
            .immediate (some (.bool (decide (decodeScalar b < 0)))),
            .immediate (some (.bool false))])
          (cm := cm) w
        exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok hConst (mirTy_int_beq_refl w true))
          (stdlib_writePlaceDestV2_local_imm hMaxChk rfl rfl)
          rfl
      apply runsV2_done (out := .returned ⟨.scalar maxSv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl
    | true =>
      let minSv := encodeScalar w true (scalarMinInt w true)
      have hMinChk : checkValV2 (.scalar minSv) (.int w true) = true :=
        checkValV2_encodeScalar w true _
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)),
         .immediate (some (.tuple [.scalar wrapSv, .bool true])),
         .immediate (some (.bool (decide (decodeScalar a < 0)))),
         .immediate (some (.bool (decide (decodeScalar b < 0)))),
         .immediate (some (.bool true))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 4 1
        [.immediate (some (.scalar minSv)),
         .immediate (some (.scalar a)), .immediate (some (.scalar b)),
         .immediate (some (.tuple [.scalar wrapSv, .bool true])),
         .immediate (some (.bool (decide (decodeScalar a < 0)))),
         .immediate (some (.bool (decide (decodeScalar b < 0)))),
         .immediate (some (.bool true))])
      · have hConst := ss_minConst_slot_ok
          (bodyLocals := (sintSaturatingMulBody w).locals)
          (locs := [.immediate none, .immediate (some (.scalar a)),
            .immediate (some (.scalar b)),
            .immediate (some (.tuple [.scalar wrapSv, .bool true])),
            .immediate (some (.bool (decide (decodeScalar a < 0)))),
            .immediate (some (.bool (decide (decodeScalar b < 0)))),
            .immediate (some (.bool true))])
          (cm := cm) w
        exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok hConst (mirTy_int_beq_refl w true))
          (stdlib_writePlaceDestV2_local_imm hMinChk rfl rfl)
          rfl
      apply runsV2_done (out := .returned ⟨.scalar minSv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl

/-- Exact bidirectional correspondence between pure-MIR `sintSaturatingAddBody`
and trusted `CoreCallOp.numSaturatingAdd w true`. -/
theorem sintSaturatingAdd_corresponds_to_coreCall (w : IntWidth)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) (res : Val) :
    PureStdlibResultV2 (sintSaturatingAddBody w)
        { args := [.scalar a, .scalar b], callerMem := cm } res ↔
      execCoreContractOpInfallible (entryMemoryWithCaller cm)
          (.numSaturatingAdd w true)
          [(.int w true, .scalar a), (.int w true, .scalar b)]
          (.int w true) =
        .ok (res, entryMemoryWithCaller cm) := by
  have hExec := sintSaturatingAdd_exec w cm a b hCM hA hB
  have hCore := coreCall_signedNumSaturatingAdd_eq_spec
    (m := entryMemoryWithCaller cm) (w := w) a b
  constructor
  · intro hRes
    have hEq := ss_pureStdlibResultV2_ret_unique hExec hRes
    rw [← hEq]
    exact hCore
  · intro hEqCore
    rw [hCore] at hEqCore
    injection hEqCore with hPair
    have hVal : Val.scalar (encodeScalar w true (specSignedSaturatingInt w
        (decodeScalar a + decodeScalar b))) = res :=
      congrArg Prod.fst hPair
    rw [← hVal]
    exact hExec

/-! ## Local Concrete `i8` Boundary Canaries -/

/-- Concrete `i8` clamping canary: `i8::MAX.saturating_add(1) = i8::MAX`. -/
theorem sintSaturatingAdd_i8_max_one_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintSaturatingAddBody .i8)
      { args := [.scalar (encodeScalar .i8 true 127),
                 .scalar (encodeScalar .i8 true 1)],
        callerMem := cm }
      (.scalar (encodeScalar .i8 true 127)) := by
  have hExec := sintSaturatingAdd_exec .i8 cm
    (encodeScalar .i8 true 127) (encodeScalar .i8 true 1)
    hCM (checkValV2_encodeScalar .i8 true _)
    (checkValV2_encodeScalar .i8 true _)
  have hDec1 : decodeScalar (encodeScalar .i8 true 127) = 127 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_max .i8 true)
  have hDec2 : decodeScalar (encodeScalar .i8 true 1) = 1 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, (int_ofNat_lt_iff 1 128).mpr (Nat.le_of_ble_eq_true rfl)⟩
    change Int.negSucc 127 ≤ Int.ofNat 1
    exact int_negSucc_le_ofNat 127 1
  rw [hDec1, hDec2] at hExec
  change PureStdlibResultV2 _ _ (.scalar (encodeScalar .i8 true
    (specSignedSaturatingInt .i8 (scalarMaxInt .i8 true + 1)))) at hExec
  rw [specSignedSaturatingAdd_max_one .i8] at hExec
  exact hExec

/-- Concrete `i8` underflow clamping canary:
`i8::MIN.saturating_sub(1) = i8::MIN`. -/
theorem sintSaturatingSub_i8_min_one_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintSaturatingSubBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 128)),
                 .scalar (encodeScalar .i8 true 1)],
        callerMem := cm }
      (.scalar (encodeScalar .i8 true (Neg.neg 128))) := by
  have hExec := sintSaturatingSub_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 128)) (encodeScalar .i8 true 1)
    hCM (checkValV2_encodeScalar .i8 true _)
    (checkValV2_encodeScalar .i8 true _)
  have hDec1 : decodeScalar (encodeScalar .i8 true (Neg.neg 128)) =
      Neg.neg 128 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min .i8 true)
  have hDec2 : decodeScalar (encodeScalar .i8 true 1) = 1 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, (int_ofNat_lt_iff 1 128).mpr (Nat.le_of_ble_eq_true rfl)⟩
    change Int.negSucc 127 ≤ Int.ofNat 1
    exact int_negSucc_le_ofNat 127 1
  rw [hDec1, hDec2] at hExec
  change PureStdlibResultV2 _ _ (.scalar (encodeScalar .i8 true
    (specSignedSaturatingInt .i8 (scalarMinInt .i8 true - 1)))) at hExec
  rw [specSignedSaturatingSub_min_one .i8] at hExec
  exact hExec

/-- Concrete `i8` product clamping canary:
`i8::MIN.saturating_mul(-1) = i8::MAX`. -/
theorem sintSaturatingMul_i8_min_negOne_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintSaturatingMulBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 128)),
                 .scalar (encodeScalar .i8 true (Neg.neg 1))],
        callerMem := cm }
      (.scalar (encodeScalar .i8 true 127)) := by
  have hExec := sintSaturatingMul_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 128)) (encodeScalar .i8 true (Neg.neg 1))
    hCM (checkValV2_encodeScalar .i8 true _)
    (checkValV2_encodeScalar .i8 true _)
  have hDec1 : decodeScalar (encodeScalar .i8 true (Neg.neg 128)) =
      Neg.neg 128 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min .i8 true)
  have hDec2 : decodeScalar (encodeScalar .i8 true (Neg.neg 1)) =
      Neg.neg 1 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, int_negSucc_lt_ofNat 0 128⟩
    change Int.negSucc 127 ≤ Int.negSucc 0
    exact (int_negSucc_le_negSucc_iff 127 0).mpr (Nat.le_of_ble_eq_true rfl)
  rw [hDec1, hDec2] at hExec
  change PureStdlibResultV2 _ _ (.scalar (encodeScalar .i8 true
    (specSignedSaturatingInt .i8 (scalarMinInt .i8 true * Neg.neg 1)))) at hExec
  rw [specSignedSaturatingMul_min_neg_one .i8] at hExec
  exact hExec

end Anneal.Stdlib.SignedSaturating

end
