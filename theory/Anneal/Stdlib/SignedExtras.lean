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

namespace Anneal.Stdlib.SignedExtras

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.SysrootNum

/-!
# Verified Signed Order, Sign, & Distance Operations
(`Anneal.Stdlib.SignedExtras`)

Pure mathematical specifications, algebraic laws, and zero-`CoreCallOp`
Profile v2 MIR models covering total signed sign, order, and overflow-free
distance methods across all six signed integer widths (`i8`, `i16`, `i32`,
`i64`, `i128`, `isize`):
- `iN::is_positive` (`x > 0`)
- `iN::is_negative` (`x < 0`)
- `iN::signum` (`-1`, `0`, or `1`)
- `iN::abs_diff` (`|a - b| : uN`, overflow-free even at `iN::MIN` vs `iN::MAX`)
- `iN::min` / `iN::max` (`Ord::min`, `Ord::max` with `min + max = a + b` and
  `max - min = abs_diff`)

Every MIR model uses only primitive binary operators (`BinOp.lt`, `BinOp.gt`,
`BinOp.sub`), `Rvalue.cast .intToInt`, and `SwitchInt`, with zero trusted
`CoreCallOp` axioms.

Gap & Standalone Scope: all operational MIR bodies in this module use synthetic
`anneal::stdlib_model::signed_extras::*` identities and by-value signatures
rather than captured sysroot `core::num` MIR; automated bridging to captured
sysroot `core` bodies remains separate from this library. Intentionally
excluded from `Anneal.Stdlib` and `Anneal.Stdlib.Canaries` (concrete `i8` and
`i64` boundary witnesses live locally below) so parallel `Anneal.Stdlib.*` PRs
merge without shared-file conflicts prior to consolidated umbrella wiring.
-/

/-! ## 1. Pure Mathematical Specifications & Algebraic Laws -/

/-- Pure specification of `iN::is_positive(x)`. -/
@[expose] def specSintIsPositive (x : Int) : Bool :=
  decide (Int.ofNat 0 < x)

/-- Pure specification of `iN::is_negative(x)`. -/
@[expose] def specSintIsNegative (x : Int) : Bool :=
  decide (x < Int.ofNat 0)

/-- Pure specification of `iN::signum(x)` (`-1`, `0`, or `1`). -/
@[expose] def specSintSignum (x : Int) : Int :=
  if decide (x < Int.ofNat 0) then Int.negSucc 0
  else if decide (Int.ofNat 0 < x) then Int.ofNat 1
  else Int.ofNat 0

/-- Pure specification of `iN::abs_diff(a, b) : uN` as an unbounded `Nat`. -/
@[expose] def specSintAbsDiff (a b : Int) : Nat :=
  if decide (a < b) then (b - a).toNat else (a - b).toNat

/-- Pure specification of `iN::min(a, b)`. -/
@[expose] def specSintMin (a b : Int) : Int :=
  if decide (a < b) then a else b

/-- Pure specification of `iN::max(a, b)`. -/
@[expose] def specSintMax (a b : Int) : Int :=
  if decide (a < b) then b else a

private theorem sex_int_le_of_not_lt {a b : Int} (h : ¬ a < b) : b ≤ a := by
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

private theorem sex_int_not_le_of_lt {a b : Int} (h : a < b) : ¬ (b ≤ a) :=
  fun hLe => int_not_lt_of_ge hLe h

private theorem sex_int_le_of_lt {a b : Int} (h : a < b) : a ≤ b := by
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

private theorem sex_int_negSucc_sub_negSucc {m n : Nat} (hNm : n ≤ m) :
    Int.negSucc n - Int.negSucc m = Int.ofNat (m - n) := by
  change Int.subNatNat (m + 1) (n + 1) = Int.ofNat (m - n)
  dsimp only [Int.subNatNat]
  have hZ : (n + 1) - (m + 1) = 0 :=
    Nat.sub_eq_zero_of_le (Nat.succ_le_succ hNm)
  rw [hZ, Nat.succ_sub_succ]

private theorem sex_int_add_comm (a b : Int) : a + b = b + a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.add_comm m n)
    | negSucc n => rfl
  | negSucc m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      change Int.negSucc (m + n + 1) = Int.negSucc (n + m + 1)
      rw [Nat.add_comm m n]

private theorem sex_int_sub_self (a : Int) : a - a = Int.ofNat 0 := by
  cases a with
  | ofNat n => rw [int_ofNat_sub_of_le (Nat.le_refl n), Nat.sub_self]
  | negSucc n => rw [sex_int_negSucc_sub_negSucc (Nat.le_refl n), Nat.sub_self]

private theorem sex_add_lt_add_of_lt_of_le {a b c d : Nat}
    (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 c) (Nat.add_le_add_left h2 b)

private theorem sex_sub_sub_self {a b : Nat} (h : b ≤ a) : a - (a - b) = b := by
  have h1 : b + (a - b) = a := Nat.add_sub_of_le h
  have h2 := congrArg (fun x => x - (a - b)) h1
  rw [Nat.add_sub_cancel] at h2
  exact h2.symm

private theorem sex_eq_sub_of_add_eq {a b c : Nat} (h : a + b = c) :
    a = c - b := by
  have h2 := congrArg (fun x => x - b) h
  rw [Nat.add_sub_cancel] at h2
  exact h2

private theorem sex_neg_half_eq_negSucc (w : IntWidth) :
    Neg.neg (Int.ofNat (intWidthHalfModulus w)) =
      Int.negSucc (intWidthHalfModulus w - 1) := by
  have hPos := intWidthHalfModulus_pos w
  cases hH : intWidthHalfModulus w with
  | zero => rw [hH] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ k => rfl

private theorem sex_two_mul_half (w : IntWidth) :
    2 * intWidthHalfModulus w = uintMod w := by
  cases w <;> decide

/-- Exact trichotomy of `is_positive`, `is_negative`, and zero. -/
theorem specSintSign_trichotomy (x : Int) :
    (specSintIsNegative x = true ∧ specSintIsPositive x = false ∧
      specSintSignum x = Int.negSucc 0) ∨
    (x = Int.ofNat 0 ∧ specSintIsNegative x = false ∧
      specSintIsPositive x = false ∧ specSintSignum x = Int.ofNat 0) ∨
    (specSintIsNegative x = false ∧ specSintIsPositive x = true ∧
      specSintSignum x = Int.ofNat 1) := by
  cases x with
  | negSucc n =>
    left
    have hNeg : decide (Int.negSucc n < Int.ofNat 0) = true :=
      decide_eq_true (int_negSucc_lt_ofNat n 0)
    have hPos : decide (Int.ofNat 0 < Int.negSucc n) = false :=
      decide_eq_false (fun h => int_not_lt_of_ge (int_negSucc_le_ofNat n 0) h)
    unfold specSintIsNegative specSintIsPositive specSintSignum
    rw [hNeg, hPos]
    exact ⟨rfl, rfl, rfl⟩
  | ofNat n =>
    cases n with
    | zero =>
      right; left
      have hNeg : decide (Int.ofNat 0 < Int.ofNat 0) = false := by decide
      unfold specSintIsNegative specSintIsPositive specSintSignum
      rw [hNeg]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ k =>
      right; right
      have hNeg : decide (Int.ofNat (k + 1) < Int.ofNat 0) = false :=
        decide_eq_false (fun h =>
          Nat.not_lt_zero (k + 1) ((int_ofNat_lt_iff (k + 1) 0).mp h))
      have hPos : decide (Int.ofNat 0 < Int.ofNat (k + 1)) = true :=
        decide_eq_true ((int_ofNat_lt_iff 0 (k + 1)).mpr (Nat.zero_lt_succ k))
      unfold specSintIsNegative specSintIsPositive specSintSignum
      rw [hNeg, hPos]
      exact ⟨rfl, rfl, rfl⟩

/-- `signum` is idempotent across all integers. -/
theorem specSintSignum_idem (x : Int) :
    specSintSignum (specSintSignum x) = specSintSignum x := by
  cases specSintSign_trichotomy x with
  | inl h => rw [h.2.2]; decide
  | inr h =>
    cases h with
    | inl h0 => rw [h0.2.2.2]; decide
    | inr hP => rw [hP.2.2]; decide

/-- `signum` always lies within signed bounds for every width `w`. -/
theorem specSintSignum_inBounds (w : IntWidth) (x : Int) :
    scalarInBounds w true (specSintSignum x) := by
  have h1In : scalarInBounds w true (Int.ofNat 1) := by
    unfold scalarInBounds scalarMinInt scalarUpperBoundInt
    rw [sex_neg_half_eq_negSucc w]
    exact ⟨int_negSucc_le_ofNat _ _,
      (int_ofNat_lt_iff 1 _).mpr (by cases w <;> decide)⟩
  have hm1In : scalarInBounds w true (Int.negSucc 0) := by
    unfold scalarInBounds scalarMinInt scalarUpperBoundInt
    rw [sex_neg_half_eq_negSucc w]
    exact ⟨(int_negSucc_le_negSucc_iff _ _).mpr (Nat.zero_le _),
      int_negSucc_lt_ofNat _ _⟩
  cases specSintSign_trichotomy x with
  | inl h => rw [h.2.2]; exact hm1In
  | inr h =>
    cases h with
    | inl h0 => rw [h0.2.2.2]; exact scalarInBounds_zero w true
    | inr hP => rw [hP.2.2]; exact h1In

private theorem sex_sub_toNat_eq_of_le {a b : Int} (hLe : a ≤ b) :
    Int.ofNat (b - a).toNat = b - a := by
  have hGe0 : Int.ofNat 0 ≤ b - a := by
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        have hMn : m ≤ n := (int_ofNat_le_iff m n).mp hLe
        rw [int_ofNat_sub_of_le hMn]
        exact (int_ofNat_le_iff 0 _).mpr (Nat.zero_le _)
      | negSucc n => exact False.elim (int_not_ofNat_le_negSucc m n hLe)
    | negSucc m =>
      cases b with
      | ofNat n =>
        change Int.ofNat 0 ≤ Int.ofNat n + Int.ofNat (m + 1)
        exact (int_ofNat_le_iff 0 _).mpr (Nat.zero_le _)
      | negSucc n =>
        have hNm : n ≤ m := (int_negSucc_le_negSucc_iff m n).mp hLe
        rw [sex_int_negSucc_sub_negSucc hNm]
        exact (int_ofNat_le_iff 0 _).mpr (Nat.zero_le _)
  cases hD : b - a with
  | ofNat k => rfl
  | negSucc k =>
    rw [hD] at hGe0
    exact False.elim (int_not_ofNat_le_negSucc 0 k hGe0)

/-- `abs_diff` is symmetric (`abs_diff a b = abs_diff b a`). -/
theorem specSintAbsDiff_symm (a b : Int) :
    specSintAbsDiff a b = specSintAbsDiff b a := by
  unfold specSintAbsDiff
  cases hAB : decide (a < b) with
  | true =>
    have hLt : a < b := of_decide_eq_true hAB
    have hBA : decide (b < a) = false :=
      decide_eq_false (fun h => int_not_lt_of_ge (sex_int_le_of_lt hLt) h)
    rw [ite_bool_true rfl, hBA, ite_bool_false rfl]
  | false =>
    have hGe : b ≤ a := sex_int_le_of_not_lt (of_decide_eq_false hAB)
    cases hBA : decide (b < a) with
    | true => rw [ite_bool_false rfl, ite_bool_true rfl]
    | false =>
      have hLe : a ≤ b := sex_int_le_of_not_lt (of_decide_eq_false hBA)
      have hEq : a = b := int_le_antisymm hLe hGe
      rw [hEq, ite_bool_false rfl]

/-- `abs_diff a a = 0`. -/
theorem specSintAbsDiff_self (a : Int) : specSintAbsDiff a a = 0 := by
  unfold specSintAbsDiff
  have hF : decide (a < a) = false :=
    decide_eq_false (fun h => int_not_lt_of_ge (int_le_refl a) h)
  rw [hF, ite_bool_false rfl]
  have hSub : a - a = Int.ofNat 0 := sex_int_sub_self a
  rw [hSub]; rfl

private theorem sex_diff_lt_uintMod_of_le {w : IntWidth} {a b : Int}
    (ha : scalarInBounds w true a) (hb : scalarInBounds w true b)
    (hLe : a ≤ b) : (b - a).toNat < uintMod w := by
  unfold scalarInBounds scalarMinInt scalarUpperBoundInt at ha hb
  rw [sex_neg_half_eq_negSucc w] at ha hb
  have hTwo := sex_two_mul_half w
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have hMn : m ≤ n := (int_ofNat_le_iff m n).mp hLe
      have hNLt : n < intWidthHalfModulus w := (int_ofNat_lt_iff n _).mp hb.2
      rw [int_ofNat_sub_of_le hMn]
      exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le n m) hNLt)
        (intWidthHalfModulus_lt_modulus w)
    | negSucc n => exact False.elim (int_not_ofNat_le_negSucc m n hLe)
  | negSucc m =>
    have hMLe : m ≤ intWidthHalfModulus w - 1 :=
      (int_negSucc_le_negSucc_iff _ _).mp ha.1
    have hMSucc : m + 1 ≤ intWidthHalfModulus w := by
      have h := Nat.add_le_add_right hMLe 1
      rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w)] at h
      exact h
    cases b with
    | ofNat n =>
      have hNLt : n < intWidthHalfModulus w := (int_ofNat_lt_iff n _).mp hb.2
      change (Int.ofNat n + Int.ofNat (m + 1)).toNat < uintMod w
      change n + (m + 1) < uintMod w
      rw [← hTwo, Nat.two_mul]
      exact sex_add_lt_add_of_lt_of_le hNLt hMSucc
    | negSucc n =>
      have hNm : n ≤ m := (int_negSucc_le_negSucc_iff m n).mp hLe
      rw [sex_int_negSucc_sub_negSucc hNm]
      change m - n < uintMod w
      have hMLt : m < intWidthHalfModulus w :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hMSucc
      exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le m n) hMLt)
        (intWidthHalfModulus_lt_modulus w)

/-- For any two representable `iN` values, `abs_diff a b < 2^bits` (so
`iN::abs_diff` never overflows `uN`, even at `iN::MIN` vs `iN::MAX`). -/
theorem specSintAbsDiff_lt_uintMod {w : IntWidth} {a b : Int}
    (ha : scalarInBounds w true a) (hb : scalarInBounds w true b) :
    specSintAbsDiff a b < uintMod w := by
  unfold specSintAbsDiff
  cases hLt : decide (a < b) with
  | true =>
    rw [ite_bool_true rfl]
    exact sex_diff_lt_uintMod_of_le ha hb
      (sex_int_le_of_lt (of_decide_eq_true hLt))
  | false =>
    rw [ite_bool_false rfl]
    exact sex_diff_lt_uintMod_of_le hb ha
      (sex_int_le_of_not_lt (of_decide_eq_false hLt))

/-- `iN::abs_diff(iN::MIN, iN::MAX) = uN::MAX` across all 6 signed widths. -/
theorem specSintAbsDiff_min_max (w : IntWidth) :
    specSintAbsDiff (scalarMinInt w true) (scalarUpperBoundInt w true - 1) =
      uintMax w := by
  unfold specSintAbsDiff scalarMinInt scalarUpperBoundInt
  rw [ite_bool_true (b := true) rfl, ite_bool_true (b := true) rfl]
  rw [sex_neg_half_eq_negSucc w]
  have hHPos := intWidthHalfModulus_pos w
  have hMax : Int.ofNat (intWidthHalfModulus w) - 1 =
      Int.ofNat (intWidthHalfModulus w - 1) :=
    int_ofNat_sub_of_le hHPos
  rw [hMax]
  have hLt : decide (Int.negSucc (intWidthHalfModulus w - 1) <
      Int.ofNat (intWidthHalfModulus w - 1)) = true :=
    decide_eq_true (int_negSucc_lt_ofNat _ _)
  rw [hLt, ite_bool_true rfl]
  change (intWidthHalfModulus w - 1) + (intWidthHalfModulus w - 1 + 1) =
    uintMax w
  rw [Nat.sub_add_cancel hHPos]
  have hTwo := sex_two_mul_half w
  dsimp only [uintMax]
  rw [← hTwo, Nat.two_mul]
  have hSum :
      (intWidthHalfModulus w - 1) + intWidthHalfModulus w + 1 =
        intWidthHalfModulus w + intWidthHalfModulus w := by
    rw [Nat.add_right_comm, Nat.sub_add_cancel hHPos]
  exact sex_eq_sub_of_add_eq hSum

/-- `min(a, b) + max(a, b) = a + b` and `max(a, b) - min(a, b) = abs_diff a b`.
-/
theorem specSintMinMax_identities (a b : Int) :
    specSintMin a b + specSintMax a b = a + b ∧
    specSintMax a b - specSintMin a b = Int.ofNat (specSintAbsDiff a b) := by
  unfold specSintMin specSintMax specSintAbsDiff
  cases hLt : decide (a < b) with
  | true =>
    rw [ite_bool_true rfl]
    exact ⟨rfl,
      (sex_sub_toNat_eq_of_le (sex_int_le_of_lt (of_decide_eq_true hLt))).symm⟩
  | false =>
    rw [ite_bool_false rfl]
    exact ⟨sex_int_add_comm b a,
      (sex_sub_toNat_eq_of_le
        (sex_int_le_of_not_lt (of_decide_eq_false hLt))).symm⟩

/-! ## 2. Zero-`CoreCallOp` Profile v2 MIR Constructors -/

@[expose] noncomputable def sexSintConst (w : IntWidth) (x : Int) : Operand :=
  .constant { ty := .int w true, lit := .scalar (encodeScalar w true x).bits }

/-- Straight-line MIR model for `iN::is_positive(x) = (x > 0)`. -/
@[expose] noncomputable def sintIsPositiveBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_extras::is_positive"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .int w true]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.binaryOp .lt (sexSintConst w (Int.ofNat 0)) (.copy ⟨1, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Straight-line MIR model for `iN::is_negative(x) = (x < 0)`. -/
@[expose] noncomputable def sintIsNegativeBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_extras::is_negative"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .int w true]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.binaryOp .lt (.copy ⟨1, []⟩) (sexSintConst w (Int.ofNat 0)))
        ]
        terminator := .return_ }
    ] }

/-- Branching MIR model for `iN::signum(x)`:
- `bb0`: `_2 := _1 < 0`; `switchInt(_2) -> [1: bb1, _: bb2]`
- `bb1`: `_0 := -1`; `return`
- `bb2`: `_3 := 0 < _1`; `switchInt(_3) -> [1: bb3, _: bb4]`
- `bb3`: `_0 := 1`; `return`
- `bb4`: `_0 := 0`; `return` -/
@[expose] noncomputable def sintSignumBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_extras::signum"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .bool, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩
            (.binaryOp .lt (.copy ⟨1, []⟩) (sexSintConst w (Int.ofNat 0)))
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      , { statements := [
            .assign ⟨0, []⟩ (.use (sexSintConst w (Int.negSucc 0)))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨3, []⟩
              (.binaryOp .lt (sexSintConst w (Int.ofNat 0)) (.copy ⟨1, []⟩))
          ]
          terminator := .switchInt (.copy ⟨3, []⟩)
            { branches := [(1, 3)], otherwise := 4 } }
      , { statements := [
            .assign ⟨0, []⟩ (.use (sexSintConst w (Int.ofNat 1)))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨0, []⟩ (.use (sexSintConst w (Int.ofNat 0)))
          ]
          terminator := .return_ }
    ] }

/-- Branching MIR model for `iN::abs_diff(a, b) -> uN`:
- `bb0`: `_3 := _1 < _2`; `_4 := _1 as uN`; `_5 := _2 as uN`;
         `switchInt(_3) -> [1: bb1, _: bb2]`
- `bb1`: `_0 := _5.wrapping_sub(_4)`; `return`
- `bb2`: `_0 := _4.wrapping_sub(_5)`; `return` -/
@[expose] noncomputable def sintAbsDiffBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_extras::abs_diff"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w true, .int w true, .bool,
      .int w false, .int w false]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .lt (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int w false)),
          .assign ⟨5, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int w false))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      , { statements := [
            .assign ⟨0, []⟩ (.binaryOp .sub (.copy ⟨5, []⟩) (.copy ⟨4, []⟩))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨0, []⟩ (.binaryOp .sub (.copy ⟨4, []⟩) (.copy ⟨5, []⟩))
          ]
          terminator := .return_ }
    ] }

/-- Branching MIR model for `iN::min(a, b)`. -/
@[expose] noncomputable def sintMinBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_extras::min"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .int w true, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .lt (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      , { statements := [ .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩)) ]
          terminator := .return_ }
      , { statements := [ .assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩)) ]
          terminator := .return_ }
    ] }

/-- Branching MIR model for `iN::max(a, b)`. -/
@[expose] noncomputable def sintMaxBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_extras::max"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .int w true, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .lt (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      , { statements := [ .assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩)) ]
          terminator := .return_ }
      , { statements := [ .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩)) ]
          terminator := .return_ }
    ] }

/-! ## 3. Operational Helpers & Two's-Complement Unsigned-Sub Bridge -/

private theorem sex_evalOperandToSlotV2_copy_local
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {lid : Nat} {ty : MirTy} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSupp : isSupportedV2LocalTy ty = true) :
    evalOperandToSlotV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (ty, some v, locals, mem) := by
  unfold evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  have hNotSupp : (!isSupportedV2LocalTy ty) = false := by rw [hSupp]; rfl
  rw [hNotSupp]
  rfl

private theorem sex_evalRvalueV2_cast_intToInt_ok
    {bodyLocals : List MirTy} {locals locals1 : List LocalSlot}
    {mem mem1 : MemoryState} {dstTy srcTy castTy : MirTy}
    {opnd : Operand} {v res : Val}
    (hOp : evalOperandToSlotV2 bodyLocals locals mem opnd =
      .ok (srcTy, some v, locals1, mem1))
    (hIntLike : isIntLikeTy srcTy = true)
    (hDst : MirTy.beq dstTy castTy = true)
    (hCast : evalIntToIntCast v castTy = .ok res) :
    evalRvalueV2 bodyLocals locals mem dstTy (.cast .intToInt opnd castTy) =
      .ok (res, locals1, mem1) := by
  dsimp only [evalRvalueV2]
  rw [hOp]
  dsimp only
  have hGuard : (!isIntLikeTy srcTy || !MirTy.beq dstTy castTy) = false := by
    rw [hIntLike, hDst]; rfl
  rw [hGuard, ite_false_of (fun hc => by cases hc), hCast]

private theorem sex_checkVal_sint_elim {sv : ScalarVal} {w : IntWidth}
    (h : checkVal (.scalar sv) (.int w true) = true) :
    sv.width = w ∧ sv.signed = true ∧ sv.wf = true := by
  have hI := checkVal_int_iff.mp h
  cases hI with
  | intro bits hRest =>
    cases hRest with
    | intro hEq hTr =>
      injection hEq with hSv
      rw [hSv]
      refine ⟨rfl, rfl, ?_⟩
      change (truncateBits w bits == bits) = true
      rw [hTr]
      exact beq_self_eq_true bits

private theorem sex_sintConst_slot_ok (locals : List LocalSlot)
    (cm : CallerMemory) (w : IntWidth) (x : Int) (locs : List MirTy) :
    evalOperandToSlotV2 locs locals (entryMemoryWithCaller cm)
        (sexSintConst w x) =
      .ok (.int w true, some (.scalar (encodeScalar w true x)),
        locals, entryMemoryWithCaller cm) := by
  have hTr : truncateBits w (encodeScalar w true x).bits =
      (encodeScalar w true x).bits :=
    truncateBits_idem w _
  have hBne : (truncateBits w (encodeScalar w true x).bits !=
      (encodeScalar w true x).bits) = false := by
    rw [hTr, bne_self_eq_false]
  unfold evalOperandToSlotV2 evalConstLit sexSintConst
  dsimp only
  rw [hBne, ite_bool_false rfl, hTr]
  rfl

private theorem sex_sintConst_prim_ok (locals : List LocalSlot)
    (cm : CallerMemory) (w : IntWidth) (x : Int) (locs : List MirTy) :
    evalPrimitiveOperandV2 locs locals (entryMemoryWithCaller cm)
        (sexSintConst w x) =
      .ok (.scalar (encodeScalar w true x),
        locals, entryMemoryWithCaller cm) := by
  unfold evalPrimitiveOperandV2
  rw [sex_sintConst_slot_ok locals cm w x locs]
  rfl

private theorem sex_evalBinOp_lt_sint {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = true)
    (hbW : b.width = w) (hbS : b.signed = true) :
    evalBinOp .lt (.scalar a) (.scalar b) =
      .ok (.bool (decide (decodeScalar a < decodeScalar b))) := by
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      have hGuard : (!(IntWidth.beq w w && (true == true))) = false := by
        rw [stdlib_intWidth_beq_refl w]; rfl
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.lt.isShift) rfl, ite_bool_false hGuard]

private theorem sex_decode_encode_zero (w : IntWidth) :
    decodeScalar (encodeScalar w true (Int.ofNat 0)) = Int.ofNat 0 := by
  rw [decodeScalar_encodeScalar]
  exact specWrapInt_eq_self_of_inBounds (scalarInBounds_zero w true)

private theorem sex_evalIntToIntCast_to_uint {w : IntWidth} {sv : ScalarVal}
    (hS : sv.signed = true) :
    evalIntToIntCast (.scalar sv) (.int w false) =
      .ok (.scalar (encodeScalar w false (decodeScalar sv))) := by
  unfold evalIntToIntCast intLikeBits
  dsimp only
  rw [hS, ite_true_of rfl]
  dsimp only
  apply congrArg (fun bv => Except.ok (Val.scalar ⟨w, false, bv⟩))
  apply congrArg (truncateBits w)
  apply bitVec_eq_of_toNat_eq
  exact nat_mod_eq_of_lt (BitVec.isLt _)

private theorem sex_specWrapBits_sub_mod {w : IntWidth} {a b : Int}
    (ha : scalarInBounds w true a) (hb : scalarInBounds w true b)
    (hLe : a ≤ b) :
    specWrapBits w
      (Int.ofNat (specWrapBits w b) - Int.ofNat (specWrapBits w a)) =
      (b - a).toNat := by
  unfold scalarInBounds scalarMinInt scalarUpperBoundInt at ha hb
  rw [sex_neg_half_eq_negSucc w] at ha hb
  have hModPos := uintMod_pos w
  have hHalfLt := intWidthHalfModulus_lt_modulus w
  have hTwo := sex_two_mul_half w
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have hMn : m ≤ n := (int_ofNat_le_iff m n).mp hLe
      have hMLt : m < uintMod w :=
        Nat.lt_trans ((int_ofNat_lt_iff m _).mp ha.2) hHalfLt
      have hNLt : n < uintMod w :=
        Nat.lt_trans ((int_ofNat_lt_iff n _).mp hb.2) hHalfLt
      rw [specWrapBits_ofNat, specWrapBits_ofNat, nat_mod_eq_of_lt hMLt,
          nat_mod_eq_of_lt hNLt, int_ofNat_sub_of_le hMn, specWrapBits_ofNat,
          nat_mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le n m) hNLt)]
      rfl
    | negSucc n => exact False.elim (int_not_ofNat_le_negSucc m n hLe)
  | negSucc m =>
    have hMLe : m ≤ intWidthHalfModulus w - 1 :=
      (int_negSucc_le_negSucc_iff _ _).mp ha.1
    have hMSucc : m + 1 ≤ intWidthHalfModulus w := by
      have h := Nat.add_le_add_right hMLe 1
      rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w)] at h
      exact h
    have hMLtMod : m < uintMod w :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_trans hMSucc
        (Nat.le_of_lt hHalfLt))
    have hWrapA : specWrapBits w (Int.negSucc m) = uintMod w - (m + 1) := by
      rw [specWrapBits_negSucc, nat_mod_eq_of_lt hMLtMod]
    cases b with
    | ofNat n =>
      have hNLtH : n < intWidthHalfModulus w := (int_ofNat_lt_iff n _).mp hb.2
      have hNLtMod : n < uintMod w := Nat.lt_trans hNLtH hHalfLt
      have hWrapB : specWrapBits w (Int.ofNat n) = n := by
        rw [specWrapBits_ofNat, nat_mod_eq_of_lt hNLtMod]
      rw [hWrapA, hWrapB]
      have hSumLt : n + (m + 1) < uintMod w := by
        rw [← hTwo, Nat.two_mul]
        exact sex_add_lt_add_of_lt_of_le hNLtH hMSucc
      have hDiffPos : n < uintMod w - (m + 1) :=
        Nat.lt_sub_of_add_lt hSumLt
      have hK : uintMod w - (m + 1) - n = uintMod w - (n + (m + 1)) := by
        rw [Nat.sub_sub, Nat.add_comm (m + 1) n]
      have hSubPos : 0 < uintMod w - (n + (m + 1)) :=
        Nat.sub_pos_of_lt hSumLt
      cases hD : uintMod w - (n + (m + 1)) with
      | zero => rw [hD] at hSubPos; exact False.elim (Nat.lt_irrefl 0 hSubPos)
      | succ d =>
        have hSubInt :
            Int.ofNat n - Int.ofNat (uintMod w - (m + 1)) = Int.negSucc d := by
          have hStep := int_ofNat_sub_of_lt hDiffPos
          rw [hK, hD] at hStep
          exact hStep
        rw [hSubInt, specWrapBits_negSucc]
        have hDLt : d < uintMod w := by
          have hLe1 : d + 1 ≤ uintMod w := by
            rw [← hD]; exact Nat.sub_le _ _
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self d) hLe1
        rw [nat_mod_eq_of_lt hDLt]
        have hEq : uintMod w - (d + 1) = n + (m + 1) := by
          rw [← hD, sex_sub_sub_self (Nat.le_of_lt hSumLt)]
        rw [hEq]
        rfl
    | negSucc n =>
      have hNm : n ≤ m := (int_negSucc_le_negSucc_iff m n).mp hLe
      have hNLtMod : n < uintMod w := Nat.lt_of_le_of_lt hNm hMLtMod
      have hWrapB : specWrapBits w (Int.negSucc n) = uintMod w - (n + 1) := by
        rw [specWrapBits_negSucc, nat_mod_eq_of_lt hNLtMod]
      rw [hWrapA, hWrapB]
      have hLeU : uintMod w - (m + 1) ≤ uintMod w - (n + 1) :=
        Nat.sub_le_sub_left (Nat.succ_le_succ hNm) (uintMod w)
      have hDiffNat :
          uintMod w - (n + 1) - (uintMod w - (m + 1)) = m - n := by
        have hM1Le : m + 1 ≤ uintMod w :=
          Nat.le_trans hMSucc (Nat.le_of_lt hHalfLt)
        have hN1Le : n + 1 ≤ uintMod w :=
          Nat.le_trans (Nat.succ_le_succ hNm) hM1Le
        have h1 : uintMod w - (n + 1) - (uintMod w - (m + 1)) +
            (uintMod w - (m + 1)) = uintMod w - (n + 1) :=
          Nat.sub_add_cancel hLeU
        have h2 : (m - n) + (uintMod w - (m + 1)) = uintMod w - (n + 1) := by
          have hSub : (m + 1) - (n + 1) = m - n := Nat.succ_sub_succ m n
          rw [← hSub]
          have hA : (m + 1) - (n + 1) + (uintMod w - (m + 1)) + (n + 1) =
              uintMod w := by
            rw [Nat.add_right_comm, Nat.sub_add_cancel (Nat.succ_le_succ hNm),
                Nat.add_comm (m + 1), Nat.sub_add_cancel hM1Le]
          exact sex_eq_sub_of_add_eq hA
        exact Nat.add_right_cancel (h1.trans h2.symm)
      rw [int_ofNat_sub_of_le hLeU, hDiffNat, sex_int_negSucc_sub_negSucc hNm,
          specWrapBits_ofNat,
          nat_mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le m n) hMLtMod)]
      rfl

private theorem sex_evalBinOp_sub_casted_uint {w : IntWidth} {a b : Int}
    (ha : scalarInBounds w true a) (hb : scalarInBounds w true b)
    (hLe : a ≤ b) :
    evalBinOp .sub (.scalar (encodeScalar w false b))
        (.scalar (encodeScalar w false a)) =
      .ok (.scalar (mkUint w (b - a).toNat)) := by
  have hbToNat : (encodeScalar w false b).bits.toNat = specWrapBits w b :=
    encodeScalar_toNat w false b
  have haToNat : (encodeScalar w false a).bits.toNat = specWrapBits w a :=
    encodeScalar_toNat w false a
  have hbLt : (encodeScalar w false b).bits.toNat < uintMod w := by
    rw [hbToNat]; exact specWrapBits_lt_uintMod w b
  have haLt : (encodeScalar w false a).bits.toNat < uintMod w := by
    rw [haToNat]; exact specWrapBits_lt_uintMod w a
  have hGuard : (!(IntWidth.beq w w && (false == false))) = false := by
    rw [stdlib_intWidth_beq_refl w]; rfl
  dsimp only [evalBinOp]
  rw [ite_bool_false (b := BinOp.sub.isShift) rfl]
  have hW1 : (encodeScalar w false b).width = w := rfl
  have hS1 : (encodeScalar w false b).signed = false := rfl
  have hW2 : (encodeScalar w false a).width = w := rfl
  have hS2 : (encodeScalar w false a).signed = false := rfl
  rw [hW1, hS1, hW2, hS2, ite_bool_false hGuard]
  have hDecB : decodeScalar (encodeScalar w false b) =
      Int.ofNat (specWrapBits w b) := by
    have h := decodeScalar_unsigned_of_lt hbLt
    rw [hbToNat] at h; exact h
  have hDecA : decodeScalar (encodeScalar w false a) =
      Int.ofNat (specWrapBits w a) := by
    have h := decodeScalar_unsigned_of_lt haLt
    rw [haToNat] at h; exact h
  rw [hDecB, hDecA]
  dsimp only [evalArithOp]
  rw [ite_bool_false (b := (false && _)) rfl,
      ite_bool_false (b := (false && false && _)) rfl,
      truncateScalar_unsigned_eq]
  unfold BinOp.isUnchecked BinOp.isOverflowing
  dsimp only
  rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
      ite_false_of (fun hc => by cases hc)]
  apply congrArg (fun sv => Except.ok (Val.scalar sv))
  apply congrArg (ScalarVal.mk w false)
  apply bitVec_eq_of_toNat_eq
  let diffInt : Int :=
    Int.ofNat (specWrapBits w b) - Int.ofNat (specWrapBits w a)
  have hL : (truncateBits w (bvOfInt 128 diffInt)).toNat =
      specWrapBits w diffInt :=
    encodeScalar_toNat w false diffInt
  change (truncateBits w (bvOfInt 128 diffInt)).toNat = _
  rw [hL, sex_specWrapBits_sub_mod ha hb hLe, truncateBits_ofNat_toNat,
      nat_mod_eq_of_lt (sex_diff_lt_uintMod_of_le ha hb hLe)]

/-! ## 4. Operational Profile v2 Execution Proofs (All 6 Widths) -/

/-- `iN::is_positive` executes cleanly across all 6 signed integer widths. -/
theorem sintIsPositive_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true) :
    PureStdlibResultV2 (sintIsPositiveBody w)
      { args := [.scalar a], callerMem := cm }
      (.bool (specSintIsPositive (decodeScalar a))) := by
  let ⟨haW, haS, _⟩ := sex_checkVal_sint_elim hA
  have hChkArgs : checkArgsMatchV2 [.scalar a] [.int w true] = true := by
    change (checkVal (.scalar a) (.int w true) && true) = true
    rw [hA]; rfl
  have hInit : initStateV2 (stdlibProg (sintIsPositiveBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a))]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  have hLt := sex_evalBinOp_lt_sint (w := w)
    (a := encodeScalar w true (Int.ofNat 0)) (b := a) rfl rfl haW haS
  rw [sex_decode_encode_zero w] at hLt
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.bool (specSintIsPositive (decodeScalar a)))),
     .immediate (some (.scalar a))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (sex_sintConst_prim_ok _ _ w (Int.ofNat 0) _)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        hLt)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  apply runsV2_done
    (out := .returned ⟨.bool (specSintIsPositive (decodeScalar a)), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `iN::is_negative` executes cleanly across all 6 signed integer widths. -/
theorem sintIsNegative_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true) :
    PureStdlibResultV2 (sintIsNegativeBody w)
      { args := [.scalar a], callerMem := cm }
      (.bool (specSintIsNegative (decodeScalar a))) := by
  let ⟨haW, haS, _⟩ := sex_checkVal_sint_elim hA
  have hChkArgs : checkArgsMatchV2 [.scalar a] [.int w true] = true := by
    change (checkVal (.scalar a) (.int w true) && true) = true
    rw [hA]; rfl
  have hInit : initStateV2 (stdlibProg (sintIsNegativeBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a))]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  have hLt := sex_evalBinOp_lt_sint (w := w)
    (a := a) (b := encodeScalar w true (Int.ofNat 0)) haW haS rfl rfl
  rw [sex_decode_encode_zero w] at hLt
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.bool (specSintIsNegative (decodeScalar a)))),
     .immediate (some (.scalar a))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (sex_sintConst_prim_ok _ _ w (Int.ofNat 0) _)
        hLt)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  apply runsV2_done
    (out := .returned ⟨.bool (specSintIsNegative (decodeScalar a)), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `iN::signum` executes cleanly across all 6 signed integer widths. -/
theorem sintSignum_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true) :
    PureStdlibResultV2 (sintSignumBody w)
      { args := [.scalar a], callerMem := cm }
      (.scalar (encodeScalar w true (specSintSignum (decodeScalar a)))) := by
  let ⟨haW, haS, _⟩ := sex_checkVal_sint_elim hA
  have hChkArgs : checkArgsMatchV2 [.scalar a] [.int w true] = true := by
    change (checkVal (.scalar a) (.int w true) && true) = true
    rw [hA]; rfl
  have hInit : initStateV2 (stdlibProg (sintSignumBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  have hLt0 := sex_evalBinOp_lt_sint (w := w)
    (a := a) (b := encodeScalar w true (Int.ofNat 0)) haW haS rfl rfl
  rw [sex_decode_encode_zero w] at hLt0
  let negFlag := decide (decodeScalar a < Int.ofNat 0)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.bool negFlag)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (sex_sintConst_prim_ok _ _ w (Int.ofNat 0) _)
        hLt0)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  cases hNeg : decide (decodeScalar a < Int.ofNat 0) with
  | true =>
    unfold specSintSignum
    rw [hNeg, ite_bool_true rfl]
    dsimp only [negFlag]; rw [hNeg]
    let m1Sv := encodeScalar w true (Int.negSucc 0)
    have hM1Chk := checkValV2_encodeScalar w true (Int.negSucc 0)
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar m1Sv)), .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.bool true)), .immediate none])
        (v := .scalar m1Sv) rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok (sex_sintConst_slot_ok _ _ w _ _)
          (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hM1Chk rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar m1Sv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    unfold specSintSignum
    rw [hNeg, ite_bool_false rfl]
    dsimp only [negFlag]; rw [hNeg]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    have hGt0 := sex_evalBinOp_lt_sint (w := w)
      (a := encodeScalar w true (Int.ofNat 0)) (b := a) rfl rfl haW haS
    rw [sex_decode_encode_zero w] at hGt0
    let posFlag := decide (Int.ofNat 0 < decodeScalar a)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate (some (.bool posFlag))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (sex_sintConst_prim_ok _ _ w (Int.ofNat 0) _)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hGt0)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    cases hPos : decide (Int.ofNat 0 < decodeScalar a) with
    | true =>
      rw [ite_bool_true rfl]
      dsimp only [posFlag]; rw [hPos]
      let p1Sv := encodeScalar w true (Int.ofNat 1)
      have hP1Chk := checkValV2_encodeScalar w true (Int.ofNat 1)
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.bool false)), .immediate (some (.bool true))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate (some (.scalar p1Sv)), .immediate (some (.scalar a)),
         .immediate (some (.bool false)), .immediate (some (.bool true))])
      · exact stdlib_assign_local_ok
          (l1 := [.immediate none, .immediate (some (.scalar a)),
                  .immediate (some (.bool false)),
                  .immediate (some (.bool true))])
          (v := .scalar p1Sv) rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok (sex_sintConst_slot_ok _ _ w _ _)
            (mirTy_int_beq_refl w true))
          (stdlib_writePlaceDestV2_local_imm hP1Chk rfl rfl)
          (by cases w <;> rfl)
      apply runsV2_done (out := .returned ⟨.scalar p1Sv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl
    | false =>
      rw [ite_bool_false rfl]
      dsimp only [posFlag]; rw [hPos]
      let zSv := encodeScalar w true (Int.ofNat 0)
      have hZChk := checkValV2_encodeScalar w true (Int.ofNat 0)
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.bool false)), .immediate (some (.bool false))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
      apply runsV2_step (s' := stdlibState cm 4 1
        [.immediate (some (.scalar zSv)), .immediate (some (.scalar a)),
         .immediate (some (.bool false)), .immediate (some (.bool false))])
      · exact stdlib_assign_local_ok
          (l1 := [.immediate none, .immediate (some (.scalar a)),
                  .immediate (some (.bool false)),
                  .immediate (some (.bool false))])
          (v := .scalar zSv) rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok (sex_sintConst_slot_ok _ _ w _ _)
            (mirTy_int_beq_refl w true))
          (stdlib_writePlaceDestV2_local_imm hZChk rfl rfl)
          (by cases w <;> rfl)
      apply runsV2_done (out := .returned ⟨.scalar zSv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl

/-- `iN::abs_diff` executes cleanly across all 6 signed integer widths and
returns the exact unsigned distance `uN` without overflow. -/
theorem sintAbsDiff_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintAbsDiffBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w
        (specSintAbsDiff (decodeScalar a) (decodeScalar b)))) := by
  let ⟨haW, haS, _⟩ := sex_checkVal_sint_elim hA
  let ⟨hbW, hbS, _⟩ := sex_checkVal_sint_elim hB
  have haIn : scalarInBounds w true (decodeScalar a) := by
    have h := decodeScalar_inBounds a; rw [haW, haS] at h; exact h
  have hbIn : scalarInBounds w true (decodeScalar b) := by
    have h := decodeScalar_inBounds b; rw [hbW, hbS] at h; exact h
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w true, .int w true] = true := by
    change (checkVal (.scalar a) (.int w true) &&
      (checkVal (.scalar b) (.int w true) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (sintAbsDiffBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none,
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let ltFlag := decide (decodeScalar a < decodeScalar b)
  let uaSv := encodeScalar w false (decodeScalar a)
  let ubSv := encodeScalar w false (decodeScalar b)
  have hUaChk := checkValV2_encodeScalar w false (decodeScalar a)
  have hUbChk := checkValV2_encodeScalar w false (decodeScalar b)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.bool ltFlag)),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (sex_evalBinOp_lt_sint haW haS hbW hbS))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.bool ltFlag)),
     .immediate (some (.scalar uaSv)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (sex_evalRvalueV2_cast_intToInt_ok
        (sex_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
        (by cases w <;> rfl) (mirTy_int_beq_refl w false)
        (sex_evalIntToIntCast_to_uint haS))
      (stdlib_writePlaceDestV2_local_imm hUaChk rfl rfl)
      (by cases w <;> rfl)
  apply runsV2_step (s' := stdlibState cm 0 3
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.bool ltFlag)),
     .immediate (some (.scalar uaSv)), .immediate (some (.scalar ubSv))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (sex_evalRvalueV2_cast_intToInt_ok
        (sex_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
        (by cases w <;> rfl) (mirTy_int_beq_refl w false)
        (sex_evalIntToIntCast_to_uint hbS))
      (stdlib_writePlaceDestV2_local_imm hUbChk rfl rfl)
      (by cases w <;> rfl)
  unfold specSintAbsDiff
  cases hLt : decide (decodeScalar a < decodeScalar b) with
  | true =>
    rw [ite_bool_true rfl]
    dsimp only [ltFlag]; rw [hLt]
    let resSv := mkUint w (decodeScalar b - decodeScalar a).toNat
    have hResChk := checkValV2_mkUint w (decodeScalar b - decodeScalar a).toNat
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate (some (.scalar uaSv)), .immediate (some (.scalar ubSv))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate (some (.scalar uaSv)), .immediate (some (.scalar ubSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (sex_evalBinOp_sub_casted_uint haIn hbIn
            (sex_int_le_of_lt (of_decide_eq_true hLt))))
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    rw [ite_bool_false rfl]
    dsimp only [ltFlag]; rw [hLt]
    let resSv := mkUint w (decodeScalar a - decodeScalar b).toNat
    have hResChk := checkValV2_mkUint w (decodeScalar a - decodeScalar b).toNat
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate (some (.scalar uaSv)), .immediate (some (.scalar ubSv))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate (some (.scalar uaSv)), .immediate (some (.scalar ubSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (sex_evalBinOp_sub_casted_uint hbIn haIn
            (sex_int_le_of_not_lt (of_decide_eq_false hLt))))
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `iN::min` executes cleanly across all 6 signed integer widths. -/
theorem sintMin_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintMinBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSintMin (decodeScalar a) (decodeScalar b)))) := by
  let ⟨haW, haS, _⟩ := sex_checkVal_sint_elim hA
  let ⟨hbW, hbS, _⟩ := sex_checkVal_sint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w true, .int w true] = true := by
    change (checkVal (.scalar a) (.int w true) &&
      (checkVal (.scalar b) (.int w true) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (sintMinBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let ltFlag := decide (decodeScalar a < decodeScalar b)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.bool ltFlag))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (sex_evalBinOp_lt_sint haW haS hbW hbS))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  unfold specSintMin
  cases hLt : decide (decodeScalar a < decodeScalar b) with
  | true =>
    rw [ite_bool_true rfl, encodeScalar_decodeScalar hA]
    dsimp only [ltFlag]; rw [hLt]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar a)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate (some (.bool true))])
        (v := .scalar a) rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (sex_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hA rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar a, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    rw [ite_bool_false rfl, encodeScalar_decodeScalar hB]
    dsimp only [ltFlag]; rw [hLt]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar b)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate (some (.bool false))])
        (v := .scalar b) rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (sex_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hB rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar b, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `iN::max` executes cleanly across all 6 signed integer widths. -/
theorem sintMax_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintMaxBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSintMax (decodeScalar a) (decodeScalar b)))) := by
  let ⟨haW, haS, _⟩ := sex_checkVal_sint_elim hA
  let ⟨hbW, hbS, _⟩ := sex_checkVal_sint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w true, .int w true] = true := by
    change (checkVal (.scalar a) (.int w true) &&
      (checkVal (.scalar b) (.int w true) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (sintMaxBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let ltFlag := decide (decodeScalar a < decodeScalar b)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.bool ltFlag))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (sex_evalBinOp_lt_sint haW haS hbW hbS))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  unfold specSintMax
  cases hLt : decide (decodeScalar a < decodeScalar b) with
  | true =>
    rw [ite_bool_true rfl, encodeScalar_decodeScalar hB]
    dsimp only [ltFlag]; rw [hLt]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar b)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate (some (.bool true))])
        (v := .scalar b) rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (sex_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hB rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar b, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    rw [ite_bool_false rfl, encodeScalar_decodeScalar hA]
    dsimp only [ltFlag]; rw [hLt]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar a)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate (some (.bool false))])
        (v := .scalar a) rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (sex_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hA rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar a, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-! ## 5. Concrete `i8` & `i64` Boundary Canaries -/

/-- Concrete `i8` and `i64` operational canaries witnessing
`i8::abs_diff(-128, 127) = 255` (`u8::MAX`), `i8::signum(-128) = -1`,
`i8::signum(0) = 0`, `i8::signum(42) = 1`, `i64::is_positive(1) = true`,
`i64::is_negative(-1) = true`, and `i8::min/max(-128, 127)`. -/
theorem sex_i8_i64_canaries (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    let min8 := encodeScalar .i8 true (Int.negSucc 127)
    let max8 := encodeScalar .i8 true (Int.ofNat 127)
    let z8 := encodeScalar .i8 true (Int.ofNat 0)
    let p42 := encodeScalar .i8 true (Int.ofNat 42)
    let p1 := encodeScalar .i64 true (Int.ofNat 1)
    let m1 := encodeScalar .i64 true (Int.negSucc 0)
    PureStdlibResultV2 (sintAbsDiffBody .i8)
      { args := [.scalar min8, .scalar max8], callerMem := cm }
      (.scalar (mkUint .i8 255)) ∧
    PureStdlibResultV2 (sintSignumBody .i8)
      { args := [.scalar min8], callerMem := cm }
      (.scalar (encodeScalar .i8 true (Int.negSucc 0))) ∧
    PureStdlibResultV2 (sintSignumBody .i8)
      { args := [.scalar z8], callerMem := cm }
      (.scalar (encodeScalar .i8 true (Int.ofNat 0))) ∧
    PureStdlibResultV2 (sintSignumBody .i8)
      { args := [.scalar p42], callerMem := cm }
      (.scalar (encodeScalar .i8 true (Int.ofNat 1))) ∧
    PureStdlibResultV2 (sintIsPositiveBody .i64)
      { args := [.scalar p1], callerMem := cm }
      (.bool true) ∧
    PureStdlibResultV2 (sintIsNegativeBody .i64)
      { args := [.scalar m1], callerMem := cm }
      (.bool true) ∧
    PureStdlibResultV2 (sintMinBody .i8)
      { args := [.scalar min8, .scalar max8], callerMem := cm }
      (.scalar min8) ∧
    PureStdlibResultV2 (sintMaxBody .i8)
      { args := [.scalar min8, .scalar max8], callerMem := cm }
      (.scalar max8) := by
  intro min8 max8 z8 p42 p1 m1
  have hmin8 := checkValV2_encodeScalar .i8 true (Int.negSucc 127)
  have hmax8 := checkValV2_encodeScalar .i8 true (Int.ofNat 127)
  have hz8 := checkValV2_encodeScalar .i8 true (Int.ofNat 0)
  have hp42 := checkValV2_encodeScalar .i8 true (Int.ofNat 42)
  have hp1 := checkValV2_encodeScalar .i64 true (Int.ofNat 1)
  have hm1 := checkValV2_encodeScalar .i64 true (Int.negSucc 0)
  have h1 := sintAbsDiff_exec .i8 cm min8 max8 hCM hmin8 hmax8
  have h2 := sintSignum_exec .i8 cm min8 hCM hmin8
  have h3 := sintSignum_exec .i8 cm z8 hCM hz8
  have h4 := sintSignum_exec .i8 cm p42 hCM hp42
  have h5 := sintIsPositive_exec .i64 cm p1 hCM hp1
  have h6 := sintIsNegative_exec .i64 cm m1 hCM hm1
  have h7 := sintMin_exec .i8 cm min8 max8 hCM hmin8 hmax8
  have h8 := sintMax_exec .i8 cm min8 max8 hCM hmin8 hmax8
  have hdMin : decodeScalar min8 = Int.negSucc 127 := by
    dsimp only [min8]; rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (by
      unfold scalarInBounds scalarMinInt scalarUpperBoundInt
      exact ⟨by decide, by decide⟩)
  have hdMax : decodeScalar max8 = Int.ofNat 127 := by
    dsimp only [max8]; rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (by
      unfold scalarInBounds scalarMinInt scalarUpperBoundInt
      exact ⟨by decide, by decide⟩)
  have hdZ : decodeScalar z8 = Int.ofNat 0 := sex_decode_encode_zero .i8
  have hd42 : decodeScalar p42 = Int.ofNat 42 := by
    dsimp only [p42]; rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (by
      unfold scalarInBounds scalarMinInt scalarUpperBoundInt
      exact ⟨by decide, by decide⟩)
  have hdP1 : decodeScalar p1 = Int.ofNat 1 := by
    dsimp only [p1]; rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (by
      unfold scalarInBounds scalarMinInt scalarUpperBoundInt
      exact ⟨by decide, by decide⟩)
  have hdM1 : decodeScalar m1 = Int.negSucc 0 := by
    dsimp only [m1]; rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (by
      unfold scalarInBounds scalarMinInt scalarUpperBoundInt
      exact ⟨by decide, by decide⟩)
  rw [hdMin, hdMax] at h1 h7 h8
  rw [hdMin] at h2
  rw [hdZ] at h3
  rw [hd42] at h4
  rw [hdP1] at h5
  rw [hdM1] at h6
  have hs1 : specSintAbsDiff (Int.negSucc 127) (Int.ofNat 127) = 255 := by
    decide
  have hs2 : specSintSignum (Int.negSucc 127) = Int.negSucc 0 := by decide
  have hs3 : specSintSignum (Int.ofNat 0) = Int.ofNat 0 := by decide
  have hs4 : specSintSignum (Int.ofNat 42) = Int.ofNat 1 := by decide
  have hs5 : specSintIsPositive (Int.ofNat 1) = true := by decide
  have hs6 : specSintIsNegative (Int.negSucc 0) = true := by decide
  have hs7 : specSintMin (Int.negSucc 127) (Int.ofNat 127) = Int.negSucc 127 :=
    by decide
  have hs8 : specSintMax (Int.negSucc 127) (Int.ofNat 127) = Int.ofNat 127 :=
    by decide
  rw [hs1] at h1
  rw [hs2] at h2
  rw [hs3] at h3
  rw [hs4] at h4
  rw [hs5] at h5
  rw [hs6] at h6
  rw [hs7] at h7
  rw [hs8] at h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

end Anneal.Stdlib.SignedExtras

end
