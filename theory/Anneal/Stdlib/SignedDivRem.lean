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

namespace Anneal.Stdlib.SignedDivRem

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.SysrootNum

/-!
# Verified Signed Division and Remainder (`Anneal.Stdlib.SignedDivRem`)

Pure mathematical specifications, exact sign-magnitude division/remainder laws
(`intTdiv_mul_add_intTmod`, `specSignedDiv_inBounds`, `specSignedRem_inBounds`),
static admission proofs (`BodyStaticAdmittedV2`), and zero-`CoreCallOp` Profile
v2 MIR models covering signed division and remainder across all six widths
(`i8`, `i16`, `i32`, `i64`, `i128`, `isize`):
- `iN::checked_div` / `iN::checked_rem` (`Option<iN>`, total across all scalar
  inputs including `rhs = 0` and `(iN::MIN, -1)`)
- `iN::saturating_div` (`iN::MAX` on `(iN::MIN, -1)`, exact `intTdiv` when
  `rhs ≠ 0`, and fail-closed `.fault .undefined` / `¬ PureStdlibResultV2`
  witness at `rhs = 0`)
- `iN::wrapping_div` / `iN::wrapping_rem` (`iN::MIN` / `0` on `(iN::MIN, -1)`,
  exact `intTdiv` / `intTmod` when `rhs ≠ 0`, and `.fault .undefined` /
  `¬ PureStdlibResultV2` witness at `rhs = 0`)

Every MIR model uses only primitive MIR arithmetic (`BinOp.div`, `BinOp.rem`),
equality guards (`BinOp.eq`), `SwitchInt`, and `Rvalue.aggregateOption` with
zero new `CoreCallOp` axioms.

Gap & Standalone Scope: all operational MIR bodies in this module use synthetic
`anneal::stdlib_model::signed_div_rem::*` identities and by-value signatures
rather than captured sysroot `core::num` MIR; automated bridging to captured
sysroot `core` bodies remains separate from this library. Intentionally
excluded from `Anneal.Stdlib` and `Anneal.Stdlib.Canaries` (concrete `i8`
boundary witnesses live locally below) so parallel `Anneal.Stdlib.*` PRs merge
without shared-file conflicts prior to consolidated umbrella wiring.
-/

/-! ## Pure Mathematical Specifications & Exact Division Laws -/

/-- Exact signed division/remainder failure condition for `(l, r)` at width
`w`: `true` iff `r = 0` or `(l = iN::MIN ∧ r = -1)`. -/
@[expose] def specSignedDivFaultFlag (w : IntWidth) (l r : Int) : Bool :=
  decide (r = 0) || (decide (l = scalarMinInt w true) && decide (r = Neg.neg 1))

/-- Pure mathematical specification of `iN::checked_div(l, r)` (`Option<iN>`).
-/
@[expose] noncomputable def specSignedCheckedDiv (w : IntWidth)
    (l r : Int) : Option Int :=
  if specSignedDivFaultFlag w l r then none else some (intTdiv l r)

/-- Pure mathematical specification of `iN::checked_rem(l, r)` (`Option<iN>`).
-/
@[expose] noncomputable def specSignedCheckedRem (w : IntWidth)
    (l r : Int) : Option Int :=
  if specSignedDivFaultFlag w l r then none else some (intTmod l r)

/-- Pure mathematical specification of `iN::saturating_div(l, r)` for `r ≠ 0`:
clamps `(iN::MIN, -1)` to `iN::MAX`, else `intTdiv l r`. -/
@[expose] noncomputable def specSignedSaturatingDiv (w : IntWidth)
    (l r : Int) : Int :=
  if decide (l = scalarMinInt w true) && decide (r = Neg.neg 1) then
    scalarMaxInt w true
  else
    intTdiv l r

/-- Pure mathematical specification of `iN::wrapping_div(l, r)` for `r ≠ 0`:
wraps `(iN::MIN, -1)` to `iN::MIN`, else `intTdiv l r`. -/
@[expose] noncomputable def specSignedWrappingDiv (w : IntWidth)
    (l r : Int) : Int :=
  if decide (l = scalarMinInt w true) && decide (r = Neg.neg 1) then
    scalarMinInt w true
  else
    intTdiv l r

/-- Pure mathematical specification of `iN::wrapping_rem(l, r)` for `r ≠ 0`:
wraps `(iN::MIN, -1)` to `0`, else `intTmod l r`. -/
@[expose] noncomputable def specSignedWrappingRem (w : IntWidth)
    (l r : Int) : Int :=
  if decide (l = scalarMinInt w true) && decide (r = Neg.neg 1) then 0
  else intTmod l r

/-- Encode an optional signed `Int` at width `w` as Profile v2
`Option<iN>`. -/
@[expose] noncomputable def optSintVal (w : IntWidth) : Option Int → Val
  | none => .optionVal none
  | some x => .optionVal (some (.scalar (encodeScalar w true x)))

private theorem sdr_bool_beq_refl (b : Bool) : (b == b) = true := by
  cases b <;> rfl

private theorem sdr_same_sint_guard_false (w : IntWidth) :
    (!(IntWidth.beq w w && (true == true))) = false := by
  rw [stdlib_intWidth_beq_refl w]
  rfl

private theorem sdr_opt_beq_refl (w : IntWidth) :
    MirTy.beq (.option (.int w true)) (.option (.int w true)) = true := by
  cases w <;> rfl

private theorem sdr_neg_half_eq_negSucc (w : IntWidth) :
    Neg.neg (Int.ofNat (intWidthHalfModulus w)) =
      Int.negSucc (intWidthHalfModulus w - 1) := by
  have hPos := intWidthHalfModulus_pos w
  cases hH : intWidthHalfModulus w with
  | zero => rw [hH] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ k => rfl

private theorem sdr_int_beq_false {a b : Int} (h : a ≠ b) :
    (a == b) = false := by
  change decide (a = b) = false
  exact decide_eq_false h

private theorem sdr_int_beq_refl (a : Int) : (a == a) = true := by
  change decide (a = a) = true
  exact decide_eq_true rfl

private theorem sdr_natAbs_le_half {w : IntWidth} {x : Int}
    (hx : scalarInBounds w true x) :
    x.natAbs ≤ intWidthHalfModulus w := by
  cases x with
  | ofNat n =>
    exact Nat.le_of_lt ((int_ofNat_lt_iff n (intWidthHalfModulus w)).mp hx.2)
  | negSucc m =>
    have h1 := hx.1
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ Int.negSucc m at h1
    rw [sdr_neg_half_eq_negSucc w] at h1
    have hLePred := (int_negSucc_le_negSucc_iff _ _).mp h1
    have h2 := Nat.add_le_add_right hLePred 1
    rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w)] at h2
    exact h2

private theorem sdr_natAbs_lt_half_of_ne_min {w : IntWidth} {x : Int}
    (hx : scalarInBounds w true x) (hNe : x ≠ scalarMinInt w true) :
    x.natAbs < intWidthHalfModulus w := by
  cases x with
  | ofNat n => exact (int_ofNat_lt_iff n (intWidthHalfModulus w)).mp hx.2
  | negSucc m =>
    have h1 := hx.1
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ Int.negSucc m at h1
    rw [sdr_neg_half_eq_negSucc w] at h1
    have hLePred := (int_negSucc_le_negSucc_iff _ _).mp h1
    have hNePred : m ≠ intWidthHalfModulus w - 1 := by
      intro hEq
      apply hNe
      change Int.negSucc m = Neg.neg (Int.ofNat (intWidthHalfModulus w))
      rw [sdr_neg_half_eq_negSucc w, hEq]
    have hLtPred := Nat.lt_of_le_of_ne hLePred hNePred
    have hSucc := Nat.add_lt_add_right hLtPred 1
    rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w)] at hSucc
    exact hSucc

private theorem sdr_inBounds_of_natAbs_lt_half {w : IntWidth} {x : Int}
    (h : x.natAbs < intWidthHalfModulus w) : scalarInBounds w true x := by
  cases x with
  | ofNat n =>
    refine ⟨?_, (int_ofNat_lt_iff n (intWidthHalfModulus w)).mpr h⟩
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ Int.ofNat n
    rw [sdr_neg_half_eq_negSucc w]
    exact int_negSucc_le_ofNat _ n
  | negSucc m =>
    have hLePred : m ≤ intWidthHalfModulus w - 1 :=
      Nat.le_sub_one_of_lt (Nat.lt_trans (Nat.lt_succ_self m) h)
    refine ⟨?_, int_negSucc_lt_ofNat m (intWidthHalfModulus w)⟩
    change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ Int.negSucc m
    rw [sdr_neg_half_eq_negSucc w]
    exact (int_negSucc_le_negSucc_iff _ m).mpr hLePred

private theorem sdr_int_neg_ofNat_natAbs (n : Nat) :
    (Int.neg (Int.ofNat n)).natAbs = n := by
  cases n <;> rfl

private theorem sdr_intTdiv_natAbs (l r : Int) :
    (intTdiv l r).natAbs = Nat.div l.natAbs r.natAbs := by
  cases l with
  | ofNat m =>
    cases r with
    | ofNat n => rfl
    | negSucc n => exact sdr_int_neg_ofNat_natAbs (Nat.div m (n + 1))
  | negSucc m =>
    cases r with
    | ofNat n => exact sdr_int_neg_ofNat_natAbs (Nat.div (m + 1) n)
    | negSucc n => rfl

private theorem sdr_intTmod_natAbs (l r : Int) :
    (intTmod l r).natAbs = Nat.mod l.natAbs r.natAbs := by
  cases l with
  | ofNat m =>
    cases r with
    | ofNat n => rfl
    | negSucc n => rfl
  | negSucc m =>
    cases r with
    | ofNat n => exact sdr_int_neg_ofNat_natAbs (Nat.mod (m + 1) n)
    | negSucc n => exact sdr_int_neg_ofNat_natAbs (Nat.mod (m + 1) (n + 1))

private theorem sdr_intTdiv_one (l : Int) : intTdiv l 1 = l := by
  cases l with
  | ofNat m => exact congrArg Int.ofNat (nat_div_one m)
  | negSucc m =>
    change Int.neg (Int.ofNat (Nat.div (m + 1) 1)) = Int.negSucc m
    rw [nat_div_one (m + 1)]
    rfl

private theorem sdr_natAbs_eq_one_cases {r : Int} (h : r.natAbs = 1) :
    r = 1 ∨ r = Neg.neg 1 := by
  cases r with
  | ofNat n =>
    have hn : n = 1 := h
    rw [hn]; exact Or.inl rfl
  | negSucc m =>
    have hm : m + 1 = 1 := h
    have hm0 : m = 0 := Nat.succ.inj hm
    rw [hm0]; exact Or.inr rfl

private theorem sdr_natAbs_pos_of_ne_zero {r : Int} (h : r ≠ 0) :
    0 < r.natAbs := by
  cases r with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (h rfl)
    | succ k => exact Nat.zero_lt_succ k
  | negSucc m => exact Nat.zero_lt_succ m

private theorem sdr_div_le_div_right {a b c : Nat} (h : a ≤ b) :
    Nat.div a c ≤ Nat.div b c := by
  cases c with
  | zero =>
    have hZ : ∀ x, Nat.div x 0 = 0 := fun x => Nat.div_zero x
    rw [hZ a, hZ b]
    exact Nat.le_refl 0
  | succ k =>
    have hc : 0 < k + 1 := Nat.zero_lt_succ k
    cases Nat.lt_or_ge (Nat.div b (k + 1)) (Nat.div a (k + 1)) with
    | inr hLe => exact hLe
    | inl hLt =>
      have hMul : (k + 1) * (Nat.div b (k + 1) + 1) ≤
          (k + 1) * Nat.div a (k + 1) :=
        Nat.mul_le_mul_left (k + 1) hLt
      rw [Nat.mul_succ] at hMul
      have h1 : b < (k + 1) * Nat.div b (k + 1) + (k + 1) := by
        have hMod := nat_mod_lt b hc
        have hEq := Nat.div_add_mod b (k + 1)
        exact Nat.lt_of_le_of_lt (Nat.le_of_eq hEq.symm)
          (Nat.add_lt_add_left hMod ((k + 1) * Nat.div b (k + 1)))
      have h2 : (k + 1) * Nat.div a (k + 1) ≤ a :=
        Nat.le_trans (Nat.le_add_right _ (Nat.mod a (k + 1)))
          (Nat.le_of_eq (Nat.div_add_mod a (k + 1)))
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hMul h2)
        (Nat.lt_of_le_of_lt h h1))

/-- When `l` is representable in `iN`, `r ≠ 0`, and
`¬(l = iN::MIN ∧ r = -1)`, `intTdiv l r` lies strictly within `iN`. -/
theorem specSignedDiv_inBounds {w : IntWidth} {l r : Int}
    (hl : scalarInBounds w true l)
    (hNz : r ≠ 0) (hNoOvf : ¬ (l = scalarMinInt w true ∧ r = Neg.neg 1)) :
    scalarInBounds w true (intTdiv l r) := by
  have hPos := sdr_natAbs_pos_of_ne_zero hNz
  cases hR : r.natAbs with
  | zero => rw [hR] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ r1 =>
    cases r1 with
    | zero =>
      cases sdr_natAbs_eq_one_cases hR with
      | inl hOne => rw [hOne, sdr_intTdiv_one l]; exact hl
      | inr hNegOne =>
        have hLNe : l ≠ scalarMinInt w true := fun hEq =>
          hNoOvf ⟨hEq, hNegOne⟩
        apply sdr_inBounds_of_natAbs_lt_half
        rw [sdr_intTdiv_natAbs, hR, nat_div_one]
        exact sdr_natAbs_lt_half_of_ne_min hl hLNe
    | succ k =>
      have hGe2 : 1 < k + 2 := Nat.succ_lt_succ (Nat.zero_lt_succ k)
      apply sdr_inBounds_of_natAbs_lt_half
      rw [sdr_intTdiv_natAbs, hR]
      exact Nat.lt_of_le_of_lt
        (sdr_div_le_div_right (sdr_natAbs_le_half hl))
        (Nat.div_lt_self (intWidthHalfModulus_pos w) hGe2)

/-- When `l` and `r` are representable in `iN` and `r ≠ 0`, `intTmod l r`
lies strictly within `iN` (with `|(intTmod l r)| < |r| ≤ 2^(bits-1)`). -/
theorem specSignedRem_inBounds {w : IntWidth} {l r : Int}
    (hr : scalarInBounds w true r) (hNz : r ≠ 0) :
    scalarInBounds w true (intTmod l r) := by
  apply sdr_inBounds_of_natAbs_lt_half
  rw [sdr_intTmod_natAbs]
  exact Nat.lt_of_lt_of_le
    (nat_mod_lt l.natAbs (sdr_natAbs_pos_of_ne_zero hNz))
    (sdr_natAbs_le_half hr)

/-- Exact truncating division identity across all integers and signs:
`(intTdiv l r) * r + (intTmod l r) = l`. -/
theorem intTdiv_mul_add_intTmod (l r : Int) :
    intTdiv l r * r + intTmod l r = l := by
  cases l with
  | ofNat m =>
    cases r with
    | ofNat n =>
      change Int.ofNat (Nat.div m n * n + Nat.mod m n) = Int.ofNat m
      rw [Nat.mul_comm]
      exact congrArg Int.ofNat (nat_div_add_mod m n)
    | negSucc n =>
      change (Int.neg (Int.ofNat (Nat.div m (n + 1)))) * Int.negSucc n +
          Int.ofNat (Nat.mod m (n + 1)) =
        Int.ofNat m
      cases hQ : Nat.div m (n + 1) with
      | zero =>
        change (0 : Int) * Int.negSucc n + Int.ofNat (Nat.mod m (n + 1)) =
          Int.ofNat m
        have h0 : (0 : Int) * Int.negSucc n = 0 := by
          change Int.negOfNat (0 * (n + 1)) = 0
          rw [Nat.zero_mul]; rfl
        have hZeroAdd : (0 : Int) + Int.ofNat (Nat.mod m (n + 1)) =
            Int.ofNat (Nat.mod m (n + 1)) := by
          exact congrArg Int.ofNat (Nat.zero_add _)
        have hDm := nat_div_add_mod m (n + 1)
        rw [hQ, Nat.mul_zero, Nat.zero_add] at hDm
        rw [h0, hZeroAdd, hDm]
      | succ q' =>
        change Int.negSucc q' * Int.negSucc n + Int.ofNat (Nat.mod m (n + 1)) =
          Int.ofNat m
        change Int.ofNat ((q' + 1) * (n + 1)) +
            Int.ofNat (Nat.mod m (n + 1)) =
          Int.ofNat m
        have hDm := nat_div_add_mod m (n + 1)
        rw [hQ, Nat.mul_comm (n + 1) (q' + 1)] at hDm
        exact congrArg Int.ofNat hDm
  | negSucc m =>
    cases r with
    | ofNat n =>
      change (Int.neg (Int.ofNat (Nat.div (m + 1) n))) * Int.ofNat n +
          Int.neg (Int.ofNat (Nat.mod (m + 1) n)) =
        Int.negSucc m
      have hDm := nat_div_add_mod (m + 1) n
      cases hQ : Nat.div (m + 1) n with
      | zero =>
        rw [hQ, Nat.mul_zero, Nat.zero_add] at hDm
        change (0 : Int) * Int.ofNat n +
            Int.neg (Int.ofNat (Nat.mod (m + 1) n)) =
          Int.negSucc m
        have h0 : (0 : Int) * Int.ofNat n = 0 :=
          congrArg Int.ofNat (Nat.zero_mul n)
        rw [h0, hDm]
        change (0 : Int) + Int.negSucc m = Int.negSucc m
        rfl
      | succ q' =>
        change Int.negSucc q' * Int.ofNat n +
            Int.neg (Int.ofNat (Nat.mod (m + 1) n)) =
          Int.negSucc m
        have hPos : 0 < (q' + 1) * n := by
          cases n with
          | zero =>
            have hDZ : Nat.div (m + 1) 0 = 0 := Nat.div_zero (m + 1)
            rw [hDZ] at hQ
            exact False.elim (Nat.succ_ne_zero q' hQ.symm)
          | succ n' =>
            exact Nat.mul_pos (Nat.zero_lt_succ q') (Nat.zero_lt_succ n')
        cases hP : (q' + 1) * n with
        | zero => rw [hP] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
        | succ p' =>
          have hMul : Int.negSucc q' * Int.ofNat n = Int.negSucc p' := by
            change Int.negOfNat ((q' + 1) * n) = Int.negSucc p'
            rw [hP]; rfl
          rw [hMul]
          cases hRem : Nat.mod (m + 1) n with
          | zero =>
            change Int.negSucc p' + (0 : Int) = Int.negSucc m
            rw [hQ, hRem, Nat.add_zero, Nat.mul_comm n (q' + 1), hP] at hDm
            have hmEq : m = p' := Nat.succ.inj hDm.symm
            rw [hmEq]; rfl
          | succ r' =>
            change Int.negSucc p' + Int.negSucc r' = Int.negSucc m
            change Int.negSucc (p' + r' + 1) = Int.negSucc m
            rw [hQ, hRem, Nat.mul_comm n (q' + 1), hP] at hDm
            have hSum : p' + 1 + (r' + 1) = m + 1 := hDm
            have hmEq : p' + r' + 1 = m := by
              have h1 : (p' + r' + 1) + 1 = m + 1 := by
                rw [← hSum]
                exact (Nat.add_right_comm p' 1 (r' + 1)).symm
              exact Nat.succ.inj h1
            rw [hmEq]
    | negSucc n =>
      change Int.ofNat (Nat.div (m + 1) (n + 1)) * Int.negSucc n +
          Int.neg (Int.ofNat (Nat.mod (m + 1) (n + 1))) =
        Int.negSucc m
      have hDm := nat_div_add_mod (m + 1) (n + 1)
      cases hQ : Nat.div (m + 1) (n + 1) with
      | zero =>
        rw [hQ, Nat.mul_zero, Nat.zero_add] at hDm
        change Int.ofNat 0 * Int.negSucc n +
            Int.neg (Int.ofNat (Nat.mod (m + 1) (n + 1))) =
          Int.negSucc m
        have h0 : Int.ofNat 0 * Int.negSucc n = 0 := by
          change Int.negOfNat (0 * (n + 1)) = 0; rw [Nat.zero_mul]; rfl
        rw [h0, hDm]; rfl
      | succ q' =>
        have hPos : 0 < (q' + 1) * (n + 1) :=
          Nat.mul_pos (Nat.zero_lt_succ q') (Nat.zero_lt_succ n)
        cases hP : (q' + 1) * (n + 1) with
        | zero => rw [hP] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
        | succ p' =>
          have hMul : Int.ofNat (q' + 1) * Int.negSucc n = Int.negSucc p' := by
            change Int.negOfNat ((q' + 1) * (n + 1)) = Int.negSucc p'
            rw [hP]; rfl
          rw [hMul]
          cases hRem : Nat.mod (m + 1) (n + 1) with
          | zero =>
            change Int.negSucc p' + (0 : Int) = Int.negSucc m
            rw [hQ, hRem, Nat.add_zero] at hDm
            rw [Nat.mul_comm (n + 1) (q' + 1), hP] at hDm
            rw [Nat.succ.inj hDm.symm]; rfl
          | succ r' =>
            change Int.negSucc p' + Int.negSucc r' = Int.negSucc m
            change Int.negSucc (p' + r' + 1) = Int.negSucc m
            rw [hQ, hRem, Nat.mul_comm (n + 1) (q' + 1), hP] at hDm
            have hSum : p' + 1 + (r' + 1) = m + 1 := hDm
            have hmEq : p' + r' + 1 = m := by
              have h1 : (p' + r' + 1) + 1 = m + 1 := by
                rw [← hSum]
                exact (Nat.add_right_comm p' 1 (r' + 1)).symm
              exact Nat.succ.inj h1
            rw [hmEq]

/-! ## Zero-`CoreCallOp` Profile v2 MIR Bodies & Static Admission -/

/-- Canonical bit-pattern for `iN::MIN` (`2^(bits - 1)` in `[0, 2^128)`). -/
@[expose] noncomputable def sdrMinConst (w : IntWidth) : Operand :=
  .constant ⟨.int w true, .scalar (BitVec.ofNat 128 (intWidthHalfModulus w))⟩

/-- Canonical bit-pattern for `iN::MAX` (`2^(bits - 1) - 1` in `[0, 2^128)`).
-/
@[expose] noncomputable def sdrMaxConst (w : IntWidth) : Operand :=
  .constant ⟨.int w true,
    .scalar (BitVec.ofNat 128 (intWidthHalfModulus w - 1))⟩

/-- Canonical `0_iN` constant operand. -/
@[expose] noncomputable def sdrZeroConst (w : IntWidth) : Operand :=
  .constant ⟨.int w true, .scalar 0⟩

/-- Canonical `-1_iN` constant operand (`2^bits - 1` masked to 128 bits). -/
@[expose] noncomputable def sdrNegOneConst (w : IntWidth) : Operand :=
  .constant ⟨.int w true, .scalar (truncateBits w (bvOfInt 128 (Neg.neg 1)))⟩

/-- Shared constructor for total zero-`CoreCallOp` checked division/remainder
bodies `iN::checked_{div,rem}(self, rhs) -> Option<iN>`.
Locals: `_0 : Option<iN>`, `_1 : iN`, `_2 : iN`, `_3.._5 : bool`, `_6 : iN`.
-/
@[expose] noncomputable def sintCheckedDivRemBody (id : String) (op : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w true), .int w true, .int w true, .bool, .bool,
      .bool, .int w true]
    basicBlocks := [
      -- bb0: _3 = (_2 == 0); switchInt(_3) -> [0: bb1, _: bb4]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩) (sdrZeroConst w))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(0, 1)], otherwise := 4 } }
      -- bb1: _4 = (_1 == iN::MIN); switchInt(_4) -> [0: bb3, _: bb2]
      , { statements := [
            .assign ⟨4, []⟩ (.binaryOp .eq (.copy ⟨1, []⟩) (sdrMinConst w))
          ]
          terminator := .switchInt (.copy ⟨4, []⟩)
            { branches := [(0, 3)], otherwise := 2 } }
      -- bb2: _5 = (_2 == -1); switchInt(_5) -> [0: bb3, _: bb4]
      , { statements := [
            .assign ⟨5, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩) (sdrNegOneConst w))
          ]
          terminator := .switchInt (.copy ⟨5, []⟩)
            { branches := [(0, 3)], otherwise := 4 } }
      -- bb3: _6 = op(_1, _2); _0 = Some(_6); return
      , { statements := [
            .assign ⟨6, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
            .assign ⟨0, []⟩
              (.aggregateOption 1 (.int w true) (some (.copy ⟨6, []⟩)))
          ]
          terminator := .return_ }
      -- bb4: _0 = None; return
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 0 (.int w true) none)
          ]
          terminator := .return_ }
    ] }

/-- Shared constructor for zero-`CoreCallOp` overflow-guarded division and
remainder bodies (`iN::saturating_div`, `iN::wrapping_div`, `iN::wrapping_rem`):
returns `ovfConst` when `self == iN::MIN && rhs == -1`, else `op(self, rhs)`
(reaching `.error .undefined` on unguarded `rhs = 0`).
Locals: `_0 : iN`, `_1 : iN`, `_2 : iN`, `_3 : bool`, `_4 : bool`. -/
@[expose] noncomputable def sintGuardedDivRemBody (id : String) (op : BinOp)
    (ovfConst : IntWidth → Operand) (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .int w true, .bool, .bool]
    basicBlocks := [
      -- bb0: _3 = (_1 == iN::MIN); switchInt(_3) -> [0: bb3, _: bb1]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .eq (.copy ⟨1, []⟩) (sdrMinConst w))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(0, 3)], otherwise := 1 } }
      -- bb1: _4 = (_2 == -1); switchInt(_4) -> [0: bb3, _: bb2]
      , { statements := [
            .assign ⟨4, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩) (sdrNegOneConst w))
          ]
          terminator := .switchInt (.copy ⟨4, []⟩)
            { branches := [(0, 3)], otherwise := 2 } }
      -- bb2: _0 = ovfConst; return
      , { statements := [.assign ⟨0, []⟩ (.use (ovfConst w))]
          terminator := .return_ }
      -- bb3: _0 = op(_1, _2); return
      , { statements := [
            .assign ⟨0, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
          ]
          terminator := .return_ }
    ] }

/-- Pure-MIR model of `iN::checked_div`. -/
@[expose] noncomputable def sintCheckedDivBody (w : IntWidth) : Body :=
  sintCheckedDivRemBody "anneal::stdlib_model::signed_div_rem::checked_div"
    .div w

/-- Pure-MIR model of `iN::checked_rem`. -/
@[expose] noncomputable def sintCheckedRemBody (w : IntWidth) : Body :=
  sintCheckedDivRemBody "anneal::stdlib_model::signed_div_rem::checked_rem"
    .rem w

/-- Pure-MIR model of `iN::saturating_div`. -/
@[expose] noncomputable def sintSaturatingDivBody (w : IntWidth) : Body :=
  sintGuardedDivRemBody "anneal::stdlib_model::signed_div_rem::saturating_div"
    .div sdrMaxConst w

/-- Pure-MIR model of `iN::wrapping_div`. -/
@[expose] noncomputable def sintWrappingDivBody (w : IntWidth) : Body :=
  sintGuardedDivRemBody "anneal::stdlib_model::signed_div_rem::wrapping_div"
    .div sdrMinConst w

/-- Pure-MIR model of `iN::wrapping_rem`. -/
@[expose] noncomputable def sintWrappingRemBody (w : IntWidth) : Body :=
  sintGuardedDivRemBody "anneal::stdlib_model::signed_div_rem::wrapping_rem"
    .rem sdrZeroConst w

theorem sintCheckedDivBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintCheckedDivBody w))
      (sintCheckedDivBody w) = true := by
  cases w <;> rfl

theorem sintCheckedRemBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintCheckedRemBody w))
      (sintCheckedRemBody w) = true := by
  cases w <;> rfl

theorem sintSaturatingDivBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintSaturatingDivBody w))
      (sintSaturatingDivBody w) = true := by
  cases w <;> rfl

theorem sintWrappingDivBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintWrappingDivBody w))
      (sintWrappingDivBody w) = true := by
  cases w <;> rfl

theorem sintWrappingRemBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintWrappingRemBody w))
      (sintWrappingRemBody w) = true := by
  cases w <;> rfl

/-! ## Operational Profile v2 Execution & Negative UB Witnesses -/

private theorem sdr_checkVal_sint_meta {w : IntWidth} {sv : ScalarVal}
    (h : checkVal (.scalar sv) (.int w true) = true) :
    sv.width = w ∧ sv.signed = true := by
  let ⟨bits, hEq, _⟩ := checkVal_int_iff.mp h
  injection hEq with hSv
  subst hSv
  exact ⟨rfl, rfl⟩

private theorem sdr_signedMinInt_eq (w : IntWidth) :
    signedMinInt w = scalarMinInt w true := by
  cases w <;> rfl

private theorem sdr_zero_trunc (w : IntWidth) :
    truncateBits w (0 : BitVec 128) = 0 := by
  cases w <;> rfl

private theorem sdr_half_trunc (w : IntWidth) :
    truncateBits w (BitVec.ofNat 128 (intWidthHalfModulus w)) =
      BitVec.ofNat 128 (intWidthHalfModulus w) := by
  cases w <;> rfl

private theorem sdr_halfSub1_trunc (w : IntWidth) :
    truncateBits w (BitVec.ofNat 128 (intWidthHalfModulus w - 1)) =
      BitVec.ofNat 128 (intWidthHalfModulus w - 1) := by
  cases w <;> rfl

private theorem sdr_negOne_trunc (w : IntWidth) :
    truncateBits w (truncateBits w (bvOfInt 128 (Neg.neg 1))) =
      truncateBits w (bvOfInt 128 (Neg.neg 1)) :=
  truncateBits_idem w _

private theorem sdr_encodeScalar_zero_eq (w : IntWidth) :
    encodeScalar w true 0 = ⟨w, true, 0⟩ := by
  cases w <;> rfl

private theorem sdr_encodeScalar_half_eq (w : IntWidth) :
    encodeScalar w true (scalarMinInt w true) =
      ⟨w, true, BitVec.ofNat 128 (intWidthHalfModulus w)⟩ := by
  cases w <;> rfl

private theorem sdr_encodeScalar_halfSub1_eq (w : IntWidth) :
    encodeScalar w true (scalarMaxInt w true) =
      ⟨w, true, BitVec.ofNat 128 (intWidthHalfModulus w - 1)⟩ := by
  cases w <;> rfl

private theorem sdr_zeroConst_decode (w : IntWidth) :
    decodeScalar ⟨w, true, 0⟩ = 0 := by
  cases w <;> rfl

private theorem sdr_negOneConst_decode (w : IntWidth) :
    decodeScalar ⟨w, true, truncateBits w (bvOfInt 128 (Neg.neg 1))⟩ =
      Neg.neg 1 := by
  have hEnc : ⟨w, true, truncateBits w (bvOfInt 128 (Neg.neg 1))⟩ =
      encodeScalar w true (Neg.neg 1) := rfl
  rw [hEnc, decodeScalar_encodeScalar]
  apply specWrapInt_eq_self_of_inBounds
  apply sdr_inBounds_of_natAbs_lt_half
  cases w <;> decide

private theorem sdr_const_slot_ok {bodyLocals : List MirTy}
    {locs : List LocalSlot} {cm : CallerMemory} (w : IntWidth)
    (bv : BitVec 128) (hTrunc : truncateBits w bv = bv) :
    evalOperandToSlotV2 bodyLocals locs (entryMemoryWithCaller cm)
        (.constant ⟨.int w true, .scalar bv⟩) =
      .ok (.int w true, some (.scalar ⟨w, true, bv⟩),
        locs, entryMemoryWithCaller cm) := by
  unfold evalOperandToSlotV2 evalConstLit
  dsimp only
  have hBne : (truncateBits w bv != bv) = false := by
    unfold bne; rw [hTrunc, beq_self_eq_true]; rfl
  rw [hBne, ite_false_of (fun hc => by cases hc)]
  rw [hTrunc]

private theorem sdr_const_prim_ok {bodyLocals : List MirTy}
    {locs : List LocalSlot} {cm : CallerMemory} (w : IntWidth)
    (bv : BitVec 128) (hTrunc : truncateBits w bv = bv) :
    evalPrimitiveOperandV2 bodyLocals locs (entryMemoryWithCaller cm)
        (.constant ⟨.int w true, .scalar bv⟩) =
      .ok (.scalar ⟨w, true, bv⟩, locs, entryMemoryWithCaller cm) := by
  unfold evalPrimitiveOperandV2
  rw [sdr_const_slot_ok w bv hTrunc]
  cases w <;> rfl

private theorem sdr_evalBinOp_eq_zero {w : IntWidth} {x : ScalarVal}
    (hX : checkVal (.scalar x) (.int w true) = true) :
    evalBinOp .eq (.scalar x) (.scalar ⟨w, true, 0⟩) =
      .ok (.bool (decide (decodeScalar x = 0))) := by
  let ⟨hxW, hxS⟩ := sdr_checkVal_sint_meta hX
  unfold evalBinOp BinOp.isShift
  dsimp only
  rw [hxW, hxS, stdlib_intWidth_beq_refl w, sdr_bool_beq_refl true,
    sdr_zeroConst_decode w]
  rfl

private theorem sdr_evalBinOp_eq_min {w : IntWidth} {x : ScalarVal}
    (hX : checkVal (.scalar x) (.int w true) = true) :
    evalBinOp .eq (.scalar x)
        (.scalar ⟨w, true, BitVec.ofNat 128 (intWidthHalfModulus w)⟩) =
      .ok (.bool (decide (decodeScalar x = scalarMinInt w true))) := by
  let ⟨hxW, hxS⟩ := sdr_checkVal_sint_meta hX
  unfold evalBinOp BinOp.isShift
  dsimp only
  rw [hxW, hxS, stdlib_intWidth_beq_refl w, sdr_bool_beq_refl true]
  have hMin : decodeScalar
      ⟨w, true, BitVec.ofNat 128 (intWidthHalfModulus w)⟩ =
      scalarMinInt w true := by
    rw [← sdr_encodeScalar_half_eq w, decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min w true)
  rw [hMin]
  rfl

private theorem sdr_evalBinOp_eq_negOne {w : IntWidth} {x : ScalarVal}
    (hX : checkVal (.scalar x) (.int w true) = true) :
    evalBinOp .eq (.scalar x)
        (.scalar ⟨w, true, truncateBits w (bvOfInt 128 (Neg.neg 1))⟩) =
      .ok (.bool (decide (decodeScalar x = Neg.neg 1))) := by
  let ⟨hxW, hxS⟩ := sdr_checkVal_sint_meta hX
  unfold evalBinOp BinOp.isShift
  dsimp only
  rw [hxW, hxS, stdlib_intWidth_beq_refl w, sdr_bool_beq_refl true,
    sdr_negOneConst_decode w]
  rfl

private noncomputable def sdrDivRemMath (op : BinOp) (l r : Int) : Int :=
  match op with
  | .div => intTdiv l r
  | _ => intTmod l r

private theorem sdr_evalBinOp_divRem_ok {op : BinOp}
    (hOp : op = .div ∨ op = .rem) {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true)
    (hNz : decodeScalar b ≠ 0)
    (hNoOvf : ¬ (decodeScalar a = scalarMinInt w true ∧
      decodeScalar b = Neg.neg 1)) :
    evalBinOp op (.scalar a) (.scalar b) =
      .ok (.scalar (encodeScalar w true
        (sdrDivRemMath op (decodeScalar a) (decodeScalar b)))) := by
  let ⟨haW, haS⟩ := sdr_checkVal_sint_meta hA
  let ⟨hbW, hbS⟩ := sdr_checkVal_sint_meta hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      have hSame :
          (!(IntWidth.beq w w && (true == true))) = false :=
        sdr_same_sint_guard_false w
      have hRZeroF : (decodeScalar ⟨w, true, bb⟩ == 0) = false :=
        sdr_int_beq_false hNz
      have hPairF : (decodeScalar ⟨w, true, ba⟩ == signedMinInt w &&
          decodeScalar ⟨w, true, bb⟩ == Neg.neg 1) = false := by
        rw [sdr_signedMinInt_eq w]
        cases hEqA : (decodeScalar ⟨w, true, ba⟩ == scalarMinInt w true) with
        | false => rfl
        | true =>
          have hL : decodeScalar ⟨w, true, ba⟩ = scalarMinInt w true :=
            of_decide_eq_true hEqA
          have hRNe : decodeScalar ⟨w, true, bb⟩ ≠ Neg.neg 1 := fun hEqB =>
            hNoOvf ⟨hL, hEqB⟩
          rw [sdr_int_beq_false hRNe]
          rfl
      cases hOp with
      | inl h =>
        subst h
        unfold evalBinOp BinOp.isShift sdrDivRemMath evalArithOp
          BinOp.isUnchecked BinOp.isOverflowing
        dsimp only
        rw [hSame, ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc), hRZeroF, hPairF,
          ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc), truncateScalar_signed_eq w _]
        dsimp only
        rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc)]
        rfl
      | inr h =>
        subst h
        unfold evalBinOp BinOp.isShift sdrDivRemMath evalArithOp
          BinOp.isUnchecked BinOp.isOverflowing
        dsimp only
        rw [hSame, ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc), hRZeroF, hPairF,
          ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc), truncateScalar_signed_eq w _]
        dsimp only
        rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc)]
        rfl

private theorem sdr_evalBinOp_divRem_zero_ub {op : BinOp}
    (hOp : op = .div ∨ op = .rem) {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true)
    (hZ : decodeScalar b = 0) :
    evalBinOp op (.scalar a) (.scalar b) = .error .undefined := by
  let ⟨haW, haS⟩ := sdr_checkVal_sint_meta hA
  let ⟨hbW, hbS⟩ := sdr_checkVal_sint_meta hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      have hSame := sdr_same_sint_guard_false w
      have hEqZero : (decodeScalar ⟨w, true, bb⟩ == 0) = true := by
        rw [hZ]; rfl
      cases hOp with
      | inl h =>
        subst h
        unfold evalBinOp BinOp.isShift evalArithOp
        dsimp only
        rw [hSame, ite_false_of (fun hc => by cases hc)]
        rw [hEqZero]
        rfl
      | inr h =>
        subst h
        unfold evalBinOp BinOp.isShift evalArithOp
        dsimp only
        rw [hSame, ite_false_of (fun hc => by cases hc)]
        rw [hEqZero]
        rfl

private theorem sdr_evalOperandToSlotV2_copy_local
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

private theorem sdr_checkedDivRem_exec (id : String) {op : BinOp}
    (hOp : op = .div ∨ op = .rem)
    (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintCheckedDivRemBody id op w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optSintVal w (if specSignedDivFaultFlag w (decodeScalar a)
          (decodeScalar b) then none
        else some (sdrDivRemMath op (decodeScalar a) (decodeScalar b)))) := by
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; exact (fun hc => by cases hc)
    | inr h => rw [h]; exact (fun hc => by cases hc)
  have hInit : initStateV2 (stdlibProg (sintCheckedDivRemBody id op w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none,
         .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
        [.int w true, .int w true] = true := by
      change checkVal (.scalar a) (.int w true) &&
        (checkVal (.scalar b) (.int w true) && true) = true
      rw [hA, hB]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool (decide (decodeScalar b = 0)))),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (sdr_const_prim_ok w 0 (sdr_zero_trunc w))
        (sdr_evalBinOp_eq_zero hB))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  cases hZero : decide (decodeScalar b = 0) with
  | true =>
    have hFlag : specSignedDivFaultFlag w (decodeScalar a) (decodeScalar b) =
        true := by
      unfold specSignedDivFaultFlag; rw [hZero]; rfl
    rw [hFlag]
    dsimp only [optSintVal]
    apply runsV2_step (s' := stdlibState cm 4 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 4 1
      [.immediate (some (.optionVal none)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate (some (.bool true)),
                .immediate none, .immediate none, .immediate none])
        (v := .optionVal none)
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok (sdr_opt_beq_refl w))
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    have hNz : decodeScalar b ≠ 0 := of_decide_eq_false hZero
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate (some (.bool (decide
         (decodeScalar a = scalarMinInt w true)))),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (sdr_const_prim_ok w (BitVec.ofNat 128 (intWidthHalfModulus w))
            (sdr_half_trunc w))
          (sdr_evalBinOp_eq_min hA))
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    cases hIsMin : decide (decodeScalar a = scalarMinInt w true) with
    | false =>
      have hLNe : decodeScalar a ≠ scalarMinInt w true :=
        of_decide_eq_false hIsMin
      have hFlag : specSignedDivFaultFlag w (decodeScalar a) (decodeScalar b) =
          false := by
        unfold specSignedDivFaultFlag; rw [hZero, hIsMin]; rfl
      rw [hFlag]
      dsimp only [optSintVal]
      let resSv := encodeScalar w true
        (sdrDivRemMath op (decodeScalar a) (decodeScalar b))
      have hResChk : checkValV2 (.scalar resSv) (.int w true) = true :=
        checkValV2_encodeScalar w true _
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.bool false)), .immediate none, .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.bool false)), .immediate none,
         .immediate (some (.scalar resSv))])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok hNotOff
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (sdr_evalBinOp_divRem_ok hOp hA hB hNz
              (fun hc => hLNe hc.1)))
          (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
          rfl
      apply runsV2_step (s' := stdlibState cm 3 2
        [.immediate (some (.optionVal (some (.scalar resSv)))),
         .immediate (some (.scalar a)), .immediate (some (.scalar b)),
         .immediate (some (.bool false)), .immediate (some (.bool false)),
         .immediate none, .immediate (some (.scalar resSv))])
      · exact stdlib_assign_local_ok
          (l1 := [.immediate none, .immediate (some (.scalar a)),
                  .immediate (some (.scalar b)),
                  .immediate (some (.bool false)),
                  .immediate (some (.bool false)), .immediate none,
                  .immediate (some (.scalar resSv))])
          (v := .optionVal (some (.scalar resSv)))
          rfl rfl rfl
          (stdlib_evalRvalueV2_aggregateOption_some_ok (sdr_opt_beq_refl w)
            (sdr_evalOperandToSlotV2_copy_local rfl rfl
              (by cases w <;> rfl))
            (mirTy_int_beq_refl w true) hResChk)
          (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hResChk)
            rfl rfl)
          (by cases w <;> rfl)
      apply runsV2_done
        (out := .returned ⟨.optionVal (some (.scalar resSv)), cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl
    | true =>
      apply runsV2_step (s' := stdlibState cm 2 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.bool true)), .immediate none, .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 2 1
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.bool true)),
         .immediate (some (.bool (decide (decodeScalar b = Neg.neg 1)))),
         .immediate none])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (sdr_const_prim_ok w (truncateBits w (bvOfInt 128 (Neg.neg 1)))
              (sdr_negOne_trunc w))
            (sdr_evalBinOp_eq_negOne hB))
          (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
          rfl
      cases hNegOne : decide (decodeScalar b = Neg.neg 1) with
      | false =>
        have hRNe : decodeScalar b ≠ Neg.neg 1 := of_decide_eq_false hNegOne
        have hFlag : specSignedDivFaultFlag w (decodeScalar a)
            (decodeScalar b) = false := by
          unfold specSignedDivFaultFlag; rw [hZero, hIsMin, hNegOne]; rfl
        rw [hFlag]
        dsimp only [optSintVal]
        let resSv := encodeScalar w true
          (sdrDivRemMath op (decodeScalar a) (decodeScalar b))
        have hResChk : checkValV2 (.scalar resSv) (.int w true) = true :=
          checkValV2_encodeScalar w true _
        apply runsV2_step (s' := stdlibState cm 3 0
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)), .immediate (some (.bool false)),
           .immediate (some (.bool true)), .immediate (some (.bool false)),
           .immediate none])
        · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
        apply runsV2_step (s' := stdlibState cm 3 1
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)), .immediate (some (.bool false)),
           .immediate (some (.bool true)), .immediate (some (.bool false)),
           .immediate (some (.scalar resSv))])
        · exact stdlib_assign_local_ok rfl rfl rfl
            (stdlib_evalRvalueV2_binaryOp_ok hNotOff
              (stdlib_evalPrimitiveOperandV2_copy_local
                rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
              (stdlib_evalPrimitiveOperandV2_copy_local
                rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
              (sdr_evalBinOp_divRem_ok hOp hA hB hNz
                (fun hc => hRNe hc.2)))
            (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
            rfl
        apply runsV2_step (s' := stdlibState cm 3 2
          [.immediate (some (.optionVal (some (.scalar resSv)))),
           .immediate (some (.scalar a)), .immediate (some (.scalar b)),
           .immediate (some (.bool false)), .immediate (some (.bool true)),
           .immediate (some (.bool false)),
           .immediate (some (.scalar resSv))])
        · exact stdlib_assign_local_ok
            (l1 := [.immediate none, .immediate (some (.scalar a)),
                    .immediate (some (.scalar b)),
                    .immediate (some (.bool false)),
                    .immediate (some (.bool true)),
                    .immediate (some (.bool false)),
                    .immediate (some (.scalar resSv))])
            (v := .optionVal (some (.scalar resSv)))
            rfl rfl rfl
            (stdlib_evalRvalueV2_aggregateOption_some_ok (sdr_opt_beq_refl w)
              (sdr_evalOperandToSlotV2_copy_local rfl rfl
                (by cases w <;> rfl))
              (mirTy_int_beq_refl w true) hResChk)
            (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hResChk)
              rfl rfl)
            (by cases w <;> rfl)
        apply runsV2_done
          (out := .returned ⟨.optionVal (some (.scalar resSv)), cm⟩)
        · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by cases w <;> rfl)
        · rfl
      | true =>
        have hFlag : specSignedDivFaultFlag w (decodeScalar a)
            (decodeScalar b) = true := by
          unfold specSignedDivFaultFlag; rw [hZero, hIsMin, hNegOne]; rfl
        rw [hFlag]
        dsimp only [optSintVal]
        apply runsV2_step (s' := stdlibState cm 4 0
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)), .immediate (some (.bool false)),
           .immediate (some (.bool true)), .immediate (some (.bool true)),
           .immediate none])
        · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
        apply runsV2_step (s' := stdlibState cm 4 1
          [.immediate (some (.optionVal none)), .immediate (some (.scalar a)),
           .immediate (some (.scalar b)), .immediate (some (.bool false)),
           .immediate (some (.bool true)), .immediate (some (.bool true)),
           .immediate none])
        · exact stdlib_assign_local_ok
            (l1 := [.immediate none, .immediate (some (.scalar a)),
                    .immediate (some (.scalar b)),
                    .immediate (some (.bool false)),
                    .immediate (some (.bool true)),
                    .immediate (some (.bool true)), .immediate none])
            (v := .optionVal none)
            rfl rfl rfl
            (stdlib_evalRvalueV2_aggregateOption_none_ok (sdr_opt_beq_refl w))
            (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
            rfl
        apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
        · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by cases w <;> rfl)
        · rfl

/-- Total `iN::checked_div` Profile v2 contract across all six widths. -/
theorem sintCheckedDiv_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintCheckedDivBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optSintVal w (specSignedCheckedDiv w (decodeScalar a)
        (decodeScalar b))) :=
  sdr_checkedDivRem_exec "anneal::stdlib_model::signed_div_rem::checked_div"
    (Or.inl rfl) w cm a b hCM hA hB

/-- Total `iN::checked_rem` Profile v2 contract across all six widths. -/
theorem sintCheckedRem_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true) :
    PureStdlibResultV2 (sintCheckedRemBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optSintVal w (specSignedCheckedRem w (decodeScalar a)
        (decodeScalar b))) :=
  sdr_checkedDivRem_exec "anneal::stdlib_model::signed_div_rem::checked_rem"
    (Or.inr rfl) w cm a b hCM hA hB

private theorem sdr_guardedDivRem_exec (id : String) {op : BinOp}
    (hOp : op = .div ∨ op = .rem) (ovfConst : IntWidth → Operand)
    (ovfInt : IntWidth → Int) (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true)
    (hNz : decodeScalar b ≠ 0)
    (hOvfSlot :
      evalOperandToSlotV2
          (sintGuardedDivRemBody id op ovfConst w).locals
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)), .immediate (some (.bool true)),
           .immediate (some (.bool true))]
          (entryMemoryWithCaller cm) (ovfConst w) =
        .ok (.int w true, some (.scalar (encodeScalar w true (ovfInt w))),
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)), .immediate (some (.bool true)),
           .immediate (some (.bool true))], entryMemoryWithCaller cm))
    (hOvfHaz : checkAssignCopyHazardV2
      (sintGuardedDivRemBody id op ovfConst w).locals
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate (some (.bool true))]
      (entryMemoryWithCaller cm) (.local 0) (.int w true)
      (.use (ovfConst w)) = .ok ()) :
    PureStdlibResultV2 (sintGuardedDivRemBody id op ovfConst w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (if decide (decodeScalar a = scalarMinInt w true) &&
            decide (decodeScalar b = Neg.neg 1) then
          ovfInt w
        else sdrDivRemMath op (decodeScalar a) (decodeScalar b)))) := by
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; exact (fun hc => by cases hc)
    | inr h => rw [h]; exact (fun hc => by cases hc)
  have hInit : initStateV2
      (stdlibProg (sintGuardedDivRemBody id op ovfConst w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
        [.int w true, .int w true] = true := by
      change checkVal (.scalar a) (.int w true) &&
        (checkVal (.scalar b) (.int w true) && true) = true
      rw [hA, hB]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool (decide (decodeScalar a = scalarMinInt w true)))),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (sdr_const_prim_ok w (BitVec.ofNat 128 (intWidthHalfModulus w))
          (sdr_half_trunc w))
        (sdr_evalBinOp_eq_min hA))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  cases hIsMin : decide (decodeScalar a = scalarMinInt w true) with
  | false =>
    have hLNe : decodeScalar a ≠ scalarMinInt w true :=
      of_decide_eq_false hIsMin
    dsimp only
    let resSv := encodeScalar w true
      (sdrDivRemMath op (decodeScalar a) (decodeScalar b))
    have hResChk : checkValV2 (.scalar resSv) (.int w true) = true :=
      checkValV2_encodeScalar w true _
    apply runsV2_step (s' := stdlibState cm 3 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 3 1
      [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok hNotOff
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (sdr_evalBinOp_divRem_ok hOp hA hB hNz (fun hc => hLNe hc.1)))
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate (some (.bool (decide (decodeScalar b = Neg.neg 1))))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (sdr_const_prim_ok w (truncateBits w (bvOfInt 128 (Neg.neg 1)))
            (sdr_negOne_trunc w))
          (sdr_evalBinOp_eq_negOne hB))
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    cases hNegOne : decide (decodeScalar b = Neg.neg 1) with
    | false =>
      have hRNe : decodeScalar b ≠ Neg.neg 1 := of_decide_eq_false hNegOne
      dsimp only
      let resSv := encodeScalar w true
        (sdrDivRemMath op (decodeScalar a) (decodeScalar b))
      have hResChk : checkValV2 (.scalar resSv) (.int w true) = true :=
        checkValV2_encodeScalar w true _
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool true)),
         .immediate (some (.bool false))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool true)),
         .immediate (some (.bool false))])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok hNotOff
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (sdr_evalBinOp_divRem_ok hOp hA hB hNz (fun hc => hRNe hc.2)))
          (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
          rfl
      apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl
    | true =>
      dsimp only
      let ovfSv := encodeScalar w true (ovfInt w)
      have hOvfChk : checkValV2 (.scalar ovfSv) (.int w true) = true :=
        checkValV2_encodeScalar w true _
      apply runsV2_step (s' := stdlibState cm 2 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool true)),
         .immediate (some (.bool true))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 2 1
        [.immediate (some (.scalar ovfSv)), .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool true)),
         .immediate (some (.bool true))])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok hOvfSlot (mirTy_int_beq_refl w true))
          (stdlib_writePlaceDestV2_local_imm hOvfChk rfl rfl)
          hOvfHaz
      apply runsV2_done (out := .returned ⟨.scalar ovfSv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl

/-- `iN::saturating_div` Profile v2 contract when `rhs ≠ 0`. -/
theorem sintSaturatingDiv_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true)
    (hNz : decodeScalar b ≠ 0) :
    PureStdlibResultV2 (sintSaturatingDivBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSignedSaturatingDiv w (decodeScalar a) (decodeScalar b)))) := by
  have hOvf := sdr_const_slot_ok
    (bodyLocals := (sintSaturatingDivBody w).locals)
    (locs := [.immediate none, .immediate (some (.scalar a)),
      .immediate (some (.scalar b)), .immediate (some (.bool true)),
      .immediate (some (.bool true))])
    (cm := cm) w (BitVec.ofNat 128 (intWidthHalfModulus w - 1))
    (sdr_halfSub1_trunc w)
  exact sdr_guardedDivRem_exec
    "anneal::stdlib_model::signed_div_rem::saturating_div"
    (Or.inl rfl) sdrMaxConst (fun w' => scalarMaxInt w' true)
    w cm a b hCM hA hB hNz
    (by rw [sdr_encodeScalar_halfSub1_eq w]; exact hOvf) rfl

/-- `iN::wrapping_div` Profile v2 contract when `rhs ≠ 0`. -/
theorem sintWrappingDiv_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true)
    (hNz : decodeScalar b ≠ 0) :
    PureStdlibResultV2 (sintWrappingDivBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSignedWrappingDiv w (decodeScalar a) (decodeScalar b)))) := by
  have hOvf := sdr_const_slot_ok
    (bodyLocals := (sintWrappingDivBody w).locals)
    (locs := [.immediate none, .immediate (some (.scalar a)),
      .immediate (some (.scalar b)), .immediate (some (.bool true)),
      .immediate (some (.bool true))])
    (cm := cm) w (BitVec.ofNat 128 (intWidthHalfModulus w))
    (sdr_half_trunc w)
  exact sdr_guardedDivRem_exec
    "anneal::stdlib_model::signed_div_rem::wrapping_div"
    (Or.inl rfl) sdrMinConst (fun w' => scalarMinInt w' true)
    w cm a b hCM hA hB hNz
    (by rw [sdr_encodeScalar_half_eq w]; exact hOvf) rfl

/-- `iN::wrapping_rem` Profile v2 contract when `rhs ≠ 0`. -/
theorem sintWrappingRem_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true)
    (hNz : decodeScalar b ≠ 0) :
    PureStdlibResultV2 (sintWrappingRemBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSignedWrappingRem w (decodeScalar a) (decodeScalar b)))) := by
  have hOvf := sdr_const_slot_ok
    (bodyLocals := (sintWrappingRemBody w).locals)
    (locs := [.immediate none, .immediate (some (.scalar a)),
      .immediate (some (.scalar b)), .immediate (some (.bool true)),
      .immediate (some (.bool true))])
    (cm := cm) w 0 (sdr_zero_trunc w)
  exact sdr_guardedDivRem_exec
    "anneal::stdlib_model::signed_div_rem::wrapping_rem"
    (Or.inr rfl) sdrZeroConst (fun _ => 0)
    w cm a b hCM hA hB hNz
    (by rw [sdr_encodeScalar_zero_eq w]; exact hOvf) rfl

private theorem sdr_evalStepV2_assign_local_err {body : Body} {bb : BasicBlock}
    {b i : Nat} {l : List LocalSlot} {cm : CallerMemory}
    {lid : LocalId} {rv : Rvalue} {ty : MirTy} {k : FaultKind}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign ⟨lid, []⟩ rv))
    (hTy : placeStaticTyV2 body.locals ⟨lid, []⟩ = some ty)
    (hRv : evalRvalueV2 body.locals l (entryMemoryWithCaller cm) ty rv =
      .error k) :
    evalStepV2 (stdlibProg body) (stdlibState cm b i l) = .fault k := by
  have hS := evalStepV2_stmt (p := stdlibProg body) (body := body)
    (defId := 0) (b := b) (i := i) (locals := l) (cm := cm)
    (m := entryMemoryWithCaller cm) rfl hBB hStmt
  change evalStepV2 (stdlibProg body) (stdlibState cm b i l) =
    evalStatementV2 body (frameV2 0 b i l) (entryMemoryWithCaller cm) cm
      (.assign ⟨lid, []⟩ rv) at hS
  rw [hS]
  unfold evalStatementV2
  dsimp only
  rw [hTy]
  dsimp only
  have hRes : resolvePlaceDestV2 body.locals l (entryMemoryWithCaller cm)
      ⟨lid, []⟩ ty = .ok (.local lid) := rfl
  rw [hRes]
  dsimp only
  rw [hRv]

private theorem sdr_guardedDivRem_zero_faults (id : String) {op : BinOp}
    (hOp : op = .div ∨ op = .rem) (ovfConst : IntWidth → Operand)
    (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true)
    (hZ : decodeScalar b = 0) :
    ReachesResultV2 (stdlibProg (sintGuardedDivRemBody id op ovfConst w))
      { args := [.scalar a, .scalar b], callerMem := cm } (.fault .undefined) ∧
    ∀ res, ¬ PureStdlibResultV2 (sintGuardedDivRemBody id op ovfConst w)
      { args := [.scalar a, .scalar b], callerMem := cm } res := by
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; exact (fun hc => by cases hc)
    | inr h => rw [h]; exact (fun hc => by cases hc)
  have hInit : initStateV2
      (stdlibProg (sintGuardedDivRemBody id op ovfConst w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
        [.int w true, .int w true] = true := by
      change checkVal (.scalar a) (.int w true) &&
        (checkVal (.scalar b) (.int w true) && true) = true
      rw [hA, hB]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  let p := stdlibProg (sintGuardedDivRemBody id op ovfConst w)
  let s0 := stdlibState cm 0 0
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate none, .immediate none]
  let s1 := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool (decide
       (decodeScalar a = scalarMinInt w true)))),
     .immediate none]
  have hStep01 : evalStepV2 p s0 = .step s1 :=
    stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (sdr_const_prim_ok w (BitVec.ofNat 128 (intWidthHalfModulus w))
          (sdr_half_trunc w))
        (sdr_evalBinOp_eq_min hA))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  have hReach01 : ReachesV2 p s0 s1 :=
    ReachesV2.tail (ReachesV2.refl s0) ⟨0, rfl, hStep01⟩
  let s3Locs : List LocalSlot :=
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool (decide
       (decodeScalar a = scalarMinInt w true)))),
     .immediate (if decide (decodeScalar a = scalarMinInt w true) then
       some (.bool false) else none)]
  have hFault3 : evalStepV2 p (stdlibState cm 3 0 s3Locs) =
      .fault .undefined := by
    have hFail :
        evalRvalueV2
            (sintGuardedDivRemBody id op ovfConst w).locals
            s3Locs (entryMemoryWithCaller cm) (.int w true)
            (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)) =
          .error .undefined := by
      cases op <;> (first
        | exact False.elim (hNotOff rfl)
        | (unfold evalRvalueV2; dsimp only;
           rw [stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
                 (by cases w <;> rfl) (by cases w <;> rfl)];
           dsimp only;
           rw [stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
                 (by cases w <;> rfl) (by cases w <;> rfl)];
           dsimp only;
           rw [sdr_evalBinOp_divRem_zero_ub hOp hA hB hZ]))
    exact sdr_evalStepV2_assign_local_err rfl rfl rfl hFail
  have hReach3 : ReachesV2 p s0 (stdlibState cm 3 0 s3Locs) := by
    cases hIsMin : decide (decodeScalar a = scalarMinInt w true) with
    | false =>
      have hStep13 : evalStepV2 p s1 = .step (stdlibState cm 3 0 s3Locs) := by
        dsimp only [s1, s3Locs]
        rw [hIsMin]
        exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      exact ReachesV2.tail hReach01 ⟨0, rfl, hStep13⟩
    | true =>
      have hRNeNegOne : decodeScalar b ≠ Neg.neg 1 := by
        rw [hZ]; intro hc; cases hc
      have hNegF : decide (decodeScalar b = Neg.neg 1) = false :=
        decide_eq_false hRNeNegOne
      let s10 := stdlibState cm 1 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool true)),
         .immediate none]
      let s11 := stdlibState cm 1 1
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool true)),
         .immediate (some (.bool false))]
      have hStep1_10 : evalStepV2 p s1 = .step s10 := by
        dsimp only [s1, s10]
        rw [hIsMin]
        exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      have hStep10_11 : evalStepV2 p s10 = .step s11 := by
        dsimp only [s10, s11]
        rw [← hNegF]
        exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (sdr_const_prim_ok w (truncateBits w (bvOfInt 128 (Neg.neg 1)))
              (sdr_negOne_trunc w))
            (sdr_evalBinOp_eq_negOne hB))
          (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
          rfl
      have hStep11_3 : evalStepV2 p s11 =
          .step (stdlibState cm 3 0 s3Locs) := by
        dsimp only [s11, s3Locs]
        rw [hIsMin]
        exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      exact ReachesV2.tail
        (ReachesV2.tail
          (ReachesV2.tail hReach01 ⟨0, rfl, hStep1_10⟩)
          ⟨0, rfl, hStep10_11⟩)
        ⟨0, rfl, hStep11_3⟩
  have hReachFault :
      ReachesResultV2 p { args := [.scalar a, .scalar b], callerMem := cm }
        (.fault .undefined) := by
    unfold ReachesResultV2
    rw [hInit]
    exact ⟨stdlibState cm 3 0 s3Locs, hReach3, 0, rfl, hFault3⟩
  exact ⟨hReachFault, fun res hRes => hRes.1.2 .undefined hReachFault⟩

/-- Fail-closed `rhs = 0` witness: in Rust `iN::saturating_div(a, 0)` panics;
this unguarded MIR model omits the panic `Assert` and reaches
`.fault .undefined`, so it cannot satisfy `PureStdlibResultV2`. -/
theorem sintSaturatingDiv_zero_undefined (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true)
    (hZ : decodeScalar b = 0) :
    ReachesResultV2 (stdlibProg (sintSaturatingDivBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } (.fault .undefined) ∧
    ∀ res, ¬ PureStdlibResultV2 (sintSaturatingDivBody w)
      { args := [.scalar a, .scalar b], callerMem := cm } res :=
  sdr_guardedDivRem_zero_faults
    "anneal::stdlib_model::signed_div_rem::saturating_div"
    (Or.inl rfl) sdrMaxConst w cm a b hCM hA hB hZ

/-- Fail-closed `rhs = 0` witness: in Rust `iN::wrapping_div(a, 0)` panics;
this unguarded MIR model omits the panic `Assert` and reaches
`.fault .undefined`, so it cannot satisfy `PureStdlibResultV2`. -/
theorem sintWrappingDiv_zero_undefined (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true)
    (hZ : decodeScalar b = 0) :
    ReachesResultV2 (stdlibProg (sintWrappingDivBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } (.fault .undefined) ∧
    ∀ res, ¬ PureStdlibResultV2 (sintWrappingDivBody w)
      { args := [.scalar a, .scalar b], callerMem := cm } res :=
  sdr_guardedDivRem_zero_faults
    "anneal::stdlib_model::signed_div_rem::wrapping_div"
    (Or.inl rfl) sdrMinConst w cm a b hCM hA hB hZ

/-- Fail-closed `rhs = 0` witness: in Rust `iN::wrapping_rem(a, 0)` panics;
this unguarded MIR model omits the panic `Assert` and reaches
`.fault .undefined`, so it cannot satisfy `PureStdlibResultV2`. -/
theorem sintWrappingRem_zero_undefined (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int w true) = true)
    (hZ : decodeScalar b = 0) :
    ReachesResultV2 (stdlibProg (sintWrappingRemBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } (.fault .undefined) ∧
    ∀ res, ¬ PureStdlibResultV2 (sintWrappingRemBody w)
      { args := [.scalar a, .scalar b], callerMem := cm } res :=
  sdr_guardedDivRem_zero_faults
    "anneal::stdlib_model::signed_div_rem::wrapping_rem"
    (Or.inr rfl) sdrZeroConst w cm a b hCM hA hB hZ

/-! ## Local Concrete `i8` Boundary Canaries -/

/-- Concrete `i8` canary: `i8::MIN.checked_div(-1) = None`. -/
theorem sintCheckedDiv_i8_min_neg_one_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintCheckedDivBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 128)),
                 .scalar (encodeScalar .i8 true (Neg.neg 1))],
        callerMem := cm }
      (.optionVal none) := by
  have hExec := sintCheckedDiv_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 128))
    (encodeScalar .i8 true (Neg.neg 1)) hCM
    (checkValV2_encodeScalar .i8 true _)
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
  exact hExec

/-- Concrete `i8` canary: `(-17i8).checked_rem(5) = Some(-2i8)`. -/
theorem sintCheckedRem_i8_neg17_5_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintCheckedRemBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 17)),
                 .scalar (encodeScalar .i8 true 5)],
        callerMem := cm }
      (.optionVal (some (.scalar (encodeScalar .i8 true (Neg.neg 2))))) := by
  have hExec := sintCheckedRem_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 17)) (encodeScalar .i8 true 5) hCM
    (checkValV2_encodeScalar .i8 true _)
    (checkValV2_encodeScalar .i8 true _)
  have hDec1 : decodeScalar (encodeScalar .i8 true (Neg.neg 17)) =
      Neg.neg 17 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, int_negSucc_lt_ofNat 16 128⟩
    change Int.negSucc 127 ≤ Int.negSucc 16
    exact (int_negSucc_le_negSucc_iff 127 16).mpr (Nat.le_of_ble_eq_true rfl)
  have hDec2 : decodeScalar (encodeScalar .i8 true 5) = 5 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, (int_ofNat_lt_iff 5 128).mpr (Nat.le_of_ble_eq_true rfl)⟩
    change Int.negSucc 127 ≤ Int.ofNat 5
    exact int_negSucc_le_ofNat 127 5
  rw [hDec1, hDec2] at hExec
  exact hExec

/-- Concrete `i8` canary: `i8::MIN.saturating_div(-1) = i8::MAX`. -/
theorem sintSaturatingDiv_i8_min_neg_one_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintSaturatingDivBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 128)),
                 .scalar (encodeScalar .i8 true (Neg.neg 1))],
        callerMem := cm }
      (.scalar (encodeScalar .i8 true 127)) := by
  have hDec2 : decodeScalar (encodeScalar .i8 true (Neg.neg 1)) =
      Neg.neg 1 := by
    rw [decodeScalar_encodeScalar]
    apply specWrapInt_eq_self_of_inBounds
    refine ⟨?_, int_negSucc_lt_ofNat 0 128⟩
    change Int.negSucc 127 ≤ Int.negSucc 0
    exact (int_negSucc_le_negSucc_iff 127 0).mpr (Nat.le_of_ble_eq_true rfl)
  have hNz : decodeScalar (encodeScalar .i8 true (Neg.neg 1)) ≠ 0 := by
    rw [hDec2]; intro hc; cases hc
  have hExec := sintSaturatingDiv_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 128))
    (encodeScalar .i8 true (Neg.neg 1)) hCM
    (checkValV2_encodeScalar .i8 true _)
    (checkValV2_encodeScalar .i8 true _) hNz
  have hDec1 : decodeScalar (encodeScalar .i8 true (Neg.neg 128)) =
      Neg.neg 128 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min .i8 true)
  rw [hDec1, hDec2] at hExec
  exact hExec

end Anneal.Stdlib.SignedDivRem

end
