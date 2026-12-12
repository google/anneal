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

namespace Anneal.Stdlib.SignedUnary

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.SysrootNum

/-!
# Verified Signed Unary Arithmetic (`Anneal.Stdlib.SignedUnary`)

Pure mathematical specifications, boundary laws, static admission proofs
(`BodyStaticAdmittedV2`), and zero-`CoreCallOp` Profile v2 MIR models covering
unary signed integer operations across all six widths (`i8`, `i16`, `i32`,
`i64`, `i128`, `isize`):
- `iN::wrapping_neg` / `iN::wrapping_abs`
- `iN::checked_neg` / `iN::checked_abs`
- `iN::saturating_neg` / `iN::saturating_abs`
- `iN::unsigned_abs` (`wrapping_abs(x) as uN`, exact `[0, 2^(bits-1)]` range)

Every MIR model uses only primitive unary negation (`UnOp.neg`), comparisons
(`BinOp.lt`, `BinOp.eq`), `SwitchInt`, `Rvalue.cast .intToInt`, and
`Rvalue.aggregateOption` with zero trusted `CoreCallOp` axioms.

Gap & Standalone Scope: all operational MIR bodies in this module use synthetic
`anneal::stdlib_model::signed_unary::*` identities and by-value signatures
rather than captured sysroot `core::num` MIR; automated bridging to captured
sysroot `core` bodies remains separate from this library. Intentionally
excluded from `Anneal.Stdlib` and `Anneal.Stdlib.Canaries` (concrete `i8`
boundary witnesses live locally below) so parallel `Anneal.Stdlib.*` PRs merge
without shared-file conflicts prior to consolidated umbrella wiring.
-/

/-! ## Pure Mathematical Specifications & Algebraic Laws -/

/-- Exact signed overflow predicate at width `w`: `true` iff `x : Int` lies
outside `[-2^(bits-1), 2^(bits-1))`. -/
@[expose] def specSignedOverflowFlag (w : IntWidth) (x : Int) : Bool :=
  decide (x < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
    x ≥ Int.ofNat (intWidthHalfModulus w))

/-- Pure specification of `iN::wrapping_neg(x)` at width `w`. -/
@[expose] noncomputable def specSignedWrappingNeg (w : IntWidth)
    (x : Int) : Int :=
  specWrapInt w true (Neg.neg x)

/-- Pure specification of `iN::wrapping_abs(x)` at width `w`. -/
@[expose] noncomputable def specSignedWrappingAbs (w : IntWidth)
    (x : Int) : Int :=
  specWrapInt w true (Int.ofNat x.natAbs)

/-- Pure specification of `iN::checked_neg(x)` returning `none` iff
`-x` overflows `iN`. -/
@[expose] def specSignedCheckedNeg (w : IntWidth) (x : Int) : Option Int :=
  if specSignedOverflowFlag w (Neg.neg x) then none else some (Neg.neg x)

/-- Pure specification of `iN::checked_abs(x)` returning `none` iff
`|x|` overflows `iN`. -/
@[expose] def specSignedCheckedAbs (w : IntWidth) (x : Int) : Option Int :=
  if specSignedOverflowFlag w (Int.ofNat x.natAbs) then none
  else some (Int.ofNat x.natAbs)

/-- Pure specification of `iN::saturating_neg(x)` clamping overflow (`iN::MIN`)
to `iN::MAX`. -/
@[expose] noncomputable def specSignedSaturatingNeg (w : IntWidth)
    (x : Int) : Int :=
  if specSignedOverflowFlag w (Neg.neg x) then scalarMaxInt w true
  else Neg.neg x

/-- Pure specification of `iN::saturating_abs(x)` clamping overflow (`iN::MIN`)
to `iN::MAX`. -/
@[expose] noncomputable def specSignedSaturatingAbs (w : IntWidth)
    (x : Int) : Int :=
  if specSignedOverflowFlag w (Int.ofNat x.natAbs) then scalarMaxInt w true
  else Int.ofNat x.natAbs

/-- Pure specification of `iN::unsigned_abs(x)` over `Nat`: `x.natAbs`
wrapped to `uN` (exact for all representable `iN` inputs). -/
@[expose] noncomputable def specSignedUnsignedAbs (w : IntWidth)
    (x : Int) : Nat :=
  Nat.mod x.natAbs (uintMod w)

/-- Encode an optional signed `Int` at width `w` as Profile v2
`Option<iN>`. -/
@[expose] noncomputable def optSintVal (w : IntWidth) : Option Int → Val
  | none => .optionVal none
  | some x => .optionVal (some (.scalar (encodeScalar w true x)))

private theorem su_bool_beq_refl (b : Bool) : (b == b) = true := by
  cases b <;> rfl

private theorem su_same_sint_guard_false (w : IntWidth) :
    (!(IntWidth.beq w w && (true == true))) = false := by
  rw [stdlib_intWidth_beq_refl w]
  rfl

private theorem su_opt_beq_refl (w : IntWidth) :
    MirTy.beq (.option (.int w true)) (.option (.int w true)) = true := by
  cases w <;> rfl

private theorem su_neg_half_eq_negSucc (w : IntWidth) :
    Neg.neg (Int.ofNat (intWidthHalfModulus w)) =
      Int.negSucc (intWidthHalfModulus w - 1) := by
  have hPos := intWidthHalfModulus_pos w
  cases hH : intWidthHalfModulus w with
  | zero => rw [hH] at hPos; exact False.elim (Nat.lt_irrefl 0 hPos)
  | succ k => rfl

private theorem su_int_not_le_of_lt {a b : Int} (h : a < b) : ¬ (b ≤ a) :=
  fun hLe => int_not_lt_of_ge hLe h

private theorem su_int_le_of_not_lt {a b : Int} (h : ¬ a < b) : b ≤ a := by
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

private theorem su_abs_eq_of_ge_zero {x : Int} (h : 0 ≤ x) :
    Int.ofNat x.natAbs = x := by
  cases x with
  | ofNat n => rfl
  | negSucc m => exact False.elim (int_not_ofNat_le_negSucc 0 m h)

private theorem su_abs_eq_neg_of_lt_zero {x : Int} (h : x < 0) :
    Int.ofNat x.natAbs = Neg.neg x := by
  cases x with
  | ofNat n => exact False.elim (int_not_lt_of_ge (int_ofNat_zero_le n) h)
  | negSucc m => rfl

private theorem su_bv_ofNat_toNat {w : Nat} (a : BitVec w) :
    BitVec.ofNat w a.toNat = a := by
  apply bitVec_eq_of_toNat_eq
  exact Nat.mod_eq_of_lt (bv_toNat_lt a)

private theorem su_scalar_eq_of_width_signed_toNat {a b : ScalarVal}
    (hW : a.width = b.width) (hS : a.signed = b.signed)
    (hN : a.bits.toNat = b.bits.toNat) : a = b := by
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at hW hS hN
      subst hW
      subst hS
      exact congrArg (fun bv => ScalarVal.mk wa sa bv)
        (bitVec_eq_of_toNat_eq hN)

private theorem su_checkVal_sint_meta {w : IntWidth} {sv : ScalarVal}
    (h : checkVal (.scalar sv) (.int w true) = true) :
    sv.width = w ∧ sv.signed = true := by
  let ⟨bits, hEq, _⟩ := checkVal_int_iff.mp h
  injection hEq with hSv
  subst hSv
  exact ⟨rfl, rfl⟩

private theorem su_half_sub_cancel (w : IntWidth) :
    uintMod w - intWidthHalfModulus w = intWidthHalfModulus w := by
  change intWidthModulus w - intWidthHalfModulus w = intWidthHalfModulus w
  rw [intWidthModulus_eq_half_add_half w, Nat.add_sub_cancel]

private theorem su_zeroConst_decode (w : IntWidth) :
    decodeScalar ⟨w, true, truncateBits w (0 : BitVec 128)⟩ = 0 := by
  cases w <;> rfl

private theorem su_encodeScalar_half_eq (w : IntWidth) :
    encodeScalar w true (scalarMinInt w true) =
      ⟨w, true, truncateBits w (BitVec.ofNat 128 (intWidthHalfModulus w))⟩ := by
  cases w <;> rfl

private theorem su_encodeScalar_specWrapInt (w : IntWidth) (s : Bool)
    (x : Int) :
    encodeScalar w s (specWrapInt w s x) = encodeScalar w s x := by
  have hDec := decodeScalar_encodeScalar w s x
  have hChk : checkValV2 (.scalar (encodeScalar w s x)) (.int w s) = true :=
    checkValV2_encodeScalar w s x
  have hRound := encodeScalar_decodeScalar hChk
  rw [hDec] at hRound
  exact hRound

private theorem su_evalOperandToSlotV2_copy_local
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

theorem specSignedOverflowFlag_eq_true_iff (w : IntWidth) (x : Int) :
    specSignedOverflowFlag w x = true ↔ ¬ scalarInBounds w true x := by
  unfold specSignedOverflowFlag scalarInBounds scalarMinInt scalarUpperBoundInt
  constructor
  · intro hFlag hIn
    have hOr : x < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
        Int.ofNat (intWidthHalfModulus w) ≤ x := of_decide_eq_true hFlag
    cases hOr with
    | inl hLt => exact su_int_not_le_of_lt hLt hIn.1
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
          su_int_le_of_not_lt (of_decide_eq_false hLo)
        have h2 : x < Int.ofNat (intWidthHalfModulus w) := by
          have hNotGe := of_decide_eq_false hHi
          cases hLt : decide (x < Int.ofNat (intWidthHalfModulus w)) with
          | true => exact of_decide_eq_true hLt
          | false =>
            exact False.elim (hNotGe
              (su_int_le_of_not_lt (of_decide_eq_false hLt)))
        exact False.elim (hNotIn ⟨h1, h2⟩)

private theorem su_scalarInBounds_of_overflowFlag_false {w : IntWidth}
    {x : Int} (h : specSignedOverflowFlag w x = false) :
    scalarInBounds w true x := by
  have hNotOr : ¬ (x < Neg.neg (Int.ofNat (intWidthHalfModulus w)) ∨
      x ≥ Int.ofNat (intWidthHalfModulus w)) := of_decide_eq_false h
  exact ⟨su_int_le_of_not_lt (fun hLt => hNotOr (Or.inl hLt)),
    by
      cases hLt : decide (x < Int.ofNat (intWidthHalfModulus w)) with
      | true => exact of_decide_eq_true hLt
      | false =>
        exact False.elim (hNotOr
          (Or.inr (su_int_le_of_not_lt (of_decide_eq_false hLt))))⟩

private theorem su_neg_inBounds_iff_ne_min {w : IntWidth} {x : Int}
    (hx : scalarInBounds w true x) :
    scalarInBounds w true (Neg.neg x) ↔ x ≠ scalarMinInt w true := by
  cases x with
  | ofNat n =>
    have hNegLtZero : Neg.neg (Int.ofNat n) ≤ 0 := by
      cases n with
      | zero => exact int_le_refl 0
      | succ k => exact int_negSucc_le_ofNat k 0
    have hNegUpper :
        Neg.neg (Int.ofNat n) < Int.ofNat (intWidthHalfModulus w) :=
      int_lt_of_le_of_lt hNegLtZero
        ((int_ofNat_lt_iff 0 (intWidthHalfModulus w)).mpr
          (intWidthHalfModulus_pos w))
    have hLtHalf : n < intWidthHalfModulus w :=
      (int_ofNat_lt_iff n (intWidthHalfModulus w)).mp hx.2
    have hMinLtNeg : Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤
        Neg.neg (Int.ofNat n) := by
      rw [su_neg_half_eq_negSucc w]
      cases n with
      | zero => exact int_negSucc_le_ofNat _ 0
      | succ k =>
        exact (int_negSucc_le_negSucc_iff _ k).mpr
          (Nat.le_sub_one_of_lt (Nat.lt_trans (Nat.lt_succ_self k) hLtHalf))
    have hNeMin : Int.ofNat n ≠ scalarMinInt w true := by
      intro hEq
      change Int.ofNat n = Neg.neg (Int.ofNat (intWidthHalfModulus w)) at hEq
      rw [su_neg_half_eq_negSucc w] at hEq
      cases hEq
    exact ⟨fun _ => hNeMin, fun _ => ⟨hMinLtNeg, hNegUpper⟩⟩
  | negSucc m =>
    have hNegHalf : scalarMinInt w true =
        Int.negSucc (intWidthHalfModulus w - 1) :=
      su_neg_half_eq_negSucc w
    have hLePred : m ≤ intWidthHalfModulus w - 1 := by
      have h1 := hx.1
      change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ Int.negSucc m at h1
      rw [su_neg_half_eq_negSucc w] at h1
      exact (int_negSucc_le_negSucc_iff _ _).mp h1
    change scalarInBounds w true (Int.ofNat (m + 1)) ↔
      Int.negSucc m ≠ scalarMinInt w true
    rw [hNegHalf]
    constructor
    · intro hIn hEq
      injection hEq with hM
      rw [hM, Nat.sub_add_cancel (intWidthHalfModulus_pos w)] at hIn
      exact int_not_lt_of_ge (int_le_refl _) hIn.2
    · intro hNe
      have hNeM : m ≠ intWidthHalfModulus w - 1 := by
        intro hEq
        exact hNe (congrArg Int.negSucc hEq)
      have hLtPred : m < intWidthHalfModulus w - 1 :=
        Nat.lt_of_le_of_ne hLePred hNeM
      have hSuccLt : m + 1 < intWidthHalfModulus w := by
        have h := Nat.add_lt_add_right hLtPred 1
        rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w)] at h
        exact h
      refine ⟨?_, (int_ofNat_lt_iff _ _).mpr hSuccLt⟩
      change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ Int.ofNat (m + 1)
      rw [su_neg_half_eq_negSucc w]
      exact int_negSucc_le_ofNat _ _

private theorem su_abs_inBounds_iff_ne_min {w : IntWidth} {x : Int}
    (hx : scalarInBounds w true x) :
    scalarInBounds w true (Int.ofNat x.natAbs) ↔ x ≠ scalarMinInt w true := by
  cases hLt : decide (x < 0) with
  | true =>
    rw [su_abs_eq_neg_of_lt_zero (of_decide_eq_true hLt)]
    exact su_neg_inBounds_iff_ne_min hx
  | false =>
    have hGe : 0 ≤ x := su_int_le_of_not_lt (of_decide_eq_false hLt)
    rw [su_abs_eq_of_ge_zero hGe]
    have hNe : x ≠ scalarMinInt w true := by
      intro hEq
      have hMinLt : scalarMinInt w true < 0 := by
        change Neg.neg (Int.ofNat (intWidthHalfModulus w)) < 0
        rw [su_neg_half_eq_negSucc w]
        exact int_negSucc_lt_ofNat _ 0
      rw [hEq] at hGe
      exact su_int_not_le_of_lt hMinLt hGe
    exact ⟨fun _ => hNe, fun _ => hx⟩

private theorem su_neg_overflow_flag_eq_decide_min {w : IntWidth} {x : Int}
    (hx : scalarInBounds w true x) :
    specSignedOverflowFlag w (Neg.neg x) =
      decide (x = scalarMinInt w true) := by
  cases hOvf : specSignedOverflowFlag w (Neg.neg x) with
  | true =>
    have hNotIn : ¬ scalarInBounds w true (Neg.neg x) :=
      (specSignedOverflowFlag_eq_true_iff w _).mp hOvf
    have hEqMin : x = scalarMinInt w true := by
      cases hEq : decide (x = scalarMinInt w true) with
      | true => exact of_decide_eq_true hEq
      | false =>
        exact False.elim (hNotIn
          ((su_neg_inBounds_iff_ne_min hx).mpr (of_decide_eq_false hEq)))
    exact Eq.symm (decide_eq_true hEqMin)
  | false =>
    have hIn : scalarInBounds w true (Neg.neg x) :=
      su_scalarInBounds_of_overflowFlag_false hOvf
    have hNeMin : x ≠ scalarMinInt w true :=
      (su_neg_inBounds_iff_ne_min hx).mp hIn
    exact Eq.symm (decide_eq_false hNeMin)

private theorem su_abs_overflow_flag_eq_decide_min {w : IntWidth} {x : Int}
    (hx : scalarInBounds w true x) :
    specSignedOverflowFlag w (Int.ofNat x.natAbs) =
      decide (x = scalarMinInt w true) := by
  cases hOvf : specSignedOverflowFlag w (Int.ofNat x.natAbs) with
  | true =>
    have hNotIn : ¬ scalarInBounds w true (Int.ofNat x.natAbs) :=
      (specSignedOverflowFlag_eq_true_iff w _).mp hOvf
    have hEqMin : x = scalarMinInt w true := by
      cases hEq : decide (x = scalarMinInt w true) with
      | true => exact of_decide_eq_true hEq
      | false =>
        exact False.elim (hNotIn
          ((su_abs_inBounds_iff_ne_min hx).mpr (of_decide_eq_false hEq)))
    exact Eq.symm (decide_eq_true hEqMin)
  | false =>
    have hIn : scalarInBounds w true (Int.ofNat x.natAbs) :=
      su_scalarInBounds_of_overflowFlag_false hOvf
    have hNeMin : x ≠ scalarMinInt w true :=
      (su_abs_inBounds_iff_ne_min hx).mp hIn
    exact Eq.symm (decide_eq_false hNeMin)

/-- `iN::MIN.wrapping_neg() = iN::MIN` across all six widths. -/
theorem specSignedWrappingNeg_min (w : IntWidth) :
    specSignedWrappingNeg w (scalarMinInt w true) = scalarMinInt w true := by
  unfold specSignedWrappingNeg
  have hNeg : Neg.neg (scalarMinInt w true) =
      Int.ofNat (intWidthHalfModulus w) := by
    change Neg.neg (Neg.neg (Int.ofNat (intWidthHalfModulus w))) = _
    cases intWidthHalfModulus w <;> rfl
  rw [hNeg]
  change (if Nat.blt (specWrapBits w (Int.ofNat (intWidthHalfModulus w)))
        (intWidthHalfModulus w) then
      Int.ofNat (specWrapBits w (Int.ofNat (intWidthHalfModulus w)))
    else
      Int.negSucc (uintMod w -
        specWrapBits w (Int.ofNat (intWidthHalfModulus w)) - 1)) =
    scalarMinInt w true
  rw [specWrapBits_ofNat,
    nat_mod_eq_of_lt (intWidthHalfModulus_lt_modulus w),
    nat_blt_false (Nat.le_refl _)]
  change Int.negSucc (uintMod w - intWidthHalfModulus w - 1) =
    Neg.neg (Int.ofNat (intWidthHalfModulus w))
  rw [su_half_sub_cancel w, su_neg_half_eq_negSucc w]

/-- `iN::MIN.wrapping_abs() = iN::MIN` across all six widths. -/
theorem specSignedWrappingAbs_min (w : IntWidth) :
    specSignedWrappingAbs w (scalarMinInt w true) = scalarMinInt w true := by
  have hNeg : Neg.neg (scalarMinInt w true) =
      Int.ofNat (scalarMinInt w true).natAbs := by
    change Neg.neg (Neg.neg (Int.ofNat (intWidthHalfModulus w))) =
      Int.ofNat (Neg.neg (Int.ofNat (intWidthHalfModulus w))).natAbs
    rw [su_neg_half_eq_negSucc w]
    rfl
  unfold specSignedWrappingAbs
  rw [← hNeg]
  exact specSignedWrappingNeg_min w

/-- `iN::MIN.checked_neg() = none` across all six widths. -/
theorem specSignedCheckedNeg_min (w : IntWidth) :
    specSignedCheckedNeg w (scalarMinInt w true) = none := by
  have hOvf : specSignedOverflowFlag w (Neg.neg (scalarMinInt w true)) =
      true := by
    rw [su_neg_overflow_flag_eq_decide_min (scalarInBounds_min w true)]
    exact decide_eq_true rfl
  unfold specSignedCheckedNeg
  rw [hOvf]
  rfl

/-- `iN::MIN.checked_abs() = none` across all six widths. -/
theorem specSignedCheckedAbs_min (w : IntWidth) :
    specSignedCheckedAbs w (scalarMinInt w true) = none := by
  have hOvf : specSignedOverflowFlag w
      (Int.ofNat (scalarMinInt w true).natAbs) = true := by
    rw [su_abs_overflow_flag_eq_decide_min (scalarInBounds_min w true)]
    exact decide_eq_true rfl
  unfold specSignedCheckedAbs
  rw [hOvf]
  rfl

/-- `iN::MIN.saturating_neg() = iN::MAX` across all six widths. -/
theorem specSignedSaturatingNeg_min (w : IntWidth) :
    specSignedSaturatingNeg w (scalarMinInt w true) = scalarMaxInt w true := by
  have hOvf : specSignedOverflowFlag w (Neg.neg (scalarMinInt w true)) =
      true := by
    rw [su_neg_overflow_flag_eq_decide_min (scalarInBounds_min w true)]
    exact decide_eq_true rfl
  unfold specSignedSaturatingNeg
  rw [hOvf]
  rfl

/-- `iN::MIN.saturating_abs() = iN::MAX` across all six widths. -/
theorem specSignedSaturatingAbs_min (w : IntWidth) :
    specSignedSaturatingAbs w (scalarMinInt w true) = scalarMaxInt w true := by
  have hOvf : specSignedOverflowFlag w
      (Int.ofNat (scalarMinInt w true).natAbs) = true := by
    rw [su_abs_overflow_flag_eq_decide_min (scalarInBounds_min w true)]
    exact decide_eq_true rfl
  unfold specSignedSaturatingAbs
  rw [hOvf]
  rfl

/-- For every representable `x : Int`, `x.natAbs ≤ intWidthHalfModulus w <
uintMod w`, so `specSignedUnsignedAbs w x = x.natAbs`. -/
theorem specSignedUnsignedAbs_exact {w : IntWidth} {x : Int}
    (hx : scalarInBounds w true x) :
    specSignedUnsignedAbs w x = x.natAbs ∧
      x.natAbs ≤ intWidthHalfModulus w := by
  have hLe : x.natAbs ≤ intWidthHalfModulus w := by
    cases x with
    | ofNat n =>
      exact Nat.le_of_lt ((int_ofNat_lt_iff n (intWidthHalfModulus w)).mp hx.2)
    | negSucc m =>
      have h1 := hx.1
      change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ Int.negSucc m at h1
      rw [su_neg_half_eq_negSucc w] at h1
      have hLePred : m ≤ intWidthHalfModulus w - 1 :=
        (int_negSucc_le_negSucc_iff _ _).mp h1
      have h2 := Nat.add_le_add_right hLePred 1
      rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w)] at h2
      exact h2
  have hLtMod : x.natAbs < uintMod w :=
    Nat.lt_of_le_of_lt hLe (intWidthHalfModulus_lt_modulus w)
  exact ⟨nat_mod_eq_of_lt hLtMod, hLe⟩

/-- `iN::MIN.unsigned_abs() = 2^(bits-1)` across all six widths. -/
theorem specSignedUnsignedAbs_min (w : IntWidth) :
    specSignedUnsignedAbs w (scalarMinInt w true) = intWidthHalfModulus w := by
  have hAbs : (scalarMinInt w true).natAbs = intWidthHalfModulus w := by
    change (Neg.neg (Int.ofNat (intWidthHalfModulus w))).natAbs = _
    rw [su_neg_half_eq_negSucc w]
    change intWidthHalfModulus w - 1 + 1 = intWidthHalfModulus w
    exact Nat.sub_add_cancel (intWidthHalfModulus_pos w)
  rw [(specSignedUnsignedAbs_exact (scalarInBounds_min w true)).1, hAbs]

/-! ## Zero-`CoreCallOp` Profile v2 MIR Bodies & Static Admission -/

/-- Pure-MIR model of `iN::wrapping_neg(x : iN) -> iN`. -/
@[expose] noncomputable def sintWrappingNegBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_unary::wrapping_neg"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.unaryOp .neg (.copy ⟨1, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR model of `iN::wrapping_abs(x : iN) -> iN`. -/
@[expose] noncomputable def sintWrappingAbsBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_unary::wrapping_abs"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.binaryOp .lt (.copy ⟨1, []⟩)
            (.constant ⟨.int w true, .scalar (0 : BitVec 128)⟩))
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      , { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
          terminator := .return_ }
      , { statements := [.assign ⟨0, []⟩ (.unaryOp .neg (.copy ⟨1, []⟩))]
          terminator := .return_ }
    ] }

/-- Pure-MIR model of `iN::unsigned_abs(x : iN) -> uN`. -/
@[expose] noncomputable def sintUnsignedAbsBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_unary::unsigned_abs"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w true, .bool, .int w true]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.binaryOp .lt (.copy ⟨1, []⟩)
            (.constant ⟨.int w true, .scalar (0 : BitVec 128)⟩))
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      , { statements := [
            .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int w false))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨3, []⟩ (.unaryOp .neg (.copy ⟨1, []⟩)),
            .assign ⟨0, []⟩ (.cast .intToInt (.copy ⟨3, []⟩) (.int w false))
          ]
          terminator := .return_ }
    ] }

/-- Pure-MIR model of `iN::checked_neg(x : iN) -> Option<iN>`. -/
@[expose] noncomputable def sintCheckedNegBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_unary::checked_neg"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w true), .int w true, .bool, .int w true]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.binaryOp .eq (.copy ⟨1, []⟩)
            (.constant ⟨.int w true,
              .scalar (BitVec.ofNat 128 (intWidthHalfModulus w))⟩))
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      , { statements := [
            .assign ⟨3, []⟩ (.unaryOp .neg (.copy ⟨1, []⟩)),
            .assign ⟨0, []⟩ (.aggregateOption 1 (.int w true)
              (some (.copy ⟨3, []⟩)))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 0 (.int w true) none)
          ]
          terminator := .return_ }
    ] }

/-- Pure-MIR model of `iN::checked_abs(x : iN) -> Option<iN>`. -/
@[expose] noncomputable def sintCheckedAbsBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_unary::checked_abs"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w true), .int w true, .bool, .bool, .int w true]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.binaryOp .lt (.copy ⟨1, []⟩)
            (.constant ⟨.int w true, .scalar (0 : BitVec 128)⟩))
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 1 (.int w true)
              (some (.copy ⟨1, []⟩)))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨3, []⟩ (.binaryOp .eq (.copy ⟨1, []⟩)
              (.constant ⟨.int w true,
                .scalar (BitVec.ofNat 128 (intWidthHalfModulus w))⟩))
          ]
          terminator := .switchInt (.copy ⟨3, []⟩)
            { branches := [(0, 3)], otherwise := 4 } }
      , { statements := [
            .assign ⟨4, []⟩ (.unaryOp .neg (.copy ⟨1, []⟩)),
            .assign ⟨0, []⟩ (.aggregateOption 1 (.int w true)
              (some (.copy ⟨4, []⟩)))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 0 (.int w true) none)
          ]
          terminator := .return_ }
    ] }

/-- Pure-MIR model of `iN::saturating_neg(x : iN) -> iN`. -/
@[expose] noncomputable def sintSaturatingNegBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_unary::saturating_neg"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.binaryOp .eq (.copy ⟨1, []⟩)
            (.constant ⟨.int w true,
              .scalar (BitVec.ofNat 128 (intWidthHalfModulus w))⟩))
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      , { statements := [.assign ⟨0, []⟩ (.unaryOp .neg (.copy ⟨1, []⟩))]
          terminator := .return_ }
      , { statements := [
            .assign ⟨0, []⟩ (.use (.constant ⟨.int w true,
              .scalar (BitVec.ofNat 128 (intWidthHalfModulus w - 1))⟩))
          ]
          terminator := .return_ }
    ] }

/-- Pure-MIR model of `iN::saturating_abs(x : iN) -> iN`. -/
@[expose] noncomputable def sintSaturatingAbsBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_unary::saturating_abs"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .bool, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.binaryOp .lt (.copy ⟨1, []⟩)
            (.constant ⟨.int w true, .scalar (0 : BitVec 128)⟩))
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      , { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
          terminator := .return_ }
      , { statements := [
            .assign ⟨3, []⟩ (.binaryOp .eq (.copy ⟨1, []⟩)
              (.constant ⟨.int w true,
                .scalar (BitVec.ofNat 128 (intWidthHalfModulus w))⟩))
          ]
          terminator := .switchInt (.copy ⟨3, []⟩)
            { branches := [(0, 3)], otherwise := 4 } }
      , { statements := [.assign ⟨0, []⟩ (.unaryOp .neg (.copy ⟨1, []⟩))]
          terminator := .return_ }
      , { statements := [
            .assign ⟨0, []⟩ (.use (.constant ⟨.int w true,
              .scalar (BitVec.ofNat 128 (intWidthHalfModulus w - 1))⟩))
          ]
          terminator := .return_ }
    ] }

theorem sintWrappingNegBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintWrappingNegBody w))
      (sintWrappingNegBody w) = true := by
  cases w <;> rfl

theorem sintWrappingAbsBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintWrappingAbsBody w))
      (sintWrappingAbsBody w) = true := by
  cases w <;> rfl

theorem sintUnsignedAbsBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintUnsignedAbsBody w))
      (sintUnsignedAbsBody w) = true := by
  cases w <;> rfl

theorem sintCheckedNegBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintCheckedNegBody w))
      (sintCheckedNegBody w) = true := by
  cases w <;> rfl

theorem sintCheckedAbsBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintCheckedAbsBody w))
      (sintCheckedAbsBody w) = true := by
  cases w <;> rfl

theorem sintSaturatingNegBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintSaturatingNegBody w))
      (sintSaturatingNegBody w) = true := by
  cases w <;> rfl

theorem sintSaturatingAbsBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (sintSaturatingAbsBody w))
      (sintSaturatingAbsBody w) = true := by
  cases w <;> rfl

/-! ## Operational Profile v2 Execution Theorems -/

private theorem su_evalRvalueV2_unaryOp_neg_ok {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem mem1 : MemoryState}
    {dstTy : MirTy} {opnd : Operand} {v res : Val}
    (hOp : evalPrimitiveOperandV2 bodyLocals locals mem opnd =
      .ok (v, locals1, mem1))
    (hUn : evalUnOp .neg v = .ok res) :
    evalRvalueV2 bodyLocals locals mem dstTy (.unaryOp .neg opnd) =
      .ok (res, locals1, mem1) := by
  dsimp only [evalRvalueV2]
  rw [hOp]
  dsimp only
  rw [hUn]

private theorem su_evalRvalueV2_cast_intToInt_ok {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem mem1 : MemoryState}
    {dstTy srcTy castTy : MirTy} {opnd : Operand} {v res : Val}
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
  rw [hGuard, ite_false_of (fun hc => by cases hc)]
  rw [hCast]

private theorem su_evalUnOp_neg_signed {w : IntWidth} {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w true) = true) :
    evalUnOp .neg (.scalar a) =
      .ok (.scalar (encodeScalar w true (Neg.neg (decodeScalar a)))) := by
  let ⟨haW, haS⟩ := su_checkVal_sint_meta hA
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS
    subst haW; subst haS
    unfold evalUnOp
    dsimp only
    rw [truncateScalar_signed_eq wa (Neg.neg (decodeScalar ⟨wa, true, ba⟩))]
    rfl

private theorem su_evalIntToIntCast_signed_to_unsigned {w : IntWidth}
    {sv : ScalarVal} (hS : sv.signed = true) :
    evalIntToIntCast (.scalar sv) (.int w false) =
      .ok (.scalar (encodeScalar w false (decodeScalar sv))) := by
  unfold evalIntToIntCast intLikeBits
  dsimp only
  rw [hS, ite_true_of rfl]
  dsimp only
  rw [su_bv_ofNat_toNat]
  rfl

private theorem su_encodeScalar_unsigned_eq_mkUint_of_ge {w : IntWidth}
    {x : Int}
    (hx : scalarInBounds w true x) (hGe : 0 ≤ x) :
    encodeScalar w false x = mkUint w x.natAbs := by
  have hMod : specWrapBits w x = x.natAbs := by
    cases x with
    | ofNat n =>
      have hLtHalf : n < intWidthHalfModulus w :=
        (int_ofNat_lt_iff n (intWidthHalfModulus w)).mp hx.2
      have hLtMod : n < uintMod w :=
        Nat.lt_trans hLtHalf (intWidthHalfModulus_lt_modulus w)
      rw [specWrapBits_ofNat, nat_mod_eq_of_lt hLtMod]
      rfl
    | negSucc m => exact False.elim (int_not_ofNat_le_negSucc 0 m hGe)
  refine su_scalar_eq_of_width_signed_toNat rfl rfl ?_
  rw [encodeScalar_toNat, hMod]
  unfold mkUint
  dsimp only
  rw [truncateBits_ofNat_toNat]
  cases x with
  | ofNat n =>
    have hLtMod : n < uintMod w :=
      Nat.lt_trans ((int_ofNat_lt_iff n (intWidthHalfModulus w)).mp hx.2)
        (intWidthHalfModulus_lt_modulus w)
    exact Eq.symm (nat_mod_eq_of_lt hLtMod)
  | negSucc m => exact False.elim (int_not_ofNat_le_negSucc 0 m hGe)

private theorem su_encodeScalar_unsigned_wrap_neg_of_lt {w : IntWidth} {x : Int}
    (hx : scalarInBounds w true x) (hLt : x < 0) :
    encodeScalar w false (specWrapInt w true (Neg.neg x)) =
      mkUint w x.natAbs := by
  have hWrapBits :
      specWrapBits w (specWrapInt w true (Neg.neg x)) = x.natAbs := by
    rw [← encodeScalar_toNat w true (specWrapInt w true (Neg.neg x)),
      su_encodeScalar_specWrapInt w true (Neg.neg x),
      encodeScalar_toNat]
    cases x with
    | ofNat n => exact False.elim (int_not_lt_of_ge (int_ofNat_zero_le n) hLt)
    | negSucc m =>
      have h1 := hx.1
      change Neg.neg (Int.ofNat (intWidthHalfModulus w)) ≤ Int.negSucc m at h1
      rw [su_neg_half_eq_negSucc w] at h1
      have hLePred : m ≤ intWidthHalfModulus w - 1 :=
        (int_negSucc_le_negSucc_iff _ _).mp h1
      have hSuccLeHalf : m + 1 ≤ intWidthHalfModulus w := by
        have h := Nat.add_le_add_right hLePred 1
        rw [Nat.sub_add_cancel (intWidthHalfModulus_pos w)] at h
        exact h
      have hSuccLtMod : m + 1 < uintMod w :=
        Nat.lt_of_le_of_lt hSuccLeHalf (intWidthHalfModulus_lt_modulus w)
      change specWrapBits w (Int.ofNat (m + 1)) = m + 1
      rw [specWrapBits_ofNat, nat_mod_eq_of_lt hSuccLtMod]
  refine su_scalar_eq_of_width_signed_toNat rfl rfl ?_
  rw [encodeScalar_toNat, hWrapBits]
  unfold mkUint
  dsimp only
  rw [truncateBits_ofNat_toNat]
  have hNatLt : x.natAbs < uintMod w :=
    Nat.lt_of_le_of_lt (specSignedUnsignedAbs_exact hx).2
      (intWidthHalfModulus_lt_modulus w)
  exact Eq.symm (nat_mod_eq_of_lt hNatLt)

private theorem su_zero_trunc (w : IntWidth) :
    truncateBits w (0 : BitVec 128) = 0 := by
  cases w <;> rfl

private theorem su_half_trunc (w : IntWidth) :
    truncateBits w (BitVec.ofNat 128 (intWidthHalfModulus w)) =
      BitVec.ofNat 128 (intWidthHalfModulus w) := by
  cases w <;> rfl

private theorem su_halfSub1_trunc (w : IntWidth) :
    truncateBits w (BitVec.ofNat 128 (intWidthHalfModulus w - 1)) =
      BitVec.ofNat 128 (intWidthHalfModulus w - 1) := by
  cases w <;> rfl

private theorem su_encodeScalar_halfSub1_eq (w : IntWidth) :
    encodeScalar w true (scalarMaxInt w true) =
      ⟨w, true, BitVec.ofNat 128 (intWidthHalfModulus w - 1)⟩ := by
  cases w <;> rfl

private theorem su_encodeScalar_half_eq' (w : IntWidth) :
    encodeScalar w true (scalarMinInt w true) =
      ⟨w, true, BitVec.ofNat 128 (intWidthHalfModulus w)⟩ := by
  cases w <;> rfl

private theorem su_const_prim_ok {bodyLocals : List MirTy}
    {locs : List LocalSlot} {cm : CallerMemory} (w : IntWidth)
    (bv : BitVec 128) (hTrunc : truncateBits w bv = bv) :
    evalPrimitiveOperandV2 bodyLocals locs (entryMemoryWithCaller cm)
        (.constant ⟨.int w true, .scalar bv⟩) =
      .ok (.scalar ⟨w, true, bv⟩, locs, entryMemoryWithCaller cm) := by
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit
  dsimp only
  have hBne : (truncateBits w bv != bv) = false := by
    unfold bne; rw [hTrunc, beq_self_eq_true]; rfl
  rw [hBne, ite_false_of (fun hc => by cases hc)]
  dsimp only
  rw [hTrunc]
  rfl

private theorem su_evalBinOp_lt_zero {w : IntWidth} {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w true) = true) :
    evalBinOp .lt (.scalar a) (.scalar ⟨w, true, 0⟩) =
      .ok (.bool (decide (decodeScalar a < 0))) := by
  let ⟨haW, haS⟩ := su_checkVal_sint_meta hA
  unfold evalBinOp BinOp.isShift
  dsimp only
  rw [haW, haS, stdlib_intWidth_beq_refl w, su_bool_beq_refl true]
  have hZ : decodeScalar ⟨w, true, 0⟩ = 0 := by
    have h := su_zeroConst_decode w
    rw [su_zero_trunc w] at h
    exact h
  rw [hZ]
  rfl

private theorem su_evalBinOp_eq_min {w : IntWidth} {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w true) = true) :
    evalBinOp .eq (.scalar a)
        (.scalar ⟨w, true, BitVec.ofNat 128 (intWidthHalfModulus w)⟩) =
      .ok (.bool (decide (decodeScalar a = scalarMinInt w true))) := by
  let ⟨haW, haS⟩ := su_checkVal_sint_meta hA
  unfold evalBinOp BinOp.isShift
  dsimp only
  rw [haW, haS, stdlib_intWidth_beq_refl w, su_bool_beq_refl true]
  have hMinDec :
      decodeScalar ⟨w, true, BitVec.ofNat 128 (intWidthHalfModulus w)⟩ =
        scalarMinInt w true := by
    rw [← su_encodeScalar_half_eq' w, decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min w true)
  rw [hMinDec]
  rfl

/-- `iN::wrapping_neg` executes cleanly in Profile v2 across all six signed
widths and returns `encodeScalar w true (specSignedWrappingNeg w
(decodeScalar a))`. -/
theorem sintWrappingNeg_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true) :
    PureStdlibResultV2 (sintWrappingNegBody w)
      { args := [.scalar a], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSignedWrappingNeg w (decodeScalar a)))) := by
  have hInit : initStateV2 (stdlibProg (sintWrappingNegBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a))]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
      (by
        change checkVal (.scalar a) (.int w true) && true = true
        rw [hA]
        rfl)
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let negSv := encodeScalar w true (Neg.neg (decodeScalar a))
  have hRetEq : encodeScalar w true (specSignedWrappingNeg w (decodeScalar a)) =
      negSv := su_encodeScalar_specWrapInt w true _
  rw [hRetEq]
  have hChk : checkValV2 (.scalar negSv) (.int w true) = true :=
    checkValV2_encodeScalar w true _
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar negSv)), .immediate (some (.scalar a))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (su_evalRvalueV2_unaryOp_neg_ok
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (su_evalUnOp_neg_signed hA))
      (stdlib_writePlaceDestV2_local_imm hChk rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.scalar negSv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

/-- `iN::wrapping_abs` executes cleanly in Profile v2 across all six signed
widths and returns `encodeScalar w true (specSignedWrappingAbs w
(decodeScalar a))`. -/
theorem sintWrappingAbs_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true) :
    PureStdlibResultV2 (sintWrappingAbsBody w)
      { args := [.scalar a], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSignedWrappingAbs w (decodeScalar a)))) := by
  let ⟨haW, haS⟩ := su_checkVal_sint_meta hA
  have haIn : scalarInBounds w true (decodeScalar a) := by
    have h := decodeScalar_inBounds a; rw [haW, haS] at h; exact h
  have hInit : initStateV2 (stdlibProg (sintWrappingAbsBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)), .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
      (by
        change checkVal (.scalar a) (.int w true) && true = true
        rw [hA]
        rfl)
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.bool (decide (decodeScalar a < 0))))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (su_const_prim_ok w 0 (su_zero_trunc w))
        (su_evalBinOp_lt_zero hA))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  cases hLt : decide (decodeScalar a < 0) with
  | false =>
    have hGe : 0 ≤ decodeScalar a :=
      su_int_le_of_not_lt (of_decide_eq_false hLt)
    have hRetEq :
        encodeScalar w true (specSignedWrappingAbs w (decodeScalar a)) =
        a := by
      unfold specSignedWrappingAbs
      rw [su_abs_eq_of_ge_zero hGe, su_encodeScalar_specWrapInt w true]
      exact encodeScalar_decodeScalar hA
    rw [hRetEq]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar a)), .immediate (some (.scalar a)),
       .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (su_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hA rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar a, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    let negSv := encodeScalar w true (Neg.neg (decodeScalar a))
    have hRetEq :
        encodeScalar w true (specSignedWrappingAbs w (decodeScalar a)) =
        negSv := by
      unfold specSignedWrappingAbs
      rw [su_abs_eq_neg_of_lt_zero (of_decide_eq_true hLt)]
      exact su_encodeScalar_specWrapInt w true _
    rw [hRetEq]
    have hNegChk : checkValV2 (.scalar negSv) (.int w true) = true :=
      checkValV2_encodeScalar w true _
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar negSv)), .immediate (some (.scalar a)),
       .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (su_evalRvalueV2_unaryOp_neg_ok
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (su_evalUnOp_neg_signed hA))
        (stdlib_writePlaceDestV2_local_imm hNegChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar negSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `iN::unsigned_abs` executes cleanly in Profile v2 across all six signed
widths and returns `mkUint w (specSignedUnsignedAbs w (decodeScalar a))`. -/
theorem sintUnsignedAbs_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true) :
    PureStdlibResultV2 (sintUnsignedAbsBody w)
      { args := [.scalar a], callerMem := cm }
      (.scalar (mkUint w (specSignedUnsignedAbs w (decodeScalar a)))) := by
  let ⟨haW, haS⟩ := su_checkVal_sint_meta hA
  have haIn : scalarInBounds w true (decodeScalar a) := by
    have h := decodeScalar_inBounds a; rw [haW, haS] at h; exact h
  have hSpecExact : specSignedUnsignedAbs w (decodeScalar a) =
      (decodeScalar a).natAbs :=
    (specSignedUnsignedAbs_exact haIn).1
  rw [hSpecExact]
  have hInit : initStateV2 (stdlibProg (sintUnsignedAbsBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
      (by
        change checkVal (.scalar a) (.int w true) && true = true
        rw [hA]
        rfl)
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.bool (decide (decodeScalar a < 0)))),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (su_const_prim_ok w 0 (su_zero_trunc w))
        (su_evalBinOp_lt_zero hA))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  let retSv := mkUint w (decodeScalar a).natAbs
  have hRetChk : checkValV2 (.scalar retSv) (.int w false) = true :=
    checkValV2_mkUint w _
  cases hLt : decide (decodeScalar a < 0) with
  | false =>
    have hGe : 0 ≤ decodeScalar a :=
      su_int_le_of_not_lt (of_decide_eq_false hLt)
    have hCast : evalIntToIntCast (.scalar a) (.int w false) =
        .ok (.scalar retSv) := by
      rw [su_evalIntToIntCast_signed_to_unsigned haS,
        su_encodeScalar_unsigned_eq_mkUint_of_ge haIn hGe]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar retSv)), .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (su_evalRvalueV2_cast_intToInt_ok
          (su_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (by cases w <;> rfl) (mirTy_int_beq_refl w false) hCast)
        (stdlib_writePlaceDestV2_local_imm hRetChk rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar retSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    let negSv := encodeScalar w true (Neg.neg (decodeScalar a))
    have hNegChk : checkValV2 (.scalar negSv) (.int w true) = true :=
      checkValV2_encodeScalar w true _
    have hCast : evalIntToIntCast (.scalar negSv) (.int w false) =
        .ok (.scalar retSv) := by
      rw [su_evalIntToIntCast_signed_to_unsigned rfl,
        decodeScalar_encodeScalar,
        su_encodeScalar_unsigned_wrap_neg_of_lt haIn (of_decide_eq_true hLt)]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate (some (.scalar negSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (su_evalRvalueV2_unaryOp_neg_ok
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (su_evalUnOp_neg_signed hA))
        (stdlib_writePlaceDestV2_local_imm hNegChk rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 2
      [.immediate (some (.scalar retSv)), .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate (some (.scalar negSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (su_evalRvalueV2_cast_intToInt_ok
          (su_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (by cases w <;> rfl) (mirTy_int_beq_refl w false) hCast)
        (stdlib_writePlaceDestV2_local_imm hRetChk rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar retSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `iN::checked_neg` executes cleanly in Profile v2 across all six signed
widths and returns `optSintVal w (specSignedCheckedNeg w (decodeScalar a))`. -/
theorem sintCheckedNeg_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true) :
    PureStdlibResultV2 (sintCheckedNegBody w)
      { args := [.scalar a], callerMem := cm }
      (optSintVal w (specSignedCheckedNeg w (decodeScalar a))) := by
  let ⟨haW, haS⟩ := su_checkVal_sint_meta hA
  have haIn : scalarInBounds w true (decodeScalar a) := by
    have h := decodeScalar_inBounds a; rw [haW, haS] at h; exact h
  have hInit : initStateV2 (stdlibProg (sintCheckedNegBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
      (by
        change checkVal (.scalar a) (.int w true) && true = true
        rw [hA]
        rfl)
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.bool (decide (decodeScalar a = scalarMinInt w true)))),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (su_const_prim_ok w (BitVec.ofNat 128 (intWidthHalfModulus w))
          (su_half_trunc w))
        (su_evalBinOp_eq_min hA))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  unfold specSignedCheckedNeg
  rw [su_neg_overflow_flag_eq_decide_min haIn]
  cases decide (decodeScalar a = scalarMinInt w true) with
  | false =>
    dsimp only [optSintVal]
    let negSv := encodeScalar w true (Neg.neg (decodeScalar a))
    have hNegChk : checkValV2 (.scalar negSv) (.int w true) = true :=
      checkValV2_encodeScalar w true _
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate (some (.scalar negSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (su_evalRvalueV2_unaryOp_neg_ok
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (su_evalUnOp_neg_signed hA))
        (stdlib_writePlaceDestV2_local_imm hNegChk rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate (some (.optionVal (some (.scalar negSv)))),
       .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate (some (.scalar negSv))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.bool false)),
                .immediate (some (.scalar negSv))])
        (v := .optionVal (some (.scalar negSv)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok (su_opt_beq_refl w)
          (su_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (mirTy_int_beq_refl w true) hNegChk)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hNegChk)
          rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.optionVal (some (.scalar negSv)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    dsimp only [optSintVal]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)), .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.bool true)), .immediate none])
        (v := .optionVal none)
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok (su_opt_beq_refl w))
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `iN::checked_abs` executes cleanly in Profile v2 across all six signed
widths and returns `optSintVal w (specSignedCheckedAbs w (decodeScalar a))`. -/
theorem sintCheckedAbs_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true) :
    PureStdlibResultV2 (sintCheckedAbsBody w)
      { args := [.scalar a], callerMem := cm }
      (optSintVal w (specSignedCheckedAbs w (decodeScalar a))) := by
  let ⟨haW, haS⟩ := su_checkVal_sint_meta hA
  have haIn : scalarInBounds w true (decodeScalar a) := by
    have h := decodeScalar_inBounds a; rw [haW, haS] at h; exact h
  have hInit : initStateV2 (stdlibProg (sintCheckedAbsBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate none, .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
      (by
        change checkVal (.scalar a) (.int w true) && true = true
        rw [hA]
        rfl)
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.bool (decide (decodeScalar a < 0)))),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (su_const_prim_ok w 0 (su_zero_trunc w))
        (su_evalBinOp_lt_zero hA))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  cases hLt : decide (decodeScalar a < 0) with
  | false =>
    have hGe : 0 ≤ decodeScalar a :=
      su_int_le_of_not_lt (of_decide_eq_false hLt)
    have hFlagF : specSignedOverflowFlag w (Int.ofNat (decodeScalar a).natAbs) =
        false := by
      rw [su_abs_eq_of_ge_zero hGe]
      cases hF : specSignedOverflowFlag w (decodeScalar a) with
      | false => rfl
      | true =>
        exact False.elim ((specSignedOverflowFlag_eq_true_iff w _).mp hF haIn)
    have hRet : optSintVal w (specSignedCheckedAbs w (decodeScalar a)) =
        .optionVal (some (.scalar a)) := by
      unfold specSignedCheckedAbs
      rw [hFlagF, ite_false_of (fun hc => by cases hc)]
      dsimp only [optSintVal]
      rw [su_abs_eq_of_ge_zero hGe, encodeScalar_decodeScalar hA]
    rw [hRet]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.optionVal (some (.scalar a)))),
       .immediate (some (.scalar a)), .immediate (some (.bool false)),
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.bool false)),
                .immediate none, .immediate none])
        (v := .optionVal (some (.scalar a)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok (su_opt_beq_refl w)
          (su_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (mirTy_int_beq_refl w true) hA)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hA) rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.optionVal (some (.scalar a)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    have hLtZ : decodeScalar a < 0 := of_decide_eq_true hLt
    have hRetSpec : specSignedCheckedAbs w (decodeScalar a) =
        if decide (decodeScalar a = scalarMinInt w true) then none
        else some (Neg.neg (decodeScalar a)) := by
      unfold specSignedCheckedAbs
      rw [su_abs_overflow_flag_eq_decide_min haIn,
        su_abs_eq_neg_of_lt_zero hLtZ]
    rw [hRetSpec]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)),
       .immediate (some (.bool
         (decide (decodeScalar a = scalarMinInt w true)))),
       .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (su_const_prim_ok w (BitVec.ofNat 128 (intWidthHalfModulus w))
            (su_half_trunc w))
          (su_evalBinOp_eq_min hA))
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    cases decide (decodeScalar a = scalarMinInt w true) with
    | false =>
      dsimp only [optSintVal]
      let negSv := encodeScalar w true (Neg.neg (decodeScalar a))
      have hNegChk : checkValV2 (.scalar negSv) (.int w true) = true :=
        checkValV2_encodeScalar w true _
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.bool true)), .immediate (some (.bool false)),
         .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.bool true)), .immediate (some (.bool false)),
         .immediate (some (.scalar negSv))])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (su_evalRvalueV2_unaryOp_neg_ok
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (su_evalUnOp_neg_signed hA))
          (stdlib_writePlaceDestV2_local_imm hNegChk rfl rfl)
          rfl
      apply runsV2_step (s' := stdlibState cm 3 2
        [.immediate (some (.optionVal (some (.scalar negSv)))),
         .immediate (some (.scalar a)), .immediate (some (.bool true)),
         .immediate (some (.bool false)), .immediate (some (.scalar negSv))])
      · exact stdlib_assign_local_ok
          (l1 := [.immediate none, .immediate (some (.scalar a)),
                  .immediate (some (.bool true)),
                  .immediate (some (.bool false)),
                  .immediate (some (.scalar negSv))])
          (v := .optionVal (some (.scalar negSv)))
          rfl rfl rfl
          (stdlib_evalRvalueV2_aggregateOption_some_ok (su_opt_beq_refl w)
            (su_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
            (mirTy_int_beq_refl w true) hNegChk)
          (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hNegChk)
            rfl rfl)
          (by cases w <;> rfl)
      apply runsV2_done
        (out := .returned ⟨.optionVal (some (.scalar negSv)), cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl
    | true =>
      dsimp only [optSintVal]
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.bool true)), .immediate (some (.bool true)),
         .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 4 1
        [.immediate (some (.optionVal none)), .immediate (some (.scalar a)),
         .immediate (some (.bool true)), .immediate (some (.bool true)),
         .immediate none])
      · exact stdlib_assign_local_ok
          (l1 := [.immediate none, .immediate (some (.scalar a)),
                  .immediate (some (.bool true)),
                  .immediate (some (.bool true)),
                  .immediate none])
          (v := .optionVal none)
          rfl rfl rfl
          (stdlib_evalRvalueV2_aggregateOption_none_ok (su_opt_beq_refl w))
          (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
          rfl
      apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl

/-- `iN::saturating_neg` executes cleanly in Profile v2 across all six signed
widths and returns `encodeScalar w true (specSignedSaturatingNeg w
(decodeScalar a))`. -/
theorem sintSaturatingNeg_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true) :
    PureStdlibResultV2 (sintSaturatingNegBody w)
      { args := [.scalar a], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSignedSaturatingNeg w (decodeScalar a)))) := by
  let ⟨haW, haS⟩ := su_checkVal_sint_meta hA
  have haIn : scalarInBounds w true (decodeScalar a) := by
    have h := decodeScalar_inBounds a; rw [haW, haS] at h; exact h
  have hInit : initStateV2 (stdlibProg (sintSaturatingNegBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)), .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
      (by
        change checkVal (.scalar a) (.int w true) && true = true
        rw [hA]
        rfl)
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.bool (decide (decodeScalar a = scalarMinInt w true))))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (su_const_prim_ok w (BitVec.ofNat 128 (intWidthHalfModulus w))
          (su_half_trunc w))
        (su_evalBinOp_eq_min hA))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  unfold specSignedSaturatingNeg
  rw [su_neg_overflow_flag_eq_decide_min haIn]
  cases decide (decodeScalar a = scalarMinInt w true) with
  | false =>
    let negSv := encodeScalar w true (Neg.neg (decodeScalar a))
    have hNegChk : checkValV2 (.scalar negSv) (.int w true) = true :=
      checkValV2_encodeScalar w true _
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar negSv)), .immediate (some (.scalar a)),
       .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (su_evalRvalueV2_unaryOp_neg_ok
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (su_evalUnOp_neg_signed hA))
        (stdlib_writePlaceDestV2_local_imm hNegChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar negSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    let maxSv := encodeScalar w true (scalarMaxInt w true)
    have hMaxChk : checkValV2 (.scalar maxSv) (.int w true) = true :=
      checkValV2_encodeScalar w true _
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar maxSv)), .immediate (some (.scalar a)),
       .immediate (some (.bool true))])
    · have hConst : evalOperandToSlotV2
          [.int w true, .int w true, .bool]
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.bool true))]
          (entryMemoryWithCaller cm)
          (.constant ⟨.int w true,
            .scalar (BitVec.ofNat 128 (intWidthHalfModulus w - 1))⟩) =
          .ok (.int w true, some (.scalar maxSv),
            [.immediate none, .immediate (some (.scalar a)),
             .immediate (some (.bool true))],
            entryMemoryWithCaller cm) := by
        unfold evalOperandToSlotV2 evalConstLit
        dsimp only
        have hBne : (truncateBits w (BitVec.ofNat 128
            (intWidthHalfModulus w - 1)) !=
            BitVec.ofNat 128 (intWidthHalfModulus w - 1)) = false := by
          unfold bne; rw [su_halfSub1_trunc w, beq_self_eq_true]; rfl
        rw [hBne, ite_false_of (fun hc => by cases hc)]
        dsimp only
        rw [su_halfSub1_trunc w, ← su_encodeScalar_halfSub1_eq w]
      exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok hConst (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hMaxChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar maxSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `iN::saturating_abs` executes cleanly in Profile v2 across all six signed
widths and returns `encodeScalar w true (specSignedSaturatingAbs w
(decodeScalar a))`. -/
theorem sintSaturatingAbs_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true) :
    PureStdlibResultV2 (sintSaturatingAbsBody w)
      { args := [.scalar a], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSignedSaturatingAbs w (decodeScalar a)))) := by
  let ⟨haW, haS⟩ := su_checkVal_sint_meta hA
  have haIn : scalarInBounds w true (decodeScalar a) := by
    have h := decodeScalar_inBounds a; rw [haW, haS] at h; exact h
  have hInit : initStateV2 (stdlibProg (sintSaturatingAbsBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl)
      (by
        change checkVal (.scalar a) (.int w true) && true = true
        rw [hA]
        rfl)
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.bool (decide (decodeScalar a < 0)))),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (su_const_prim_ok w 0 (su_zero_trunc w))
        (su_evalBinOp_lt_zero hA))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  cases hLt : decide (decodeScalar a < 0) with
  | false =>
    have hGe : 0 ≤ decodeScalar a :=
      su_int_le_of_not_lt (of_decide_eq_false hLt)
    have hFlagF : specSignedOverflowFlag w (Int.ofNat (decodeScalar a).natAbs) =
        false := by
      rw [su_abs_eq_of_ge_zero hGe]
      cases hF : specSignedOverflowFlag w (decodeScalar a) with
      | false => rfl
      | true =>
        exact False.elim ((specSignedOverflowFlag_eq_true_iff w _).mp hF haIn)
    have hRet :
        encodeScalar w true (specSignedSaturatingAbs w (decodeScalar a)) =
        a := by
      unfold specSignedSaturatingAbs
      rw [hFlagF, su_abs_eq_of_ge_zero hGe]
      exact encodeScalar_decodeScalar hA
    rw [hRet]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar a)), .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (su_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hA rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar a, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | true =>
    have hLtZ : decodeScalar a < 0 := of_decide_eq_true hLt
    have hRetSpec : specSignedSaturatingAbs w (decodeScalar a) =
        if decide (decodeScalar a = scalarMinInt w true) then
          scalarMaxInt w true
        else Neg.neg (decodeScalar a) := by
      unfold specSignedSaturatingAbs
      rw [su_abs_overflow_flag_eq_decide_min haIn,
        su_abs_eq_neg_of_lt_zero hLtZ]
    rw [hRetSpec]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)),
       .immediate (some (.bool
         (decide (decodeScalar a = scalarMinInt w true))))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun hc => by cases hc)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (su_const_prim_ok w (BitVec.ofNat 128 (intWidthHalfModulus w))
            (su_half_trunc w))
          (su_evalBinOp_eq_min hA))
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    cases decide (decodeScalar a = scalarMinInt w true) with
    | false =>
      let negSv := encodeScalar w true (Neg.neg (decodeScalar a))
      have hNegChk : checkValV2 (.scalar negSv) (.int w true) = true :=
        checkValV2_encodeScalar w true _
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.bool true)), .immediate (some (.bool false))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate (some (.scalar negSv)), .immediate (some (.scalar a)),
         .immediate (some (.bool true)), .immediate (some (.bool false))])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (su_evalRvalueV2_unaryOp_neg_ok
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (su_evalUnOp_neg_signed hA))
          (stdlib_writePlaceDestV2_local_imm hNegChk rfl rfl)
          rfl
      apply runsV2_done (out := .returned ⟨.scalar negSv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl
    | true =>
      let maxSv := encodeScalar w true (scalarMaxInt w true)
      have hMaxChk : checkValV2 (.scalar maxSv) (.int w true) = true :=
        checkValV2_encodeScalar w true _
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.bool true)), .immediate (some (.bool true))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 4 1
        [.immediate (some (.scalar maxSv)), .immediate (some (.scalar a)),
         .immediate (some (.bool true)), .immediate (some (.bool true))])
      · have hConst : evalOperandToSlotV2
            [.int w true, .int w true, .bool, .bool]
            [.immediate none, .immediate (some (.scalar a)),
             .immediate (some (.bool true)), .immediate (some (.bool true))]
            (entryMemoryWithCaller cm)
            (.constant ⟨.int w true,
              .scalar (BitVec.ofNat 128 (intWidthHalfModulus w - 1))⟩) =
            .ok (.int w true, some (.scalar maxSv),
              [.immediate none, .immediate (some (.scalar a)),
               .immediate (some (.bool true)), .immediate (some (.bool true))],
              entryMemoryWithCaller cm) := by
          unfold evalOperandToSlotV2 evalConstLit
          dsimp only
          have hBne : (truncateBits w (BitVec.ofNat 128
              (intWidthHalfModulus w - 1)) !=
              BitVec.ofNat 128 (intWidthHalfModulus w - 1)) = false := by
            unfold bne; rw [su_halfSub1_trunc w, beq_self_eq_true]; rfl
          rw [hBne, ite_false_of (fun hc => by cases hc)]
          rw [su_halfSub1_trunc w, ← su_encodeScalar_halfSub1_eq w]
        exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok hConst (mirTy_int_beq_refl w true))
          (stdlib_writePlaceDestV2_local_imm hMaxChk rfl rfl)
          rfl
      apply runsV2_done (out := .returned ⟨.scalar maxSv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl

/-! ## Local Concrete `i8` Boundary Canaries -/

/-- Concrete `i8` canary: `i8::MIN.checked_neg() = None`. -/
theorem sintCheckedNeg_i8_min_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintCheckedNegBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 128))],
        callerMem := cm }
      (.optionVal none) := by
  have hExec := sintCheckedNeg_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 128)) hCM
    (checkValV2_encodeScalar .i8 true _)
  have hDec : decodeScalar (encodeScalar .i8 true (Neg.neg 128)) =
      Neg.neg 128 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min .i8 true)
  rw [hDec] at hExec
  change PureStdlibResultV2 _ _ (optSintVal .i8 (specSignedCheckedNeg .i8
    (scalarMinInt .i8 true))) at hExec
  rw [specSignedCheckedNeg_min .i8] at hExec
  exact hExec

/-- Concrete `i8` canary: `i8::MIN.saturating_neg() = i8::MAX`. -/
theorem sintSaturatingNeg_i8_min_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintSaturatingNegBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 128))],
        callerMem := cm }
      (.scalar (encodeScalar .i8 true 127)) := by
  have hExec := sintSaturatingNeg_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 128)) hCM
    (checkValV2_encodeScalar .i8 true _)
  have hDec : decodeScalar (encodeScalar .i8 true (Neg.neg 128)) =
      Neg.neg 128 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min .i8 true)
  rw [hDec] at hExec
  change PureStdlibResultV2 _ _ (.scalar (encodeScalar .i8 true
    (specSignedSaturatingNeg .i8 (scalarMinInt .i8 true)))) at hExec
  rw [specSignedSaturatingNeg_min .i8] at hExec
  exact hExec

/-- Concrete `i8` canary: `i8::MIN.unsigned_abs() = 128u8`. -/
theorem sintUnsignedAbs_i8_min_canary (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (sintUnsignedAbsBody .i8)
      { args := [.scalar (encodeScalar .i8 true (Neg.neg 128))],
        callerMem := cm }
      (.scalar (mkUint .i8 128)) := by
  have hExec := sintUnsignedAbs_exec .i8 cm
    (encodeScalar .i8 true (Neg.neg 128)) hCM
    (checkValV2_encodeScalar .i8 true _)
  have hDec : decodeScalar (encodeScalar .i8 true (Neg.neg 128)) =
      Neg.neg 128 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_min .i8 true)
  rw [hDec] at hExec
  change PureStdlibResultV2 _ _ (.scalar (mkUint .i8
    (specSignedUnsignedAbs .i8 (scalarMinInt .i8 true)))) at hExec
  rw [specSignedUnsignedAbs_min .i8] at hExec
  exact hExec

end Anneal.Stdlib.SignedUnary

end
