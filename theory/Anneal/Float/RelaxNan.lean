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
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Anneal.InitLemmas
public import Anneal.Float.SoftFloat
public import Anneal.Float.IeeeCast
public import Anneal.Float.IeeeArith

public section

/-!
# Compositional NaN-Relaxed Bitwise Equivalence (`Anneal.Float.RelaxNan`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `partial`, `0` `omega`, `0` `bv_decide`, `0` `_sparseCasesOn`,
`#print axioms ⊆ {propext}` across `isNaNBits_of_mem_nanChoices` /
`convertFloatBits_*`, `0` `Quot.sound`, `0` `Classical.choice`) congruence
and monotonicity library built atop `Anneal.Float.IeeeArith` (`nanChoices`,
`FloatArithMode`, `EvalFloatBinOpRel`, `EvalFloatFmaRel`, `EvalFloatToFloatRel`,
`EvalRelaxedFmaRel`):

1. **NaN-Relaxed Equivalence (`RelaxNanRel`, `relaxNanBool`):**
   - `RelaxNanRel f x y` (`x ≈_nan y`) holds iff `x` and `y` have identical bit
     patterns, or both decode as NaN in format `f` (`relaxNan_refl`,
     `relaxNan_symm`, `relaxNan_trans`).
   - Non-NaN collapse (`relaxNan_of_not_nan_left`, `relaxNan_of_not_nan_right`):
     whenever either operand is non-NaN (finite, signed zero, or `±∞`),
     `RelaxNanRel f x y` collapses to exact bit equality `x = y`.
2. **NaN Invariance of Bitwise Sign Ops & `nanChoices` Closure:**
   - `isNaNBits_evalFloatNeg`, `isNaNBits_evalFloatAbs`,
     `isNaNBits_evalFloatCopysign`, `isNaNBits_of_mem_nanChoices`, and
     `lt_pow2_of_mem_nanChoices` prove that every bitwise sign operator
     preserves NaN classification and every bit pattern admitted by RFC 3514
     `nanChoices` is an in-range (`< 2^f.width`) NaN.
3. **Congruence & Mode Monotonicity Pack:**
   - `relaxNan_neg_abs_copysign` (with explicit sign-bit preservation for
     `copysign`), `relaxNan_binOp_sound`, `relaxNan_fma_sound`,
     `relaxNan_floatToFloat_sound`, `relaxNan_evalFloatPartialCompare`,
     `relaxNan_evalFloatCmp`, `relaxNan_evalFloatToIntSaturating`, and
     `relaxNan_evalFloatToIntChecked`.
   - `FloatArithMode.le` monotonicity across `EvalFloatBinOpRel`,
     `EvalFloatFmaRel`, `EvalFloatToFloatRel`, and `EvalRelaxedFmaRel`, plus
     non-NaN output collapse (`relaxNan_binOp_nonNan_collapse`,
     `relaxNan_fma_nonNan_collapse`).
4. **Positive & Non-Vacuous Negative Controls:**
   - Distinct quiet/signaling NaNs with opposite signs are related, whereas
     distinct finite bit patterns (`1.0` vs `2.0`), distinct signed zeros
     (`+0.0` vs `-0.0`), NaN vs finite/infinity, and `copysign` with differing
     NaN sign bits fail `RelaxNanRel`.
-/

namespace Anneal.Float

/-! ## Part I: `RelaxNanRel` Definition, Reflection, & Equivalence Laws -/

/-- Compositional NaN-relaxed bit-pattern equivalence (`x ≈_nan y`): `x` and `y`
are bit-identical unless both decode as NaN in IEEE-754 format `f`. -/
@[expose] def RelaxNanRel (f : IeeeFormat) (x y : Nat) : Prop :=
  (isNaNBits f x = true ∧ isNaNBits f y = true) ∨ x = y

/-- Decidable boolean reflection of `RelaxNanRel`. -/
@[expose] def relaxNanBool (f : IeeeFormat) (x y : Nat) : Bool :=
  (isNaNBits f x && isNaNBits f y) || Nat.beq x y

/-- Exact reflection between `relaxNanBool` and `RelaxNanRel`. -/
theorem relaxNanBool_iff (f : IeeeFormat) (x y : Nat) :
    relaxNanBool f x y = true ↔ RelaxNanRel f x y := by
  dsimp only [relaxNanBool, RelaxNanRel]
  rw [Anneal.InitLemmas.bool_or_eq_true_iff,
    Anneal.InitLemmas.bool_and_iff,
    Anneal.InitLemmas.nat_beq_iff]

/-- Reflexivity of `RelaxNanRel`. -/
theorem relaxNan_refl (f : IeeeFormat) (x : Nat) :
    RelaxNanRel f x x :=
  Or.inr rfl

/-- Symmetry of `RelaxNanRel`. -/
theorem relaxNan_symm {f : IeeeFormat} {x y : Nat}
    (h : RelaxNanRel f x y) : RelaxNanRel f y x := by
  cases h with
  | inl hNan => exact Or.inl ⟨hNan.2, hNan.1⟩
  | inr hEq => exact Or.inr hEq.symm

/-- Transitivity of `RelaxNanRel`. -/
theorem relaxNan_trans {f : IeeeFormat} {x y z : Nat}
    (hxy : RelaxNanRel f x y) (hyz : RelaxNanRel f y z) :
    RelaxNanRel f x z := by
  cases hxy with
  | inr hEqXY =>
    rw [hEqXY]
    exact hyz
  | inl hNanXY =>
    cases hyz with
    | inr hEqYZ =>
      rw [← hEqYZ]
      exact Or.inl hNanXY
    | inl hNanYZ =>
      exact Or.inl ⟨hNanXY.1, hNanYZ.2⟩

/-- Direct constructor when both operands are NaN. -/
theorem relaxNan_of_nan (f : IeeeFormat) {x y : Nat}
    (hx : isNaNBits f x = true) (hy : isNaNBits f y = true) :
    RelaxNanRel f x y :=
  Or.inl ⟨hx, hy⟩

/-- `RelaxNanRel` preserves `isNaNBits` classification. -/
theorem relaxNan_isNaNBits_eq {f : IeeeFormat} {x y : Nat}
    (h : RelaxNanRel f x y) :
    isNaNBits f x = isNaNBits f y := by
  cases h with
  | inl hNan => rw [hNan.1, hNan.2]
  | inr hEq => rw [hEq]

/-- Non-NaN collapse (left): whenever `x` is non-NaN, `RelaxNanRel f x y`
collapses to exact bit equality `x = y`. -/
theorem relaxNan_of_not_nan_left (f : IeeeFormat) {x y : Nat}
    (hNotNaN : isNaNBits f x = false) :
    RelaxNanRel f x y ↔ x = y := by
  constructor
  · intro h
    cases h with
    | inl hNan =>
      rw [hNotNaN] at hNan
      exact Bool.noConfusion hNan.1
    | inr hEq => exact hEq
  · intro hEq
    exact Or.inr hEq

/-- Non-NaN collapse (right): whenever `y` is non-NaN, `RelaxNanRel f x y`
collapses to exact bit equality `x = y`. -/
theorem relaxNan_of_not_nan_right (f : IeeeFormat) {x y : Nat}
    (hNotNaN : isNaNBits f y = false) :
    RelaxNanRel f x y ↔ x = y := by
  constructor
  · intro h
    cases h with
    | inl hNan =>
      rw [hNotNaN] at hNan
      exact Bool.noConfusion hNan.2
    | inr hEq => exact hEq
  · intro hEq
    exact Or.inr hEq

/-! ## Part II: NaN Invariance of Bitwise Sign Ops & `nanChoices` Closure -/

private theorem signBitMask_eq_frac_mul_exp (f : IeeeFormat) :
    f.signBitMask = pow2 f.fractionBits * pow2 f.exponentBits := by
  cases f <;> rfl

private theorem pow2_width_eq_signBitMask_mul_two (f : IeeeFormat) :
    pow2 f.width = f.signBitMask * 2 := by
  cases f <;> rfl

private theorem unpack_add_mul_signBitMask (f : IeeeFormat) (a k : Nat) :
    (unpackBits f (a + f.signBitMask * k)).exponent = (unpackBits f a).exponent ∧
    (unpackBits f (a + f.signBitMask * k)).fraction = (unpackBits f a).fraction := by
  dsimp only [unpackBits]
  have hSplit : f.signBitMask * k = pow2 f.fractionBits * (pow2 f.exponentBits * k) := by
    rw [signBitMask_eq_frac_mul_exp f, Nat.mul_assoc]
  rw [hSplit]
  have hPosF : 0 < pow2 f.fractionBits := pow2_pos f.fractionBits
  have hFrac :
      Nat.mod (a + pow2 f.fractionBits * (pow2 f.exponentBits * k))
        (pow2 f.fractionBits) = Nat.mod a (pow2 f.fractionBits) :=
    Nat.add_mul_mod_self_left a (pow2 f.fractionBits) (pow2 f.exponentBits * k)
  have hDiv :
      Nat.div (a + pow2 f.fractionBits * (pow2 f.exponentBits * k))
        (pow2 f.fractionBits) =
      Nat.div a (pow2 f.fractionBits) + pow2 f.exponentBits * k :=
    Nat.add_mul_div_left a (pow2 f.exponentBits * k) hPosF
  have hExp :
      Nat.mod (Nat.div (a + pow2 f.fractionBits * (pow2 f.exponentBits * k))
        (pow2 f.fractionBits)) (pow2 f.exponentBits) =
      Nat.mod (Nat.div a (pow2 f.fractionBits)) (pow2 f.exponentBits) := by
    rw [hDiv]
    exact Nat.add_mul_mod_self_left _ (pow2 f.exponentBits) k
  exact ⟨hExp, hFrac⟩

private theorem isNaNBits_eq_of_exp_frac (f : IeeeFormat) {a b : Nat}
    (hExp : (unpackBits f a).exponent = (unpackBits f b).exponent)
    (hFrac : (unpackBits f a).fraction = (unpackBits f b).fraction) :
    isNaNBits f a = isNaNBits f b := by
  dsimp only [isNaNBits, decodeBits]
  rw [hExp, hFrac]
  cases Nat.beq (unpackBits f b).exponent f.allOnesExp with
  | true =>
    cases Nat.beq (unpackBits f b).fraction 0 with
    | true => rfl
    | false => rfl
  | false =>
    cases Nat.beq (unpackBits f b).exponent 0 with
    | true =>
      cases Nat.beq (unpackBits f b).fraction 0 with
      | true => rfl
      | false => rfl
    | false => rfl

/-- Reduction modulo `2^f.width` preserves `isNaNBits` unconditionally. -/
theorem isNaNBits_mod_pow2 (f : IeeeFormat) (bits : Nat) :
    isNaNBits f (Nat.mod bits (pow2 f.width)) = isNaNBits f bits := by
  have hDecomp :
      Nat.mod bits (pow2 f.width) + f.signBitMask * (2 * Nat.div bits (pow2 f.width)) =
        bits := by
    rw [← Nat.mul_assoc, ← pow2_width_eq_signBitMask_mul_two f,
      Nat.add_comm]
    exact Nat.div_add_mod bits (pow2 f.width)
  have hUnp := unpack_add_mul_signBitMask f (Nat.mod bits (pow2 f.width))
    (2 * Nat.div bits (pow2 f.width))
  rw [hDecomp] at hUnp
  exact isNaNBits_eq_of_exp_frac f hUnp.1.symm hUnp.2.symm

/-- `evalFloatAbs` preserves `isNaNBits` unconditionally. -/
theorem isNaNBits_evalFloatAbs (f : IeeeFormat) (bits : Nat) :
    isNaNBits f (evalFloatAbs f bits) = isNaNBits f bits := by
  dsimp only [evalFloatAbs]
  have hDecomp :
      Nat.mod bits f.signBitMask + f.signBitMask * Nat.div bits f.signBitMask = bits := by
    rw [Nat.add_comm]
    exact Nat.div_add_mod bits f.signBitMask
  have hUnp := unpack_add_mul_signBitMask f (Nat.mod bits f.signBitMask)
    (Nat.div bits f.signBitMask)
  rw [hDecomp] at hUnp
  exact isNaNBits_eq_of_exp_frac f hUnp.1.symm hUnp.2.symm

/-- `evalFloatNeg` preserves `isNaNBits` unconditionally. -/
theorem isNaNBits_evalFloatNeg (f : IeeeFormat) (bits : Nat) :
    isNaNBits f (evalFloatNeg f bits) = isNaNBits f bits := by
  rw [← isNaNBits_mod_pow2 f bits]
  dsimp only [evalFloatNeg]
  let b := Nat.mod bits (pow2 f.width)
  change isNaNBits f (match Nat.ble f.signBitMask b with
    | true => b - f.signBitMask
    | false => b + f.signBitMask) = isNaNBits f b
  cases hBle : Nat.ble f.signBitMask b with
  | true =>
    have hGe : f.signBitMask ≤ b := Nat.le_of_ble_eq_true hBle
    have hAdd : (b - f.signBitMask) + f.signBitMask * 1 = b := by
      rw [Nat.mul_one]
      exact Nat.sub_add_cancel hGe
    have hUnp := unpack_add_mul_signBitMask f (b - f.signBitMask) 1
    rw [hAdd] at hUnp
    exact isNaNBits_eq_of_exp_frac f hUnp.1.symm hUnp.2.symm
  | false =>
    have hAdd : b + f.signBitMask = b + f.signBitMask * 1 := by
      rw [Nat.mul_one]
    rw [hAdd]
    have hUnp := unpack_add_mul_signBitMask f b 1
    exact isNaNBits_eq_of_exp_frac f hUnp.1 hUnp.2

/-- `evalFloatCopysign` preserves `isNaNBits` of its magnitude operand
regardless of the sign operand. -/
theorem isNaNBits_evalFloatCopysign (f : IeeeFormat) (magBits sgnBits : Nat) :
    isNaNBits f (evalFloatCopysign f magBits sgnBits) = isNaNBits f magBits := by
  dsimp only [evalFloatCopysign]
  cases signBitOf f (Nat.mod sgnBits (pow2 f.width)) with
  | false => exact isNaNBits_evalFloatAbs f magBits
  | true =>
    have hAdd :
        evalFloatAbs f magBits + f.signBitMask =
          evalFloatAbs f magBits + f.signBitMask * 1 := by
      rw [Nat.mul_one]
    rw [hAdd]
    have hUnp := unpack_add_mul_signBitMask f (evalFloatAbs f magBits) 1
    exact (isNaNBits_eq_of_exp_frac f hUnp.1 hUnp.2).trans
      (isNaNBits_evalFloatAbs f magBits)

/-- Every quiet NaN is classified as NaN by `isNaNBits`. -/
theorem isNaNBits_of_isQuietNaNBits (f : IeeeFormat) {bits : Nat}
    (h : isQuietNaNBits f bits = true) :
    isNaNBits f bits = true := by
  dsimp only [isQuietNaNBits] at h
  dsimp only [isNaNBits]
  cases hDec : decodeBits f bits with
  | zero _ => rw [hDec] at h; exact Bool.noConfusion h
  | finite _ _ _ => rw [hDec] at h; exact Bool.noConfusion h
  | inf _ => rw [hDec] at h; exact Bool.noConfusion h
  | nan _ _ _ => rfl

private theorem isNaNBits_nanChoicesQuieted (target : IeeeFormat) :
    ∀ (inputs : List (IeeeFormat × Nat)) {x : Nat},
      x ∈ nanChoicesQuieted target inputs →
      isNaNBits target x = true ∧ x < pow2 target.width
  | [], _, hMem => nomatch hMem
  | inp :: rest, x, hMem => by
    dsimp only [nanChoicesQuieted, List.foldr] at hMem
    cases hNan : isNaNBits inp.1 (Nat.mod inp.2 (pow2 inp.1.width)) with
    | false =>
      rw [hNan] at hMem
      exact isNaNBits_nanChoicesQuieted target rest hMem
    | true =>
      rw [hNan] at hMem
      cases hMem with
      | head _ =>
        have hModMod :
            Nat.mod (Nat.mod inp.2 (pow2 inp.1.width)) (pow2 inp.1.width) =
              Nat.mod inp.2 (pow2 inp.1.width) :=
          Anneal.InitLemmas.nat_mod_mod inp.2 (pow2 inp.1.width)
        have hNanMod :
            isNaNBits inp.1
              (Nat.mod (Nat.mod inp.2 (pow2 inp.1.width)) (pow2 inp.1.width)) = true := by
          rw [hModMod]
          exact hNan
        have hQuiet := convertFloatBits_nan_isQuietNaNBits .tiesToEven inp.1 target hNanMod
        exact ⟨isNaNBits_of_isQuietNaNBits target hQuiet,
          convertFloatBits_lt .tiesToEven inp.1 target _⟩
      | tail _ hTail =>
        exact isNaNBits_nanChoicesQuieted target rest hTail

private theorem isNaNBits_encodeBits_nan (target : IeeeFormat) (neg : Bool)
    {frac : Nat} (hFracLt : frac < pow2 target.fractionBits)
    (hFracNe0 : Nat.beq frac 0 = false) :
    isNaNBits target (encodeBits target neg target.allOnesExp frac) = true ∧
      encodeBits target neg target.allOnesExp frac < pow2 target.width := by
  have hAllLt : target.allOnesExp < pow2 target.exponentBits := by
    cases target <;> decide
  have hLt := encodeBits_lt target neg hAllLt hFracLt
  refine ⟨?_, hLt⟩
  dsimp only [isNaNBits, decodeBits]
  rw [unpackBits_encodeBits target neg hAllLt hFracLt]
  dsimp only
  have hAllBeq : Nat.beq target.allOnesExp target.allOnesExp = true := by
    cases target <;> decide
  rw [hAllBeq, hFracNe0]

private theorem isNaNBits_nanChoicesSignaling (target : IeeeFormat) :
    ∀ (inputs : List (IeeeFormat × Nat)) {x : Nat},
      x ∈ nanChoicesSignaling target inputs →
      isNaNBits target x = true ∧ x < pow2 target.width
  | [], _, hMem => nomatch hMem
  | inp :: rest, x, hMem => by
    dsimp only [nanChoicesSignaling, List.foldr] at hMem
    cases hSig : isSignalingNaNBits inp.1 (Nat.mod inp.2 (pow2 inp.1.width)) with
    | false =>
      rw [hSig] at hMem
      exact isNaNBits_nanChoicesSignaling target rest hMem
    | true =>
      rw [hSig] at hMem
      dsimp only at hMem
      let converted := evalFloatToFloatRoundTiesToEven inp.1 target
        (Nat.mod inp.2 (pow2 inp.1.width))
      let c := unpackBits target converted
      let lower := Nat.mod c.fraction target.quietBitMask
      change x ∈ (match Nat.beq lower 0 with
        | true => nanChoicesSignaling target rest
        | false => encodeBits target c.neg target.allOnesExp lower ::
            nanChoicesSignaling target rest) at hMem
      cases hLow0 : Nat.beq lower 0 with
      | true =>
        rw [hLow0] at hMem
        exact isNaNBits_nanChoicesSignaling target rest hMem
      | false =>
        rw [hLow0] at hMem
        cases hMem with
        | head _ =>
          have hMaskPos : 0 < target.quietBitMask := by cases target <;> decide
          have hMaskLt : target.quietBitMask < pow2 target.fractionBits := by
            cases target <;> decide
          have hLowLt : lower < pow2 target.fractionBits :=
            Nat.lt_trans (Nat.mod_lt c.fraction hMaskPos) hMaskLt
          exact isNaNBits_encodeBits_nan target c.neg hLowLt hLow0
        | tail _ hTail =>
          exact isNaNBits_nanChoicesSignaling target rest hTail

private theorem isNaNBits_expandNanSigns (target : IeeeFormat) :
    ∀ (cands : List Nat),
      (∀ c, c ∈ cands → isNaNBits target c = true ∧ c < pow2 target.width) →
      ∀ {x : Nat}, x ∈ expandNanSigns target cands →
        isNaNBits target x = true ∧ x < pow2 target.width
  | [], _, _, hMem => nomatch hMem
  | cand :: rest, hAll, x, hMem => by
    dsimp only [expandNanSigns, List.foldr] at hMem
    cases hMem with
    | head _ => exact hAll cand (List.Mem.head rest)
    | tail _ hTail =>
      cases hTail with
      | head _ =>
        have hCand := hAll cand (List.Mem.head rest)
        have hNegNan : isNaNBits target (evalFloatNeg target cand) = true := by
          rw [isNaNBits_evalFloatNeg]
          exact hCand.1
        exact ⟨hNegNan, evalFloatNeg_lt target cand⟩
      | tail _ hRest =>
        exact isNaNBits_expandNanSigns target rest
          (fun c hc => hAll c (List.Mem.tail cand hc)) hRest

private theorem mem_of_mem_append {α : Type} {x : α} :
    ∀ {xs ys : List α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | y :: _, _, .tail _ h =>
    match mem_of_mem_append h with
    | .inl hx => Or.inl (.tail y hx)
    | .inr hy => Or.inr hy

private theorem nanChoices_inv (target : IeeeFormat)
    (inputs : List (IeeeFormat × Nat)) (mode : FloatArithMode) {x : Nat}
    (hMem : x ∈ nanChoices target inputs mode) :
    isNaNBits target x = true ∧ x < pow2 target.width := by
  cases mode with
  | deterministic =>
    dsimp only [nanChoices] at hMem
    cases hMem with
    | head _ => exact ⟨isNaNBits_preferredNaNBits target, preferredNaNBits_lt target⟩
    | tail _ hNil => nomatch hNil
  | nondeterministic =>
    dsimp only [nanChoices] at hMem
    have hBase :
        ∀ c, c ∈ preferredNaNBits target ::
            (nanChoicesQuieted target inputs ++ nanChoicesSignaling target inputs) →
          isNaNBits target c = true ∧ c < pow2 target.width := by
      intro c hc
      cases hc with
      | head _ => exact ⟨isNaNBits_preferredNaNBits target, preferredNaNBits_lt target⟩
      | tail _ hApp =>
        cases mem_of_mem_append hApp with
        | inl hQ => exact isNaNBits_nanChoicesQuieted target inputs hQ
        | inr hS => exact isNaNBits_nanChoicesSignaling target inputs hS
    exact isNaNBits_expandNanSigns target _ hBase hMem

/-- Every bit pattern admitted by RFC 3514 `nanChoices` is a NaN in `target`. -/
theorem isNaNBits_of_mem_nanChoices (target : IeeeFormat)
    (inputs : List (IeeeFormat × Nat)) (mode : FloatArithMode) {x : Nat}
    (hMem : x ∈ nanChoices target inputs mode) :
    isNaNBits target x = true :=
  (nanChoices_inv target inputs mode hMem).1

/-- Every bit pattern admitted by `nanChoices` fits in `target.width` bits. -/
theorem lt_pow2_of_mem_nanChoices (target : IeeeFormat)
    (inputs : List (IeeeFormat × Nat)) (mode : FloatArithMode) {x : Nat}
    (hMem : x ∈ nanChoices target inputs mode) :
    x < pow2 target.width :=
  (nanChoices_inv target inputs mode hMem).2

/-! ## Part III: Bitwise Sign Congruence (`neg`, `abs`, `copysign`) -/

/-- Congruence of `evalFloatNeg` under `RelaxNanRel`. -/
theorem relaxNan_evalFloatNeg (f : IeeeFormat) {x y : Nat}
    (h : RelaxNanRel f x y) :
    RelaxNanRel f (evalFloatNeg f x) (evalFloatNeg f y) := by
  cases h with
  | inr hEq =>
    rw [hEq]
    exact relaxNan_refl f _
  | inl hNan =>
    refine Or.inl ⟨?_, ?_⟩
    · rw [isNaNBits_evalFloatNeg]; exact hNan.1
    · rw [isNaNBits_evalFloatNeg]; exact hNan.2

/-- Congruence of `evalFloatAbs` under `RelaxNanRel`. -/
theorem relaxNan_evalFloatAbs (f : IeeeFormat) {x y : Nat}
    (h : RelaxNanRel f x y) :
    RelaxNanRel f (evalFloatAbs f x) (evalFloatAbs f y) := by
  cases h with
  | inr hEq =>
    rw [hEq]
    exact relaxNan_refl f _
  | inl hNan =>
    refine Or.inl ⟨?_, ?_⟩
    · rw [isNaNBits_evalFloatAbs]; exact hNan.1
    · rw [isNaNBits_evalFloatAbs]; exact hNan.2

/-- Congruence of `evalFloatCopysign` when magnitudes are `RelaxNanRel` and sign
operands have equal sign bits. Note that IEEE-754 `copysign` observes the sign
bit of `sgn` even when `sgn` is NaN, so agreement of `signBitOf` (or non-NaN
`sgn`) is necessary when `mag` is non-NaN. -/
theorem relaxNan_evalFloatCopysign (f : IeeeFormat) {m1 m2 s1 s2 : Nat}
    (hm : RelaxNanRel f m1 m2)
    (hs : signBitOf f (Nat.mod s1 (pow2 f.width)) =
      signBitOf f (Nat.mod s2 (pow2 f.width))) :
    RelaxNanRel f (evalFloatCopysign f m1 s1) (evalFloatCopysign f m2 s2) := by
  cases hm with
  | inr hEq =>
    rw [hEq]
    refine Or.inr ?_
    dsimp only [evalFloatCopysign]
    rw [hs]
  | inl hNan =>
    refine Or.inl ⟨?_, ?_⟩
    · rw [isNaNBits_evalFloatCopysign]; exact hNan.1
    · rw [isNaNBits_evalFloatCopysign]; exact hNan.2

/-- Congruence of `evalFloatCopysign` with a shared sign operand `sgn`. -/
theorem relaxNan_evalFloatCopysign_fixedSign (f : IeeeFormat) {m1 m2 : Nat}
    (sgn : Nat) (hm : RelaxNanRel f m1 m2) :
    RelaxNanRel f (evalFloatCopysign f m1 sgn) (evalFloatCopysign f m2 sgn) :=
  relaxNan_evalFloatCopysign f hm rfl

/-- Congruence of `evalFloatCopysign` when both arguments are `RelaxNanRel` and
the sign operand is non-NaN. -/
theorem relaxNan_evalFloatCopysign_notNanSign (f : IeeeFormat) {m1 m2 s1 s2 : Nat}
    (hm : RelaxNanRel f m1 m2) (hs : RelaxNanRel f s1 s2)
    (hNotNaN : isNaNBits f s1 = false) :
    RelaxNanRel f (evalFloatCopysign f m1 s1) (evalFloatCopysign f m2 s2) := by
  have hEqS : s1 = s2 := (relaxNan_of_not_nan_left f hNotNaN).mp hs
  rw [hEqS]
  exact relaxNan_evalFloatCopysign_fixedSign f s2 hm

/-- Combined bitwise sign-operation congruence pack for `neg`, `abs`, and
`copysign` (for any fixed sign operand `s`). -/
theorem relaxNan_neg_abs_copysign (f : IeeeFormat) {x y : Nat} (s : Nat)
    (h : RelaxNanRel f x y) :
    RelaxNanRel f (evalFloatNeg f x) (evalFloatNeg f y) ∧
    RelaxNanRel f (evalFloatAbs f x) (evalFloatAbs f y) ∧
    RelaxNanRel f (evalFloatCopysign f x s) (evalFloatCopysign f y s) :=
  ⟨relaxNan_evalFloatNeg f h,
   relaxNan_evalFloatAbs f h,
   relaxNan_evalFloatCopysign_fixedSign f s h⟩

/-! ## Part IV: Mode Monotonicity & Arithmetic / FMA / Cast Congruence -/

/-- Precision-nondeterminism order on `FloatArithMode`: `.deterministic` refines
`.nondeterministic`. -/
@[expose] def FloatArithMode.le : FloatArithMode → FloatArithMode → Prop
  | .deterministic, .deterministic => True
  | .deterministic, .nondeterministic => True
  | .nondeterministic, .deterministic => False
  | .nondeterministic, .nondeterministic => True

/-- Reflexivity of `FloatArithMode.le`. -/
theorem floatArithMode_le_refl (m : FloatArithMode) : m.le m := by
  cases m with
  | deterministic => exact True.intro
  | nondeterministic => exact True.intro

/-- Transitivity of `FloatArithMode.le`. -/
theorem floatArithMode_le_trans {m1 m2 m3 : FloatArithMode}
    (h12 : m1.le m2) (h23 : m2.le m3) : m1.le m3 := by
  cases m1 with
  | deterministic =>
    cases m3 with
    | deterministic => exact True.intro
    | nondeterministic => exact True.intro
  | nondeterministic =>
    cases m2 with
    | deterministic => exact False.elim h12
    | nondeterministic => exact h23

/-- Monotonicity of `EvalFloatBinOpRel` in `FloatArithMode`. -/
theorem evalFloatBinOpRel_mono {m1 m2 : FloatArithMode} (hm : m1.le m2)
    (op : FloatBinOp) (f : IeeeFormat) {l r out : Nat}
    (h : EvalFloatBinOpRel m1 op f l r out) :
    EvalFloatBinOpRel m2 op f l r out := by
  cases m1 with
  | deterministic =>
    cases m2 with
    | deterministic => exact h
    | nondeterministic => exact evalFloatBinOpRel_det_imp_nondet op f h
  | nondeterministic =>
    cases m2 with
    | deterministic => exact False.elim hm
    | nondeterministic => exact h

/-- Monotonicity of `EvalFloatFmaRel` in `FloatArithMode`. -/
theorem evalFloatFmaRel_mono {m1 m2 : FloatArithMode} (hm : m1.le m2)
    (f : IeeeFormat) {a b c out : Nat}
    (h : EvalFloatFmaRel m1 f a b c out) :
    EvalFloatFmaRel m2 f a b c out := by
  cases m1 with
  | deterministic =>
    cases m2 with
    | deterministic => exact h
    | nondeterministic => exact evalFloatFmaRel_det_imp_nondet f h
  | nondeterministic =>
    cases m2 with
    | deterministic => exact False.elim hm
    | nondeterministic => exact h

/-- Monotonicity of `EvalFloatToFloatRel` in `FloatArithMode`. -/
theorem evalFloatToFloatRel_mono {m1 m2 : FloatArithMode} (hm : m1.le m2)
    (src dst : IeeeFormat) {bits out : Nat}
    (h : EvalFloatToFloatRel m1 src dst bits out) :
    EvalFloatToFloatRel m2 src dst bits out := by
  cases m1 with
  | deterministic =>
    cases m2 with
    | deterministic => exact h
    | nondeterministic => exact evalFloatToFloatRel_det_imp_nondet src dst h
  | nondeterministic =>
    cases m2 with
    | deterministic => exact False.elim hm
    | nondeterministic => exact h

/-- Monotonicity of `EvalRelaxedFmaRel` in `FloatArithMode`. -/
theorem evalRelaxedFmaRel_mono {m1 m2 : FloatArithMode} (hm : m1.le m2)
    (f : IeeeFormat) {a b c out : Nat}
    (h : EvalRelaxedFmaRel m1 f a b c out) :
    EvalRelaxedFmaRel m2 f a b c out := by
  cases h with
  | inl hFused => exact Or.inl (evalFloatFmaRel_mono hm f hFused)
  | inr hUnfused =>
    cases hUnfused with
    | intro mid hPair =>
      exact Or.inr ⟨mid,
        evalFloatBinOpRel_mono hm .mul f hPair.1,
        evalFloatBinOpRel_mono hm .add f hPair.2⟩

private theorem decodeBits_nan_of_isNaNBits (f : IeeeFormat) {bits : Nat}
    (h : isNaNBits f bits = true) :
    ∃ neg q p, decodeBits f (Nat.mod bits (pow2 f.width)) = .nan neg q p := by
  have hMod : isNaNBits f (Nat.mod bits (pow2 f.width)) = true := by
    rw [isNaNBits_mod_pow2]
    exact h
  dsimp only [isNaNBits] at hMod
  cases hDec : decodeBits f (Nat.mod bits (pow2 f.width)) with
  | zero _ => rw [hDec] at hMod; exact Bool.noConfusion hMod
  | finite _ _ _ => rw [hDec] at hMod; exact Bool.noConfusion hMod
  | inf _ => rw [hDec] at hMod; exact Bool.noConfusion hMod
  | nan neg q p => exact ⟨neg, q, p, rfl⟩

/-- Any NaN left operand forces `evalFloatArithBase` to return
`preferredNaNBits f`. -/
theorem evalFloatArithBase_nan_left (op : FloatBinOp) (f : IeeeFormat)
    {l : Nat} (r : Nat) (hl : isNaNBits f l = true) :
    evalFloatArithBase op f l r = preferredNaNBits f := by
  cases decodeBits_nan_of_isNaNBits f hl with
  | intro neg h1 =>
    cases h1 with
    | intro q h2 =>
      cases h2 with
      | intro p hDec =>
        cases op with
        | add =>
          dsimp only [evalFloatArithBase]
          rw [hDec]
          rfl
        | sub =>
          dsimp only [evalFloatArithBase]
          rw [hDec]
          rfl
        | mul =>
          dsimp only [evalFloatArithBase]
          rw [hDec]
        | div =>
          dsimp only [evalFloatArithBase]
          rw [hDec]
        | rem =>
          dsimp only [evalFloatArithBase]
          rw [hDec]

private theorem exactSumFloat_nan_right (f : IeeeFormat) (l : FloatKind)
    (neg q : Bool) (p : Nat) :
    exactSumFloat f l (.nan neg q p) = preferredNaNBits f := by
  cases l with
  | zero _ => rfl
  | finite _ _ _ => rfl
  | inf _ => rfl
  | nan _ _ _ => rfl

/-- Any NaN right operand forces `evalFloatArithBase` to return
`preferredNaNBits f`. -/
theorem evalFloatArithBase_nan_right (op : FloatBinOp) (f : IeeeFormat)
    (l : Nat) {r : Nat} (hr : isNaNBits f r = true) :
    evalFloatArithBase op f l r = preferredNaNBits f := by
  cases decodeBits_nan_of_isNaNBits f hr with
  | intro neg h1 =>
    cases h1 with
    | intro q h2 =>
      cases h2 with
      | intro p hDec =>
        cases op with
        | add =>
          dsimp only [evalFloatArithBase]
          rw [hDec]
          exact exactSumFloat_nan_right f _ neg q p
        | sub =>
          dsimp only [evalFloatArithBase]
          rw [hDec]
          dsimp only [negateFloatKind]
          exact exactSumFloat_nan_right f _ (!neg) q p
        | mul =>
          dsimp only [evalFloatArithBase]
          rw [hDec]
          cases decodeBits f (Nat.mod l (pow2 f.width)) with
          | zero _ => rfl
          | finite _ _ _ => rfl
          | inf _ => rfl
          | nan _ _ _ => rfl
        | div =>
          dsimp only [evalFloatArithBase]
          rw [hDec]
          cases decodeBits f (Nat.mod l (pow2 f.width)) with
          | zero _ => rfl
          | finite _ _ _ => rfl
          | inf _ => rfl
          | nan _ _ _ => rfl
        | rem =>
          dsimp only [evalFloatArithBase]
          rw [hDec]
          cases decodeBits f (Nat.mod l (pow2 f.width)) with
          | zero _ => rfl
          | finite _ _ _ => rfl
          | inf _ => rfl
          | nan _ _ _ => rfl

/-- `evalFloatArithBase` is strictly invariant under `RelaxNanRel` on both
operands. -/
theorem evalFloatArithBase_congr_relaxNan (op : FloatBinOp) (f : IeeeFormat)
    {l1 l2 r1 r2 : Nat} (hl : RelaxNanRel f l1 l2) (hr : RelaxNanRel f r1 r2) :
    evalFloatArithBase op f l1 r1 = evalFloatArithBase op f l2 r2 := by
  cases hl with
  | inl hNanL =>
    rw [evalFloatArithBase_nan_left op f r1 hNanL.1,
      evalFloatArithBase_nan_left op f r2 hNanL.2]
  | inr hEqL =>
    cases hr with
    | inl hNanR =>
      rw [evalFloatArithBase_nan_right op f l1 hNanR.1,
        evalFloatArithBase_nan_right op f l2 hNanR.2]
    | inr hEqR =>
      rw [hEqL, hEqR]

/-- Any outcome of `EvalFloatBinOpRel` (under any `FloatArithMode`) is
`RelaxNanRel`-equivalent to the deterministic base result
`evalFloatArithBase`. -/
theorem relaxNan_binOp_rel_base (mode : FloatArithMode) (op : FloatBinOp)
    (f : IeeeFormat) {l r out : Nat}
    (h : EvalFloatBinOpRel mode op f l r out) :
    RelaxNanRel f out (evalFloatArithBase op f l r) := by
  dsimp only [EvalFloatBinOpRel] at h
  revert h
  cases hBase : isNaNBits f (evalFloatArithBase op f l r) with
  | false =>
    intro hEq
    exact Or.inr hEq
  | true =>
    intro hMem
    exact Or.inl ⟨isNaNBits_of_mem_nanChoices f _ mode hMem, hBase⟩

/-- Compositional binary-arithmetic congruence across arbitrary `FloatArithMode`
choices (`m1`, `m2`): `RelaxNanRel`-related inputs produce `RelaxNanRel`-related
outputs under `EvalFloatBinOpRel`. -/
theorem relaxNan_binOp_sound (m1 m2 : FloatArithMode) (op : FloatBinOp)
    (f : IeeeFormat) {l1 l2 r1 r2 out1 out2 : Nat}
    (hl : RelaxNanRel f l1 l2) (hr : RelaxNanRel f r1 r2)
    (h1 : EvalFloatBinOpRel m1 op f l1 r1 out1)
    (h2 : EvalFloatBinOpRel m2 op f l2 r2 out2) :
    RelaxNanRel f out1 out2 := by
  have hb1 : RelaxNanRel f out1 (evalFloatArithBase op f l1 r1) :=
    relaxNan_binOp_rel_base m1 op f h1
  have hb2 : RelaxNanRel f out2 (evalFloatArithBase op f l2 r2) :=
    relaxNan_binOp_rel_base m2 op f h2
  have hBaseEq : evalFloatArithBase op f l1 r1 = evalFloatArithBase op f l2 r2 :=
    evalFloatArithBase_congr_relaxNan op f hl hr
  rw [hBaseEq] at hb1
  exact relaxNan_trans hb1 (relaxNan_symm hb2)

/-- Non-NaN collapse for `EvalFloatBinOpRel`: whenever the base result is
non-NaN, `RelaxNanRel`-related inputs force exact bit equality `out1 = out2`
across arbitrary `FloatArithMode`s. -/
theorem relaxNan_binOp_nonNan_collapse (m1 m2 : FloatArithMode) (op : FloatBinOp)
    (f : IeeeFormat) {l1 l2 r1 r2 out1 out2 : Nat}
    (hl : RelaxNanRel f l1 l2) (hr : RelaxNanRel f r1 r2)
    (hNotNaN : isNaNBits f (evalFloatArithBase op f l1 r1) = false)
    (h1 : EvalFloatBinOpRel m1 op f l1 r1 out1)
    (h2 : EvalFloatBinOpRel m2 op f l2 r2 out2) :
    out1 = out2 := by
  have hBaseEq : evalFloatArithBase op f l1 r1 = evalFloatArithBase op f l2 r2 :=
    evalFloatArithBase_congr_relaxNan op f hl hr
  have hNotNaN2 : isNaNBits f (evalFloatArithBase op f l2 r2) = false := by
    rw [← hBaseEq]
    exact hNotNaN
  have hOut1 : out1 = evalFloatArithBase op f l1 r1 :=
    (evalFloatBinOpRel_of_not_nan m1 op f out1 hNotNaN).mp h1
  have hOut2 : out2 = evalFloatArithBase op f l2 r2 :=
    (evalFloatBinOpRel_of_not_nan m2 op f out2 hNotNaN2).mp h2
  rw [hOut1, hOut2, hBaseEq]

/-- Any NaN first operand forces `evalFloatFmaBase` to return
`preferredNaNBits f`. -/
theorem evalFloatFmaBase_nan_a (f : IeeeFormat) {a : Nat} (b c : Nat)
    (ha : isNaNBits f a = true) :
    evalFloatFmaBase f a b c = preferredNaNBits f := by
  cases decodeBits_nan_of_isNaNBits f ha with
  | intro neg h1 =>
    cases h1 with
    | intro q h2 =>
      cases h2 with
      | intro p hDec =>
        dsimp only [evalFloatFmaBase]
        rw [hDec]

/-- Any NaN second operand forces `evalFloatFmaBase` to return
`preferredNaNBits f`. -/
theorem evalFloatFmaBase_nan_b (f : IeeeFormat) (a : Nat) {b : Nat} (c : Nat)
    (hb : isNaNBits f b = true) :
    evalFloatFmaBase f a b c = preferredNaNBits f := by
  cases decodeBits_nan_of_isNaNBits f hb with
  | intro neg h1 =>
    cases h1 with
    | intro q h2 =>
      cases h2 with
      | intro p hDec =>
        dsimp only [evalFloatFmaBase]
        rw [hDec]
        cases decodeBits f (Nat.mod a (pow2 f.width)) with
        | zero _ => rfl
        | finite _ _ _ => rfl
        | inf _ => rfl
        | nan _ _ _ => rfl

/-- Any NaN third operand forces `evalFloatFmaBase` to return
`preferredNaNBits f`. -/
theorem evalFloatFmaBase_nan_c (f : IeeeFormat) (a b : Nat) {c : Nat}
    (hc : isNaNBits f c = true) :
    evalFloatFmaBase f a b c = preferredNaNBits f := by
  cases decodeBits_nan_of_isNaNBits f hc with
  | intro neg h1 =>
    cases h1 with
    | intro q h2 =>
      cases h2 with
      | intro p hDec =>
        dsimp only [evalFloatFmaBase]
        rw [hDec]
        cases decodeBits f (Nat.mod a (pow2 f.width)) with
        | nan _ _ _ => rfl
        | zero _ =>
          cases decodeBits f (Nat.mod b (pow2 f.width)) with
          | zero _ => rfl
          | finite _ _ _ => rfl
          | inf _ => rfl
          | nan _ _ _ => rfl
        | finite _ _ _ =>
          cases decodeBits f (Nat.mod b (pow2 f.width)) with
          | zero _ => rfl
          | finite _ _ _ => rfl
          | inf _ => rfl
          | nan _ _ _ => rfl
        | inf _ =>
          cases decodeBits f (Nat.mod b (pow2 f.width)) with
          | zero _ => rfl
          | finite _ _ _ => rfl
          | inf _ => rfl
          | nan _ _ _ => rfl

/-- `evalFloatFmaBase` is strictly invariant under `RelaxNanRel` on all three
operands. -/
theorem evalFloatFmaBase_congr_relaxNan (f : IeeeFormat)
    {a1 a2 b1 b2 c1 c2 : Nat}
    (ha : RelaxNanRel f a1 a2) (hb : RelaxNanRel f b1 b2)
    (hc : RelaxNanRel f c1 c2) :
    evalFloatFmaBase f a1 b1 c1 = evalFloatFmaBase f a2 b2 c2 := by
  cases ha with
  | inl hNanA =>
    rw [evalFloatFmaBase_nan_a f b1 c1 hNanA.1,
      evalFloatFmaBase_nan_a f b2 c2 hNanA.2]
  | inr hEqA =>
    cases hb with
    | inl hNanB =>
      rw [evalFloatFmaBase_nan_b f a1 c1 hNanB.1,
        evalFloatFmaBase_nan_b f a2 c2 hNanB.2]
    | inr hEqB =>
      cases hc with
      | inl hNanC =>
        rw [evalFloatFmaBase_nan_c f a1 b1 hNanC.1,
          evalFloatFmaBase_nan_c f a2 b2 hNanC.2]
      | inr hEqC =>
        rw [hEqA, hEqB, hEqC]

/-- Any outcome of `EvalFloatFmaRel` is `RelaxNanRel`-equivalent to the
deterministic base FMA result `evalFloatFmaBase`. -/
theorem relaxNan_fma_rel_base (mode : FloatArithMode) (f : IeeeFormat)
    {a b c out : Nat} (h : EvalFloatFmaRel mode f a b c out) :
    RelaxNanRel f out (evalFloatFmaBase f a b c) := by
  dsimp only [EvalFloatFmaRel] at h
  revert h
  cases hBase : isNaNBits f (evalFloatFmaBase f a b c) with
  | false =>
    intro hEq
    exact Or.inr hEq
  | true =>
    intro hMem
    exact Or.inl ⟨isNaNBits_of_mem_nanChoices f _ mode hMem, hBase⟩

/-- Compositional FMA congruence across arbitrary `FloatArithMode` choices
(`m1`, `m2`): `RelaxNanRel`-related inputs produce `RelaxNanRel`-related outputs
under `EvalFloatFmaRel`. -/
theorem relaxNan_fma_sound (m1 m2 : FloatArithMode) (f : IeeeFormat)
    {a1 a2 b1 b2 c1 c2 out1 out2 : Nat}
    (ha : RelaxNanRel f a1 a2) (hb : RelaxNanRel f b1 b2)
    (hc : RelaxNanRel f c1 c2)
    (h1 : EvalFloatFmaRel m1 f a1 b1 c1 out1)
    (h2 : EvalFloatFmaRel m2 f a2 b2 c2 out2) :
    RelaxNanRel f out1 out2 := by
  have hb1 : RelaxNanRel f out1 (evalFloatFmaBase f a1 b1 c1) :=
    relaxNan_fma_rel_base m1 f h1
  have hb2 : RelaxNanRel f out2 (evalFloatFmaBase f a2 b2 c2) :=
    relaxNan_fma_rel_base m2 f h2
  have hBaseEq : evalFloatFmaBase f a1 b1 c1 = evalFloatFmaBase f a2 b2 c2 :=
    evalFloatFmaBase_congr_relaxNan f ha hb hc
  rw [hBaseEq] at hb1
  exact relaxNan_trans hb1 (relaxNan_symm hb2)

/-- Non-NaN collapse for `EvalFloatFmaRel`: whenever `evalFloatFmaBase` is
non-NaN, `RelaxNanRel`-related inputs force exact bit equality `out1 = out2`
across arbitrary `FloatArithMode`s. -/
theorem relaxNan_fma_nonNan_collapse (m1 m2 : FloatArithMode) (f : IeeeFormat)
    {a1 a2 b1 b2 c1 c2 out1 out2 : Nat}
    (ha : RelaxNanRel f a1 a2) (hb : RelaxNanRel f b1 b2)
    (hc : RelaxNanRel f c1 c2)
    (hNotNaN : isNaNBits f (evalFloatFmaBase f a1 b1 c1) = false)
    (h1 : EvalFloatFmaRel m1 f a1 b1 c1 out1)
    (h2 : EvalFloatFmaRel m2 f a2 b2 c2 out2) :
    out1 = out2 := by
  have hBaseEq : evalFloatFmaBase f a1 b1 c1 = evalFloatFmaBase f a2 b2 c2 :=
    evalFloatFmaBase_congr_relaxNan f ha hb hc
  have hNotNaN2 : isNaNBits f (evalFloatFmaBase f a2 b2 c2) = false := by
    rw [← hBaseEq]
    exact hNotNaN
  have hOut1 : out1 = evalFloatFmaBase f a1 b1 c1 :=
    (evalFloatFmaRel_of_not_nan m1 f out1 hNotNaN).mp h1
  have hOut2 : out2 = evalFloatFmaBase f a2 b2 c2 :=
    (evalFloatFmaRel_of_not_nan m2 f out2 hNotNaN2).mp h2
  rw [hOut1, hOut2, hBaseEq]

/-- Compositional congruence for double-rounded unfused `mul` + `add` chains
via `relaxNan_binOp_sound`. -/
theorem relaxNan_unfusedMulAdd_sound (m1 m2 : FloatArithMode) (f : IeeeFormat)
    {a1 a2 b1 b2 c1 c2 mid1 mid2 out1 out2 : Nat}
    (ha : RelaxNanRel f a1 a2) (hb : RelaxNanRel f b1 b2)
    (hc : RelaxNanRel f c1 c2)
    (hMul1 : EvalFloatBinOpRel m1 .mul f a1 b1 mid1)
    (hAdd1 : EvalFloatBinOpRel m1 .add f mid1 c1 out1)
    (hMul2 : EvalFloatBinOpRel m2 .mul f a2 b2 mid2)
    (hAdd2 : EvalFloatBinOpRel m2 .add f mid2 c2 out2) :
    RelaxNanRel f out1 out2 :=
  relaxNan_binOp_sound m1 m2 .add f
    (relaxNan_binOp_sound m1 m2 .mul f ha hb hMul1 hMul2)
    hc hAdd1 hAdd2

/-- Any outcome of `EvalFloatToFloatRel` is `RelaxNanRel`-equivalent to the
deterministic base conversion `evalFloatToFloatRoundTiesToEven`. -/
theorem relaxNan_floatToFloat_rel_base (mode : FloatArithMode)
    (src dst : IeeeFormat) {bits out : Nat}
    (h : EvalFloatToFloatRel mode src dst bits out) :
    RelaxNanRel dst out (evalFloatToFloatRoundTiesToEven src dst bits) := by
  dsimp only [EvalFloatToFloatRel] at h
  revert h
  cases hBase : isNaNBits dst (evalFloatToFloatRoundTiesToEven src dst bits) with
  | false =>
    intro hEq
    exact Or.inr hEq
  | true =>
    intro hMem
    exact Or.inl ⟨isNaNBits_of_mem_nanChoices dst _ mode hMem, hBase⟩

/-- Compositional float-to-float cast congruence under `RelaxNanRel`. -/
theorem relaxNan_floatToFloat_sound (m1 m2 : FloatArithMode)
    (src dst : IeeeFormat) {x1 x2 out1 out2 : Nat}
    (hx : RelaxNanRel src x1 x2)
    (h1 : EvalFloatToFloatRel m1 src dst x1 out1)
    (h2 : EvalFloatToFloatRel m2 src dst x2 out2) :
    RelaxNanRel dst out1 out2 := by
  have hb1 := relaxNan_floatToFloat_rel_base m1 src dst h1
  have hb2 := relaxNan_floatToFloat_rel_base m2 src dst h2
  cases hx with
  | inr hEq =>
    rw [hEq] at hb1
    exact relaxNan_trans hb1 (relaxNan_symm hb2)
  | inl hNan =>
    have hMod1 : isNaNBits src (Nat.mod x1 (pow2 src.width)) = true := by
      rw [isNaNBits_mod_pow2]; exact hNan.1
    have hMod2 : isNaNBits src (Nat.mod x2 (pow2 src.width)) = true := by
      rw [isNaNBits_mod_pow2]; exact hNan.2
    have hBase1 : isNaNBits dst (evalFloatToFloatRoundTiesToEven src dst x1) = true :=
      isNaNBits_of_isQuietNaNBits dst
        (convertFloatBits_nan_isQuietNaNBits .tiesToEven src dst hMod1)
    have hBase2 : isNaNBits dst (evalFloatToFloatRoundTiesToEven src dst x2) = true :=
      isNaNBits_of_isQuietNaNBits dst
        (convertFloatBits_nan_isQuietNaNBits .tiesToEven src dst hMod2)
    exact relaxNan_trans hb1
      (relaxNan_trans (Or.inl ⟨hBase1, hBase2⟩) (relaxNan_symm hb2))

/-- Congruence of `evalFloatPartialCompare` under `RelaxNanRel`. -/
theorem relaxNan_evalFloatPartialCompare (f : IeeeFormat)
    {l1 l2 r1 r2 : Nat} (hl : RelaxNanRel f l1 l2) (hr : RelaxNanRel f r1 r2) :
    evalFloatPartialCompare f l1 r1 = evalFloatPartialCompare f l2 r2 := by
  cases hl with
  | inl hNanL =>
    cases decodeBits_nan_of_isNaNBits f hNanL.1 with
    | intro n1 h1 =>
      cases h1 with
      | intro q1 h2 =>
        cases h2 with
        | intro p1 hDec1 =>
          cases decodeBits_nan_of_isNaNBits f hNanL.2 with
          | intro n2 h3 =>
            cases h3 with
            | intro q2 h4 =>
              cases h4 with
              | intro p2 hDec2 =>
                dsimp only [evalFloatPartialCompare]
                rw [hDec1, hDec2]
  | inr hEqL =>
    cases hr with
    | inr hEqR => rw [hEqL, hEqR]
    | inl hNanR =>
      cases decodeBits_nan_of_isNaNBits f hNanR.1 with
      | intro n1 h1 =>
        cases h1 with
        | intro q1 h2 =>
          cases h2 with
          | intro p1 hDec1 =>
            cases decodeBits_nan_of_isNaNBits f hNanR.2 with
            | intro n2 h3 =>
              cases h3 with
              | intro q2 h4 =>
                cases h4 with
                | intro p2 hDec2 =>
                  dsimp only [evalFloatPartialCompare]
                  rw [hEqL, hDec1, hDec2]
                  cases decodeBits f (Nat.mod l2 (pow2 f.width)) with
                  | zero _ => rfl
                  | finite _ _ _ => rfl
                  | inf _ => rfl
                  | nan _ _ _ => rfl

/-- Congruence of `evalFloatCmp` under `RelaxNanRel`. -/
theorem relaxNan_evalFloatCmp (op : FloatCmpOp) (f : IeeeFormat)
    {l1 l2 r1 r2 : Nat} (hl : RelaxNanRel f l1 l2) (hr : RelaxNanRel f r1 r2) :
    evalFloatCmp op f l1 r1 = evalFloatCmp op f l2 r2 := by
  dsimp only [evalFloatCmp]
  rw [relaxNan_evalFloatPartialCompare f hl hr]

/-- Congruence of saturating `evalFloatToIntSaturating` under `RelaxNanRel`. -/
theorem relaxNan_evalFloatToIntSaturating (src : IeeeFormat)
    (target : FloatIntTarget) (pw : FloatPtrWidth) {x y : Nat}
    (h : RelaxNanRel src x y) :
    evalFloatToIntSaturating src x target pw =
      evalFloatToIntSaturating src y target pw := by
  cases h with
  | inr hEq => rw [hEq]
  | inl hNan =>
    have hm1 : isNaNBits src (Nat.mod x (pow2 src.width)) = true := by
      rw [isNaNBits_mod_pow2]; exact hNan.1
    have hm2 : isNaNBits src (Nat.mod y (pow2 src.width)) = true := by
      rw [isNaNBits_mod_pow2]; exact hNan.2
    have hb1 := evalFloatToIntSaturating_of_isNaN src target pw hm1
    have hb2 := evalFloatToIntSaturating_of_isNaN src target pw hm2
    dsimp only [evalFloatToIntSaturating] at hb1 hb2
    dsimp only [evalFloatToIntSaturating]
    rw [hb1, hb2]

/-- Congruence of checked `evalFloatToIntChecked` under `RelaxNanRel`. -/
theorem relaxNan_evalFloatToIntChecked (src : IeeeFormat)
    (target : FloatIntTarget) (pw : FloatPtrWidth) {x y : Nat}
    (h : RelaxNanRel src x y) :
    evalFloatToIntChecked src x target pw =
      evalFloatToIntChecked src y target pw := by
  cases h with
  | inr hEq => rw [hEq]
  | inl hNan =>
    cases decodeBits_nan_of_isNaNBits src hNan.1 with
    | intro n1 h1 =>
      cases h1 with
      | intro q1 h2 =>
        cases h2 with
        | intro p1 hDec1 =>
          cases decodeBits_nan_of_isNaNBits src hNan.2 with
          | intro n2 h3 =>
            cases h3 with
            | intro q2 h4 =>
              cases h4 with
              | intro p2 hDec2 =>
                dsimp only [evalFloatToIntChecked]
                rw [hDec1, hDec2]

/-! ## Part V: Positive & Non-Vacuous Negative Controls -/

/-- Positive control: distinct quiet and signaling NaN payloads with opposite
signs satisfy `RelaxNanRel` in both `f32` and `f64`, and remain related after
negation, absolute value, and `copysign`. -/
theorem canary_relaxNan_distinct_nans_related :
    RelaxNanRel .binary32 0x7fc00001 0xff800001 ∧
    RelaxNanRel .binary64 0x7ff8000000000001 0xfff0000000000007 ∧
    RelaxNanRel .binary32
      (evalFloatNeg .binary32 0x7fc00001)
      (evalFloatNeg .binary32 0xff800001) ∧
    RelaxNanRel .binary32
      (evalFloatAbs .binary32 0x7fc00001)
      (evalFloatAbs .binary32 0xff800001) ∧
    RelaxNanRel .binary32
      (evalFloatCopysign .binary32 0x7fc00001 0x80000000)
      (evalFloatCopysign .binary32 0xff800001 0x80000000) := by
  have h32 : RelaxNanRel .binary32 0x7fc00001 0xff800001 :=
    (relaxNanBool_iff .binary32 0x7fc00001 0xff800001).mp rfl
  have h64 : RelaxNanRel .binary64 0x7ff8000000000001 0xfff0000000000007 :=
    (relaxNanBool_iff .binary64 0x7ff8000000000001 0xfff0000000000007).mp rfl
  have hOps := relaxNan_neg_abs_copysign .binary32 0x80000000 h32
  exact ⟨h32, h64, hOps.1, hOps.2.1, hOps.2.2⟩

/-- Non-vacuous negative control: distinct finite values (`1.0` vs `2.0` in
`f32` and `f64`), distinct signed zeros (`+0.0` vs `-0.0`), and NaN vs finite or
infinity all FAIL `RelaxNanRel`. -/
theorem canary_relaxNan_finite_mismatch_fails :
    ¬ RelaxNanRel .binary32 0x3f800000 0x40000000 ∧
    ¬ RelaxNanRel .binary64 0x3ff0000000000000 0x4000000000000000 ∧
    ¬ RelaxNanRel .binary32 0x00000000 0x80000000 ∧
    ¬ RelaxNanRel .binary32 0x7fc00000 0x3f800000 ∧
    ¬ RelaxNanRel .binary32 0x7fc00000 0x7f800000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hB : relaxNanBool .binary32 0x3f800000 0x40000000 = true :=
      (relaxNanBool_iff .binary32 0x3f800000 0x40000000).mpr h
    exact Bool.noConfusion hB
  · intro h
    have hB : relaxNanBool .binary64 0x3ff0000000000000 0x4000000000000000 = true :=
      (relaxNanBool_iff .binary64 0x3ff0000000000000 0x4000000000000000).mpr h
    exact Bool.noConfusion hB
  · intro h
    have hB : relaxNanBool .binary32 0x00000000 0x80000000 = true :=
      (relaxNanBool_iff .binary32 0x00000000 0x80000000).mpr h
    exact Bool.noConfusion hB
  · intro h
    have hB : relaxNanBool .binary32 0x7fc00000 0x3f800000 = true :=
      (relaxNanBool_iff .binary32 0x7fc00000 0x3f800000).mpr h
    exact Bool.noConfusion hB
  · intro h
    have hB : relaxNanBool .binary32 0x7fc00000 0x7f800000 = true :=
      (relaxNanBool_iff .binary32 0x7fc00000 0x7f800000).mpr h
    exact Bool.noConfusion hB

/-- Non-vacuous `copysign` sign-bit sensitivity control: `+qNaN` and `-qNaN` are
`RelaxNanRel`-equivalent, yet `copysign(1.0, +qNaN) = +1.0` and
`copysign(1.0, -qNaN) = -1.0` are NOT `RelaxNanRel`-equivalent. -/
theorem canary_relaxNan_copysign_nan_sign_sensitivity :
    RelaxNanRel .binary32 0x7fc00000 0xffc00000 ∧
    ¬ RelaxNanRel .binary32
      (evalFloatCopysign .binary32 0x3f800000 0x7fc00000)
      (evalFloatCopysign .binary32 0x3f800000 0xffc00000) := by
  refine ⟨(relaxNanBool_iff .binary32 0x7fc00000 0xffc00000).mp rfl, ?_⟩
  intro h
  have hB :
      relaxNanBool .binary32
        (evalFloatCopysign .binary32 0x3f800000 0x7fc00000)
        (evalFloatCopysign .binary32 0x3f800000 0xffc00000) = true :=
    (relaxNanBool_iff .binary32 _ _).mpr h
  exact Bool.noConfusion hB

end Anneal.Float

end
